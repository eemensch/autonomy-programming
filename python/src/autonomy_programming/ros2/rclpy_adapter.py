"""Thin adapter from rclpy objects to the autonomy_programming Protocols.

This module imports rclpy at module load time. Callers are expected
to have a ROS2 environment sourced (setup.bash) before importing it.
Code that should work without ROS2 must import from
`autonomy_programming.ros2.protocol` or `autonomy_programming.ros2.fakes` instead.

We deliberately keep this file small: it is the *only* place where
rclpy-specific types are allowed. Any adapter-level quirk (API drift
between Humble/Jazzy/Kilted, polling intervals, cancellation timing)
belongs here, not in the bridge code that depends on the Protocols.

Status: written against rclpy as shipped with ROS2 Jazzy Jalisco
(2024-05). The API subset we touch (ActionClient.wait_for_server,
send_goal_async, GoalHandle.get_result_async,
GoalHandle.cancel_goal_async, Node.create_subscription) has been
stable across LTS releases from Humble onwards. If future drift
occurs, add compat shims here.

See RECONCILIATION.md (R18) for open semantic questions.
"""

from __future__ import annotations

import asyncio
from typing import Any, Optional

# rclpy is a hard import here by design — this file is only loaded
# when the caller explicitly opts into the real-rclpy path.
try:
    import rclpy  # noqa: F401
    from rclpy.action import ActionClient as _RclpyActionClient
    from rclpy.node import Node as _RclpyNode
    from action_msgs.msg import GoalStatus as _RclpyGoalStatus
except ImportError as e:  # pragma: no cover
    raise ImportError(
        "autonomy_programming.ros2.rclpy_adapter requires a ROS2 environment. "
        "Source /opt/ros/<distro>/setup.bash before importing. "
        "For unit tests without ROS2, use autonomy_programming.ros2.fakes."
    ) from e

from autonomy_programming.ros2.protocol import (
    ActionClientProtocol,
    ActionFailed,
    GoalHandle,
    GoalRejected,
    GoalStatus,
    NodeProtocol,
    SubscriptionProtocol,
)


# ---------------------------------------------------------------------------
# Internal: run an rclpy Future under asyncio
# ---------------------------------------------------------------------------


async def _await_rclpy_future(future: Any) -> Any:
    """Bridge an `rclpy.task.Future` into asyncio.

    rclpy futures are not asyncio futures. We poll them at a short
    interval. This is the same pattern used by rclpy's own examples
    (`rclpy/examples/...`). A callback-based bridge is possible but
    adds complexity; polling is adequate for the cadences the
    behaviour framework cares about.
    """
    while not future.done():
        await asyncio.sleep(0.005)
    if future.exception() is not None:
        raise future.exception()  # type: ignore[misc]
    return future.result()


# ---------------------------------------------------------------------------
# GoalHandle adapter
# ---------------------------------------------------------------------------


class RclpyGoalHandle(GoalHandle[Any]):
    """Wraps an rclpy ClientGoalHandle."""

    def __init__(self, client_goal_handle: Any) -> None:
        self._handle = client_goal_handle
        self._result_future: Optional[Any] = None

    @property
    def accepted(self) -> bool:
        return bool(self._handle.accepted)

    @property
    def status(self) -> int:
        # rclpy exposes the status as an integer matching
        # action_msgs/GoalStatus; map it straight through.
        return int(self._handle.status)

    async def result(self) -> Any:
        if self._result_future is None:
            self._result_future = self._handle.get_result_async()
        wrapped = await _await_rclpy_future(self._result_future)
        status = int(wrapped.status)
        if status == GoalStatus.SUCCEEDED:
            return wrapped.result
        if status == GoalStatus.ABORTED:
            raise ActionFailed(status, "ROS2 action aborted")
        if status == GoalStatus.CANCELED:
            raise asyncio.CancelledError()
        raise ActionFailed(status, f"unexpected ROS2 goal status {status}")

    async def cancel(self) -> None:
        cancel_future = self._handle.cancel_goal_async()
        await _await_rclpy_future(cancel_future)


# ---------------------------------------------------------------------------
# ActionClient adapter
# ---------------------------------------------------------------------------


class RclpyActionClient(ActionClientProtocol[Any, Any]):
    def __init__(self, node: _RclpyNode, action_type: Any, action_name: str) -> None:
        self._client = _RclpyActionClient(node, action_type, action_name)

    async def wait_for_server(self, timeout: Optional[float] = None) -> bool:
        # rclpy's wait_for_server is blocking; step it in small
        # increments to remain co-operative with the event loop.
        step = 0.05
        elapsed = 0.0
        while True:
            if self._client.server_is_ready():
                return True
            if timeout is not None and elapsed >= timeout:
                return False
            await asyncio.sleep(step)
            elapsed += step

    async def send_goal_async(self, goal: Any) -> GoalHandle[Any]:
        future = self._client.send_goal_async(goal)
        client_goal_handle = await _await_rclpy_future(future)
        return RclpyGoalHandle(client_goal_handle)


# ---------------------------------------------------------------------------
# Subscription adapter
# ---------------------------------------------------------------------------


class RclpySubscription(SubscriptionProtocol[Any]):
    """Latest-value subscription wrapper."""

    def __init__(self, node: _RclpyNode, msg_type: Any, topic_name: str, qos: int = 10) -> None:
        self._latest: Any = None
        self._has_received = False
        self._sub = node.create_subscription(
            msg_type, topic_name, self._on_msg, qos
        )
        self._node = node

    def _on_msg(self, msg: Any) -> None:
        self._latest = msg
        self._has_received = True

    @property
    def latest(self) -> Any:
        return self._latest

    @property
    def has_received(self) -> bool:
        return self._has_received

    def unsubscribe(self) -> None:
        self._node.destroy_subscription(self._sub)


# ---------------------------------------------------------------------------
# Node adapter
# ---------------------------------------------------------------------------


class RclpyNodeAdapter(NodeProtocol):
    """Wraps an rclpy.node.Node in the framework's NodeProtocol."""

    def __init__(self, node: _RclpyNode) -> None:
        self._node = node

    def action_client(
        self, action_type: Any, action_name: str
    ) -> ActionClientProtocol[Any, Any]:
        return RclpyActionClient(self._node, action_type, action_name)

    def subscription(
        self, msg_type: Any, topic_name: str, *, qos: int = 10
    ) -> SubscriptionProtocol[Any]:
        return RclpySubscription(self._node, msg_type, topic_name, qos=qos)


def adapt_node(node: _RclpyNode) -> NodeProtocol:
    """Convenience: wrap a live rclpy.node.Node as a NodeProtocol."""
    return RclpyNodeAdapter(node)
