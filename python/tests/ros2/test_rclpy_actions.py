"""End-to-end tests for the rclpy action-client adapter.

Each test stands up an in-process ActionServer using the standard
`action_tutorials_interfaces/Fibonacci` action type, then exercises
the bridge against it. Every action lifecycle path the bridge cares
about (accept/reject, succeed/abort, external cancel, server
unavailable) is covered here.

The action server used in each test is parameterized via the fields
of the `ServerPolicy` dataclass, so each test declares exactly the
behaviour it wants and nothing else.
"""

from __future__ import annotations

import asyncio
import threading
import time
from dataclasses import dataclass
from typing import Optional

import pytest

rclpy = pytest.importorskip("rclpy")

from action_tutorials_interfaces.action import Fibonacci  # noqa: E402
from rclpy.action import ActionServer, CancelResponse, GoalResponse  # noqa: E402
from rclpy.action.server import ServerGoalHandle  # noqa: E402
from rclpy.callback_groups import ReentrantCallbackGroup  # noqa: E402
from rclpy.executors import MultiThreadedExecutor  # noqa: E402
from rclpy.node import Node  # noqa: E402

from autonomy_programming.ros2 import ActionFailed, GoalRejected  # noqa: E402
from autonomy_programming.ros2.actions import (  # noqa: E402
    ServerUnavailable,
    action_goal,
)
from autonomy_programming.ros2.rclpy_adapter import adapt_node  # noqa: E402

pytestmark = pytest.mark.ros2


# ---------------------------------------------------------------------------
# Test server: a configurable Fibonacci server
# ---------------------------------------------------------------------------


@dataclass
class ServerPolicy:
    """Declarative configuration for the test action server.

    Fields
    ------
    accept:
        Whether to accept incoming goals.
    execute_delay:
        Seconds to sleep inside the execute callback before returning.
        Gives tests a window to cancel.
    outcome:
        One of "succeed", "abort". Determines which status the server
        reports after the delay.
    """

    accept: bool = True
    execute_delay: float = 0.0
    outcome: str = "succeed"


class FibonacciTestServer:
    """In-process Fibonacci action server driven by a ServerPolicy.

    We use ReentrantCallbackGroup + MultiThreadedExecutor so that the
    cancel callback can run while the execute callback is still
    blocked inside its sleep. This is the standard pattern for
    cancellable rclpy action servers.
    """

    def __init__(self, node: Node, action_name: str, policy: ServerPolicy) -> None:
        self._policy = policy
        self._cb_group = ReentrantCallbackGroup()
        self._server = ActionServer(
            node,
            Fibonacci,
            action_name,
            execute_callback=self._execute_cb,
            goal_callback=self._goal_cb,
            cancel_callback=self._cancel_cb,
            callback_group=self._cb_group,
        )

    def _goal_cb(self, goal_request) -> GoalResponse:
        return GoalResponse.ACCEPT if self._policy.accept else GoalResponse.REJECT

    def _cancel_cb(self, goal_handle: ServerGoalHandle) -> CancelResponse:
        return CancelResponse.ACCEPT

    def _execute_cb(self, goal_handle: ServerGoalHandle):
        # Use blocking time.sleep broken into small chunks so the
        # cancel callback (running on a different thread) can flip
        # the cancel-requested flag mid-execution.
        deadline = time.monotonic() + self._policy.execute_delay
        while time.monotonic() < deadline:
            if goal_handle.is_cancel_requested:
                goal_handle.canceled()
                result = Fibonacci.Result()
                result.sequence = []
                return result
            time.sleep(0.01)

        if self._policy.outcome == "succeed":
            goal_handle.succeed()
            result = Fibonacci.Result()
            result.sequence = [0, 1, 1, 2, 3]
            return result
        elif self._policy.outcome == "abort":
            goal_handle.abort()
            result = Fibonacci.Result()
            result.sequence = []
            return result
        else:
            raise ValueError(f"unknown outcome {self._policy.outcome!r}")

    def destroy(self) -> None:
        self._server.destroy()


# ---------------------------------------------------------------------------
# Fixture: spinning multithreaded node + configurable server
# ---------------------------------------------------------------------------


@pytest.fixture
def mt_node():
    """A Node with a MultiThreadedExecutor running in a background thread.

    Multithreaded is required so the cancel callback and execute
    callback can run concurrently — see FibonacciTestServer for why.
    """
    ctx = rclpy.context.Context()
    rclpy.init(context=ctx)
    node = Node("bl_test_action_node", context=ctx)
    executor = MultiThreadedExecutor(num_threads=4, context=ctx)
    executor.add_node(node)

    stop = threading.Event()

    def _spin() -> None:
        while not stop.is_set():
            executor.spin_once(timeout_sec=0.05)

    thread = threading.Thread(target=_spin, daemon=True)
    thread.start()
    try:
        yield node
    finally:
        stop.set()
        thread.join(timeout=2.0)
        executor.shutdown()
        node.destroy_node()
        rclpy.shutdown(context=ctx)


def _make_goal(order: int = 5) -> Fibonacci.Goal:
    g = Fibonacci.Goal()
    g.order = order
    return g


# ---------------------------------------------------------------------------
# Tests
# ---------------------------------------------------------------------------


async def test_rclpy_action_success(mt_node):
    server = FibonacciTestServer(
        mt_node,
        "bl_fib_success",
        ServerPolicy(accept=True, execute_delay=0.05, outcome="succeed"),
    )
    try:
        protocol_node = adapt_node(mt_node)
        client = protocol_node.action_client(Fibonacci, "bl_fib_success")

        result = await action_goal(
            client, _make_goal(), wait_for_server_timeout=5.0
        ).run()
        assert list(result.sequence) == [0, 1, 1, 2, 3]
    finally:
        server.destroy()


async def test_rclpy_action_rejected(mt_node):
    server = FibonacciTestServer(
        mt_node,
        "bl_fib_reject",
        ServerPolicy(accept=False),
    )
    try:
        protocol_node = adapt_node(mt_node)
        client = protocol_node.action_client(Fibonacci, "bl_fib_reject")

        with pytest.raises(GoalRejected):
            await action_goal(
                client, _make_goal(), wait_for_server_timeout=5.0
            ).run()
    finally:
        server.destroy()


async def test_rclpy_action_aborted(mt_node):
    server = FibonacciTestServer(
        mt_node,
        "bl_fib_abort",
        ServerPolicy(accept=True, execute_delay=0.05, outcome="abort"),
    )
    try:
        protocol_node = adapt_node(mt_node)
        client = protocol_node.action_client(Fibonacci, "bl_fib_abort")

        with pytest.raises(ActionFailed):
            await action_goal(
                client, _make_goal(), wait_for_server_timeout=5.0
            ).run()
    finally:
        server.destroy()


async def test_rclpy_action_external_cancel(mt_node):
    """Cancelling the Behavior task must cancel the goal on the server."""
    server = FibonacciTestServer(
        mt_node,
        "bl_fib_long",
        ServerPolicy(accept=True, execute_delay=5.0, outcome="succeed"),
    )
    try:
        protocol_node = adapt_node(mt_node)
        client = protocol_node.action_client(Fibonacci, "bl_fib_long")

        behavior = action_goal(
            client, _make_goal(), wait_for_server_timeout=5.0
        )
        task = asyncio.create_task(behavior.run())
        # Let the goal reach the server and start executing.
        await asyncio.sleep(0.3)
        task.cancel()
        with pytest.raises(asyncio.CancelledError):
            await task
    finally:
        server.destroy()


async def test_rclpy_action_server_unavailable(mt_node):
    """No server registered under this name => ServerUnavailable."""
    protocol_node = adapt_node(mt_node)
    client = protocol_node.action_client(Fibonacci, "bl_fib_nothing_here")

    with pytest.raises(ServerUnavailable):
        await action_goal(
            client, _make_goal(), wait_for_server_timeout=0.3
        ).run()
