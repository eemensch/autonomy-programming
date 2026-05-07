"""In-memory fakes implementing the ROS2 Protocols.

These exist so the bridge unit tests can exercise every code path
without requiring a running ROS2 system. They are intentionally
simple: no DDS, no message type validation, no concurrency beyond
asyncio primitives.

Usage pattern
-------------

    node = FakeNode()

    # Register an action handler on the fake node.
    def handle_nav(goal):
        return FakeActionOutcome(
            accept=True,
            result_after=0.05,
            result={"pose": goal["target"]},
        )

    node.register_action("navigate_to_pose", handle_nav)
    client = node.action_client(None, "navigate_to_pose")
    handle = await client.send_goal_async({"target": "door_A"})
    result = await handle.result()

    # Subscriptions are configured by publishing directly.
    sub = node.subscription(None, "/battery", qos=10)
    node.publish("/battery", {"percentage": 42.0})
    assert sub.latest == {"percentage": 42.0}
"""

from __future__ import annotations

import asyncio
from dataclasses import dataclass, field
from typing import Any, Callable, Dict, List, Optional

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
# Action fake
# ---------------------------------------------------------------------------


@dataclass
class FakeActionOutcome:
    """Describes what a fake action server should do with a goal.

    Fields
    ------
    accept:
        Whether the server accepts the goal. False means the goal
        handle's `.accepted` will be False and `.result()` will raise
        `GoalRejected`.
    result_after:
        Seconds to wait after acceptance before the result is
        available. During this window, the goal is cancellable.
    result:
        The value to return from `.result()` if the goal completes
        successfully.
    status_on_complete:
        One of `GoalStatus.SUCCEEDED` / `ABORTED`. SUCCEEDED yields
        `result`; ABORTED raises `ActionFailed`.
    """

    accept: bool = True
    result_after: float = 0.0
    result: Any = None
    status_on_complete: int = GoalStatus.SUCCEEDED


ActionHandler = Callable[[Any], FakeActionOutcome]


class FakeGoalHandle(GoalHandle[Any]):
    """In-memory GoalHandle backed by an asyncio task."""

    def __init__(self, outcome: FakeActionOutcome) -> None:
        self._outcome = outcome
        self._accepted = outcome.accept
        self._status = (
            GoalStatus.ACCEPTED if outcome.accept else GoalStatus.UNKNOWN
        )
        self._cancel_requested = False
        self._result_event: asyncio.Event = asyncio.Event()
        if outcome.accept:
            self._task: Optional[asyncio.Task] = asyncio.create_task(
                self._run_outcome()
            )
        else:
            self._task = None

    async def _run_outcome(self) -> None:
        self._status = GoalStatus.EXECUTING
        try:
            if self._outcome.result_after > 0:
                await asyncio.sleep(self._outcome.result_after)
        except asyncio.CancelledError:
            self._status = GoalStatus.CANCELED
            self._result_event.set()
            raise
        if self._cancel_requested:
            self._status = GoalStatus.CANCELED
        else:
            self._status = self._outcome.status_on_complete
        self._result_event.set()

    @property
    def accepted(self) -> bool:
        return self._accepted

    @property
    def status(self) -> int:
        return self._status

    async def result(self) -> Any:
        if not self._accepted:
            raise GoalRejected("fake: goal was not accepted")
        await self._result_event.wait()
        if self._status == GoalStatus.SUCCEEDED:
            return self._outcome.result
        if self._status == GoalStatus.ABORTED:
            raise ActionFailed(GoalStatus.ABORTED, "fake: goal aborted")
        if self._status == GoalStatus.CANCELED:
            raise asyncio.CancelledError()
        raise ActionFailed(self._status, f"fake: unexpected status {self._status}")

    async def cancel(self) -> None:
        if self._task is None or self._task.done():
            return
        self._cancel_requested = True
        self._task.cancel()
        try:
            await self._task
        except asyncio.CancelledError:
            pass


class FakeActionClient(ActionClientProtocol[Any, Any]):
    """Fake action client dispatched against a FakeNode handler."""

    def __init__(
        self,
        node: "FakeNode",
        action_name: str,
    ) -> None:
        self._node = node
        self._action_name = action_name

    async def wait_for_server(self, timeout: Optional[float] = None) -> bool:
        # The fake node "serves" an action iff a handler is registered.
        deadline_elapsed = 0.0
        step = 0.01
        while True:
            if self._action_name in self._node._action_handlers:
                return True
            if timeout is not None and deadline_elapsed >= timeout:
                return False
            if timeout is None:
                # No handler and no timeout: wait forever (poll).
                await asyncio.sleep(step)
                continue
            await asyncio.sleep(step)
            deadline_elapsed += step

    async def send_goal_async(self, goal: Any) -> GoalHandle[Any]:
        handler = self._node._action_handlers.get(self._action_name)
        if handler is None:
            # No server: fake an immediate rejection.
            outcome = FakeActionOutcome(accept=False)
        else:
            outcome = handler(goal)
        return FakeGoalHandle(outcome)


# ---------------------------------------------------------------------------
# Subscription fake
# ---------------------------------------------------------------------------


class FakeSubscription(SubscriptionProtocol[Any]):
    def __init__(self, topic: str) -> None:
        self._topic = topic
        self._latest: Any = None
        self._has_received = False
        self._active = True

    def _receive(self, msg: Any) -> None:
        if not self._active:
            return
        self._latest = msg
        self._has_received = True

    @property
    def latest(self) -> Any:
        return self._latest

    @property
    def has_received(self) -> bool:
        return self._has_received

    def unsubscribe(self) -> None:
        self._active = False


# ---------------------------------------------------------------------------
# Node fake
# ---------------------------------------------------------------------------


class FakeNode(NodeProtocol):
    """A minimal NodeProtocol implementation for tests.

    `register_action` attaches a handler function that maps each
    incoming goal to a `FakeActionOutcome`. `publish` broadcasts a
    message to all subscriptions on the given topic.
    """

    def __init__(self) -> None:
        self._action_handlers: Dict[str, ActionHandler] = {}
        self._subscriptions: Dict[str, List[FakeSubscription]] = {}

    # Action plumbing --------------------------------------------------------

    def register_action(self, action_name: str, handler: ActionHandler) -> None:
        self._action_handlers[action_name] = handler

    def unregister_action(self, action_name: str) -> None:
        self._action_handlers.pop(action_name, None)

    def action_client(
        self, action_type: Any, action_name: str
    ) -> ActionClientProtocol[Any, Any]:
        return FakeActionClient(self, action_name)

    # Subscription plumbing --------------------------------------------------

    def subscription(
        self, msg_type: Any, topic_name: str, *, qos: int = 10
    ) -> SubscriptionProtocol[Any]:
        sub = FakeSubscription(topic_name)
        self._subscriptions.setdefault(topic_name, []).append(sub)
        return sub

    def publish(self, topic_name: str, msg: Any) -> None:
        for sub in self._subscriptions.get(topic_name, []):
            sub._receive(msg)
