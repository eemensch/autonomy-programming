"""Protocol layer defining the subset of rclpy the bridge depends on.

Rationale
---------

The bridge code is written against these Protocol classes rather than
against rclpy directly. This has three benefits:

1. Unit tests use in-memory fakes (see `fakes.py`) and run without
   any ROS2 install. The conformance suite must be runnable by
   anyone who pip-installs this package, not only by people who have
   sourced a ROS2 setup.bash.

2. The rclpy surface used by the framework is enumerated explicitly
   in one place. This is exactly what Phase 2 (Lean formalization)
   needs as the set of "external primitives" the formal model must
   account for.

3. API drift between ROS2 distributions (Humble → Iron → Jazzy →
   Kilted) is absorbed in `rclpy_adapter.py`, not leaked through
   the bridge's public types.

The Protocols are intentionally coarse: enough to implement a
`Behavior[Result]` wrapping an action client, and a `Behavior[T]`
wrapping a topic subscription. Services, parameters, tf2, and
lifecycle are out of scope for now and will be added when a scenario
needs them.

See RECONCILIATION.md (R18) for open semantic questions.
"""

from __future__ import annotations

from typing import (
    Any,
    Awaitable,
    Callable,
    Generic,
    Optional,
    Protocol,
    TypeVar,
    runtime_checkable,
)

from autonomy_programming.core import BehaviorFailed

GoalT = TypeVar("GoalT")
ResultT = TypeVar("ResultT")
FeedbackT = TypeVar("FeedbackT")
MessageT = TypeVar("MessageT")


# ---------------------------------------------------------------------------
# Status and error types
# ---------------------------------------------------------------------------


class GoalStatus:
    """Mirror of `action_msgs/GoalStatus` constants.

    We redefine these instead of importing from `action_msgs` so the
    Protocol layer has zero rclpy dependency.
    """

    UNKNOWN = 0
    ACCEPTED = 1
    EXECUTING = 2
    CANCELING = 3
    SUCCEEDED = 4
    CANCELED = 5
    ABORTED = 6


class GoalRejected(BehaviorFailed):
    """The action server rejected the goal without executing it.

    This is a framework-level `BehaviorFailed`, so it can be caught by
    `fallback`. Rationale: a rejected goal means the action will not
    run and produces no result, which is exactly the error-recovery
    case `fallback` is for.
    """


class ActionFailed(BehaviorFailed):
    """The action executed but terminated in ABORTED state.

    Distinct from `GoalRejected` (goal never started) and from
    `asyncio.CancelledError` (goal cancelled by us). See
    RECONCILIATION.md (R18) for the semantic mapping of action status
    codes.
    """

    def __init__(self, status: int, message: str = "") -> None:
        super().__init__(message or f"action aborted (status={status})")
        self.status = status


# ---------------------------------------------------------------------------
# Goal handle protocol
# ---------------------------------------------------------------------------


@runtime_checkable
class GoalHandle(Protocol, Generic[ResultT]):
    """A handle to an in-flight goal on an action server.

    Returned by `ActionClientProtocol.send_goal_async`. Exposes the
    bare minimum needed to (a) check acceptance, (b) await the result,
    (c) cancel.
    """

    @property
    def accepted(self) -> bool:
        """True iff the server accepted the goal for execution."""
        ...

    async def result(self) -> ResultT:
        """Await the final result of the goal.

        Raises:
            ActionFailed: if the goal terminated in ABORTED.
            asyncio.CancelledError: if the goal was cancelled.
        """
        ...

    @property
    def status(self) -> int:
        """Current goal status (one of GoalStatus constants)."""
        ...

    async def cancel(self) -> None:
        """Request cancellation of this goal.

        Blocks until the server acknowledges the cancellation. The
        `result()` coroutine (if still pending) will raise
        `asyncio.CancelledError`.
        """
        ...


# ---------------------------------------------------------------------------
# Action client protocol
# ---------------------------------------------------------------------------


@runtime_checkable
class ActionClientProtocol(Protocol, Generic[GoalT, ResultT]):
    """A minimal action client surface: wait-for-server + send-goal.

    Implementations exist for:
      - In-memory fakes (tests/unit tests, `fakes.FakeActionClient`)
      - Real rclpy (`rclpy_adapter.RclpyActionClient`)

    Feedback is out of scope for this Protocol; scenarios that need
    feedback can extend it, and we log the decision in RECONCILIATION.md.
    """

    async def wait_for_server(self, timeout: Optional[float] = None) -> bool:
        """Wait until the action server is available.

        Returns True if the server became available within `timeout`
        seconds, False otherwise. If `timeout` is None, waits
        indefinitely and always returns True.
        """
        ...

    async def send_goal_async(self, goal: GoalT) -> GoalHandle[ResultT]:
        """Send a goal and return a handle once acceptance is decided.

        The returned handle's `.accepted` property is the answer. If
        False, the handle's `.result()` must not be awaited (implementations
        should raise in that case).
        """
        ...


# ---------------------------------------------------------------------------
# Subscription protocol
# ---------------------------------------------------------------------------

MessageHandler = Callable[[MessageT], None]


@runtime_checkable
class SubscriptionProtocol(Protocol, Generic[MessageT]):
    """A minimal subscription surface for reading latest-value topics.

    The bridge's condition behaviours read the latest received message
    (snapshot semantics). Streaming / every-message semantics is not
    exposed here; if a scenario needs it we'll add a separate Protocol.
    """

    @property
    def latest(self) -> Optional[MessageT]:
        """The most recently received message, or None if none yet."""
        ...

    @property
    def has_received(self) -> bool:
        """True iff at least one message has been received."""
        ...

    def unsubscribe(self) -> None:
        """Tear down the subscription."""
        ...


# ---------------------------------------------------------------------------
# Node protocol
# ---------------------------------------------------------------------------


@runtime_checkable
class NodeProtocol(Protocol):
    """A factory for action clients and subscriptions.

    In real ROS2 this is wrapped around `rclpy.node.Node`. In tests it
    is the `FakeNode`. The bridge never touches a Node directly — it
    only asks a NodeProtocol to produce action clients and
    subscriptions.
    """

    def action_client(
        self, action_type: Any, action_name: str
    ) -> ActionClientProtocol[Any, Any]:
        """Create an action client for the named action."""
        ...

    def subscription(
        self, msg_type: Any, topic_name: str, *, qos: int = 10
    ) -> SubscriptionProtocol[Any]:
        """Create a latest-value subscription on the named topic."""
        ...
