"""Wrap a ROS2 action client as a Behavior.

The public entry point is `action_goal`, which takes an
`ActionClientProtocol` and a goal value, and returns a
`Behavior[ResultT]`. Running the behaviour:

    1. Waits for the server (bounded by `wait_for_server_timeout`).
    2. Sends the goal.
    3. If the goal is rejected -> raises GoalRejected (BehaviorFailed).
    4. Awaits the result.
    5. If the action aborts -> raises ActionFailed (BehaviorFailed).
    6. If the outer Behavior is cancelled -> cancels the goal on the
       server, waits for acknowledgement, re-raises CancelledError.

Design choices — see RECONCILIATION.md (R18):

* Rejection and abort are both `BehaviorFailed`, so `fallback` can
  catch either. They are distinct subclasses so user code can
  distinguish if needed.
* External cancellation of the behaviour calls `GoalHandle.cancel()`
  and awaits it before propagating `CancelledError`. This gives the
  action server a chance to release resources before the framework
  moves on.
* `wait_for_server` is called on every `.run()` invocation. Alternative:
  cache acceptance per client. We chose per-run for safety (the
  server may have gone away between runs), at the cost of an extra
  round-trip. Revisit once the Lean model pins down whether
  "external effect" primitives are allowed to cache discovery state.
"""

from __future__ import annotations

import asyncio
from typing import Optional, TypeVar

from autonomy_programming.core import Behavior, BehaviorFailed
from autonomy_programming.ros2.protocol import (
    ActionClientProtocol,
    ActionFailed,
    GoalRejected,
    GoalStatus,
)

GoalT = TypeVar("GoalT")
ResultT = TypeVar("ResultT")


class ServerUnavailable(BehaviorFailed):
    """The action server did not become available within the wait timeout."""


def action_goal(
    client: ActionClientProtocol[GoalT, ResultT],
    goal: GoalT,
    *,
    wait_for_server_timeout: Optional[float] = 5.0,
    name: str = "",
) -> Behavior[ResultT]:
    """Build a Behavior that sends a goal and awaits the result.

    Parameters
    ----------
    client:
        An action client implementing `ActionClientProtocol`. May be
        a real rclpy-backed adapter or a fake.
    goal:
        The goal message value, of whatever type the client expects.
    wait_for_server_timeout:
        Seconds to wait for the action server to become available. If
        the server is not up by then, the behaviour raises
        `ServerUnavailable` (catchable via `fallback`). Pass None to
        wait indefinitely.
    name:
        Optional human-readable name for the resulting Behavior.

    Returns
    -------
    Behavior[ResultT] that completes with the action's result on
    SUCCEEDED, raises `GoalRejected` on rejection, `ActionFailed` on
    abort, or `ServerUnavailable` if the server never appears.
    External cancellation triggers a goal cancel on the server.
    """

    async def _factory() -> ResultT:
        # 1. Wait for server.
        available = await client.wait_for_server(timeout=wait_for_server_timeout)
        if not available:
            raise ServerUnavailable(
                f"action server unavailable after {wait_for_server_timeout}s"
            )

        # 2. Send goal.
        handle = await client.send_goal_async(goal)
        if not handle.accepted:
            raise GoalRejected("goal rejected by action server")

        # 3. Await the result, cancelling the server-side goal on
        #    outer cancellation.
        try:
            return await handle.result()
        except asyncio.CancelledError:
            # Ask the server to cancel, then re-raise so the outer
            # framework sees the cancellation. Shield the cancel
            # request itself from further cancellation so it actually
            # runs.
            try:
                await asyncio.shield(handle.cancel())
            except asyncio.CancelledError:
                pass
            raise
        except ActionFailed:
            raise
        # Other exceptions propagate as-is (programmer errors, rclpy
        # internal faults, etc.).

    display = name or f"action_goal({goal!r})"
    return Behavior(_factory, name=display)


def action_goal_or_none(
    client: ActionClientProtocol[GoalT, ResultT],
    goal: GoalT,
    *,
    wait_for_server_timeout: Optional[float] = 5.0,
    name: str = "",
) -> Behavior[Optional[ResultT]]:
    """Variant that maps all BehaviorFailed outcomes to None.

    Useful when an action is "fire and forget from the caller's
    perspective": success yields the result, any failure yields None.
    This does NOT catch `CancelledError` — cancellation still
    propagates.

    Note: this is a convenience. Prefer `action_goal` + `fallback` in
    code where the distinction between rejection, abort, and server
    unavailability matters.
    """

    base = action_goal(
        client,
        goal,
        wait_for_server_timeout=wait_for_server_timeout,
        name=name,
    )

    async def _factory() -> Optional[ResultT]:
        try:
            return await base.run()
        except BehaviorFailed:
            return None

    return Behavior(_factory, name=f"{base.name}?")
