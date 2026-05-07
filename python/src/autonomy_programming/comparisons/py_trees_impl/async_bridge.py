"""Bridge layer between py_trees ticks and our async FakeNode actions.

Two public entry points:

* `AsyncActionGoal` — a `py_trees.behaviour.Behaviour` that wraps
  one call to an action client's `send_goal_async` + `result()`.
* `drive_async` — an async coroutine that ticks a py_trees tree
  on a fixed cadence until it resolves to SUCCESS or FAILURE.

The design follows the pattern used in real py_trees_ros
integrations that call `rclpy.action.ActionClient`: a Behaviour
holds an internal reference to an in-flight operation, returns
RUNNING until it completes, and cancels the operation from
`terminate()` when the tree interrupts it (e.g., because a higher
priority branch took over).
"""

from __future__ import annotations

import asyncio
import time
from typing import Any, Callable, Optional

import py_trees

from autonomy_programming.core import BehaviorFailed
from autonomy_programming.ros2.protocol import GoalHandle, NodeProtocol


# ---------------------------------------------------------------------------
# Action-goal Behaviour
# ---------------------------------------------------------------------------


class AsyncActionGoal(py_trees.behaviour.Behaviour):
    """A py_trees leaf that sends one action goal and awaits its result.

    Parameters
    ----------
    name:
        Human-readable leaf name, shown in py_trees visualisations.
    node:
        The `NodeProtocol` (a `FakeNode` in the test harness) that
        produces the action client.
    action_name:
        The action name, e.g. ``"navigate_through_door"``.
    goal_fn:
        A zero-argument callable returning the goal payload. A
        callable (not a static value) is used so that goal data
        sourced from the blackboard is read *at the moment the leaf
        starts running*, not at construction time. This mirrors the
        real py_trees pattern of pulling goal fields from blackboard
        keys on `initialise()`.

    Lifecycle
    ---------
    `initialise()` spawns an asyncio Task that runs one full
    send-goal / await-result cycle. `update()` polls the task; while
    it is running, the leaf returns RUNNING. On completion the leaf
    returns SUCCESS or FAILURE (any `BehaviorFailed` maps to
    FAILURE, as does `CancelledError`). `terminate()` schedules a
    background cancellation task if the leaf is interrupted while
    the goal is still in flight; the cancel is not awaited inline
    because py_trees' `terminate` is synchronous.
    """

    def __init__(
        self,
        name: str,
        node: NodeProtocol,
        action_name: str,
        goal_fn: Callable[[], Any],
    ) -> None:
        super().__init__(name)
        self._node = node
        self._action_name = action_name
        self._goal_fn = goal_fn
        self._task: Optional[asyncio.Task] = None
        self._handle: Optional[GoalHandle[Any]] = None

    def initialise(self) -> None:
        """Kick off a fresh action call."""
        self._handle = None
        self._task = asyncio.ensure_future(self._run_goal())

    async def _run_goal(self) -> Any:
        client = self._node.action_client(None, self._action_name)
        available = await client.wait_for_server(timeout=2.0)
        if not available:
            raise BehaviorFailed(f"{self._action_name}: server unavailable")
        goal = self._goal_fn()
        handle = await client.send_goal_async(goal)
        self._handle = handle
        if not handle.accepted:
            raise BehaviorFailed(f"{self._action_name}: goal rejected")
        try:
            return await handle.result()
        except asyncio.CancelledError:
            # Ask the server to cancel; mirror `action_goal`'s shield.
            try:
                await asyncio.shield(handle.cancel())
            except asyncio.CancelledError:
                pass
            raise

    def update(self) -> py_trees.common.Status:
        if self._task is None:
            return py_trees.common.Status.FAILURE
        if not self._task.done():
            return py_trees.common.Status.RUNNING
        exc = self._task.exception()
        if exc is None:
            return py_trees.common.Status.SUCCESS
        # Any failure -> FAILURE. py_trees has no richer error channel.
        return py_trees.common.Status.FAILURE

    def terminate(self, new_status: py_trees.common.Status) -> None:
        """Cancel an in-flight goal if the tree is moving us out.

        Called by py_trees whenever this leaf transitions out of
        RUNNING (either because we completed, or because a higher
        priority branch interrupted us). In the latter case we need
        to cancel the goal on the server side, otherwise the robot
        keeps executing a command the tree has already abandoned.

        Because `terminate` is synchronous, the cancel is scheduled
        as a background task. The driver's `asyncio.sleep` between
        ticks gives it a chance to run before the next tick.
        """
        task = self._task
        handle = self._handle
        if task is not None and not task.done():
            async def _bg_cancel() -> None:
                try:
                    if handle is not None:
                        await handle.cancel()
                except Exception:
                    pass
                task.cancel()
                try:
                    await task
                except BaseException:
                    pass

            asyncio.ensure_future(_bg_cancel())

        self._task = None
        self._handle = None


# ---------------------------------------------------------------------------
# Tick-loop driver
# ---------------------------------------------------------------------------


async def drive_async(
    root: py_trees.behaviour.Behaviour,
    *,
    tick_period: float = 0.05,
    max_duration: float = 5.0,
) -> py_trees.common.Status:
    """Tick a py_trees tree on a fixed cadence until it resolves.

    Parameters
    ----------
    root:
        The root behaviour of the tree.
    tick_period:
        Seconds between ticks. Default is 0.05 (20 Hz) — the same
        cadence `autonomy_programming.reactive` polls its boolean tests at,
        so the two implementations observe the world at the same
        rate. Fair comparison requires matching this.
    max_duration:
        Hard upper bound on wall-clock seconds the tree is allowed
        to run. Raises `asyncio.TimeoutError` if the tree has not
        returned SUCCESS or FAILURE by then. Prevents infinite-loop
        test hangs.

    Returns
    -------
    The root's terminal status (SUCCESS or FAILURE).
    """
    start = time.monotonic()
    while True:
        root.tick_once()
        status = root.status
        if status in (
            py_trees.common.Status.SUCCESS,
            py_trees.common.Status.FAILURE,
        ):
            return status
        if time.monotonic() - start > max_duration:
            raise asyncio.TimeoutError(
                f"py_trees tree did not resolve within {max_duration}s"
            )
        await asyncio.sleep(tick_period)
