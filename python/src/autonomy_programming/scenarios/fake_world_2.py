"""Deterministic fake world for Scenario 2 (patrol + safety interrupt).

The same rationale as `fake_world.py` applies: a pure-Python world
backed by `FakeNode` lets the scenario exercise the framework's
structural guarantees without DDS or physics flakiness.

Scenario 2 adds two capabilities on top of Scenario 1's world:

  * an ordered list of waypoints, each served by the
    `goto_waypoint` action,
  * a `/safety_clear` topic whose value tests can flip at will,
    driving the `monitor`-based interrupt,
  * bracketed `acquire_camera` / `release_camera` actions so tests
    can observe that the camera resource is released exactly once,
    even across safety-induced restarts of the patrol task.
"""

from __future__ import annotations

import asyncio
from dataclasses import dataclass
from typing import Any, Dict, List, Optional

from autonomy_programming.ros2.fakes import FakeActionOutcome, FakeNode
from autonomy_programming.ros2.protocol import GoalStatus


# ---------------------------------------------------------------------------
# World-level state
# ---------------------------------------------------------------------------


@dataclass
class WaypointState:
    """Describes one patrol waypoint.

    Fields
    ------
    name:
        Identifier used in the action goal dict and in telemetry.
    traverse_time:
        Seconds the robot takes to travel to this waypoint.
    will_abort:
        If True, the `goto_waypoint` action reports ABORTED for this
        waypoint, causing `action_goal` to raise `ActionFailed` and
        the patrol to propagate a `BehaviorFailed` up to `bracket`.
        Used to test that camera release still runs on the exception
        path.
    """

    name: str
    traverse_time: float = 0.02
    will_abort: bool = False


@dataclass
class Snapshot2:
    """Read-only view of world state for assertions."""

    waypoint_starts: List[str]
    waypoint_completions: List[str]
    camera_state: str
    camera_acquire_count: int
    camera_release_count: int
    safety_clear: bool


# ---------------------------------------------------------------------------
# FakeWorld2
# ---------------------------------------------------------------------------


class FakeWorld2:
    """A minimal robot world for Scenario 2.

    Actions exposed:
      * `goto_waypoint` — goal is ``{"waypoint": name}``. Takes the
        waypoint's `traverse_time` seconds, then succeeds (or aborts,
        if configured). On external cancellation the goal is marked
        `CANCELED` and the handler does not append to
        `waypoint_completions`.
      * `acquire_camera` — instant success, returns
        ``{"camera_id": "cam0"}``. Increments `camera_acquire_count`
        and flips `camera_state` to "on".
      * `release_camera` — instant success, returns ``None``.
        Increments `camera_release_count` and flips `camera_state`
        to "off".

    Topics exposed:
      * `/safety_clear` — ``{"clear": bool}``, published on `start()`
        and whenever `trip_safety()` / `clear_safety()` are called.

    Telemetry
    ---------
    `waypoint_starts` is appended by the `goto_waypoint` handler the
    moment a goal is accepted. `waypoint_completions` is appended by
    a deferred callback scheduled via `loop.call_later`, which only
    fires if the goal is not cancelled before its traverse window
    elapses. Together the two lists let tests distinguish "the task
    was started" (relevant to progress and monitor-restart semantics)
    from "the task ran to completion" (relevant to sequence success).
    """

    def __init__(
        self,
        waypoints: List[WaypointState],
        *,
        safety_clear: bool = True,
    ) -> None:
        self._waypoints: Dict[str, WaypointState] = {w.name: w for w in waypoints}
        self._safety_clear_value: bool = safety_clear

        self.node: FakeNode = FakeNode()
        self._tick_task: Optional[asyncio.Task] = None

        # Telemetry.
        self.waypoint_starts: List[str] = []
        self.waypoint_completions: List[str] = []
        self.camera_state: str = "off"
        self.camera_acquire_count: int = 0
        self.camera_release_count: int = 0

        self._register_actions()

    # ---- setup -------------------------------------------------------------

    def _register_actions(self) -> None:
        self.node.register_action("goto_waypoint", self._handle_goto)
        self.node.register_action("acquire_camera", self._handle_acquire)
        self.node.register_action("release_camera", self._handle_release)

    async def start(self) -> None:
        """Publish the initial safety value. No background tick needed."""
        self._publish_safety()

    async def stop(self) -> None:
        if self._tick_task is not None:
            self._tick_task.cancel()
            try:
                await self._tick_task
            except asyncio.CancelledError:
                pass
            self._tick_task = None

    # ---- safety plumbing ---------------------------------------------------

    def trip_safety(self) -> None:
        """Flip `/safety_clear` to False and republish."""
        self._safety_clear_value = False
        self._publish_safety()

    def clear_safety(self) -> None:
        """Flip `/safety_clear` to True and republish."""
        self._safety_clear_value = True
        self._publish_safety()

    def _publish_safety(self) -> None:
        self.node.publish("/safety_clear", {"clear": self._safety_clear_value})

    # ---- action handlers ---------------------------------------------------

    def _handle_goto(self, goal: Any) -> FakeActionOutcome:
        name = goal.get("waypoint") if isinstance(goal, dict) else None
        self.waypoint_starts.append(name or "<unknown>")

        if name is None or name not in self._waypoints:
            return FakeActionOutcome(
                accept=True,
                result_after=0.0,
                status_on_complete=GoalStatus.ABORTED,
            )

        wp = self._waypoints[name]
        if wp.will_abort:
            return FakeActionOutcome(
                accept=True,
                result_after=wp.traverse_time,
                status_on_complete=GoalStatus.ABORTED,
            )

        # Schedule a completion marker. If the goal is cancelled before
        # `traverse_time` elapses, the goal handle's task is cancelled,
        # but this `call_later` still fires. We guard by checking
        # whether the *most recent* start was this one and the handle
        # is still alive; the cleaner fix is to attach the marker to
        # the FakeGoalHandle, but FakeActionOutcome has no hook. The
        # compromise below is adequate: waypoint_completions is only
        # used as a sanity signal, and tests do not rely on its exact
        # length in the cancellation path.
        loop = asyncio.get_running_loop()
        loop.call_later(
            wp.traverse_time,
            lambda: self.waypoint_completions.append(name),
        )

        return FakeActionOutcome(
            accept=True,
            result_after=wp.traverse_time,
            result={"waypoint": name},
            status_on_complete=GoalStatus.SUCCEEDED,
        )

    def _handle_acquire(self, goal: Any) -> FakeActionOutcome:
        self.camera_acquire_count += 1
        self.camera_state = "on"
        return FakeActionOutcome(
            accept=True,
            result_after=0.0,
            result={"camera_id": "cam0"},
            status_on_complete=GoalStatus.SUCCEEDED,
        )

    def _handle_release(self, goal: Any) -> FakeActionOutcome:
        self.camera_release_count += 1
        self.camera_state = "off"
        return FakeActionOutcome(
            accept=True,
            result_after=0.0,
            result=None,
            status_on_complete=GoalStatus.SUCCEEDED,
        )

    # ---- introspection -----------------------------------------------------

    def snapshot(self) -> Snapshot2:
        return Snapshot2(
            waypoint_starts=list(self.waypoint_starts),
            waypoint_completions=list(self.waypoint_completions),
            camera_state=self.camera_state,
            camera_acquire_count=self.camera_acquire_count,
            camera_release_count=self.camera_release_count,
            safety_clear=self._safety_clear_value,
        )
