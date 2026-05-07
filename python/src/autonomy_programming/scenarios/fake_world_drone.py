"""Deterministic fake world for the drone inspection scenario.

Same rationale as ``fake_world.py`` and ``fake_world_2.py``: a
pure-Python world backed by ``FakeNode`` lets the scenario exercise
the framework's structural guarantees without Gazebo or physics.

Actions exposed:
  * ``takeoff``  — instant success, returns ``{"altitude": <alt>}``.
  * ``land``     — instant success, returns ``{}``.
  * ``fly_to``   — takes ``fly_time`` seconds, returns ``{"waypoint": name}``.
                   Cancellation is supported (goal marked CANCELED).
  * ``inspect``  — takes ``duration`` from goal dict, returns
                   ``{"waypoint": name, "inspected": True}``.

Topics exposed:
  * ``/geofence_status`` — ``{"violated": bool}``, published on
    ``start()`` and whenever ``violate_geofence()`` / ``clear_geofence()``
    are called.

Telemetry
---------
``takeoff_count``, ``land_count``: bracket lifecycle.
``fly_to_starts``, ``fly_to_completions``: waypoint ordering.
``inspect_starts``, ``inspect_completions``: inspection progress.
``fly_to_during_recovery``: count of fly_to goals accepted while
geofence is violated — should be 0 (one-sidedness).
"""

from __future__ import annotations

import asyncio
from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional

from autonomy_programming.ros2.fakes import FakeActionOutcome, FakeNode
from autonomy_programming.ros2.protocol import GoalStatus


@dataclass
class DroneSnapshot:
    """Read-only view of world state for assertions."""

    takeoff_count: int
    land_count: int
    fly_to_starts: List[str]
    fly_to_completions: List[str]
    fly_to_during_recovery: int
    inspect_starts: List[str]
    inspect_completions: List[str]
    geofence_violated: bool


class FakeWorldDrone:
    """A minimal drone world for the inspection scenario.

    Parameters
    ----------
    waypoints:
        List of valid waypoint names.
    fly_time:
        Seconds each ``fly_to`` action takes.
    inspect_time_override:
        If set, overrides the ``duration`` field from the goal dict
        for all inspect actions.  Useful for testing timeouts.
    geofence_violated:
        Initial geofence state.
    """

    def __init__(
        self,
        waypoints: List[str],
        *,
        fly_time: float = 0.02,
        inspect_time_override: Optional[float] = None,
        geofence_violated: bool = False,
    ) -> None:
        self._waypoints = set(waypoints)
        self._fly_time = fly_time
        self._inspect_time_override = inspect_time_override
        self._geofence_violated = geofence_violated

        self.node: FakeNode = FakeNode()

        # Telemetry.
        self.takeoff_count: int = 0
        self.land_count: int = 0
        self.fly_to_starts: List[str] = []
        self.fly_to_completions: List[str] = []
        self.fly_to_during_recovery: int = 0
        self.inspect_starts: List[str] = []
        self.inspect_completions: List[str] = []

        self._register_actions()

    # ---- setup -------------------------------------------------------------

    def _register_actions(self) -> None:
        self.node.register_action("takeoff", self._handle_takeoff)
        self.node.register_action("land", self._handle_land)
        self.node.register_action("fly_to", self._handle_fly_to)
        self.node.register_action("inspect", self._handle_inspect)

    async def start(self) -> None:
        self._publish_geofence()

    async def stop(self) -> None:
        pass

    # ---- geofence plumbing -------------------------------------------------

    def violate_geofence(self) -> None:
        self._geofence_violated = True
        self._publish_geofence()

    def clear_geofence(self) -> None:
        self._geofence_violated = False
        self._publish_geofence()

    def _publish_geofence(self) -> None:
        self.node.publish("/geofence_status", {"violated": self._geofence_violated})

    # ---- action handlers ---------------------------------------------------

    def _handle_takeoff(self, goal: Any) -> FakeActionOutcome:
        self.takeoff_count += 1
        altitude = goal.get("altitude", 2.0) if isinstance(goal, dict) else 2.0
        return FakeActionOutcome(
            accept=True,
            result_after=0.0,
            result={"altitude": altitude},
            status_on_complete=GoalStatus.SUCCEEDED,
        )

    def _handle_land(self, goal: Any) -> FakeActionOutcome:
        self.land_count += 1
        return FakeActionOutcome(
            accept=True,
            result_after=0.0,
            result={},
            status_on_complete=GoalStatus.SUCCEEDED,
        )

    def _handle_fly_to(self, goal: Any) -> FakeActionOutcome:
        name = goal.get("waypoint") if isinstance(goal, dict) else None
        self.fly_to_starts.append(name or "<unknown>")
        if self._geofence_violated:
            self.fly_to_during_recovery += 1

        loop = asyncio.get_running_loop()
        loop.call_later(
            self._fly_time,
            lambda: self.fly_to_completions.append(name or "<unknown>"),
        )

        return FakeActionOutcome(
            accept=True,
            result_after=self._fly_time,
            result={"waypoint": name},
            status_on_complete=GoalStatus.SUCCEEDED,
        )

    def _handle_inspect(self, goal: Any) -> FakeActionOutcome:
        name = goal.get("waypoint", "<unknown>") if isinstance(goal, dict) else "<unknown>"
        duration = goal.get("duration", 0.5) if isinstance(goal, dict) else 0.5
        if self._inspect_time_override is not None:
            duration = self._inspect_time_override
        self.inspect_starts.append(name)

        loop = asyncio.get_running_loop()
        loop.call_later(
            duration,
            lambda: self.inspect_completions.append(name),
        )

        return FakeActionOutcome(
            accept=True,
            result_after=duration,
            result={"waypoint": name, "inspected": True},
            status_on_complete=GoalStatus.SUCCEEDED,
        )

    # ---- introspection -----------------------------------------------------

    def snapshot(self) -> DroneSnapshot:
        return DroneSnapshot(
            takeoff_count=self.takeoff_count,
            land_count=self.land_count,
            fly_to_starts=list(self.fly_to_starts),
            fly_to_completions=list(self.fly_to_completions),
            fly_to_during_recovery=self.fly_to_during_recovery,
            inspect_starts=list(self.inspect_starts),
            inspect_completions=list(self.inspect_completions),
            geofence_violated=self._geofence_violated,
        )
