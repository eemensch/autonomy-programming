"""Deterministic fake world for the multi-drone swarm SAR scenario.

Same rationale as ``fake_world_drone.py`` and ``fake_world_arm.py``:
a pure-Python world backed by N independent ``FakeNode`` instances
lets the scenario exercise the framework's structural guarantees
without Gazebo or physics. The scenario_swarm brain receives one
``NodeProtocol`` per drone via the ``nodes`` accessor.

Geometry
--------

Each drone has a sector represented as a list of named ``(x, y)``
waypoints. The beacon lives at a fixed ``(x, y)`` somewhere in the
union of the sectors. A waypoint "detects" the beacon iff the
Euclidean distance between the waypoint and the beacon is at most
``sensor_range``.

Per-drone telemetry
-------------------

For each drone (keyed by name):

* ``takeoff_count``, ``land_count``: bracket lifecycle.
* ``fly_to_starts``: ordered waypoint names visited.
* ``scan_starts``, ``scan_detections``: scan attempts and the subset
  that detected the beacon.
* ``command_times``: monotonic event-loop time of every fly_to /
  scan goal accepted for this drone, used by the immediate-cancel
  observability test.
* ``terminal_time``: the loop time at which this drone's
  ``search_route`` exited (success or failure), or ``None`` if it
  was cancelled by the parent quorum before exiting on its own.
* ``terminal_kind``: one of ``"success"``, ``"failure"``,
  ``"cancelled"``, or ``None`` (still running).
"""

from __future__ import annotations

import asyncio
from dataclasses import dataclass, field
from math import hypot
from typing import Any, Dict, List, Optional, Sequence

from autonomy_programming.ros2.fakes import FakeActionOutcome, FakeNode
from autonomy_programming.ros2.protocol import GoalStatus
from autonomy_programming.scenarios.scenario_swarm import Beacon, Waypoint


@dataclass
class DroneTelemetry:
    """Read-only view of one drone's world state for assertions."""

    name: str
    takeoff_count: int
    land_count: int
    fly_to_starts: List[str]
    scan_starts: List[str]
    scan_detections: List[str]
    command_times: List[float]
    terminal_time: Optional[float]
    terminal_kind: Optional[str]


@dataclass
class SwarmSnapshot:
    """Snapshot of every drone plus mission-level telemetry."""

    drones: Dict[str, DroneTelemetry]


class FakeWorldSwarm:
    """Multi-drone fake world for the swarm SAR scenario.

    Parameters
    ----------
    sectors
        Mapping ``drone_name -> waypoint route``. The number of
        drones is ``len(sectors)``.
    beacon
        The beacon position. A waypoint detects the beacon iff its
        Euclidean distance to ``beacon`` is at most ``sensor_range``.
    sensor_range
        Detection radius (units match waypoint / beacon coordinates).
    fly_time
        Seconds each ``fly_to`` action takes.
    scan_time
        Seconds each ``scan`` action takes.
    """

    def __init__(
        self,
        sectors: Dict[str, Sequence[Waypoint]],
        beacon: Beacon,
        *,
        sensor_range: float = 2.0,
        fly_time: float = 0.02,
        scan_time: float = 0.005,
    ) -> None:
        self._beacon = beacon
        self._sensor_range = sensor_range
        self._fly_time = fly_time
        self._scan_time = scan_time

        self._sectors: Dict[str, List[Waypoint]] = {
            name: list(route) for name, route in sectors.items()
        }
        self._nodes: Dict[str, FakeNode] = {
            name: FakeNode() for name in sectors
        }

        # Per-drone telemetry.
        self._takeoff_count: Dict[str, int] = {n: 0 for n in sectors}
        self._land_count: Dict[str, int] = {n: 0 for n in sectors}
        self._fly_to_starts: Dict[str, List[str]] = {n: [] for n in sectors}
        self._scan_starts: Dict[str, List[str]] = {n: [] for n in sectors}
        self._scan_detections: Dict[str, List[str]] = {n: [] for n in sectors}
        self._command_times: Dict[str, List[float]] = {n: [] for n in sectors}
        self._terminal_time: Dict[str, Optional[float]] = {n: None for n in sectors}
        self._terminal_kind: Dict[str, Optional[str]] = {n: None for n in sectors}

        # Per-drone fly-time override for the adversarial-timing test.
        # If set, overrides ``fly_time`` for the named drone only.
        self._fly_time_override: Dict[str, float] = {}

        self._register_actions()

    # ---- setup -------------------------------------------------------------

    @property
    def nodes(self) -> List[FakeNode]:
        """Per-drone NodeProtocols in deterministic name order."""
        return [self._nodes[name] for name in self._sectors]

    @property
    def drone_names(self) -> List[str]:
        return list(self._sectors)

    def sector(self, name: str) -> List[Waypoint]:
        return list(self._sectors[name])

    def _register_actions(self) -> None:
        for drone_name, node in self._nodes.items():
            node.register_action(
                "takeoff", self._make_takeoff_handler(drone_name)
            )
            node.register_action(
                "land", self._make_land_handler(drone_name)
            )
            node.register_action(
                "fly_to", self._make_fly_to_handler(drone_name)
            )
            node.register_action(
                "scan", self._make_scan_handler(drone_name)
            )

    async def start(self) -> None:
        pass

    async def stop(self) -> None:
        pass

    # ---- adversarial-timing knob ------------------------------------------

    def set_fly_time(self, drone_name: str, seconds: float) -> None:
        """Override ``fly_time`` for one drone (for adversarial timing tests)."""
        self._fly_time_override[drone_name] = seconds

    # ---- terminal-status hooks --------------------------------------------

    def record_terminal(self, drone_name: str, kind: str) -> None:
        """Record that a drone's ``search_route`` exited with the given kind.

        Called by the ``record_drone_outcome`` helper that tests wire
        into the brain (see ``test_scenario_swarm.py``). Not called
        by the production scenario_swarm; it is purely a test
        instrumentation hook.
        """
        loop = asyncio.get_running_loop()
        self._terminal_time[drone_name] = loop.time()
        self._terminal_kind[drone_name] = kind

    # ---- action handlers ---------------------------------------------------

    def _make_takeoff_handler(self, drone_name: str):
        def _handle(goal: Any) -> FakeActionOutcome:
            self._takeoff_count[drone_name] += 1
            altitude = (
                goal.get("altitude", 2.0) if isinstance(goal, dict) else 2.0
            )
            return FakeActionOutcome(
                accept=True,
                result_after=0.0,
                result={"altitude": altitude},
                status_on_complete=GoalStatus.SUCCEEDED,
            )

        return _handle

    def _make_land_handler(self, drone_name: str):
        def _handle(goal: Any) -> FakeActionOutcome:
            self._land_count[drone_name] += 1
            return FakeActionOutcome(
                accept=True,
                result_after=0.0,
                result={},
                status_on_complete=GoalStatus.SUCCEEDED,
            )

        return _handle

    def _make_fly_to_handler(self, drone_name: str):
        def _handle(goal: Any) -> FakeActionOutcome:
            wp_name = (
                goal.get("waypoint", "<unknown>")
                if isinstance(goal, dict)
                else "<unknown>"
            )
            self._fly_to_starts[drone_name].append(wp_name)
            loop = asyncio.get_running_loop()
            self._command_times[drone_name].append(loop.time())
            duration = self._fly_time_override.get(drone_name, self._fly_time)
            return FakeActionOutcome(
                accept=True,
                result_after=duration,
                result={"waypoint": wp_name},
                status_on_complete=GoalStatus.SUCCEEDED,
            )

        return _handle

    def _make_scan_handler(self, drone_name: str):
        def _handle(goal: Any) -> FakeActionOutcome:
            wp_name = (
                goal.get("waypoint", "<unknown>")
                if isinstance(goal, dict)
                else "<unknown>"
            )
            x = goal.get("x", 0.0) if isinstance(goal, dict) else 0.0
            y = goal.get("y", 0.0) if isinstance(goal, dict) else 0.0
            self._scan_starts[drone_name].append(wp_name)
            loop = asyncio.get_running_loop()
            self._command_times[drone_name].append(loop.time())

            distance = hypot(x - self._beacon.x, y - self._beacon.y)
            detected = distance <= self._sensor_range
            if detected:
                self._scan_detections[drone_name].append(wp_name)
                return FakeActionOutcome(
                    accept=True,
                    result_after=self._scan_time,
                    result={"waypoint": wp_name, "detected": True},
                    status_on_complete=GoalStatus.SUCCEEDED,
                )
            else:
                return FakeActionOutcome(
                    accept=True,
                    result_after=self._scan_time,
                    result={"waypoint": wp_name, "detected": False},
                    status_on_complete=GoalStatus.ABORTED,
                )

        return _handle

    # ---- introspection -----------------------------------------------------

    def snapshot(self) -> SwarmSnapshot:
        return SwarmSnapshot(
            drones={
                name: DroneTelemetry(
                    name=name,
                    takeoff_count=self._takeoff_count[name],
                    land_count=self._land_count[name],
                    fly_to_starts=list(self._fly_to_starts[name]),
                    scan_starts=list(self._scan_starts[name]),
                    scan_detections=list(self._scan_detections[name]),
                    command_times=list(self._command_times[name]),
                    terminal_time=self._terminal_time[name],
                    terminal_kind=self._terminal_kind[name],
                )
                for name in self._sectors
            }
        )
