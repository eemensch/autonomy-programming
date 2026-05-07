"""A deterministic fake robot world for Phase 4 scenario validation.

Rationale
---------

The purpose of Phase 4 is to demonstrate that the framework's
structural guarantees (chattering-freedom, progress, typed data
passing) hold when a real robot is driven through a realistic
control flow. A physics simulator (Gazebo) adds nothing to that
demonstration because the guarantees are properties of the
*behaviour algebra*, not of the robot dynamics. What it does add is
non-determinism (DDS discovery, physics stepping, CPU-dependent
timing), which makes the comparison tier (BT.CPP / py_trees) unfair
and the tests flaky.

`FakeWorld` is therefore the primary artifact for scenario
validation. It:

  * owns a `FakeNode` from `autonomy_programming.ros2.fakes`, so the scenario
    behaviour composition is written against the same `NodeProtocol`
    that a real-rclpy deployment uses — a one-line swap;
  * runs a background asyncio tick loop that advances world state
    (battery drain, charging, door timers) in small steps;
  * lets tests *precisely* control physical conditions: force a
    specific battery value, open or block a door, inject oscillation.

A Gazebo-backed version is a separate, optional deployment check
that validates "the same behaviour composition actually drives a real
Nav2 stack." It is not the scientific artifact.
"""

from __future__ import annotations

import asyncio
from dataclasses import dataclass, field
from typing import Any, Callable, Dict, List, Optional

from autonomy_programming.ros2.fakes import FakeActionOutcome, FakeNode
from autonomy_programming.ros2.protocol import GoalStatus


# ---------------------------------------------------------------------------
# World-level state
# ---------------------------------------------------------------------------


@dataclass
class DoorState:
    """Describes one physical door in the world.

    Fields
    ------
    name:
        Stable identifier used by the behaviour composition as the
        action-name suffix (e.g. `navigate_through_door/door_A`).
    open:
        Whether the door is currently passable. A closed door rejects
        navigation attempts.
    traverse_time:
        Seconds a successful navigation through this door takes.
    """

    name: str
    open: bool = True
    traverse_time: float = 0.05


@dataclass
class BatteryState:
    """Mutable battery state tracked by the world tick loop.

    Fields
    ------
    percentage:
        Current battery level in [0, 100].
    drain_rate:
        Percentage points lost per simulated second while the robot
        is navigating (not docked).
    charge_rate:
        Percentage points gained per simulated second while docked.
    noise_amplitude:
        If non-zero, the battery percentage reported on the topic
        is the true value plus a deterministic square-wave of this
        amplitude, flipping sign every `noise_period` seconds. This
        is used to exercise chattering-freedom: the *reported*
        battery flaps across the threshold while the *true* battery
        stays unambiguously low, and the monitor must not interrupt
        recovery.
    noise_period:
        Seconds between sign flips of the square wave.
    """

    percentage: float = 100.0
    drain_rate: float = 0.0
    charge_rate: float = 0.0
    noise_amplitude: float = 0.0
    noise_period: float = 0.05


@dataclass
class WorldSnapshot:
    """Read-only view of world state, used in assertions."""

    battery: float
    docked: bool
    navigation_attempts: List[str]
    dock_invocation_count: int


# ---------------------------------------------------------------------------
# FakeWorld
# ---------------------------------------------------------------------------


class FakeWorld:
    """A minimal robot world for Scenario 1.

    Actions exposed to the NodeProtocol:
      * `navigate_through_door` — goal is a dict ``{"door": name}``.
        Succeeds iff the named door is currently open. Takes
        `DoorState.traverse_time` seconds. While navigating, battery
        drains at `drain_rate`.
      * `dock_and_charge` — any goal. Docks the robot and charges
        until battery reaches `dock_full_threshold` (default 95).
        Takes as long as charging needs.

    Topics exposed:
      * `/battery_state` — dict ``{"percentage": float}``, published
        at ~50 Hz by the tick loop.
      * `/detected_doors` — dict ``{"doors": [name, ...]}``, published
        once on `start()` (models a one-shot perception step).

    Lifecycle
    ---------
    Instantiate the world, call `await world.start()`, then use
    `world.node` as the `NodeProtocol` for your behaviour composition.
    Call `await world.stop()` in the test's teardown.
    """

    def __init__(
        self,
        doors: List[DoorState],
        battery: Optional[BatteryState] = None,
        *,
        dock_full_threshold: float = 95.0,
        tick_interval: float = 0.01,
    ) -> None:
        self._doors: Dict[str, DoorState] = {d.name: d for d in doors}
        self._doors_order: List[str] = [d.name for d in doors]
        self._battery = battery or BatteryState()
        self._dock_full_threshold = dock_full_threshold
        self._tick_interval = tick_interval

        self.node: FakeNode = FakeNode()
        self._tick_task: Optional[asyncio.Task] = None
        self._time: float = 0.0

        # Telemetry for assertions.
        self.navigation_attempts: List[str] = []
        self.dock_invocation_count: int = 0
        self.docked: bool = False
        self.navigating: bool = False

        self._register_actions()

    # ---- setup -------------------------------------------------------------

    def _register_actions(self) -> None:
        self.node.register_action(
            "navigate_through_door", self._handle_navigate
        )
        self.node.register_action("dock_and_charge", self._handle_dock)

    async def start(self) -> None:
        """Begin the background world tick and publish the door list."""
        self.node.publish("/detected_doors", {"doors": list(self._doors_order)})
        # Publish an initial battery reading so subscribers have
        # something before the first tick.
        self._publish_battery()
        self._tick_task = asyncio.create_task(self._tick_loop())

    async def stop(self) -> None:
        if self._tick_task is not None:
            self._tick_task.cancel()
            try:
                await self._tick_task
            except asyncio.CancelledError:
                pass
            self._tick_task = None

    # ---- world tick --------------------------------------------------------

    async def _tick_loop(self) -> None:
        """Advance battery state and republish it on `/battery_state`."""
        try:
            while True:
                await asyncio.sleep(self._tick_interval)
                self._time += self._tick_interval
                if self.docked:
                    self._battery.percentage = min(
                        100.0,
                        self._battery.percentage
                        + self._battery.charge_rate * self._tick_interval,
                    )
                elif self.navigating:
                    self._battery.percentage = max(
                        0.0,
                        self._battery.percentage
                        - self._battery.drain_rate * self._tick_interval,
                    )
                self._publish_battery()
        except asyncio.CancelledError:
            raise

    def _publish_battery(self) -> None:
        reported = self._battery.percentage
        if self._battery.noise_amplitude > 0.0:
            # Deterministic square wave so chattering tests are
            # reproducible. sign flips every noise_period seconds.
            phase = int(self._time / max(self._battery.noise_period, 1e-6))
            sign = 1 if phase % 2 == 0 else -1
            reported = reported + sign * self._battery.noise_amplitude
        self.node.publish("/battery_state", {"percentage": reported})

    # ---- action handlers ---------------------------------------------------

    def _handle_navigate(self, goal: Any) -> FakeActionOutcome:
        door_name = goal.get("door") if isinstance(goal, dict) else None
        self.navigation_attempts.append(door_name or "<unknown>")

        if door_name is None or door_name not in self._doors:
            return FakeActionOutcome(
                accept=True,
                result_after=0.0,
                status_on_complete=GoalStatus.ABORTED,
            )

        door = self._doors[door_name]
        if not door.open:
            # Server accepts the goal and then aborts — this models
            # a Nav2-style "I tried and failed" outcome, not a goal
            # rejection. The bridge surfaces it as ActionFailed.
            return FakeActionOutcome(
                accept=True,
                result_after=door.traverse_time,
                status_on_complete=GoalStatus.ABORTED,
            )

        # Successful navigation. Mark navigating state for the tick
        # loop to drain battery during traversal.
        return FakeActionOutcome(
            accept=True,
            result_after=door.traverse_time,
            result={"door": door_name},
            status_on_complete=GoalStatus.SUCCEEDED,
        )

    def _handle_dock(self, goal: Any) -> FakeActionOutcome:
        """Dock handler.

        Accepts the goal and then charges until the battery is full.
        The `result_after` window is computed from the current battery
        level so the action completes exactly when charging finishes.
        """
        deficit = max(0.0, self._dock_full_threshold - self._battery.percentage)
        charge_time = deficit / max(self._battery.charge_rate, 1e-6)

        # Flip state flags for the tick loop. Do it before the action
        # starts sleeping (the FakeGoalHandle's sleep *is* the charge
        # window).
        self.docked = True
        self.navigating = False

        # Schedule an undock + mark-charged after the charge window.
        loop = asyncio.get_running_loop()
        loop.call_later(charge_time, self._finish_docking)

        self.dock_invocation_count += 1

        return FakeActionOutcome(
            accept=True,
            result_after=charge_time,
            result={"battery": self._dock_full_threshold},
            status_on_complete=GoalStatus.SUCCEEDED,
        )

    def _finish_docking(self) -> None:
        # Snap battery to the full-threshold exactly. Relying on the
        # tick-loop accumulation would drift because asyncio.sleep is
        # not perfectly periodic.
        self._battery.percentage = self._dock_full_threshold
        self.docked = False

    # ---- introspection -----------------------------------------------------

    def set_navigating(self, value: bool) -> None:
        """Tests use this to force battery drain on/off manually."""
        self.navigating = value

    def force_battery(self, pct: float) -> None:
        self._battery.percentage = pct
        self._publish_battery()

    def snapshot(self) -> WorldSnapshot:
        return WorldSnapshot(
            battery=self._battery.percentage,
            docked=self.docked,
            navigation_attempts=list(self.navigation_attempts),
            dock_invocation_count=self.dock_invocation_count,
        )
