"""Deterministic fake world for the FPS NPC scenario tests.

Implements `scenario_fps_npc.WorldProtocol` with scripted state and a
detailed call log so tests can assert structural properties of the
brain (chattering-freedom, recovery atomicity, bracket cleanup,
timeout surfacing) without bringing in a game engine.

Conventions
-----------

* Every command logs ``(name, _start)`` and ``(name, _end)`` events
  on entry and exit. Tests inspect the resulting call log.
* Commands sleep for a configurable duration to model in-flight
  work. The default durations are short (5--10 ms) so tests run
  in a few hundred milliseconds.
* HP, ammo, alive, reloading state are mutable. Tests use the
  ``force_*`` setters or supply a ``hp_oscillator`` callback to
  drive sensor readings.
* No background tick loop. State changes happen on command
  execution or via the test's ``force_*`` hooks. This keeps tests
  deterministic and avoids the timing flakiness a tick loop would
  introduce.
"""

from __future__ import annotations

import asyncio
from dataclasses import dataclass, field
from typing import Any, Callable, List, Optional, Tuple

from autonomy_programming.scenarios.scenario_fps_npc import (
    CoverPoint,
    Enemy,
    Pickup,
    Point,
)


CallEvent = Tuple[str, ...]


@dataclass
class FakeFPSWorld:
    """In-memory `WorldProtocol` with deterministic timing.

    Initial state is configured at construction; use ``force_*``
    setters during a test to perturb it (e.g. force the agent
    dead mid-reload to verify bracket cleanup).

    The ``hp_oscillator`` field, if supplied, is called on every
    ``health()`` read with the world's running call counter and
    returns the value to report. This lets tests script
    arbitrary HP traces without time-stamping.
    """

    # Initial state
    hp_initial: float = 100.0
    max_hp: float = 100.0
    ammo_initial: int = 30
    is_dead_initial: bool = False
    is_reloading_initial: bool = False
    pickups: List[Pickup] = field(default_factory=list)
    enemies: List[Enemy] = field(default_factory=list)
    cover_points: List[CoverPoint] = field(default_factory=list)

    # Post-respawn state. ``None`` means "reuse ``ammo_initial`` /
    # ``hp_initial``". A test that wants to start with empty ammo
    # (to provoke a reload bracket) but have the agent come back
    # with a fresh magazine after death sets these explicitly.
    respawn_ammo: Optional[int] = None
    respawn_hp: Optional[float] = None

    # Timing (seconds)
    stow_duration: float = 0.005
    ready_duration: float = 0.005
    load_duration: float = 0.05
    respawn_duration: float = 0.02
    consume_duration: float = 0.005
    engage_duration: float = 0.01
    hold_step_duration: float = 0.01
    travel_speed: float = 1.0  # world units per second

    # Optional script: called as ``hp_oscillator(read_count) -> float``.
    hp_oscillator: Optional[Callable[[int], float]] = None

    def __post_init__(self) -> None:
        self._hp = self.hp_initial
        self._ammo = self.ammo_initial
        self._dead = self.is_dead_initial
        self._reloading = self.is_reloading_initial
        self._position = Point(0.0, 0.0, 0.0)
        self._pickups = list(self.pickups)
        self._enemies = list(self.enemies)
        self._cover = list(self.cover_points)

        self.calls: List[CallEvent] = []
        self._health_reads = 0

    # ------------------------------------------------------------------
    # Sensors
    # ------------------------------------------------------------------

    async def is_dead(self) -> bool:
        return self._dead

    async def health(self) -> float:
        self._health_reads += 1
        if self.hp_oscillator is not None:
            return self.hp_oscillator(self._health_reads)
        return self._hp

    async def max_health(self) -> float:
        return self.max_hp

    async def ammo(self) -> int:
        return self._ammo

    async def is_reloading(self) -> bool:
        return self._reloading

    async def nearest_enemy(self, max_range: float) -> Optional[Enemy]:
        in_range = [e for e in self._enemies if e.distance <= max_range]
        if not in_range:
            return None
        return min(in_range, key=lambda e: e.distance)

    async def nearest_pickup(self, max_distance: float) -> Optional[Pickup]:
        in_range = [p for p in self._pickups if p.distance <= max_distance]
        if not in_range:
            return None
        return min(in_range, key=lambda p: p.distance)

    async def nearest_cover(self) -> Optional[CoverPoint]:
        if not self._cover:
            return None
        return min(self._cover, key=lambda c: c.distance)

    # ------------------------------------------------------------------
    # Commands
    # ------------------------------------------------------------------

    async def respawn(self) -> None:
        self.calls.append(("respawn_start",))
        try:
            await asyncio.sleep(self.respawn_duration)
            self._dead = False
            self._hp = (
                self.respawn_hp if self.respawn_hp is not None else self.hp_initial
            )
            self._ammo = (
                self.respawn_ammo
                if self.respawn_ammo is not None
                else self.ammo_initial
            )
            self._reloading = False
        finally:
            self.calls.append(("respawn_end",))

    async def stow_weapon(self) -> None:
        self.calls.append(("stow_start",))
        try:
            await asyncio.sleep(self.stow_duration)
            self._reloading = True
        finally:
            self.calls.append(("stow_end",))

    async def ready_weapon(self) -> None:
        self.calls.append(("ready_start",))
        try:
            await asyncio.sleep(self.ready_duration)
            self._reloading = False
        finally:
            self.calls.append(("ready_end",))

    async def load_magazine(self) -> None:
        self.calls.append(("load_start",))
        try:
            await asyncio.sleep(self.load_duration)
            self._ammo = self.ammo_initial
            self.calls.append(("load_end",))
        except asyncio.CancelledError:
            self.calls.append(("load_cancelled",))
            raise

    async def go_to(self, point: Point) -> None:
        dx = point.x - self._position.x
        dy = point.y - self._position.y
        dz = point.z - self._position.z
        dist = (dx * dx + dy * dy + dz * dz) ** 0.5
        travel = dist / max(self.travel_speed, 1e-6)

        self.calls.append(("go_to_start", point.x, point.y))
        try:
            await asyncio.sleep(travel)
            self._position = point
            self.calls.append(("go_to_end", point.x, point.y))
        except asyncio.CancelledError:
            self.calls.append(("go_to_cancelled", point.x, point.y))
            raise

    async def consume_pickup(self, pickup: Pickup) -> None:
        self.calls.append(("consume_start", pickup.id))
        try:
            await asyncio.sleep(self.consume_duration)
            if pickup in self._pickups:
                self._pickups.remove(pickup)
            self._hp = min(100.0, self._hp + 50.0)
        finally:
            self.calls.append(("consume_end", pickup.id))

    async def engage(self, target: Enemy) -> None:
        self.calls.append(("engage_start", target.id))
        try:
            await asyncio.sleep(self.engage_duration)
            self._ammo = max(0, self._ammo - 1)
        finally:
            self.calls.append(("engage_end", target.id))

    async def hold_position(self) -> None:
        self.calls.append(("hold_start",))
        try:
            await asyncio.sleep(self.hold_step_duration)
        finally:
            self.calls.append(("hold_end",))

    async def shutdown(self) -> None:
        self.calls.append(("shutdown",))

    # ------------------------------------------------------------------
    # Test hooks
    # ------------------------------------------------------------------

    def force_dead(self, value: bool = True) -> None:
        self._dead = value

    def force_health(self, value: float) -> None:
        self._hp = value

    def force_ammo(self, value: int) -> None:
        self._ammo = value

    def force_reloading(self, value: bool) -> None:
        self._reloading = value

    def add_pickup(self, pickup: Pickup) -> None:
        self._pickups.append(pickup)

    def remove_pickup(self, pickup_id: str) -> None:
        self._pickups = [p for p in self._pickups if p.id != pickup_id]

    def add_enemy(self, enemy: Enemy) -> None:
        self._enemies.append(enemy)

    def remove_enemy(self, enemy_id: str) -> None:
        self._enemies = [e for e in self._enemies if e.id != enemy_id]

    def names(self) -> List[str]:
        """Just the event names (first tuple element), for easy log scanning."""
        return [c[0] for c in self.calls]
