"""Deterministic in-memory fake world for the bevy_behave chase scenario tests.

Implements ``scenario_bevy_chase.WorldProtocol`` with:

* a settable player trajectory ``(sim_seconds) -> Point2D`` so tests can
  script the player's motion (stationary, drifting, teleporting away);
* an enemy whose position is mutated by ``step_chase``;
* a call log so property tests can assert ordering and counts.

The world's notion of "current time" comes from ``time.monotonic()``
between ``start()`` and now. The brain's ``asyncio.sleep`` calls
advance the wall clock; the trajectory is sampled on each
``player_position`` read. No background tick task is needed.
"""

from __future__ import annotations

import math
import time
from dataclasses import dataclass, field
from typing import Callable, List, Optional, Tuple

from autonomy_programming.games.scenario_bevy_chase import Point2D


CallEvent = Tuple[str, ...]


def _stationary_at_50() -> Callable[[float], Point2D]:
    """Default trajectory: player stands still at (50, 0)."""
    return lambda _t: Point2D(50.0, 0.0)


@dataclass
class FakeBevyWorld:
    """In-memory chase world.

    Construction parameters mirror the source's ECS components:
    ``enemy_initial`` is the initial enemy position, ``enemy_speed`` is
    ``ENEMY_SPEED`` from chase.rs (default 100.), and
    ``player_trajectory`` is a function of simulated seconds since
    ``start()`` returning the player's current position.
    """

    enemy_initial: Point2D = Point2D(0.0, 0.0)
    enemy_speed: float = 100.0
    player_trajectory: Callable[[float], Point2D] = field(
        default_factory=_stationary_at_50
    )

    def __post_init__(self) -> None:
        self._enemy = self.enemy_initial
        self._start_time: Optional[float] = None
        self.calls: List[CallEvent] = []
        self.colour_index: int = 0

    # ------------------------------------------------------------------
    # Lifecycle
    # ------------------------------------------------------------------

    async def start(self) -> None:
        self._start_time = time.monotonic()

    async def stop(self) -> None:
        # Symmetry with the other fakes; nothing to clean up here.
        return

    def _sim_seconds(self) -> float:
        if self._start_time is None:
            return 0.0
        return time.monotonic() - self._start_time

    # ------------------------------------------------------------------
    # WorldProtocol
    # ------------------------------------------------------------------

    async def enemy_position(self) -> Point2D:
        return self._enemy

    async def player_position(self) -> Point2D:
        return self.player_trajectory(self._sim_seconds())

    async def distance_to_player(self) -> float:
        p = await self.player_position()
        dx = p.x - self._enemy.x
        dy = p.y - self._enemy.y
        return math.sqrt(dx * dx + dy * dy)

    async def step_chase(self, dt: float) -> None:
        p = await self.player_position()
        dx = p.x - self._enemy.x
        dy = p.y - self._enemy.y
        d = math.sqrt(dx * dx + dy * dy)
        if d > 1e-9:
            step = min(self.enemy_speed * dt, d)
            self._enemy = Point2D(
                self._enemy.x + dx / d * step,
                self._enemy.y + dy / d * step,
            )
        self.calls.append(("step_chase",))

    async def randomize_colour(self) -> None:
        self.colour_index += 1
        self.calls.append(("randomize_colour", self.colour_index))

    async def shutdown(self) -> None:
        self.calls.append(("shutdown",))

    # ------------------------------------------------------------------
    # Test hooks
    # ------------------------------------------------------------------

    def teleport_enemy(self, p: Point2D) -> None:
        self._enemy = p

    def set_player_trajectory(
        self, traj: Callable[[float], Point2D]
    ) -> None:
        """Swap the player trajectory mid-run.

        Useful for "player escapes" tests: replace with
        ``lambda t: Point2D(huge, 0)`` to teleport the player
        out of vision range.
        """
        self.player_trajectory = traj

    def names(self) -> List[str]:
        """Just the event name from each call entry; convenient for log scans."""
        return [c[0] for c in self.calls]
