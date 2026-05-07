r"""Scenario: chase brain ported from ``bevy_behave/examples/chase.rs``.

Source tree (verbatim from ``RJ/bevy_behave``, MIT/Apache-2.0)
-------------------------------------------------------------

::

    Forever
      Sequence
        spawn(WaitUntilPlayerIsNear { player, vision_radius })
        Sequence
          spawn(MoveTowardsPlayer  { player, speed })
          trigger(RandomizeColour)
          Wait(5.0)

Constants from ``chase.rs``::

    PLAYER_SPEED:        200.   (lives in the world's player trajectory)
    ENEMY_SPEED:         100.
    ENEMY_VISION_RADIUS: 300.

Translation to framework
------------------------

::

    chase = on_cancel(
              _forever_attempting(
                sequence(
                  wait_until_near,
                  sequence(
                    move_towards_player,
                    sequence(
                      randomize_colour,
                      wait(after_catch_seconds))))),
              do_shutdown)

Mapping
-------

* ``Forever (over a Sequence)`` -> ``_forever_attempting``. Bevy's
  ``Forever`` re-runs its child indefinitely; if a ``Sequence`` child
  fails, the failure surfaces, and ``Forever`` restarts the round.
  ``_forever_attempting`` absorbs ``BehaviorFailed`` and re-runs.
  External cancellation propagates as usual.
* ``spawn(WaitUntilPlayerIsNear)`` -> ``wait_until_near``. Polls
  distance every ``wait_poll_interval`` seconds; returns when the
  enemy-to-player distance is at most ``vision_radius``. No
  ``BehaviorFailed`` exit -- mirroring the source, this leaf only
  succeeds.
* ``spawn(MoveTowardsPlayer)`` -> ``move_towards_player``. Loops:
  step the chase by ``chase_step_dt``; return on arrival
  (``distance <= catch_radius``); raise ``PlayerEscaped`` (a
  ``BehaviorFailed`` subclass) if the player exits ``vision_radius``.
  The escape failure is absorbed by ``_forever_attempting``,
  matching the source.
* ``trigger(RandomizeColour)`` -> ``randomize_colour``. One-shot
  command on the world.
* ``Wait(5.0)`` -> ``wait(seconds)``. ``asyncio.sleep`` of the
  configured duration.

Why this is a clean test of the framework
-----------------------------------------

1. ``sequence`` is the dominant composition; the source tree has two
   nested 3-child sequences. Translating them is a structural sanity
   check on non-reactive sequencing.
2. The "player escapes mid-chase -> outer Forever restarts" semantic
   in bevy_behave is the same pattern as ``fallback`` followed by a
   loop; the explicit ``BehaviorFailed`` channel keeps escape
   distinguishable from arrival.
3. The Wait between rounds (5.0 s in the source) is the natural
   place to add a ``timeout`` if the host wanted to bound how long
   colour-cycling can take. Not done here -- this is a faithful
   port -- but the seam is obvious.
"""

from __future__ import annotations

import asyncio
from dataclasses import dataclass
from typing import Optional, Protocol

from autonomy_programming import (
    Behavior,
    BehaviorFailed,
    action,
    on_cancel,
    sequence,
)


# ---------------------------------------------------------------------------
# Domain types
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Point2D:
    """A 2D world position.

    The source uses ``bevy::math::Vec2``. We mirror the 2D-only
    convention here; chase has no Y-axis component beyond the ground
    plane.
    """

    x: float
    y: float


# ---------------------------------------------------------------------------
# Failure types
# ---------------------------------------------------------------------------


class PlayerEscaped(BehaviorFailed):
    """The player exited the enemy's vision radius during the chase."""


# ---------------------------------------------------------------------------
# WorldProtocol -- what the chase brain expects from its environment
# ---------------------------------------------------------------------------


class WorldProtocol(Protocol):
    """The minimal surface the chase brain composes against.

    Mirrors the bevy_behave example's per-task component fields
    (``WaitUntilPlayerIsNear``, ``MoveTowardsPlayer``) but threads
    them through method calls rather than ECS components so the
    brain stays plain Python.
    """

    async def enemy_position(self) -> Point2D: ...
    async def player_position(self) -> Point2D: ...
    async def distance_to_player(self) -> float: ...

    async def step_chase(self, dt: float) -> None:
        """Move the enemy toward the player by ``ENEMY_SPEED * dt``.

        Mutates only the enemy. The world's idea of player position
        evolves via its own clock; the brain uses ``asyncio.sleep``
        between steps to let that clock advance.
        """

    async def randomize_colour(self) -> None:
        """One-shot: cycle the enemy's colour. Mirrors the
        ``trigger(RandomizeColour)`` event in the source."""

    async def shutdown(self) -> None:
        """Called from ``on_cancel``'s cleanup slot when the brain
        is externally cancelled."""


# ---------------------------------------------------------------------------
# Brain parameters
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ChaseParams:
    """Brain parameters; defaults mirror the bevy_behave chase example.

    Tests typically pass smaller values for ``after_catch_seconds`` and
    the poll intervals so a full chase round completes in tens of
    milliseconds rather than the 5-second cinematic pause the source
    uses.
    """

    vision_radius: float = 300.0
    catch_radius: float = 10.0
    chase_step_dt: float = 0.05      # seconds per chase step
    wait_poll_interval: float = 0.05  # seconds between distance polls in the wait phase
    after_catch_seconds: float = 5.0  # mirrors Wait(5.0) in the source


# ---------------------------------------------------------------------------
# Leaves
# ---------------------------------------------------------------------------


def wait_until_near(
    world: WorldProtocol, params: ChaseParams
) -> Behavior[None]:
    """Pass-through gate: returns when the player is within
    ``vision_radius``.

    The source models this as a spawned task whose ``ECS update`` checks
    distance each frame. Here we poll explicitly with
    ``wait_poll_interval``; the only exit is success.
    """

    async def _go() -> None:
        while True:
            d = await world.distance_to_player()
            # Strict ``<`` mirrors chase.rs:217 (``distance_to_player <
            # vision_radius.0``). The boundary case is unreachable in
            # continuous-float arithmetic, but the strict form is kept
            # for verbatim fidelity with the upstream.
            if d < params.vision_radius:
                return
            await asyncio.sleep(params.wait_poll_interval)

    return action(_go, name="wait_until_near")


def move_towards_player(
    world: WorldProtocol, params: ChaseParams
) -> Behavior[None]:
    """Drive the enemy toward the player.

    Returns on arrival (``distance <= catch_radius``); raises
    ``PlayerEscaped`` if the player leaves the vision radius mid-chase.
    The latter mirrors the source's failure path: when
    ``MoveTowardsPlayer`` reports failure, the surrounding ``Sequence``
    fails, and the outer ``Forever`` restarts the round (which begins
    by waiting for the player to be near again).
    """

    async def _go() -> None:
        while True:
            d = await world.distance_to_player()
            # Strict ``<`` mirrors chase.rs:268 (``distance_to_player <
            # 10.0``). chase.rs hardcodes 10.0 for the catch threshold;
            # we expose it via ``params.catch_radius`` whose default is
            # 10.0.
            if d < params.catch_radius:
                return
            # Strict ``>`` mirrors chase.rs:270 (``distance_to_player >
            # vision_radius.0``).
            if d > params.vision_radius:
                raise PlayerEscaped(
                    f"player escaped at distance {d:.2f} (vision={params.vision_radius})"
                )
            await world.step_chase(params.chase_step_dt)
            await asyncio.sleep(params.chase_step_dt)

    return action(_go, name="move_towards_player")


def randomize_colour(world: WorldProtocol) -> Behavior[None]:
    async def _go() -> None:
        await world.randomize_colour()

    return action(_go, name="randomize_colour")


def wait(seconds: float) -> Behavior[None]:
    """The ``Wait(t)`` leaf. ``asyncio.sleep`` is the natural translation."""

    async def _go() -> None:
        await asyncio.sleep(seconds)

    return action(_go, name=f"wait({seconds})")


def do_shutdown(world: WorldProtocol) -> Behavior[None]:
    async def _go() -> None:
        await world.shutdown()

    return action(_go, name="do_shutdown")


# ---------------------------------------------------------------------------
# Forever-with-failure-tolerance
# ---------------------------------------------------------------------------


def _forever_attempting(b: Behavior[None]) -> Behavior[None]:
    """Re-run a finite behaviour indefinitely, absorbing ``BehaviorFailed``.

    Mirrors bevy_behave's ``Forever`` wrapping a ``Sequence``: when
    any child of the sequence fails, the outer Sequence fails;
    ``Forever`` converts the failure into "go around again". External
    cancellation propagates as usual (``asyncio.CancelledError``).

    A non-``BehaviorFailed`` exception (programmer error, system
    error) propagates unchanged -- matching the framework's discipline
    that ``BehaviorFailed`` is the *only* exception class that
    represents a domain-level failure to be caught.
    """

    async def _go() -> None:
        while True:
            try:
                await b.run()
            except BehaviorFailed:
                # The chase round failed (player escaped, etc.). Restart.
                pass

    return action(_go, name=f"forever_attempting({b.name})")


# ---------------------------------------------------------------------------
# Brain builder
# ---------------------------------------------------------------------------


def make_chase_brain(
    world: WorldProtocol,
    params: Optional[ChaseParams] = None,
) -> Behavior[None]:
    """Build the chase brain.

    Structure (see the module docstring for the source mapping):

    .. code-block:: text

        on_cancel(
          _forever_attempting(
            sequence(
              wait_until_near,
              sequence(
                move_towards_player,
                sequence(
                  randomize_colour,
                  wait(after_catch_seconds))))),
          do_shutdown)
    """
    p = params if params is not None else ChaseParams()

    inner_sequence: Behavior[None] = sequence(
        move_towards_player(world, p),
        sequence(
            randomize_colour(world),
            wait(p.after_catch_seconds),
        ),
    )
    full_round: Behavior[None] = sequence(
        wait_until_near(world, p),
        inner_sequence,
    )
    return on_cancel(_forever_attempting(full_round), do_shutdown(world))
