r"""Scenario: agent brain translated from a public BT case study.

Translates the behaviour tree shown in the PlayCanvas blog post
"Turning a Gaussian Splat into a Videogame" into this framework.
The original is a four-primitive (sequence / selector / condition /
action) tree ticked every frame; here the same intent is expressed
with `Behavior` composition so the latent failure modes of the
tick-and-traverse model -- progress, chattering at thresholds,
bool/failure conflation, orphaned resources -- are ruled out by
construction.

Domain framing
--------------

The source is a first-person shooter NPC. Identifier names retain
the source vocabulary (`engage_target`, `ammo`, `respawn`, ...) so
a reader cross-referencing the blog can locate the corresponding
nodes verbatim. Docstrings use a domain-neutral framing: an agent
that monitors itself for layered concerns (out of action, critical
health, depleted resource), interrupts a base routine on each, and
runs an atomic recovery. The translation is not specific to any
game; the same brain shape applies, e.g., to a robot that watches
battery and tool state during a patrol. See
``python/SCENARIO_FPS_NPC.md`` for the full neutrality discussion.

Source tree (paraphrased from the post)
---------------------------------------

    selector(
      sequence(isDead, autoRespawn),
      sequence(isAlive, selector(
        sequence(isReloading, stopShooting),
        sequence(ammoEmpty,   doReload),
        ...(healPriority    > 0.4 ? [sequence(hpBelow, hasPickupsNearby, goToPickup)] : []),
        ...(lootPriority    > 0.7 ? [sequence(hasPickupsNearby, goToPickup)]          : []),
        ...(retreatThreshold> 0.3 ? [sequence(hpBelow, retreat)]                      : []),
        ...(aggression      > 0.2 ? [sequence(hasEnemiesInRange, engageEnemy)]        : []),
        guard
      ))
    )

Translation (rough Haskell)
---------------------------

    brain traits world =
      on_cancel
        (monitor is_dead              respawn
        (monitor weapon_unavailable   prepare_weapon
        (heal_layer    traits
        (loot_layer    traits
        (retreat_layer traits
        (combat_or_guard traits))))))
        shutdown

Each `monitor` is one-sided: its recovery runs to completion
without re-checking its trigger, which kills chattering at the
trigger boundary by construction. `bracket` makes the reload cycle
atomic on every exit path. `hysteresis` debounces the noisy health
scalar before it becomes a boolean trigger. Outer monitors carry
higher priority -- the same priority order the source's selector
encodes via child position.
"""

from __future__ import annotations

import asyncio
from dataclasses import dataclass
from typing import Optional, Protocol

from autonomy_programming import (
    Behavior,
    BehaviorFailed,
    Completed,
    TimedOut,
    action,
    bind,
    bracket,
    fail,
    fallback,
    hysteresis,
    monitor,
    on_cancel,
    pure,
    sequence,
    timeout,
)


# ---------------------------------------------------------------------------
# Domain types
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Point:
    """A location in the agent's world."""

    x: float
    y: float
    z: float = 0.0


@dataclass(frozen=True)
class Enemy:
    """A tracked hostile target.

    Domain note: in the source post this is a player or another NPC.
    The neutral reading is "an external entity the agent's effector
    is directed at"; the framework makes no assumptions about the
    interaction beyond the existence of a `WorldProtocol.engage`
    command that consumes one.
    """

    id: str
    location: Point
    distance: float


@dataclass(frozen=True)
class Pickup:
    """A consumable supply node the agent can travel to and consume.

    Domain note: a health pickup in the source post. The neutral
    reading is "a depletable resource at a fixed location which,
    when consumed, restores an internal quantity of the agent".
    """

    id: str
    location: Point
    distance: float


@dataclass(frozen=True)
class CoverPoint:
    """A location the agent can travel to and shelter at."""

    id: str
    location: Point
    distance: float


# ---------------------------------------------------------------------------
# Personality traits -- structural parameters for the brain builder
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Traits:
    """Structural parameters that decide which monitor layers are built.

    Each of ``aggression``, ``retreat_threshold``, ``heal_priority``,
    ``loot_priority`` is in [0, 1] and serves two roles. (1) It gates
    whether a corresponding layer is added: the reference splices
    conditional branches into a selector at construction time; here the
    same gates produce a stack of nested `monitor` calls, with priority
    encoded by nesting depth (outer = higher priority). (2)
    ``retreat_threshold`` doubles as the fraction of max-health below
    which the heal/retreat layers fire (e.g. 0.1 = "below 10 %
    health"); ``aggression`` doubles as the engage range selector
    (>0.6 → long-range engage at 25 m, otherwise 18 m).

    The numeric gate thresholds (0.2, 0.3, 0.4, 0.7) mirror the
    reference; a caller building a different agent may pick different
    gates by calling the layer builders directly.

    ``randomness`` (in [0, 1]) is mirrored from the reference but is
    not consumed by the control composition. The framework treats
    randomised behaviour as a sensor-layer concern (a deterministic
    noise harness wrapping float sensors before they reach the
    triggers); see the CHAOS preset note at the bottom of this file.
    """

    aggression: float = 0.5
    retreat_threshold: float = 0.5
    heal_priority: float = 0.5
    loot_priority: float = 0.5
    randomness: float = 0.0

    # Operational parameters
    health_band: float = 0.05          # half-width of hysteresis dead band, in fraction-of-max-hp space
    pickup_window: float = 15.0
    pickup_timeout: float = 10.0
    idle_after_failed_recovery: float = 1.0


# ---------------------------------------------------------------------------
# World protocol -- what the brain expects from its environment
# ---------------------------------------------------------------------------


class WorldProtocol(Protocol):
    """The minimal surface the brain composes against.

    Sensors (read-only async methods returning typed values) and
    commands (async methods that run to completion or raise) are
    separated. Production deployments wrap the engine's frame-local
    NPC view; tests supply a deterministic in-memory fake. The
    protocol is local to this scenario rather than reusing
    `NodeProtocol` because the source domain is not ROS; the shape
    -- typed async sensors plus typed async commands -- is the
    same.

    Implementation contract
    -----------------------

    * Commands commit their state changes before they return:
      after `await world.ready_weapon()` returns, the next
      `await world.is_reloading()` reports False.
    * Sensors are pure-of-side-effects: calling a sensor twice
      in sequence returns two values that reflect world state at
      each call time, but neither call mutates anything the
      brain observes.
    * Cancellation: command coroutines must let
      `asyncio.CancelledError` propagate, optionally after rolling
      back any externally visible partial state.
    """

    # --- sensors ---
    async def is_dead(self) -> bool: ...
    async def health(self) -> float: ...
    async def max_health(self) -> float: ...
    async def ammo(self) -> int: ...
    async def is_reloading(self) -> bool: ...
    async def nearest_enemy(self, max_range: float) -> Optional[Enemy]: ...
    async def nearest_pickup(self, max_distance: float) -> Optional[Pickup]: ...
    async def nearest_cover(self) -> Optional[CoverPoint]: ...

    # --- commands ---
    async def respawn(self) -> None: ...
    async def stow_weapon(self) -> None: ...
    async def ready_weapon(self) -> None: ...
    async def load_magazine(self) -> None: ...
    async def go_to(self, point: Point) -> None: ...
    async def consume_pickup(self, pickup: Pickup) -> None: ...
    async def engage(self, target: Enemy) -> None: ...
    async def hold_position(self) -> None: ...
    async def shutdown(self) -> None: ...


# ---------------------------------------------------------------------------
# Failure types
# ---------------------------------------------------------------------------


class NoEnemyInRange(BehaviorFailed):
    """No engageable target is within the agent's engage range."""


class NoPickupNearby(BehaviorFailed):
    """No supply node is within the agent's pickup window."""


class NoCoverAvailable(BehaviorFailed):
    """No cover point is available for the retreat recovery."""


class PickupUnreachable(BehaviorFailed):
    """A pickup was selected but the agent could not reach it
    before the per-attempt deadline."""


# ---------------------------------------------------------------------------
# Sensor leaves
# ---------------------------------------------------------------------------


def dead_check(world: WorldProtocol) -> Behavior[bool]:
    async def _go() -> bool:
        return await world.is_dead()

    return action(_go, name="dead_check")


def health_value(world: WorldProtocol) -> Behavior[float]:
    async def _go() -> float:
        return await world.health()

    return action(_go, name="health_value")


def health_fraction(world: WorldProtocol) -> Behavior[float]:
    """Read health as a fraction of max in [0, 1].

    The reference implementation uses ``hp < maxHp * retreatThreshold``
    as the trigger predicate, with ``retreatThreshold`` differing per
    personality (0.1 for an aggressive NPC, 0.8 for a cowardly one).
    Computing the fraction in the sensor lets ``health_critical`` use
    ``traits.retreat_threshold`` directly as the hysteresis centre,
    matching the per-trait threshold semantics exactly.
    """

    async def _go() -> float:
        max_hp = await world.max_health()
        if max_hp <= 0:
            return 0.0
        return (await world.health()) / max_hp

    return action(_go, name="health_fraction")


def health_critical(world: WorldProtocol, traits: Traits) -> Behavior[bool]:
    """Debounced health-critical trigger.

    `hysteresis` keeps the boolean stable when the underlying
    health scalar dithers across the threshold. Without it, the
    boolean would flip every time damage and a heal pulse
    interleaved across the threshold, defeating the structural
    chattering-freedom of the surrounding `monitor` (which
    protects recovery from being interrupted, but has nothing to
    say about the trigger itself oscillating).

    Polarity: ``hysteresis`` reports True when its scalar rises
    above ``hi`` and False when it drops below ``lo``. Health is
    "critical" in the LOW direction, so we invert the result and
    feed the band so that crossing the upper threshold
    de-asserts critical and crossing the lower threshold
    asserts it. The hysteresis state is owned by the inner
    `Behavior`; this wrapper is stateless.

    The threshold centre is ``traits.retreat_threshold`` directly
    (in fraction-of-max-hp space), matching the reference's
    per-trait ``hp < maxHp * retreatThreshold`` semantics.
    """
    health_high = hysteresis(
        lo=traits.retreat_threshold - traits.health_band,
        hi=traits.retreat_threshold + traits.health_band,
        sensor=health_fraction(world),
    )

    async def _go() -> bool:
        return not await health_high.run()

    return action(_go, name="health_critical")


def ammo_value(world: WorldProtocol) -> Behavior[int]:
    async def _go() -> int:
        return await world.ammo()

    return action(_go, name="ammo_value")


def reloading_check(world: WorldProtocol) -> Behavior[bool]:
    async def _go() -> bool:
        return await world.is_reloading()

    return action(_go, name="reloading_check")


def weapon_unavailable(world: WorldProtocol) -> Behavior[bool]:
    """True iff the agent cannot apply its effector right now.

    Composes two sensor reads: the explicit `is_reloading` state
    and the `ammo == 0` predicate. The source tree handles these
    in two separate selector branches whose interaction depends on
    a tick-time visibility ordering; collapsing them into one
    trigger gives the surrounding `monitor` a single well-defined
    edge to react to.

    Domain note: ``ammo`` reads as "depletable resource count" in
    the neutral framing; ``is_reloading`` reads as "the agent is
    mid re-stock cycle".
    """

    async def _go() -> bool:
        if await world.is_reloading():
            return True
        return await world.ammo() <= 0

    return action(_go, name="weapon_unavailable")


def pickup_nearby(world: WorldProtocol, traits: Traits) -> Behavior[bool]:
    """True iff at least one supply node is within `pickup_window`."""

    async def _go() -> bool:
        return (await world.nearest_pickup(traits.pickup_window)) is not None

    return action(_go, name="pickup_nearby")


def heal_trigger(world: WorldProtocol, traits: Traits) -> Behavior[bool]:
    """Trigger for the heal layer: critical health AND a pickup nearby.

    Mirrors the source tree's compound condition
    ``sequence(hpBelow(retreat), hasPickupsNearby, goToPickup)``,
    where the first two children act as guards on the third.
    Here the guard is folded into the `monitor`'s test argument
    so the recovery slot only contains the action.

    Implementation note: this builds a fresh `health_critical`
    instance, so its hysteresis is independent of any other
    layer's. That keeps state local and avoids races between
    layers polling concurrently. Successive layers track each
    other within at most one poll period.
    """
    hp = health_critical(world, traits)
    near = pickup_nearby(world, traits)

    async def _go() -> bool:
        if not await hp.run():
            return False
        return await near.run()

    return action(_go, name="heal_trigger")


# ---------------------------------------------------------------------------
# Atomic recoveries (no internal reactivity)
# ---------------------------------------------------------------------------


def do_respawn(world: WorldProtocol) -> Behavior[None]:
    """One-shot lifecycle reset.

    The source tree fires `autoRespawn` from a sequence under
    `isDead` on every tick the agent is dead. Here it is the
    recovery slot of the outermost `monitor`; the one-sidedness
    of `monitor` guarantees it runs once per death and to
    completion before the alive loop is restarted, eliminating
    the per-tick re-entry that the source tree relies on
    `autoRespawn` being idempotent to absorb.
    """

    async def _go() -> None:
        await world.respawn()

    return action(_go, name="do_respawn")


def prepare_weapon(world: WorldProtocol) -> Behavior[None]:
    """Atomic effector-prep cycle: stow -> load -> ready, guaranteed.

    The source tree handles weapon-out-of-action in two distinct
    selector branches:

        sequence(isReloading, stopShooting)
        sequence(ammoEmpty,   doReload)

    The first asserts a state ("don't fire while reloading");
    the second initiates the reload. Their interaction depends
    on the tick visibility of `isReloading` between the two
    branches, which is implementation-defined in the source.

    Here a single `bracket` makes the cycle atomic:

        acquire = stow_weapon       (puts the effector in load state)
        use     = load_magazine     (does the work)
        release = ready_weapon      (always runs, even on cancel)

    On any exit path -- completion, `BehaviorFailed`, external
    cancellation -- the effector ends up in a defined state. The
    "weapon left in mid-state" failure mode is structurally
    absent.

    Domain note: in robotics this maps onto, e.g., a manipulator
    pause / re-equip cycle, where `release = ready_weapon` is the
    safe default state and `bracket`'s release-on-cancel is what
    makes the procedure interrupt-safe.
    """
    return bracket(
        acquire=action(lambda: world.stow_weapon(), name="stow_weapon"),
        release=lambda _: action(lambda: world.ready_weapon(), name="ready_weapon"),
        use=lambda _: action(lambda: world.load_magazine(), name="load_magazine"),
    )


def go_to_point(world: WorldProtocol, point: Point) -> Behavior[None]:
    async def _go() -> None:
        await world.go_to(point)

    return action(_go, name=f"go_to({point.x:.1f},{point.y:.1f})")


def consume(world: WorldProtocol, pickup: Pickup) -> Behavior[None]:
    async def _go() -> None:
        await world.consume_pickup(pickup)

    return action(_go, name=f"consume({pickup.id})")


def go_heal(world: WorldProtocol, traits: Traits) -> Behavior[None]:
    """Travel to and consume the nearest pickup, with a deadline.

    Threads the pickup target via `bind` so that `consume`
    receives the same object that `nearest_pickup` selected --
    no shared mutable state, no possibility of the consumer
    seeing a different pickup than the selector chose.

    `timeout` bounds the travel attempt: if the pickup is
    unreachable within `pickup_timeout` seconds the recovery
    raises `PickupUnreachable` rather than hanging the agent.
    The raised failure is a typed `BehaviorFailed` subclass, so
    a wrapping `fallback` (or the brain builder's
    `_best_effort` wrapper) can catch it cleanly.
    """

    def _after_select(p: Optional[Pickup]) -> Behavior[None]:
        if p is None:
            return fail(NoPickupNearby("no pickup in window"))

        # `timeout(t, b)` returns `Behavior[Completed[A] | TimedOut]`.
        # The two outcomes are distinguishable for any ``A``, so the
        # body can be a plain ``Behavior[None]`` -- there is no need
        # to lift it to a non-unit sentinel as ``Optional[None]``
        # would have required.
        bounded = timeout(
            traits.pickup_timeout,
            sequence(go_to_point(world, p.location), consume(world, p)),
        )

        def _after_arrival(r) -> Behavior[None]:
            match r:
                case TimedOut():
                    return fail(
                        PickupUnreachable(f"could not reach pickup {p.id}")
                    )
                case Completed():
                    return pure(None)

        return bind(bounded, _after_arrival)

    async def _select() -> Optional[Pickup]:
        return await world.nearest_pickup(traits.pickup_window)

    return bind(action(_select, name="select_pickup"), _after_select)


def retreat_to_cover(world: WorldProtocol) -> Behavior[None]:
    """Travel to the nearest cover point, raising if none exists."""

    def _after_select(c: Optional[CoverPoint]) -> Behavior[None]:
        if c is None:
            return fail(NoCoverAvailable("no cover available"))
        return go_to_point(world, c.location)

    async def _select() -> Optional[CoverPoint]:
        return await world.nearest_cover()

    return bind(action(_select, name="select_cover"), _after_select)


# ---------------------------------------------------------------------------
# Combat and guard (the base routine)
# ---------------------------------------------------------------------------


def engage_target(world: WorldProtocol, traits: Traits) -> Behavior[None]:
    """Find the nearest enemy in range and engage it.

    The source tree uses ``sequence(hasEnemiesInRange(attackRange),
    engageEnemy)`` with ``attackRange = aggression > 0.6 ? 25 : 18``,
    so the engage range is itself trait-derived. We mirror that
    here: the selection runs against the derived range, not a
    framework-level constant.

    The selection result is the value threaded through `bind`, so
    the engaged target is the same object as the detected one by
    construction. Typed data flow, no blackboard.

    Raises `NoEnemyInRange` (a `BehaviorFailed` subclass) when no
    target is within range. The caller's `fallback` to
    `hold_position` catches this.

    Simplification vs. the reference: the reference's `engageEnemy`
    additionally tracks last-known-position memory and a
    "just-spotted" push window. Those are deliberate game-feel
    decisions that sit *inside* the recovery; the structural
    composition is unchanged.
    """
    attack_range = 25.0 if traits.aggression > 0.6 else 18.0

    def _after_select(e: Optional[Enemy]) -> Behavior[None]:
        if e is None:
            return fail(NoEnemyInRange("no enemy in engage range"))

        async def _engage() -> None:
            await world.engage(e)

        return action(_engage, name=f"engage({e.id})")

    async def _select() -> Optional[Enemy]:
        return await world.nearest_enemy(attack_range)

    return bind(action(_select, name="select_enemy"), _after_select)


def hold_position(world: WorldProtocol) -> Behavior[None]:
    async def _go() -> None:
        await world.hold_position()

    return action(_go, name="hold_position")


def _loop(b: Behavior[None]) -> Behavior[None]:
    """Re-run a finite behaviour indefinitely until cancelled.

    The framework's combinators describe finite computations.
    The agent's base routine is the long-running task each
    `monitor` layer interrupts; building it from finite leaves
    requires explicit looping. `_loop` is a private convenience:
    it sits between `combat_or_guard` and the surrounding
    `monitor` so that one engage / hold pass returning does not
    end the whole brain.

    External cancellation propagates as usual.
    """

    async def _go() -> None:
        while True:
            await b.run()

    return action(_go, name=f"loop({b.name})")


def combat_or_guard(world: WorldProtocol, traits: Traits) -> Behavior[None]:
    """The looped base routine: try to engage, fall back to holding position.

    `fallback` here is `try/except`, *not* the reactive BT
    Fallback node. If `engage_target` raises `NoEnemyInRange`
    (or any other `BehaviorFailed`), the guard branch runs once.
    There is no re-ticking: the engage path was tried, it failed,
    the guard path is now in charge.

    The whole pass is wrapped in `_loop` so the agent keeps
    re-evaluating between passes; one pass is one ``engage``
    call (or one ``hold_position`` call) in the world. The
    surrounding monitors interrupt this loop on their triggers.

    Engage is gated by the aggression trait at build time. An
    agent below the threshold gets `hold_position` directly as
    its base routine, with no engage attempt at all.
    """
    one_pass = (
        fallback(engage_target(world, traits), hold_position(world))
        if traits.aggression > 0.2
        else hold_position(world)
    )
    return _loop(one_pass)


# ---------------------------------------------------------------------------
# Brain builder
# ---------------------------------------------------------------------------


def _idle(seconds: float) -> Behavior[None]:
    """Pause for a fixed duration. Used as a graceful no-op."""

    async def _go() -> None:
        await asyncio.sleep(seconds)

    return action(_go, name=f"idle({seconds:.2f})")


def _best_effort(recovery: Behavior[None], idle_after: float) -> Behavior[None]:
    """Run a recovery; on `BehaviorFailed`, idle briefly instead of propagating.

    Each recovery layer is wrapped with this so a transient
    failure (no pickup nearby for `go_heal`, no cover for
    `retreat_to_cover`) does not bring down the whole agent. The
    short idle prevents the surrounding `monitor` from
    tight-looping the recovery while its trigger is still true.

    `BehaviorFailed` is the only exception class that gets
    swallowed -- programmer errors and system errors still
    propagate. This is the scenario's design choice; a brain
    that wants strict recovery semantics can drop the wrapper.
    """
    return fallback(recovery, _idle(idle_after))


def do_shutdown(world: WorldProtocol) -> Behavior[None]:
    async def _go() -> None:
        await world.shutdown()

    return action(_go, name="do_shutdown")


def make_brain(
    world: WorldProtocol,
    traits: Traits,
    *,
    poll_interval: float = 0.05,
) -> Behavior[None]:
    """Build the full agent behaviour for a given personality.

    Structure (outermost first; inner layers are added in
    reverse so the last wrap is the outermost):

        on_cancel(
          monitor( is_dead,            do_respawn,
          monitor( weapon_unavailable, prepare_weapon,
          [opt]   monitor( heal_trigger,        go_heal,
          [opt]   monitor( pickup_nearby,       go_heal,
          [opt]   monitor( health_critical,     retreat_to_cover,
                  combat_or_guard ))))),
          do_shutdown)

    Outer monitors carry higher priority. Trait gates correspond
    to the source tree's conditional branch splices; the ordering
    of the gated layers (heal -> loot -> retreat) matches the
    source's selector position. See SCENARIO_FPS_NPC.md for the
    full mapping.

    Each gated recovery is wrapped in `_best_effort` so a
    transient failure (no pickup, no cover) degrades to a brief
    idle rather than killing the agent. The two ungated
    recoveries (`do_respawn`, `prepare_weapon`) are not wrapped:
    if those fail the agent should genuinely terminate.

    The hysteresis instances inside the heal and retreat layers
    are independent (one per layer). They track each other within
    at most one poll period, which is below human perception for
    typical interactive frame rates.
    """
    inner: Behavior[None] = combat_or_guard(world, traits)

    if traits.retreat_threshold > 0.3:
        inner = monitor(
            health_critical(world, traits),
            _best_effort(retreat_to_cover(world), traits.idle_after_failed_recovery),
            inner,
            poll_interval=poll_interval,
        )

    if traits.loot_priority > 0.7:
        inner = monitor(
            pickup_nearby(world, traits),
            _best_effort(go_heal(world, traits), traits.idle_after_failed_recovery),
            inner,
            poll_interval=poll_interval,
        )

    if traits.heal_priority > 0.4:
        inner = monitor(
            heal_trigger(world, traits),
            _best_effort(go_heal(world, traits), traits.idle_after_failed_recovery),
            inner,
            poll_interval=poll_interval,
        )

    inner = monitor(
        weapon_unavailable(world),
        prepare_weapon(world),
        inner,
        poll_interval=poll_interval,
    )

    inner = monitor(
        dead_check(world),
        do_respawn(world),
        inner,
        poll_interval=poll_interval,
    )

    return on_cancel(inner, do_shutdown(world))


# ---------------------------------------------------------------------------
# Named personalities mirroring the source post
# ---------------------------------------------------------------------------


# Preset trait values mirroring the eight named NPCs from the
# reference implementation (refs/FPS_Game/npc-ai.js,
# DEFAULT_PERSONALITIES). Each tuple of (aggression, retreat_threshold,
# heal_priority, loot_priority, randomness) is reproduced verbatim.
#
# Names follow the personality *key* (e.g. ``aggressive`` ->
# SGT_HAVOC) rather than the displayName, so cross-referencing the
# reference is unambiguous.

SGT_HAVOC = Traits(           # ref key: "aggressive"
    aggression=0.9, retreat_threshold=0.1,
    heal_priority=0.2, loot_priority=0.1, randomness=0.2,
)
GHOST = Traits(               # ref key: "cautious"
    aggression=0.3, retreat_threshold=0.5,
    heal_priority=0.9, loot_priority=0.5, randomness=0.1,
)
LOOT_GOBLIN = Traits(         # ref key: "greedy"
    aggression=0.4, retreat_threshold=0.4,
    heal_priority=0.5, loot_priority=0.95, randomness=0.2,
)
CHAOS = Traits(               # ref key: "chaotic"
    aggression=0.5, retreat_threshold=0.3,
    heal_priority=0.3, loot_priority=0.3, randomness=0.8,
)
CAPTAIN_VALOR = Traits(       # ref key: "heroic"
    aggression=0.7, retreat_threshold=0.15,
    heal_priority=0.4, loot_priority=0.1, randomness=0.1,
)
CHICKEN = Traits(             # ref key: "cowardly"
    aggression=0.1, retreat_threshold=0.8,
    heal_priority=0.95, loot_priority=0.7, randomness=0.3,
)
STRATEGIST = Traits(          # ref key: "tactical"
    aggression=0.5, retreat_threshold=0.4,
    heal_priority=0.7, loot_priority=0.4, randomness=0.05,
)
GRUMPS = Traits(              # ref key: "grumpy"
    aggression=0.6, retreat_threshold=0.3,
    heal_priority=0.6, loot_priority=0.3, randomness=0.2,
)

# Note on CHAOS. The reference's "chaotic" personality with
# ``randomness: 0.8`` perturbs aim and decision points with noise.
# In this framework, ``randomness`` is data the *sensor layer*
# consumes, not a control combinator: a deterministic noise harness
# sits below the framework and produces a perturbed
# ``Behavior[float]`` (analogous to ``hysteresis``), which is then
# debounced and lifted into a `Behavior[bool]` trigger. The control
# combinators see only clean booleans; the structural guarantees
# (chattering-freedom, progress, bracket totality) hold for any
# clean input regardless of how noisy the underlying scalar is.
# A reference noise wrapper is left out of this scenario to keep
# scope tight; CHAOS is included here as a preset so the eight
# named personalities round-trip from the reference.
