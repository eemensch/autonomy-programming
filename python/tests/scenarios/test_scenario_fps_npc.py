"""Property validation for the FPS NPC scenario.

Each test drives a `FakeFPSWorld` through a `make_brain` composition
and asserts one structural guarantee the framework makes:

    chattering-freedom    : a heal recovery, once started, runs to
                            completion under an oscillating health
                            signal -- the recovery's internal steps
                            appear contiguously in the call log.
    bracket cleanup       : an atomic reload (`bracket(stow, ready,
                            load)`) interrupted by a higher-priority
                            trigger still runs ``ready_weapon`` -- the
                            release is guaranteed on every exit path.
    timeout surfaces      : an unreachable pickup hits the deadline,
                            surfaces ``PickupUnreachable``, the
                            best-effort wrapper idles, and the agent
                            does not hang.
    trait gating          : ``make_brain(traits)`` produces a layer
                            stack that contains exactly the layers
                            the trait gates select.
    sanity / baseline     : a pacifist agent with no triggers active
                            holds position indefinitely.
"""

from __future__ import annotations

import asyncio
from typing import List

from autonomy_programming.scenarios.fake_world_fps_npc import FakeFPSWorld
from autonomy_programming.scenarios.scenario_fps_npc import (
    CHICKEN,
    Enemy,
    LOOT_GOBLIN,
    Pickup,
    Point,
    STRATEGIST,
    Traits,
    make_brain,
)


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


async def _run_for(world: FakeFPSWorld, brain, duration: float) -> None:
    """Run a brain in the background for ``duration`` seconds, then cancel."""
    task = asyncio.create_task(brain.run())
    try:
        await asyncio.sleep(duration)
    finally:
        task.cancel()
        try:
            await task
        except asyncio.CancelledError:
            pass


def _heal_recovery_blocks(names: List[str]) -> List[List[str]]:
    """Extract each `[go_to_start, go_to_end, consume_start, consume_end]`
    contiguous block from the event-name log.

    A block here is the externally observable footprint of one
    completed `go_heal` recovery: travel to a pickup, then
    consume it. Tests assert that each block appears as a
    contiguous sub-sequence with no other event names
    interleaved.
    """
    blocks: List[List[str]] = []
    i = 0
    while i < len(names):
        if names[i] == "go_to_start":
            j = i
            window = [names[k] for k in range(j, min(j + 4, len(names)))]
            if window == ["go_to_start", "go_to_end", "consume_start", "consume_end"]:
                blocks.append(window)
                i = j + 4
                continue
        i += 1
    return blocks


# ---------------------------------------------------------------------------
# 1. Chattering-freedom of the heal recovery
# ---------------------------------------------------------------------------


async def test_heal_recovery_runs_atomically_under_oscillating_health():
    """Under fast health oscillation across the dead band, each heal
    recovery's internal sequence (go_to -> consume) must appear as a
    contiguous block in the call log.

    Why this matters
    ----------------

    The source tree's reactive selector would re-pick the highest-priority
    branch every tick; if the boolean flips during recovery, the recovery
    is interrupted. Here `monitor`'s one-sidedness guarantees that recovery
    runs to completion regardless of trigger flips. The contiguity of the
    recovery block is the externally visible consequence.
    """
    # Health oscillator: alternates 50.0 and 20.0 on each read.
    # Both values straddle the dead band [25, 35]; this makes the
    # underlying hysteresis flip frequently. The surrounding
    # `monitor` should ignore those flips during recovery.
    def osc(read_count: int) -> float:
        return 50.0 if read_count % 2 == 0 else 20.0

    pickups = [
        Pickup(id="P1", location=Point(0.2, 0.0), distance=0.2),
        Pickup(id="P2", location=Point(0.4, 0.0), distance=0.4),
        Pickup(id="P3", location=Point(0.6, 0.0), distance=0.6),
    ]
    world = FakeFPSWorld(
        hp_initial=20.0,
        pickups=pickups,
        travel_speed=4.0,
        consume_duration=0.005,
        hp_oscillator=osc,
    )

    brain = make_brain(world, STRATEGIST, poll_interval=0.005)
    await _run_for(world, brain, duration=0.6)

    names = world.names()
    blocks = _heal_recovery_blocks(names)

    # At least one full heal recovery completed.
    assert len(blocks) >= 1, f"no contiguous heal block found; events={names}"

    # Every observed heal block is exactly the expected sub-sequence;
    # nothing was interleaved between go_to and consume.
    for block in blocks:
        assert block == [
            "go_to_start",
            "go_to_end",
            "consume_start",
            "consume_end",
        ], f"interleaved recovery block: {block}"

    # Each consume_end is preceded by exactly one go_to_end (no extra
    # go_to_starts between consume_start and consume_end).
    consume_ends = [i for i, n in enumerate(names) if n == "consume_end"]
    for i in consume_ends:
        # Look at the four events ending at i; should be the heal block.
        window = names[max(0, i - 3) : i + 1]
        assert window == [
            "go_to_start",
            "go_to_end",
            "consume_start",
            "consume_end",
        ], f"non-atomic heal recovery ending at index {i}: {window}"


# ---------------------------------------------------------------------------
# 2. Bracket cleanup under cancellation
# ---------------------------------------------------------------------------


async def test_bracket_releases_weapon_when_death_interrupts_reload():
    """If the agent dies mid-load, ``ready_weapon`` (the bracket release)
    runs anyway, and ``load_magazine`` does not complete.

    Why this matters
    ----------------

    The source tree's reload branch can be preempted at any tick by a
    higher-priority branch winning the next selector pass. There is no
    construct that guarantees the weapon ends in a defined state. Here
    `bracket(stow, ready, load)` makes the cycle atomic: the release is
    invoked on cancellation, success, or `BehaviorFailed`, exactly once.
    """
    # Pacifist with empty ammo so weapon_unavailable triggers immediately.
    traits = Traits(
        aggression=0.0,
        retreat_threshold=0.0,
        heal_priority=0.0,
        loot_priority=0.0,
    )
    world = FakeFPSWorld(
        hp_initial=100.0,
        ammo_initial=0,           # weapon_unavailable is True from the start
        respawn_ammo=30,          # after death the agent comes back loaded
        load_duration=0.2,        # long enough to interrupt mid-flight
        respawn_duration=0.02,
    )

    brain = make_brain(world, traits, poll_interval=0.005)

    async def _kill_at(t: float) -> None:
        await asyncio.sleep(t)
        world.force_dead(True)

    killer = asyncio.create_task(_kill_at(0.05))   # mid-load
    try:
        await _run_for(world, brain, duration=0.3)
    finally:
        await killer

    names = world.names()

    # Stow ran exactly once.
    assert names.count("stow_end") == 1, names
    # Load was started but cancelled; load_end never appeared.
    assert names.count("load_start") == 1, names
    assert names.count("load_end") == 0, names
    assert names.count("load_cancelled") == 1, names
    # Ready (the bracket release) ran exactly once.
    assert names.count("ready_end") == 1, names
    # Death drove a respawn after the bracket released.
    assert names.count("respawn_end") == 1, names

    # Order: stow -> load_start -> load_cancelled -> ready -> respawn.
    idx = {ev: names.index(ev) for ev in (
        "stow_end", "load_start", "load_cancelled",
        "ready_end", "respawn_end",
    )}
    assert idx["stow_end"] < idx["load_start"]
    assert idx["load_start"] < idx["load_cancelled"]
    assert idx["load_cancelled"] < idx["ready_end"]
    assert idx["ready_end"] < idx["respawn_end"]


# ---------------------------------------------------------------------------
# 3. Timeout surfaces typed failure
# ---------------------------------------------------------------------------


async def test_pickup_unreachable_surfaces_typed_failure_without_hanging():
    """A pickup placed beyond the timeout's reach surfaces
    ``PickupUnreachable`` from `go_heal`, the best-effort wrapper
    idles, the heal monitor restarts, and the agent does not hang.

    Why this matters
    ----------------

    The source tree has no concept of an unreachable target; a leaf
    that cannot make progress runs forever until something higher-priority
    flips. `timeout` lifts the deadline into the type system as
    a sum of `Completed[A] | TimedOut`, and the caller decides what to do.
    """
    far_pickup = Pickup(id="FAR", location=Point(100.0, 0.0), distance=100.0)
    # retreat_threshold=0.3 sits exactly at the layer gate (strict >0.3),
    # so the retreat layer is NOT built; heal_trigger uses it as the
    # fraction-of-max threshold (30% of max HP). HP_initial=20 (=20% of
    # max=100) is below 30% - band, so the trigger fires.
    traits = Traits(
        aggression=0.0,
        retreat_threshold=0.3,        # gate is strict >, so retreat layer absent
        heal_priority=0.5,            # heal layer enabled
        loot_priority=0.0,
        pickup_window=200.0,          # within window for the trigger
        pickup_timeout=0.05,          # but unreachable in time
        idle_after_failed_recovery=0.05,
    )
    world = FakeFPSWorld(
        hp_initial=20.0,              # heal_trigger fires
        pickups=[far_pickup],
        travel_speed=1.0,             # ETA = 100s
    )

    brain = make_brain(world, traits, poll_interval=0.005)
    await _run_for(world, brain, duration=0.5)

    names = world.names()

    # The agent attempted to travel at least once, never arrived.
    assert names.count("go_to_start") >= 1
    assert names.count("go_to_end") == 0          # never reached
    assert names.count("go_to_cancelled") >= 1    # timeout cancelled travel
    # consume was never invoked because go_to never returned.
    assert "consume_start" not in names
    # The agent re-tried (idle then heal_trigger fires again because
    # HP is still 20 and the pickup is still in the world).
    assert names.count("go_to_start") >= 2, (
        f"expected multiple retries, got {names.count('go_to_start')}: {names}"
    )


# ---------------------------------------------------------------------------
# 4. Trait gating selects exactly the expected layers
# ---------------------------------------------------------------------------


def test_trait_gates_select_expected_layer_stack():
    """Layer presence in the brain matches the trait gates exactly.

    The `Behavior.name` string assembled by the combinators contains
    a stable substring per layer. Asserting against substrings is
    fragile if combinator naming changes; this test treats it as a
    structural smoke check rather than a formal characterization.
    """

    class _Stub:
        async def is_dead(self): return False
        async def health(self): return 100.0
        async def ammo(self): return 30
        async def is_reloading(self): return False
        async def nearest_enemy(self, m): return None
        async def nearest_pickup(self, d): return None
        async def nearest_cover(self): return None
        async def respawn(self): pass
        async def stow_weapon(self): pass
        async def ready_weapon(self): pass
        async def load_magazine(self): pass
        async def go_to(self, p): pass
        async def consume_pickup(self, p): pass
        async def engage(self, e): pass
        async def hold_position(self): pass
        async def shutdown(self): pass

    world = _Stub()

    pacifist = Traits(
        aggression=0.0, retreat_threshold=0.0,
        heal_priority=0.0, loot_priority=0.0,
    )
    full = Traits(
        aggression=0.9, retreat_threshold=0.9,
        heal_priority=0.9, loot_priority=0.9,
    )

    pacifist_name = make_brain(world, pacifist).name
    chicken_name = make_brain(world, CHICKEN).name
    goblin_name = make_brain(world, LOOT_GOBLIN).name
    full_name = make_brain(world, full).name

    # Always-present layers
    for nm in (pacifist_name, chicken_name, goblin_name, full_name):
        assert "dead_check" in nm
        assert "weapon_unavailable" in nm

    # Pacifist: no engage, no heal trigger, no pickup_nearby trigger,
    # no health_critical trigger as a separate retreat layer.
    assert "select_enemy" not in pacifist_name
    assert "heal_trigger" not in pacifist_name
    assert "pickup_nearby" not in pacifist_name

    # CHICKEN: aggression 0.1, retreat 0.9, heal 0.6, loot 0.4
    # -> retreat (yes), heal (yes), loot (no), engage (no)
    assert "select_enemy" not in chicken_name
    assert "heal_trigger" in chicken_name
    assert "pickup_nearby" not in chicken_name      # loot trigger absent
    assert "health_critical" in chicken_name        # retreat trigger present

    # LOOT_GOBLIN: aggression 0.3, retreat 0.5, heal 0.5, loot 0.9
    # -> all four optional layers + engage
    assert "select_enemy" in goblin_name
    assert "heal_trigger" in goblin_name
    assert "pickup_nearby" in goblin_name
    assert "health_critical" in goblin_name

    # All-traits-high agent has every layer.
    assert "select_enemy" in full_name
    assert "heal_trigger" in full_name
    assert "pickup_nearby" in full_name
    assert "health_critical" in full_name


# ---------------------------------------------------------------------------
# 5. Sanity / baseline: pacifist holds position when no triggers fire
# ---------------------------------------------------------------------------


async def test_pacifist_with_no_triggers_holds_position_indefinitely():
    """A pacifist agent with healthy state and no enemies / pickups runs
    only ``hold_position``; the long-running base routine loops cleanly.
    """
    traits = Traits(
        aggression=0.0,
        retreat_threshold=0.0,
        heal_priority=0.0,
        loot_priority=0.0,
    )
    world = FakeFPSWorld(
        hp_initial=100.0,
        ammo_initial=30,
        pickups=[],
        enemies=[],
    )
    brain = make_brain(world, traits, poll_interval=0.01)
    await _run_for(world, brain, duration=0.2)

    names = world.names()
    # Many hold cycles, no engage, no reload, no respawn, no go_to.
    assert names.count("hold_end") >= 5, names
    assert "engage_start" not in names
    assert "stow_start" not in names
    assert "respawn_start" not in names
    assert "go_to_start" not in names


# ---------------------------------------------------------------------------
# 6. Bonus: engage runs against an in-range enemy and resolves to guard
#    when there is none
# ---------------------------------------------------------------------------


async def test_engage_then_guard_when_enemy_disappears():
    """An aggressive agent engages while an enemy is present and falls
    back to ``hold_position`` once the enemy is removed.

    Demonstrates `fallback` as `try/except` (not reactive switching) at
    the base routine: the engage path raises ``NoEnemyInRange`` once
    nothing is in range, and the next loop iteration tries the engage
    path fresh -- no oscillation.
    """
    enemy = Enemy(id="E1", location=Point(2.0, 0.0), distance=2.0)
    # aggression=0.9 derives an attack_range of 25.0 in engage_target
    # (the trait crosses the 0.6 threshold for the long-range value).
    # The enemy at distance 2.0 sits comfortably within that range.
    traits = Traits(
        aggression=0.9,
        retreat_threshold=0.0,
        heal_priority=0.0,
        loot_priority=0.0,
    )
    world = FakeFPSWorld(
        hp_initial=100.0,
        ammo_initial=30,
        enemies=[enemy],
        engage_duration=0.01,
    )

    brain = make_brain(world, traits, poll_interval=0.01)

    async def _remove_enemy_at(t: float) -> None:
        await asyncio.sleep(t)
        world.remove_enemy("E1")

    remover = asyncio.create_task(_remove_enemy_at(0.1))
    try:
        await _run_for(world, brain, duration=0.3)
    finally:
        await remover

    names = world.names()
    # At least one engage happened while the enemy was present.
    assert names.count("engage_end") >= 1, names
    # After removal, hold_position took over.
    assert names.count("hold_end") >= 1, names
    # Order: at least one engage_end appears before any hold_end after
    # the enemy was removed.
    last_engage = max(i for i, n in enumerate(names) if n == "engage_end")
    first_hold_after = next(
        (i for i, n in enumerate(names) if n == "hold_end" and i > last_engage),
        None,
    )
    assert first_hold_after is not None, names
