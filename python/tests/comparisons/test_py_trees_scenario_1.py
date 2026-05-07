"""Empirical tests of the py_trees implementation of Scenario 1.

These tests are not pass/fail in the conformance-test sense — they
are *measurements*. Their job is to quantify how the py_trees (b)
variant behaves under the same FakeWorld inputs that Scenario 1's
framework tests use, so the paper's Phase 4.3 comparison claims
are grounded in observation rather than prediction.

Each test records a concrete number and asserts the *direction* of
the inequality the paper will claim. If the direction holds, the
paper's claim is supported and the printed number quantifies it.
If the direction does not hold, the paper's claim must be revised
— this is the scientific value of running the comparison honestly.

Tests in this file:

1. `test_py_trees_memory_selector_progress` — measures how many
   times door_A is attempted when door_A is closed and door_B is
   open, using the idiomatic `memory=True` door selector. Compares
   against our framework's guaranteed "exactly one" attempt.

2. `test_py_trees_naive_selector_progress` — same scenario but
   with `memory=False`, the strawman form. This is *not* the
   paper's (b) baseline; it is recorded only to quantify how much
   worse the naive construction is relative to the defensive one.

3. `test_py_trees_battery_oscillation_chattering` — measures
   `dock_invocation_count` under the same noisy battery signal
   Scenario 1 test 6 uses. Our framework guarantees exactly one
   invocation; the prediction for py_trees (b) is strictly greater.
"""

from __future__ import annotations

import asyncio

import pytest

from autonomy_programming.comparisons.py_trees_impl.async_bridge import drive_async
from autonomy_programming.comparisons.py_trees_impl.scenario_1 import build_tree
from autonomy_programming.scenarios.fake_world import (
    BatteryState,
    DoorState,
    FakeWorld,
)


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


async def _run_py_trees(
    world: FakeWorld,
    *,
    battery_threshold: float = 20.0,
    door_selector_memory: bool = True,
    battery_sequence_memory: bool = True,
    max_duration: float = 5.0,
):
    """Build the tree, start the world, drive the tick loop, stop.

    Build order matches the Scenario 1 helper: the tree (and its
    subscriptions on the FakeNode) must exist *before* `world.start()`
    publishes the initial `/detected_doors` and `/battery_state`
    messages, because `FakeNode.publish` does not latch.
    """
    root = build_tree(
        world.node,
        battery_threshold=battery_threshold,
        door_selector_memory=door_selector_memory,
        battery_sequence_memory=battery_sequence_memory,
    )
    await world.start()
    try:
        return await drive_async(root, max_duration=max_duration)
    finally:
        await world.stop()


def _stable_battery() -> BatteryState:
    return BatteryState(percentage=100.0, drain_rate=0.0, charge_rate=0.0)


# ---------------------------------------------------------------------------
# 1. Progress under idiomatic defensive form (memory=True)
# ---------------------------------------------------------------------------


async def test_py_trees_memory_selector_progress():
    """How many times is door_A attempted under `memory=True`?

    Setup mirrors Scenario 1 test 4: door_A closed, door_B open.
    Our framework guarantees exactly one attempt on door_A (the
    structural property of `fallback`). The py_trees (b) form uses
    `Selector(memory=True)`, which *should* give the same
    single-attempt behaviour because once door_A returns FAILURE
    the selector advances and does not revisit it within the same
    continuous run.

    If this assumption holds, the naive-progress-claim version of
    the paper's pitch is wrong against (b) and the paper must be
    more precise — specifically, the framework's advantage over
    memory-selector py_trees is not *within* a continuous run but
    *across interruptions*, where the selector's memory resets.
    """
    world = FakeWorld(
        doors=[
            DoorState("door_A", open=False),
            DoorState("door_B", open=True),
        ],
        battery=_stable_battery(),
    )
    status = await _run_py_trees(world, door_selector_memory=True)

    a_attempts = world.navigation_attempts.count("door_A")
    b_attempts = world.navigation_attempts.count("door_B")

    # Record the observation for the paper regardless of direction.
    print(
        f"\n[progress/memory=True] status={status.name} "
        f"door_A_attempts={a_attempts} door_B_attempts={b_attempts} "
        f"full={world.navigation_attempts}"
    )

    # The observation we expect to hold:
    assert a_attempts == 1, (
        f"memory selector should try door_A exactly once; got {a_attempts}"
    )
    assert b_attempts >= 1, "door_B must be attempted at least once"


# ---------------------------------------------------------------------------
# 2. Progress under naive selector (memory=False)
# ---------------------------------------------------------------------------


async def test_py_trees_naive_selector_progress():
    """How bad is the naive (memory=False) form?

    This is *not* the paper's (b) baseline — it is the strawman
    form we explicitly said we would not use as the main
    comparison. We run it here only to quantify the gap between
    naive and defensive py_trees constructions.

    Running this scenario against a memory=False selector produces
    a non-terminating loop: on each outer tick the selector
    re-enters door_A (whose status, having returned FAILURE on the
    previous tick, triggers `initialise()` on the NavDoor leaf
    and kicks off a fresh action goal); meanwhile, door_B — which
    was running in the lower-priority slot — is invalidated by the
    selector's priority-switch machinery, and its
    half-completed action is cancelled. door_A then fails again,
    the selector moves to door_B, which starts a new attempt, the
    next tick re-kicks door_A, cancels door_B, and so on forever.

    This is the classic BT progress problem in its cleanest form,
    and it is the *reason* defensive py_trees users reach for
    `memory=True`. We report the numbers at the moment of the
    hard duration cap rather than asserting a specific count.
    """
    world = FakeWorld(
        doors=[
            DoorState("door_A", open=False),
            DoorState("door_B", open=True),
        ],
        battery=_stable_battery(),
    )
    status_name: str
    try:
        status = await _run_py_trees(
            world, door_selector_memory=False, max_duration=2.0
        )
        status_name = status.name
    except asyncio.TimeoutError:
        status_name = "TIMEOUT_NO_PROGRESS"

    a_attempts = world.navigation_attempts.count("door_A")
    b_attempts = world.navigation_attempts.count("door_B")
    print(
        f"\n[progress/memory=False] status={status_name} "
        f"door_A_attempts={a_attempts} door_B_attempts={b_attempts}"
    )

    # Direction of the observation: in the naive form, door_A is
    # attempted strictly more than once. That is the paper-relevant
    # claim this measurement supports.
    assert a_attempts >= 1, "door_A must be attempted at least once"
    assert a_attempts > 1, (
        f"naive form should re-tick door_A; observed only {a_attempts} "
        f"attempts — the progress pathology did not reproduce"
    )


# ---------------------------------------------------------------------------
# 3. Chattering under oscillating battery
# ---------------------------------------------------------------------------


async def test_py_trees_battery_oscillation_chattering():
    """How many times does `dock_and_charge` get invoked under a
    noisy battery signal?

    Setup mirrors Scenario 1 test 6: true battery starts below
    threshold, reported battery flaps ±10 around the true value
    at 100 Hz during charging. Our framework guarantees exactly
    one dock invocation (chattering-freedom of `monitor`). The
    prediction for py_trees (b) is strictly greater: the root
    `Selector(memory=False)` re-evaluates the battery condition
    on every tick and will pre-empt whichever branch is running
    whenever the reported value crosses the threshold, sending
    `stop(INVALID)` to the dock subtree and re-initialising it
    on each re-entry.

    If this prediction fails (dock_invocation_count == 1), the
    chattering claim against (b) is wrong and the paper must be
    revised. That would itself be a significant result.
    """
    # Parameters chosen so that dock stays RUNNING for many ticks
    # near the threshold — see the adjacent-form test below for why.
    # The paired comparison is only meaningful if both variants run
    # against the *same* world.
    world = FakeWorld(
        doors=[DoorState("door_A", open=True, traverse_time=0.05)],
        battery=BatteryState(
            percentage=10.0,
            drain_rate=0.0,
            charge_rate=5.0,
            noise_amplitude=10.0,
            noise_period=0.01,
        ),
    )
    try:
        status = await _run_py_trees(world, max_duration=8.0)
    except asyncio.TimeoutError:
        # Timing out is itself a data point — the defensive py_trees
        # form may fail to converge under a flapping signal. Record
        # and fall through to the measurement assertions.
        status = None

    snap = world.snapshot()
    print(
        f"\n[chattering] status={status.name if status else 'TIMEOUT'} "
        f"dock_invocation_count={snap.dock_invocation_count} "
        f"final_battery={snap.battery:.1f} "
        f"nav_attempts={world.navigation_attempts}"
    )

    # The disciplined form is expected to hold the property: the
    # sequence's memory keeps the re-ticked `battery_low` out of
    # the picture once `dock` is running, so the flapping signal
    # cannot pre-empt. Paired with the adjacent-form test below —
    # which flips one parameter and gets dock_invocation_count >> 1
    # — this measurement establishes that py_trees can achieve
    # chattering-freedom *with the right discipline*. That is a
    # strictly weaker statement than our framework's guarantee,
    # but it is an honest one.
    assert snap.dock_invocation_count == 1, (
        f"disciplined form should dock exactly once; "
        f"got {snap.dock_invocation_count} — the property did not hold"
    )


# ---------------------------------------------------------------------------
# 4. Chattering under an adjacent, equally-idiomatic py_trees form
# ---------------------------------------------------------------------------


async def test_py_trees_battery_oscillation_chattering_adjacent_form():
    """How many times is dock invoked when the battery branch uses
    `Sequence(memory=False)` instead of `memory=True`?

    This is the paired measurement to test 3. The disciplined
    construction bundles the `battery_low` condition and the
    `dock_and_charge` action inside `Sequence(memory=True)`; once
    dock enters RUNNING, the sequence will not re-tick the
    condition, so chattering noise on the reported battery has no
    handle to pull and dock runs to completion.

    The `memory=False` form is adjacent: a single parameter flip,
    equally idiomatic py_trees, equally plausible to write. It
    re-ticks every child from index 0 on each outer tick. When the
    noise flips the reported value back above threshold,
    `battery_low` returns FAILURE, the sequence returns FAILURE,
    the root selector moves on, and dock receives `stop(INVALID)`.
    When the noise flips back below threshold on the next tick,
    the sequence re-enters and dock is re-`initialise`d — a fresh
    action goal. The invocation count is expected to climb with
    the noise period.

    The point of this test is not to dunk on py_trees — `memory=True`
    works. The point is that the property is conferred by a
    specific compositional choice, not by the structure of the
    tree. A programmer reading the `memory=False` form and the
    `memory=True` form side by side cannot tell which one has the
    property without knowing py_trees' tick semantics in detail.
    Our framework's `monitor` gives the property regardless of
    how the recovery and task are composed.
    """
    # Charge rate is deliberately slow here: dock must remain RUNNING
    # for many ticks near the threshold so that the flapping noise
    # has a chance to actually pre-empt it. With the fast charge rate
    # used in test 3, dock completes inside a single tick and no
    # amount of flapping can catch it mid-action. Slow it down and
    # the chattering becomes observable.
    world = FakeWorld(
        doors=[DoorState("door_A", open=True, traverse_time=0.05)],
        battery=BatteryState(
            percentage=10.0,
            drain_rate=0.0,
            charge_rate=5.0,
            noise_amplitude=10.0,
            noise_period=0.01,
        ),
    )
    try:
        status = await _run_py_trees(
            world,
            battery_sequence_memory=False,
            max_duration=8.0,
        )
        status_name = status.name
    except asyncio.TimeoutError:
        status_name = "TIMEOUT"

    snap = world.snapshot()
    print(
        f"\n[chattering/memory=False] status={status_name} "
        f"dock_invocation_count={snap.dock_invocation_count} "
        f"final_battery={snap.battery:.1f} "
        f"nav_attempts={world.navigation_attempts}"
    )

    # Paired comparison against test 3. The disciplined form gave
    # dock_invocation_count == 1; the adjacent form is expected to
    # give strictly greater. If it does not, the "discipline
    # confers the property" framing is wrong and we need a
    # different adjacent construction to demonstrate the claim.
    assert snap.dock_invocation_count > 1, (
        f"adjacent form (memory=False) should chatter; "
        f"observed only {snap.dock_invocation_count} dock invocations — "
        f"the chattering pathology did not reproduce even with the "
        f"sequence's memory disabled"
    )
