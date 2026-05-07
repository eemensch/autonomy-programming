"""Property validation for Scenario 1 (door navigation + battery monitoring).

Each test drives a `FakeWorld` through the `scenario_1` composition
and asserts one framework guarantee:

    happy path              : fallback stops at first success
    sequential fallback     : fallback tries alternatives on failure
    all-doors failure       : recursive base case raises
    progress                : failed alternatives are tried exactly once
    battery→recharge→resume : monitor's trigger/recover/resume cycle
    chattering-freedom      : recovery runs to completion under a
                              flapping test signal
    data passing            : perception's door list flows into
                              navigation via bind (no blackboard)
"""

from __future__ import annotations

import pytest

from autonomy_programming.scenarios.fake_world import (
    BatteryState,
    DoorState,
    FakeWorld,
)
from autonomy_programming.scenarios.scenario_1 import AllDoorsFailed, scenario_1


# ---------------------------------------------------------------------------
# Fixtures / helpers
# ---------------------------------------------------------------------------


async def _run_scenario(world: FakeWorld, *, battery_threshold: float = 20.0):
    """Build the behaviour, start the world, run, stop.

    Order matters: building the behaviour eagerly creates its
    subscriptions on the FakeNode, so they are registered *before*
    `world.start()` publishes the first `/detected_doors` message.
    `FakeNode.publish` does not latch, so a subscription created
    after start() would miss the initial message.
    """
    behavior = scenario_1(world.node, battery_threshold=battery_threshold)
    await world.start()
    try:
        return await behavior.run()
    finally:
        await world.stop()


def _stable_battery() -> BatteryState:
    return BatteryState(
        percentage=100.0, drain_rate=0.0, charge_rate=0.0
    )


# ---------------------------------------------------------------------------
# 1. Happy path
# ---------------------------------------------------------------------------


async def test_happy_path_first_door_succeeds():
    world = FakeWorld(
        doors=[DoorState("door_A"), DoorState("door_B")],
        battery=_stable_battery(),
    )
    result = await _run_scenario(world)
    assert world.navigation_attempts == ["door_A"]
    assert result == {"door": "door_A"}


# ---------------------------------------------------------------------------
# 2. Sequential door fallback
# ---------------------------------------------------------------------------


async def test_sequential_door_fallback():
    world = FakeWorld(
        doors=[
            DoorState("door_A", open=False),
            DoorState("door_B", open=True),
        ],
        battery=_stable_battery(),
    )
    result = await _run_scenario(world)
    assert world.navigation_attempts == ["door_A", "door_B"]
    assert result == {"door": "door_B"}


# ---------------------------------------------------------------------------
# 3. All doors fail
# ---------------------------------------------------------------------------


async def test_all_doors_fail_raises():
    world = FakeWorld(
        doors=[
            DoorState("door_A", open=False),
            DoorState("door_B", open=False),
        ],
        battery=_stable_battery(),
    )
    with pytest.raises(AllDoorsFailed):
        await _run_scenario(world)


# ---------------------------------------------------------------------------
# 4. Progress: failed alternatives tried exactly once
# ---------------------------------------------------------------------------


async def test_progress_first_door_tried_exactly_once():
    world = FakeWorld(
        doors=[
            DoorState("door_A", open=False),
            DoorState("door_B", open=True),
        ],
        battery=_stable_battery(),
    )
    await _run_scenario(world)
    # The structural guarantee: after door_A fails via `fallback`,
    # the framework does not re-tick it. If this count were >1 the
    # BT progress problem would be present.
    assert world.navigation_attempts.count("door_A") == 1
    assert world.navigation_attempts.count("door_B") == 1


# ---------------------------------------------------------------------------
# 5. Battery triggers recharge, then navigation resumes
# ---------------------------------------------------------------------------


async def test_battery_triggers_recharge_then_navigation_resumes():
    # A single long-traversal door. Battery starts just above
    # threshold but drains fast enough that the monitor triggers
    # before the traversal completes. After dock/charge, monitor
    # restarts the task from scratch; the second attempt succeeds
    # because the battery is now full.
    world = FakeWorld(
        doors=[DoorState("door_A", open=True, traverse_time=0.2)],
        battery=BatteryState(
            percentage=25.0,
            drain_rate=100.0,   # 100 pct/sec -> crosses threshold in ~50ms
            charge_rate=500.0,  # fast charge for test determinism
        ),
    )
    # Tell the world to mark "navigating" so drain applies. Our
    # FakeWorld does not auto-flip this, so drive it manually: set
    # navigating True before starting, and the scenario will flip
    # docked/navigating through its action handlers.
    world.navigating = True
    result = await _run_scenario(world)

    assert result == {"door": "door_A"}
    assert world.dock_invocation_count >= 1
    # After successful recharge and a successful traversal, battery
    # should be at or near the dock full threshold. We allow some
    # drain from the second (successful) navigation.
    snap = world.snapshot()
    assert snap.battery >= 50.0


# ---------------------------------------------------------------------------
# 6. Chattering-freedom under battery oscillation
# ---------------------------------------------------------------------------


async def test_chattering_freedom_under_battery_oscillation():
    """The reported battery flaps across the threshold many times
    during charging. `monitor`'s one-sidedness must keep
    `dock_and_charge` running to completion — so it is invoked
    exactly once, not once per crossing.

    A naive reactive-fallback implementation would re-trigger recovery
    on every threshold cross, leading to many partial dock cycles.
    """
    world = FakeWorld(
        doors=[DoorState("door_A", open=True, traverse_time=0.05)],
        battery=BatteryState(
            percentage=15.0,         # starts below threshold (20)
            drain_rate=0.0,
            charge_rate=200.0,       # finishes quickly but not instantly
            noise_amplitude=10.0,    # reported flaps +-10 around true value
            noise_period=0.01,       # ~100 Hz flap during a ~400ms charge
        ),
    )
    await _run_scenario(world)

    # Exactly one recharge cycle — this is the structural guarantee
    # of `monitor`: once recovery starts, the test is not observed
    # again until recovery completes. Any number > 1 would mean the
    # reported flapping interrupted the recharge.
    assert world.dock_invocation_count == 1
    assert world.snapshot().battery >= 95.0


# ---------------------------------------------------------------------------
# 7. Typed data passing from perception to navigation
# ---------------------------------------------------------------------------


async def test_data_passing_from_perception_to_navigation():
    """The scenario's door list comes from the `/detected_doors` topic
    (perceive_doors). If the bridge were using a blackboard, a
    hardcoded default would still "work" for some door names and
    silently break for others. Using custom names forces the data
    flow to be observable.
    """
    world = FakeWorld(
        doors=[DoorState("door_C"), DoorState("door_D")],
        battery=_stable_battery(),
    )
    result = await _run_scenario(world)
    assert world.navigation_attempts == ["door_C"]
    assert result == {"door": "door_C"}
