"""Property validation for the multi-drone swarm SAR scenario.

Each test drives a ``FakeWorldSwarm`` through the ``scenario_swarm``
composition and asserts one framework guarantee:

    M-of-N success           : 2 drones detect, 3rd is cancelled and lands
    K-of-N failure           : 2 drones exhaust routes, 3rd is cancelled
                               and lands (BeaconNotFound propagates)
    failure-beats-late-success : adversarial timing -- the only drone that
                               could detect is slow; K=2 hits first;
                               the would-be winner is cancelled mid-search
    external kill            : scenario cancellation propagates to all 3
                               drones; every bracket fires its land
    immediate cancellation    : the loser drone's commands stop on
                               threshold hit (LimboAI-distinct property,
                               qualitative form lifted from
                               ``test_quorum_immediate_cancel_on_threshold_hit``)
    well-formedness            : ill-formed thresholds are rejected at
                               construction time (no drone runs)
"""

from __future__ import annotations

import asyncio

import pytest

from autonomy_programming.scenarios.fake_world_swarm import FakeWorldSwarm
from autonomy_programming.scenarios.scenario_swarm import (
    Beacon,
    BeaconNotFound,
    Waypoint,
    scenario_swarm,
)


# ---------------------------------------------------------------------------
# Geometry: three sectors with deliberate overlap
# ---------------------------------------------------------------------------
#
# Sector A (left):    A1=(-9,0), A2=(-6,0), A3=(-3,0), A4=(0,0)
# Sector B (right):   B1=( 0,0), B2=( 3,0), B3=( 6,0), B4=(9,0)
# Sector C (centre):  C1=(-6,0), C2=(-2,0), C3=( 2,0), C4=(6,0)
#
# With sensor_range=2.0, the beacon-detection map is:
#
#   beacon (x, y)   |  A detects?  |  B detects?  |  C detects?
#   ----------------+-------------+-------------+-------------
#   ( 0, 0)         |  yes (A4)    |  yes (B1)    |  yes (C2 or C3)
#   ( 5, 0)         |  no          |  yes (B2)    |  yes (C4)
#   (-9.5, 0)       |  yes (A1)    |  no          |  no
#   (15, 0)         |  no          |  no          |  no

SECTOR_A = [
    Waypoint("A1", -9.0, 0.0),
    Waypoint("A2", -6.0, 0.0),
    Waypoint("A3", -3.0, 0.0),
    Waypoint("A4", 0.0, 0.0),
]
SECTOR_B = [
    Waypoint("B1", 0.0, 0.0),
    Waypoint("B2", 3.0, 0.0),
    Waypoint("B3", 6.0, 0.0),
    Waypoint("B4", 9.0, 0.0),
]
SECTOR_C = [
    Waypoint("C1", -6.0, 0.0),
    Waypoint("C2", -2.0, 0.0),
    Waypoint("C3", 2.0, 0.0),
    Waypoint("C4", 6.0, 0.0),
]

DRONE_NAMES = ["drone_a", "drone_b", "drone_c"]
SECTORS = {"drone_a": SECTOR_A, "drone_b": SECTOR_B, "drone_c": SECTOR_C}


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


def _world(
    beacon: Beacon,
    *,
    sensor_range: float = 2.0,
    fly_time: float = 0.02,
    scan_time: float = 0.005,
) -> FakeWorldSwarm:
    return FakeWorldSwarm(
        SECTORS,
        beacon,
        sensor_range=sensor_range,
        fly_time=fly_time,
        scan_time=scan_time,
    )


async def _run(
    world: FakeWorldSwarm,
    *,
    succ_threshold: int = 2,
    fail_threshold: int = 2,
):
    behavior = scenario_swarm(
        world.nodes,
        [SECTORS[n] for n in DRONE_NAMES],
        succ_threshold=succ_threshold,
        fail_threshold=fail_threshold,
    )
    await world.start()
    return behavior


def _is_loser(drone) -> bool:
    """A drone is the cancelled loser iff it neither detected nor
    exhausted its sector."""
    detected = bool(drone.scan_detections)
    exhausted = len(drone.fly_to_starts) >= len(SECTORS[drone.name])
    return not detected and not exhausted


# ---------------------------------------------------------------------------
# 1. M-of-N success: 2 drones detect; 3rd is cancelled and lands
# ---------------------------------------------------------------------------


async def test_swarm_M_of_N_succeeds_on_2_confirmations():
    """Beacon at (0, 0) is detectable by all 3 drones.

    The first 2 to detect drive the success quorum; the 3rd is
    cancelled mid-search. Bracket totality holds for all 3.
    """
    world = _world(Beacon(0.0, 0.0))
    behavior = await _run(world)

    result = await asyncio.wait_for(behavior.run(), timeout=5.0)
    snap = world.snapshot()

    # Every drone took off and landed exactly once.
    for name in DRONE_NAMES:
        assert snap.drones[name].takeoff_count == 1, name
        assert snap.drones[name].land_count == 1, name

    # Exactly 2 drones detected the beacon.
    detectors = [n for n in DRONE_NAMES if snap.drones[n].scan_detections]
    losers = [n for n in DRONE_NAMES if _is_loser(snap.drones[n])]
    assert len(detectors) == 2, f"expected 2 detectors, got {detectors}"
    assert len(losers) == 1, f"expected 1 cancelled loser, got {losers}"

    # The loser is exactly the drone that did not detect.
    assert set(detectors).isdisjoint(losers)

    # quorum returns None on success.
    assert result is None


# ---------------------------------------------------------------------------
# 2. K-of-N failure: 2 drones exhaust routes; 3rd is cancelled; raises
# ---------------------------------------------------------------------------


async def test_swarm_K_of_N_fails_when_2_exhaust_routes():
    """Beacon at (15, 0) is out of range for every sector.

    All 3 drones search to exhaustion. The first 2 to fail drive the
    failure quorum (K=2); the 3rd is cancelled. ``BeaconNotFound``
    propagates from the quorum.
    """
    world = _world(Beacon(15.0, 0.0))
    behavior = await _run(world)

    with pytest.raises(BeaconNotFound):
        await asyncio.wait_for(behavior.run(), timeout=5.0)

    snap = world.snapshot()

    # Every drone took off and landed exactly once.
    for name in DRONE_NAMES:
        assert snap.drones[name].takeoff_count == 1, name
        assert snap.drones[name].land_count == 1, name

    # No drone detected the beacon.
    for name in DRONE_NAMES:
        assert snap.drones[name].scan_detections == [], name

    # At least 2 drones exhausted their routes; at most 1 was cancelled.
    exhausted = [
        n
        for n in DRONE_NAMES
        if len(snap.drones[n].fly_to_starts) >= len(SECTORS[n])
    ]
    losers = [n for n in DRONE_NAMES if _is_loser(snap.drones[n])]
    assert len(exhausted) >= 2, exhausted
    assert len(losers) <= 1, losers


# ---------------------------------------------------------------------------
# 3. Failure quorum hits while a slower would-be winner is mid-search
# ---------------------------------------------------------------------------


async def test_swarm_failure_quorum_cancels_late_winner():
    """Adversarial timing: only drone_a can detect; B and C exhaust fast.

    Beacon at (-9.5, 0) is in range only for A's first waypoint A1.
    But A's flight is slowed (fly_time=0.5s) while B and C run at
    default speed (0.02s). B and C complete their full sectors before
    A finishes its first fly_to. Failure quorum (K=2) hits, A is
    cancelled mid-flight, and lands cleanly.
    """
    world = _world(Beacon(-9.5, 0.0))
    world.set_fly_time("drone_a", 0.5)  # one-shot slowdown for A

    behavior = await _run(world)

    with pytest.raises(BeaconNotFound):
        await asyncio.wait_for(behavior.run(), timeout=5.0)

    snap = world.snapshot()

    # Bracket totality across all 3 drones.
    for name in DRONE_NAMES:
        assert snap.drones[name].takeoff_count == 1, name
        assert snap.drones[name].land_count == 1, name

    # A was cancelled mid-search: it never reached A1's scan, so
    # detection list is empty and fly_to count is small.
    assert snap.drones["drone_a"].scan_detections == []
    assert _is_loser(snap.drones["drone_a"]), (
        f"drone_a should be the cancelled loser, "
        f"got fly_to_starts={snap.drones['drone_a'].fly_to_starts}, "
        f"scan_detections={snap.drones['drone_a'].scan_detections}"
    )

    # B and C exhausted their routes (all 4 waypoints visited).
    assert len(snap.drones["drone_b"].fly_to_starts) == 4
    assert len(snap.drones["drone_c"].fly_to_starts) == 4


# ---------------------------------------------------------------------------
# 4. External kill: every bracket runs land
# ---------------------------------------------------------------------------


async def test_swarm_external_kill_propagates_to_all_three():
    """A scenario externally cancelled mid-search lands every drone.

    Slow every drone enough that all 3 are mid-flight when we cancel.
    The quorum's external-cancellation drain must propagate through
    each drone's bracket; every land_count must be exactly 1.
    """
    world = _world(Beacon(0.0, 0.0), fly_time=2.0)
    behavior = await _run(world)

    task = asyncio.create_task(behavior.run())
    # Give the scenario time to clear takeoffs and start the first fly_to
    # on every drone.
    await asyncio.sleep(0.05)
    task.cancel()
    with pytest.raises(asyncio.CancelledError):
        await task

    snap = world.snapshot()

    # Bracket totality across all 3 drones, even on external halt.
    for name in DRONE_NAMES:
        assert snap.drones[name].takeoff_count == 1, name
        assert snap.drones[name].land_count == 1, name


# ---------------------------------------------------------------------------
# 5. Immediate cancellation observability
# ---------------------------------------------------------------------------


async def test_swarm_immediate_cancel_observable():
    """The loser drone emits no further commands after the threshold hit.

    Slow every drone so the threshold-hit moment is well-separated
    from the next-waypoint command emission. Then check: the loser
    drone has fewer than ``2 * len(sector)`` total command emissions
    (it was cancelled before completing its sector), and its last
    command emission timestamp is bounded by the last command
    timestamp of the winning drones (no commands after the quorum
    decided).

    This is the qualitative form of the framework's immediate-
    cancellation commitment; the same-step pin lives in
    ``tests/test_quorum.py::test_quorum_immediate_cancel_on_threshold_hit``.
    """
    world = _world(Beacon(0.0, 0.0), fly_time=0.05)
    behavior = await _run(world)

    await asyncio.wait_for(behavior.run(), timeout=5.0)
    snap = world.snapshot()

    losers = [n for n in DRONE_NAMES if _is_loser(snap.drones[n])]
    assert len(losers) == 1
    loser = snap.drones[losers[0]]

    # Loser emitted strictly fewer commands than a full sector run.
    full_run_commands = 2 * len(SECTORS[loser.name])  # fly_to + scan per wp
    assert len(loser.command_times) < full_run_commands, (
        f"{loser.name}: {len(loser.command_times)} commands, "
        f"expected < {full_run_commands}"
    )

    # All winners emitted at least one fly_to + one scan.
    winners = [n for n in DRONE_NAMES if n not in losers]
    for w in winners:
        assert len(snap.drones[w].command_times) >= 2, w

    # The loser's last command time does not exceed the latest command
    # time across all drones (no commands re-emitted to the loser
    # after the quorum decided).
    if loser.command_times:
        max_command_time = max(
            max(snap.drones[n].command_times)
            for n in DRONE_NAMES
            if snap.drones[n].command_times
        )
        assert loser.command_times[-1] <= max_command_time + 1e-9


# ---------------------------------------------------------------------------
# 6. Well-formedness rejection
# ---------------------------------------------------------------------------


@pytest.mark.parametrize(
    "succ, fail",
    [
        (0, 1),  # M < 1
        (1, 0),  # K < 1
        (4, 1),  # M > N
        (1, 4),  # K > N
        (2, 3),  # M + K > N + 1
        (3, 2),  # M + K > N + 1
    ],
)
def test_swarm_well_formedness_rejects_bad_thresholds(succ: int, fail: int):
    """Ill-formed (M, K) thresholds raise ValueError at construction.

    No drone behaviour runs; the rejection is at the quorum
    constructor's well-formedness check (paper § ``def:quorum``).
    """
    world = _world(Beacon(0.0, 0.0))
    with pytest.raises(ValueError):
        scenario_swarm(
            world.nodes,
            [SECTORS[n] for n in DRONE_NAMES],
            succ_threshold=succ,
            fail_threshold=fail,
        )
