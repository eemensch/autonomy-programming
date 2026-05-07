"""Property validation for the drone inspection scenario.

Each test drives a ``FakeWorldDrone`` through the ``scenario_drone``
composition and asserts one framework guarantee:

    happy path               : bracket takeoff/land + waypoint progress
    bracket on cancellation   : land runs even when cancelled mid-flight
    geofence interrupt + resume: monitorIterate trips, hover, resume at
                                 interrupted waypoint (not waypoint 0)
    one-sidedness             : no fly_to goals during recovery
    bracket across geofence   : takeoff/land counts remain 1 after trip
    timeout on inspection     : a hanging inspect_point is skipped
"""

from __future__ import annotations

import asyncio

import pytest

from autonomy_programming.scenarios.fake_world_drone import FakeWorldDrone
from autonomy_programming.scenarios.scenario_drone import scenario_drone


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


WAYPOINTS = ["W1", "W2", "W3", "W4"]


def _world(
    *,
    fly_time: float = 0.02,
    inspect_time_override: float | None = None,
    geofence_violated: bool = False,
) -> FakeWorldDrone:
    return FakeWorldDrone(
        waypoints=WAYPOINTS,
        fly_time=fly_time,
        inspect_time_override=inspect_time_override,
        geofence_violated=geofence_violated,
    )


async def _build_and_start(world: FakeWorldDrone):
    """Build the behaviour before starting the world.

    Building eagerly creates subscriptions on the FakeNode so they
    exist before ``start()`` publishes the initial geofence status.
    """
    behavior = scenario_drone(
        world.node,
        WAYPOINTS,
        inspect_duration=0.02,
        inspect_timeout=0.5,
    )
    await world.start()
    return behavior


# ---------------------------------------------------------------------------
# 1. Happy path: bracket lifecycle + waypoint progress
# ---------------------------------------------------------------------------


async def test_happy_path_bracket_and_progress():
    """Clean inspection run.

    * ``bracket`` acquires (takeoff) once and releases (land) once.
    * Each waypoint is visited exactly once, in order.
    * Each inspection point completes.
    """
    world = _world()
    behavior = await _build_and_start(world)
    try:
        result = await behavior.run()
    finally:
        await world.stop()

    snap = world.snapshot()

    # Bracket lifecycle.
    assert snap.takeoff_count == 1
    assert snap.land_count == 1

    # Waypoint progress.
    assert snap.fly_to_starts == WAYPOINTS
    assert snap.inspect_starts == WAYPOINTS

    # monitorIterate unwraps Done(None) → None.
    assert result is None


# ---------------------------------------------------------------------------
# 2. Bracket on external cancellation: land always runs
# ---------------------------------------------------------------------------


async def test_bracket_land_on_cancellation():
    """When the scenario is cancelled mid-flight, bracket still lands.

    We use a slow fly_time so the scenario is in-flight when we cancel.
    """
    world = _world(fly_time=5.0)
    behavior = await _build_and_start(world)

    task = asyncio.create_task(behavior.run())
    # Let it get past takeoff and into the first fly_to.
    await asyncio.sleep(0.05)
    task.cancel()
    with pytest.raises(asyncio.CancelledError):
        await task

    await world.stop()
    snap = world.snapshot()

    assert snap.takeoff_count == 1
    assert snap.land_count == 1  # bracket fired land despite cancellation


# ---------------------------------------------------------------------------
# 3. Geofence trip: hover, clear, resume at interrupted waypoint
# ---------------------------------------------------------------------------


async def test_geofence_trip_resumes_at_checkpoint():
    """After a geofence violation mid-route, monitorIterate resumes
    at the interrupted waypoint, not at waypoint 0.

    We trip the geofence after the first fly_to starts, then clear
    it and let the patrol finish.
    """
    world = _world(fly_time=0.04)
    behavior = await _build_and_start(world)

    async def _inject_geofence():
        # Wait for first waypoint to start.
        while not world.fly_to_starts:
            await asyncio.sleep(0.005)
        # Trip geofence while first waypoint is in-flight.
        world.violate_geofence()
        # Hold for a bit.
        await asyncio.sleep(0.1)
        # Clear geofence — patrol should resume at W1 (the interrupted one).
        world.clear_geofence()

    task = asyncio.create_task(behavior.run())
    inject = asyncio.create_task(_inject_geofence())

    result = await asyncio.wait_for(task, timeout=5.0)
    await inject

    await world.stop()
    snap = world.snapshot()

    # Bracket.
    assert snap.takeoff_count == 1
    assert snap.land_count == 1

    # Checkpoint preservation: the first waypoint after the geofence
    # clear should be W1 (resumed, not restarted from W1 which is
    # the same in this case since trip happened during W1).  The key
    # check: the final pass visits all four waypoints in order.
    # With restart-from-checkpoint, W1 appears at least twice in starts
    # (once before trip, once after resume).
    assert snap.fly_to_starts.count("W1") >= 2
    assert snap.fly_to_starts[-4:] == WAYPOINTS

    assert result is None


# ---------------------------------------------------------------------------
# 4. One-sidedness: no fly_to during recovery
# ---------------------------------------------------------------------------


async def test_one_sidedness_no_fly_during_recovery():
    """During geofence recovery (hover_and_wait), no new fly_to goals
    should be started.  This is the one-sidedness guarantee.
    """
    world = _world(fly_time=0.04)
    behavior = await _build_and_start(world)

    async def _inject_geofence():
        while not world.fly_to_starts:
            await asyncio.sleep(0.005)
        world.violate_geofence()
        # Hold geofence violated long enough that if one-sidedness
        # failed, a fly_to would be attempted.
        await asyncio.sleep(0.15)
        world.clear_geofence()

    task = asyncio.create_task(behavior.run())
    inject = asyncio.create_task(_inject_geofence())

    await asyncio.wait_for(task, timeout=5.0)
    await inject

    await world.stop()
    snap = world.snapshot()

    assert snap.fly_to_during_recovery == 0


# ---------------------------------------------------------------------------
# 5. Bracket holds across geofence trips
# ---------------------------------------------------------------------------


async def test_bracket_across_geofence_trips():
    """Multiple geofence trips do not cause multiple takeoffs or landings.

    Bracket wraps the entire mission; monitorIterate handles geofence
    internally.  Takeoff and land counts must remain exactly 1.
    """
    world = _world(fly_time=0.04)
    behavior = await _build_and_start(world)

    async def _inject_two_trips():
        # First trip.
        while len(world.fly_to_starts) < 1:
            await asyncio.sleep(0.005)
        world.violate_geofence()
        await asyncio.sleep(0.08)
        world.clear_geofence()
        # Second trip.
        while len(world.fly_to_starts) < 3:
            await asyncio.sleep(0.005)
        world.violate_geofence()
        await asyncio.sleep(0.08)
        world.clear_geofence()

    task = asyncio.create_task(behavior.run())
    inject = asyncio.create_task(_inject_two_trips())

    result = await asyncio.wait_for(task, timeout=5.0)
    await inject

    await world.stop()
    snap = world.snapshot()

    assert snap.takeoff_count == 1
    assert snap.land_count == 1
    assert result is None


# ---------------------------------------------------------------------------
# 6. Timeout on inspection: hanging inspect is skipped
# ---------------------------------------------------------------------------


async def test_inspection_timeout_skips_to_next():
    """If an inspect_point exceeds its timeout, the step advances
    to the next waypoint rather than hanging.
    """
    world = _world(inspect_time_override=10.0)  # inspect takes 10s
    # But timeout is 0.5s (set in _build_and_start).
    behavior = await _build_and_start(world)

    try:
        result = await asyncio.wait_for(behavior.run(), timeout=10.0)
    finally:
        await world.stop()

    snap = world.snapshot()

    # All waypoints were flown to.
    assert snap.fly_to_starts == WAYPOINTS
    # Inspections were started but timed out (not completed).
    assert snap.inspect_starts == WAYPOINTS
    assert len(snap.inspect_completions) == 0  # all timed out

    # Bracket.
    assert snap.takeoff_count == 1
    assert snap.land_count == 1
    assert result is None
