"""Property validation for Scenario 2b (patrol with resume-preserving monitor).

Same physical setup as Scenario 2 but uses `monitor_iterate` instead of
`monitor`. The key difference: after a safety-induced interrupt, the
patrol resumes at the interrupted waypoint rather than restarting from A.

Tests mirror Scenario 2's structure with one critical change: the
restart-from-top test is replaced by a resume-at-checkpoint test.
"""

from __future__ import annotations

import asyncio

import pytest

from autonomy_programming.scenarios.fake_world_2 import FakeWorld2, WaypointState
from autonomy_programming.scenarios.scenario_2b import scenario_2b


WAYPOINT_NAMES = ["A", "B", "C", "D"]


def _world(
    *,
    traverse_time: float = 0.02,
    safety_clear: bool = True,
) -> FakeWorld2:
    waypoints = [
        WaypointState(name=n, traverse_time=traverse_time)
        for n in WAYPOINT_NAMES
    ]
    return FakeWorld2(waypoints=waypoints, safety_clear=safety_clear)


async def _build_and_start(world: FakeWorld2):
    behavior = scenario_2b(world.node, WAYPOINT_NAMES)
    await world.start()
    return behavior


async def test_happy_path_visits_all_waypoints_in_order():
    """No interrupts: all waypoints visited exactly once, in order."""
    world = _world()
    behavior = await _build_and_start(world)
    try:
        await behavior.run()
    finally:
        await world.stop()

    snap = world.snapshot()
    assert snap.waypoint_starts == WAYPOINT_NAMES
    assert snap.waypoint_completions == WAYPOINT_NAMES
    assert snap.camera_acquire_count == 1
    assert snap.camera_release_count == 1


async def test_resume_after_safety_trip_skips_completed_waypoints():
    """After a safety trip mid-patrol, resume at the interrupted waypoint.

    This is the key test that distinguishes Scenario 2b from Scenario 2.
    Trip the safety after waypoint A completes but during B. After
    recovery, the patrol should resume at B (not restart at A).
    """
    world = _world(traverse_time=0.05)
    behavior = await _build_and_start(world)
    try:
        task = asyncio.create_task(behavior.run())

        # Wait for waypoint A to start
        for _ in range(200):
            if world.waypoint_starts:
                break
            await asyncio.sleep(0.002)
        assert world.waypoint_starts == ["A"]

        # Wait for A to complete and B to start
        for _ in range(200):
            if len(world.waypoint_starts) >= 2:
                break
            await asyncio.sleep(0.002)
        assert "B" in world.waypoint_starts

        # Trip safety while B is running
        world.trip_safety()
        await asyncio.sleep(0.02)
        world.clear_safety()

        await asyncio.wait_for(task, timeout=3.0)
    finally:
        await world.stop()

    starts = world.waypoint_starts
    # A should appear exactly once — it completed before the trip,
    # so the checkpoint advanced past it.
    assert starts.count("A") == 1, (
        f"A should not restart; got starts={starts}"
    )
    # B should appear at least twice — interrupted then resumed.
    assert starts.count("B") >= 2, (
        f"B should re-run after trip; got starts={starts}"
    )
    # All four waypoints should eventually complete.
    assert all(w in world.waypoint_completions for w in WAYPOINT_NAMES), (
        f"all waypoints should complete; got completions={world.waypoint_completions}"
    )


async def test_bracket_holds_across_resume_restarts():
    """Camera acquire/release each happen exactly once, even with trips."""
    world = _world(traverse_time=0.05)
    behavior = await _build_and_start(world)
    try:
        task = asyncio.create_task(behavior.run())

        # Wait for patrol to start, trip once, clear
        for _ in range(200):
            if world.waypoint_starts:
                break
            await asyncio.sleep(0.002)

        world.trip_safety()
        await asyncio.sleep(0.03)
        world.clear_safety()

        await asyncio.wait_for(task, timeout=3.0)
    finally:
        await world.stop()

    snap = world.snapshot()
    assert snap.camera_acquire_count == 1
    assert snap.camera_release_count == 1
    assert snap.camera_state == "off"
