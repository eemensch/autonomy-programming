"""Empirical tests of the py_trees implementation of Scenario 2.

These tests are measurements, not pass/fail conformance checks.
Scenario 2 exercises bracket, monitor, and a sequence over
waypoints — none of which py_trees provides as a built-in. The
paper's py_trees (b) construction in `scenario_2.py` synthesises
the two missing primitives as custom composites totalling
roughly 180 lines of code.

Each test records concrete counters and asserts the *direction*
we expect for a disciplined construction. A failure here would
be a paper-relevant finding: either the custom composites are
not actually equivalent to the framework primitives, or an
adjacent idiomatic alternative we thought was correct is not.

Tests:

1. `test_happy_path` — clean patrol, no safety trip. Expected:
   camera acquired 1x, released 1x, all four waypoints started.
2. `test_bracket_releases_on_patrol_failure` — waypoint B
   aborts. Expected: camera still released despite the patrol
   raising. This is the bracket's finally-guarantee, which is
   *not* structurally provided by py_trees — we get it only
   because `BracketComposite`'s state machine runs RELEASE on
   both success and failure of the body.
3. `test_safety_trip_interrupts_and_resumes` — patrol starts,
   safety trips, wait, safety clears, patrol restarts. Expected:
   camera acquired/released exactly once; final four waypoint
   starts are a clean pass.
4. `test_bracket_holds_across_monitor_restarts` — two safety
   trips in succession. Expected: acquire/release counts still
   exactly one each, even with multiple internal restarts.
"""

from __future__ import annotations

import asyncio

import pytest

from autonomy_programming.comparisons.py_trees_impl.async_bridge import drive_async
from autonomy_programming.comparisons.py_trees_impl.scenario_2 import build_tree
from autonomy_programming.scenarios.fake_world_2 import FakeWorld2, WaypointState


WAYPOINT_NAMES = ["A", "B", "C", "D"]


def _world(
    *,
    traverse_time: float = 0.02,
    abort_waypoint: str | None = None,
    safety_clear: bool = True,
) -> FakeWorld2:
    waypoints = [
        WaypointState(
            name=n,
            traverse_time=traverse_time,
            will_abort=(n == abort_waypoint),
        )
        for n in WAYPOINT_NAMES
    ]
    return FakeWorld2(waypoints=waypoints, safety_clear=safety_clear)


async def _build_and_start(world: FakeWorld2):
    root = build_tree(world.node, WAYPOINT_NAMES)
    await world.start()
    return root


# ---------------------------------------------------------------------------
# 1. Happy path
# ---------------------------------------------------------------------------


async def test_py_trees_s2_happy_path():
    world = _world()
    root = await _build_and_start(world)
    try:
        status = await drive_async(root, max_duration=5.0)
    finally:
        await world.stop()

    snap = world.snapshot()
    print(
        f"\n[s2/happy] status={status.name} "
        f"starts={snap.waypoint_starts} "
        f"acquire={snap.camera_acquire_count} "
        f"release={snap.camera_release_count}"
    )

    assert status.name == "SUCCESS", f"expected SUCCESS, got {status.name}"
    assert snap.waypoint_starts == WAYPOINT_NAMES
    assert snap.camera_acquire_count == 1
    assert snap.camera_release_count == 1
    assert snap.camera_state == "off"


# ---------------------------------------------------------------------------
# 2. Bracket releases on patrol failure
# ---------------------------------------------------------------------------


async def test_py_trees_s2_bracket_releases_on_patrol_failure():
    world = _world(abort_waypoint="B")
    root = await _build_and_start(world)
    try:
        status = await drive_async(root, max_duration=5.0)
    finally:
        await world.stop()

    snap = world.snapshot()
    print(
        f"\n[s2/failure] status={status.name} "
        f"starts={snap.waypoint_starts} "
        f"acquire={snap.camera_acquire_count} "
        f"release={snap.camera_release_count}"
    )

    # Patrol ran A then aborted at B.
    assert snap.waypoint_starts[:2] == ["A", "B"]
    assert "C" not in snap.waypoint_starts
    assert "D" not in snap.waypoint_starts

    # The bracket's release must have run despite the body failing.
    assert snap.camera_acquire_count == 1, (
        "acquire should have run once before the patrol started"
    )
    assert snap.camera_release_count == 1, (
        "BracketComposite state machine should run RELEASE on body FAILURE; "
        f"observed release_count={snap.camera_release_count}"
    )
    assert snap.camera_state == "off"


# ---------------------------------------------------------------------------
# 3. Safety trip interrupts and wait_until_clear resumes
# ---------------------------------------------------------------------------


async def test_py_trees_s2_safety_trip_interrupts_and_resumes():
    world = _world(traverse_time=0.08)
    root = await _build_and_start(world)
    run_task: asyncio.Task
    try:
        run_task = asyncio.create_task(drive_async(root, max_duration=5.0))

        # Wait for the first waypoint to start.
        for _ in range(200):
            if world.waypoint_starts:
                break
            await asyncio.sleep(0.002)
        assert world.waypoint_starts, "patrol did not start"

        # Trip safety.
        world.trip_safety()
        await asyncio.sleep(0.15)
        world.clear_safety()

        status = await asyncio.wait_for(run_task, timeout=5.0)
    finally:
        await world.stop()

    snap = world.snapshot()
    print(
        f"\n[s2/interrupt] status={status.name} "
        f"starts={snap.waypoint_starts} "
        f"acquire={snap.camera_acquire_count} "
        f"release={snap.camera_release_count}"
    )

    assert status.name == "SUCCESS"
    # A restart-from-top should leave the final four starts as a clean pass.
    assert snap.waypoint_starts[-4:] == WAYPOINT_NAMES
    # Bracket ran exactly once.
    assert snap.camera_acquire_count == 1
    assert snap.camera_release_count == 1


# ---------------------------------------------------------------------------
# 4. Bracket holds across monitor restarts
# ---------------------------------------------------------------------------


async def test_py_trees_s2_bracket_holds_across_monitor_restarts():
    world = _world(traverse_time=0.06)
    root = await _build_and_start(world)
    try:
        run_task = asyncio.create_task(drive_async(root, max_duration=8.0))

        for _ in range(200):
            if world.waypoint_starts:
                break
            await asyncio.sleep(0.002)

        # First trip.
        world.trip_safety()
        await asyncio.sleep(0.08)
        world.clear_safety()

        # Wait for at least one additional start to fire (so the
        # second trip is unambiguously in the second cycle).
        before_second = len(world.waypoint_starts)
        for _ in range(200):
            if len(world.waypoint_starts) > before_second:
                break
            await asyncio.sleep(0.002)

        # Second trip.
        world.trip_safety()
        await asyncio.sleep(0.08)
        world.clear_safety()

        status = await asyncio.wait_for(run_task, timeout=8.0)
    finally:
        await world.stop()

    snap = world.snapshot()
    print(
        f"\n[s2/two_trips] status={status.name} "
        f"starts={snap.waypoint_starts} "
        f"acquire={snap.camera_acquire_count} "
        f"release={snap.camera_release_count}"
    )

    assert status.name == "SUCCESS"
    assert snap.waypoint_starts[-4:] == WAYPOINT_NAMES
    assert snap.camera_acquire_count == 1, (
        f"acquire should run exactly once; got {snap.camera_acquire_count}"
    )
    assert snap.camera_release_count == 1, (
        f"release should run exactly once; got {snap.camera_release_count}"
    )
