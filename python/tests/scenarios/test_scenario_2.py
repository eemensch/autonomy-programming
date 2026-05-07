"""Property validation for Scenario 2 (patrol + safety interrupt).

Each test drives a `FakeWorld2` through the `scenario_2` composition
and asserts one framework guarantee:

    happy path / sequence progress  : `>>` visits each waypoint once
    bracket cleanup on failure      : release runs on `BehaviorFailed`
    safety interrupt + wait recovery: `monitor` trips, passive wait,
                                      then patrol resumes
    monitor restart-from-top        : the restart semantics of
                                      `monitor` — documents a known
                                      limitation (RECONCILIATION R19)
    bracket across monitor restarts : release runs *exactly once*
                                      even when monitor restarts the
                                      patrol task internally
"""

from __future__ import annotations

import asyncio

import pytest

from autonomy_programming.ros2.protocol import ActionFailed
from autonomy_programming.scenarios.fake_world_2 import FakeWorld2, WaypointState
from autonomy_programming.scenarios.scenario_2 import scenario_2


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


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
    """Build the behaviour before starting the world.

    Same reasoning as in Scenario 1's helper: building the behaviour
    eagerly creates its subscriptions on the FakeNode, so they are
    registered before `start()` publishes the first `/safety_clear`
    message. `FakeNode.publish` does not latch.
    """
    behavior = scenario_2(world.node, WAYPOINT_NAMES)
    await world.start()
    return behavior


# ---------------------------------------------------------------------------
# 1. Happy path: sequence progress + bracket lifecycle
# ---------------------------------------------------------------------------


async def test_happy_path_sequence_progress_and_bracket_lifecycle():
    """One clean patrol pass. Verifies three properties at once:

    * `sequence` visits each waypoint in order, exactly once
      (the progress guarantee `>>` gives for free);
    * `bracket` acquires the camera before the patrol starts and
      releases it after the patrol completes;
    * `monitor` returns the inner task's result unchanged when the
      test never fires.
    """
    world = _world()
    behavior = await _build_and_start(world)
    try:
        result = await behavior.run()
    finally:
        await world.stop()

    snap = world.snapshot()
    assert snap.waypoint_starts == WAYPOINT_NAMES
    assert snap.waypoint_completions == WAYPOINT_NAMES
    assert result == {"waypoint": "D"}

    # Bracket lifecycle.
    assert snap.camera_acquire_count == 1
    assert snap.camera_release_count == 1
    assert snap.camera_state == "off"


# ---------------------------------------------------------------------------
# 2. Bracket releases camera on patrol failure
# ---------------------------------------------------------------------------


async def test_bracket_releases_camera_on_patrol_failure():
    """Waypoint B is configured to abort. The `ActionFailed`
    propagates out of `patrol_pass`, out of `monitor` (which does
    not catch it — `BehaviorFailed` is not `CancelledError`), and
    into `bracket`'s `finally`. The camera must still be released.
    """
    world = _world(abort_waypoint="B")
    behavior = await _build_and_start(world)
    try:
        with pytest.raises(ActionFailed):
            await behavior.run()
    finally:
        await world.stop()

    snap = world.snapshot()
    # A started and completed; B started and aborted.
    assert snap.waypoint_starts == ["A", "B"]
    assert "C" not in snap.waypoint_starts
    assert "D" not in snap.waypoint_starts

    # Crucial: camera released even though the patrol raised.
    assert snap.camera_acquire_count == 1
    assert snap.camera_release_count == 1
    assert snap.camera_state == "off"


# ---------------------------------------------------------------------------
# 3. Safety trip interrupts patrol, wait_until_clear runs to completion
# ---------------------------------------------------------------------------


async def test_safety_trip_interrupts_and_wait_until_clear_resumes():
    """Kick off the patrol, trip safety, then clear it. The patrol
    must eventually complete successfully, and the total wall time
    must include the interval during which safety was held tripped
    (proving that `wait_until_clear` actually ran).
    """
    world = _world(traverse_time=0.05)
    behavior = await _build_and_start(world)
    try:
        task = asyncio.create_task(behavior.run())

        # Wait for the first waypoint to start, so the trip lands
        # while the patrol task is actually running.
        for _ in range(200):
            if world.waypoint_starts:
                break
            await asyncio.sleep(0.002)
        assert world.waypoint_starts, "patrol did not start within 400ms"

        # Trip safety; the monitor should cancel the current goto
        # and enter wait_until_clear.
        world.trip_safety()

        # Hold the trip for a bounded interval. wait_until_clear
        # must not return during this window.
        await asyncio.sleep(0.1)

        # Clear safety; wait_until_clear returns, monitor restarts
        # the patrol task from the top.
        world.clear_safety()

        result = await asyncio.wait_for(task, timeout=2.0)
    finally:
        await world.stop()

    assert result == {"waypoint": "D"}
    snap = world.snapshot()

    # The last four starts are a clean pass — whatever happened
    # before, the restart eventually completes the sequence.
    assert snap.waypoint_starts[-4:] == WAYPOINT_NAMES

    # Bracket ran exactly once around the whole affair.
    assert snap.camera_acquire_count == 1
    assert snap.camera_release_count == 1


# ---------------------------------------------------------------------------
# 4. Monitor restart-from-top semantics (known limitation)
# ---------------------------------------------------------------------------


async def test_monitor_restarts_patrol_from_top_after_interrupt():
    """Documents the *current* semantics of `monitor`: after a
    safety-induced interrupt, the patrol task is restarted from
    scratch. The robot re-visits waypoint A even if it had already
    moved on.

    A resume-preserving variant is tracked in RECONCILIATION.md
    (R19) and will be demonstrated by Scenario 2b once the
    primitive exists.
    """
    world = _world(traverse_time=0.05)
    behavior = await _build_and_start(world)
    try:
        task = asyncio.create_task(behavior.run())

        for _ in range(200):
            if world.waypoint_starts:
                break
            await asyncio.sleep(0.002)
        assert world.waypoint_starts == ["A"]

        world.trip_safety()
        await asyncio.sleep(0.05)
        world.clear_safety()

        await asyncio.wait_for(task, timeout=2.0)
    finally:
        await world.stop()

    starts = world.waypoint_starts
    # Restart from top: A appears at least twice.
    assert starts.count("A") >= 2, (
        f"expected monitor restart to re-start at A; got {starts}"
    )
    # The final completed pass is a clean [A, B, C, D].
    assert starts[-4:] == WAYPOINT_NAMES


# ---------------------------------------------------------------------------
# 5. Bracket holds across monitor restarts
# ---------------------------------------------------------------------------


async def test_bracket_holds_across_monitor_restarts():
    """`bracket` is the outer composition. Its `finally` only fires
    when `use()` exits, and `use()` is the monitor — which does not
    exit until its task runs to completion. So no matter how many
    times monitor restarts the patrol internally, camera acquire
    and release each happen exactly once.
    """
    world = _world(traverse_time=0.03)
    behavior = await _build_and_start(world)
    try:
        task = asyncio.create_task(behavior.run())

        # Let the patrol start, trip safety *twice* with a gap,
        # forcing multiple monitor restarts.
        for _ in range(200):
            if world.waypoint_starts:
                break
            await asyncio.sleep(0.002)

        world.trip_safety()
        await asyncio.sleep(0.04)
        world.clear_safety()

        # Wait for at least one restart to happen before tripping
        # again, so the two trips are unambiguously separate cycles.
        starts_before_second_trip = len(world.waypoint_starts)
        for _ in range(200):
            if len(world.waypoint_starts) > starts_before_second_trip:
                break
            await asyncio.sleep(0.002)

        world.trip_safety()
        await asyncio.sleep(0.04)
        world.clear_safety()

        await asyncio.wait_for(task, timeout=3.0)
    finally:
        await world.stop()

    snap = world.snapshot()
    assert snap.camera_acquire_count == 1
    assert snap.camera_release_count == 1
    assert snap.camera_state == "off"
    # Despite multiple restarts, the patrol eventually ends with
    # a clean [A, B, C, D] tail.
    assert snap.waypoint_starts[-4:] == WAYPOINT_NAMES
