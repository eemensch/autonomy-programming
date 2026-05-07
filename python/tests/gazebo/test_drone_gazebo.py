"""Gazebo-backed assertions for the drone inspection scenario.

These tests run the same scenario (scenario_drone.py) against a real
Gazebo simulation via GazeboDroneNode, checking framework invariants
(bracket, one-sidedness, checkpoint preservation) with generous
timeouts to absorb physics timing variability.

Requires:
  - Gazebo Harmonic running drone_inspection.sdf
  - ros_gz_bridge forwarding /X3/gazebo/command/twist and
    /model/x3/odometry

Launch with:
    ros2 launch gazebo_demo/launch/drone_demo.launch.py

Run tests:
    cd python && .venv/bin/python -m pytest tests/gazebo/test_drone_gazebo.py -m gazebo
"""

from __future__ import annotations

import asyncio

import pytest

pytestmark = pytest.mark.gazebo

WAYPOINTS = ["W1", "W2", "W3", "W4"]


@pytest.fixture
async def drone_node():
    """Create and start a GazeboDroneNode, yield it, then stop."""
    from autonomy_programming.ros2.gazebo_drone_node import GazeboDroneNode

    node = GazeboDroneNode()
    await node.start()
    yield node
    await node.stop()


# ---------------------------------------------------------------------------
# 1. Happy path: bracket lifecycle + waypoint progress
# ---------------------------------------------------------------------------


async def test_happy_path_bracket_and_progress(drone_node):
    """Fly the full inspection route and verify bracket/progress."""
    from autonomy_programming.scenarios.scenario_drone import scenario_drone

    behavior = scenario_drone(
        drone_node,
        WAYPOINTS,
        inspect_duration=1.0,
        inspect_timeout=10.0,
    )

    result = await asyncio.wait_for(behavior.run(), timeout=120.0)

    snap = drone_node.snapshot()
    assert snap.takeoff_count == 1
    assert snap.land_count == 1
    assert snap.fly_to_starts == WAYPOINTS
    assert snap.inspect_starts == WAYPOINTS
    assert result is None

    # Drone should be near the ground after landing.
    _, _, z = drone_node.position
    assert z < 0.5


# ---------------------------------------------------------------------------
# 2. Bracket on external cancellation: land always runs
# ---------------------------------------------------------------------------


async def test_bracket_land_on_cancellation(drone_node):
    """Cancel mid-flight and verify bracket still lands."""
    from autonomy_programming.scenarios.scenario_drone import scenario_drone

    behavior = scenario_drone(
        drone_node,
        WAYPOINTS,
        inspect_duration=1.0,
        inspect_timeout=10.0,
    )

    task = asyncio.create_task(behavior.run())
    # Let the drone take off and start flying to first waypoint.
    await asyncio.sleep(5.0)
    task.cancel()
    with pytest.raises(asyncio.CancelledError):
        await task

    snap = drone_node.snapshot()
    assert snap.takeoff_count == 1
    assert snap.land_count == 1  # bracket fired land despite cancel


# ---------------------------------------------------------------------------
# 3. Geofence trip: hover, clear, resume
# ---------------------------------------------------------------------------


async def test_geofence_trip_resumes(drone_node):
    """Trip geofence during flight, clear it, verify patrol resumes."""
    from autonomy_programming.scenarios.scenario_drone import scenario_drone

    behavior = scenario_drone(
        drone_node,
        WAYPOINTS,
        inspect_duration=1.0,
        inspect_timeout=10.0,
    )

    async def _inject_geofence():
        # Wait for the first fly_to to start.
        while not drone_node.fly_to_starts:
            await asyncio.sleep(0.1)
        await asyncio.sleep(1.0)
        drone_node.violate_geofence()
        await asyncio.sleep(3.0)
        drone_node.clear_geofence()

    task = asyncio.create_task(behavior.run())
    inject = asyncio.create_task(_inject_geofence())

    result = await asyncio.wait_for(task, timeout=180.0)
    await inject

    snap = drone_node.snapshot()
    assert snap.takeoff_count == 1
    assert snap.land_count == 1
    assert snap.fly_to_during_recovery == 0
    # All waypoints visited after resume.
    assert snap.fly_to_starts[-4:] == WAYPOINTS
    assert result is None
