"""Gazebo-backed assertions for the multi-drone swarm SAR scenario.

Runs the same ``scenario_swarm`` composition exercised by
``test_scenario_swarm.py`` against the kinematic 3-drone Gazebo
world ``swarm_search.sdf``. Assertions are framework-structural
(bracket totality, M-of-N quorum completion, qualitative
immediate-cancel) with generous timeouts to absorb physics jitter.

Requires:
  - Gazebo Harmonic running ``swarm_search.sdf``
  - ros_gz_bridge forwarding ``/drone_{a,b,c}/cmd_vel`` and
    ``/model/drone_{a,b,c}/odometry``

Launch with::

    ros2 launch gazebo_demo/launch/swarm_demo.launch.py

Run tests::

    cd python
    .venv/bin/python -m pytest tests/gazebo/test_swarm_gazebo.py -m gazebo
"""

from __future__ import annotations

import asyncio

import pytest

from autonomy_programming.scenarios.scenario_swarm import (
    Beacon,
    BeaconNotFound,
    Waypoint,
    scenario_swarm,
)

pytestmark = pytest.mark.gazebo


# ---------------------------------------------------------------------------
# Geometry (matches FakeWorld test, scaled to swarm_search.sdf bounds)
# ---------------------------------------------------------------------------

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
    Waypoint("C1", -6.0, -2.0),
    Waypoint("C2", -2.0, -2.0),
    Waypoint("C3", 2.0, -2.0),
    Waypoint("C4", 6.0, -2.0),
]

DRONE_NAMES = ["x3_a", "x3_b", "x3_c"]
SECTORS = [SECTOR_A, SECTOR_B, SECTOR_C]


# ---------------------------------------------------------------------------
# Fixture
# ---------------------------------------------------------------------------


@pytest.fixture
async def swarm_node():
    """Create and start a GazeboSwarmNode; tear down after the test."""
    from autonomy_programming.ros2.gazebo_swarm_node import GazeboSwarmNode

    node = GazeboSwarmNode()
    await node.start()
    yield node
    await node.stop()


# ---------------------------------------------------------------------------
# 1. Happy path: M-of-N quorum success, bracket totality
# ---------------------------------------------------------------------------


async def test_happy_path_M_of_N_succeeds(swarm_node):
    """Beacon at (0, 0) -- all 3 drones can detect.

    First 2 to detect drive the success quorum (M=2); the 3rd is
    cancelled mid-search and lands cleanly. Bracket totality:
    every drone takes off and lands exactly once.
    """
    swarm_node.set_beacon_position(0.0, 0.0)
    behavior = scenario_swarm(
        swarm_node.nodes,
        SECTORS,
        succ_threshold=2,
        fail_threshold=2,
    )

    result = await asyncio.wait_for(behavior.run(), timeout=240.0)
    snap = swarm_node.snapshot()

    for name in DRONE_NAMES:
        d = snap.drones[name]
        assert d.takeoff_count == 1, f"{name}: takeoff_count={d.takeoff_count}"
        assert d.land_count == 1, f"{name}: land_count={d.land_count}"

    detectors = [n for n in DRONE_NAMES if snap.drones[n].scan_detections]
    assert len(detectors) == 2, (
        f"expected 2 detectors, got {detectors}"
    )

    assert result is None


# ---------------------------------------------------------------------------
# 2. Failure quorum: beacon out of every sector
# ---------------------------------------------------------------------------


async def test_failure_quorum_all_routes_exhaust(swarm_node):
    """Beacon at (15, 0) is unreachable -- failure quorum (K=2) hits.

    No drone detects; at least 2 exhaust their routes; the third
    is cancelled. ``BeaconNotFound`` propagates from ``quorum``;
    every drone lands.
    """
    swarm_node.set_beacon_position(15.0, 0.0)
    behavior = scenario_swarm(
        swarm_node.nodes,
        SECTORS,
        succ_threshold=2,
        fail_threshold=2,
    )

    with pytest.raises(BeaconNotFound):
        await asyncio.wait_for(behavior.run(), timeout=300.0)

    snap = swarm_node.snapshot()
    for name in DRONE_NAMES:
        d = snap.drones[name]
        assert d.takeoff_count == 1, f"{name}: takeoff_count={d.takeoff_count}"
        assert d.land_count == 1, f"{name}: land_count={d.land_count}"
        assert d.scan_detections == [], f"{name}: detected={d.scan_detections}"


# ---------------------------------------------------------------------------
# 3. External cancel propagates to all 3 brackets
# ---------------------------------------------------------------------------


async def test_external_cancel_lands_every_drone(swarm_node):
    """External cancellation mid-mission lands every drone.

    The quorum's external-cancellation drain propagates through each
    drone's bracket; every land_count is exactly 1.
    """
    swarm_node.set_beacon_position(0.0, 0.0)
    behavior = scenario_swarm(
        swarm_node.nodes,
        SECTORS,
        succ_threshold=2,
        fail_threshold=2,
    )

    task = asyncio.create_task(behavior.run())
    # Let takeoffs finish and first fly_to start.
    await asyncio.sleep(8.0)
    task.cancel()
    with pytest.raises(asyncio.CancelledError):
        await task

    snap = swarm_node.snapshot()
    for name in DRONE_NAMES:
        d = snap.drones[name]
        assert d.takeoff_count == 1, f"{name}: takeoff_count={d.takeoff_count}"
        assert d.land_count == 1, f"{name}: land_count={d.land_count}"
