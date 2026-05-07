"""Gazebo-backed assertions for the arm pick-and-place scenario.

These tests run scenario_arm.py against a real Gazebo simulation via
GazeboArmNode, checking framework invariants (bracket gripper release,
typed data flow, sequence progress) with generous timeouts.

Requires:
  - Gazebo Harmonic running arm_pick_place.sdf
  - ros_gz_bridge forwarding /model/arm/joint_trajectory and
    /arm/gripper/cmd

Launch with:
    ros2 launch gazebo_demo/launch/arm_demo.launch.py

Run tests:
    cd python && .venv/bin/python -m pytest tests/gazebo/test_arm_gazebo.py -m gazebo
"""

from __future__ import annotations

import asyncio

import pytest

from autonomy_programming.scenarios.fake_world_arm import DETECTED_OBJECT, GRASP_PLAN

pytestmark = pytest.mark.gazebo


@pytest.fixture
async def arm_node():
    """Create and start a GazeboArmNode, yield it, then stop."""
    from autonomy_programming.ros2.gazebo_arm_node import GazeboArmNode

    node = GazeboArmNode()
    await node.start()
    yield node
    await node.stop()


# ---------------------------------------------------------------------------
# 1. Happy path: bracket lifecycle + step progress
# ---------------------------------------------------------------------------


async def test_happy_path_bracket_and_progress(arm_node):
    """Full pick-and-place cycle.  Bracket closes and opens gripper."""
    from autonomy_programming.scenarios.scenario_arm import scenario_arm

    behavior = scenario_arm(arm_node, grasp_timeout=30.0)

    result = await asyncio.wait_for(behavior.run(), timeout=60.0)

    snap = arm_node.snapshot()
    assert snap.close_gripper_count == 1
    assert snap.open_gripper_count == 1
    assert snap.gripper_closed is False
    assert snap.detect_count == 1
    assert snap.compute_grasp_count == 1
    assert snap.move_starts == ["pre_grasp", "grasp_pose", "place_pose"]
    assert result is None


# ---------------------------------------------------------------------------
# 2. Bracket on external cancellation: gripper opens
# ---------------------------------------------------------------------------


async def test_bracket_open_on_cancellation(arm_node):
    """Cancel during transport; bracket still opens the gripper."""
    from autonomy_programming.scenarios.scenario_arm import scenario_arm

    behavior = scenario_arm(arm_node, grasp_timeout=30.0)

    task = asyncio.create_task(behavior.run())
    # Wait for the arm to reach the transport phase (past close_gripper).
    while arm_node.close_gripper_count == 0:
        await asyncio.sleep(0.2)
    # Give the transport move a moment to start, then cancel.
    await asyncio.sleep(1.0)
    task.cancel()
    with pytest.raises(asyncio.CancelledError):
        await task

    snap = arm_node.snapshot()
    assert snap.close_gripper_count == 1
    assert snap.open_gripper_count == 1  # bracket release fired
    assert snap.gripper_closed is False


# ---------------------------------------------------------------------------
# 3. Typed data flow
# ---------------------------------------------------------------------------


async def test_typed_data_flow(arm_node):
    """Verify compute_grasp received the detect result via bind."""
    from autonomy_programming.scenarios.scenario_arm import scenario_arm

    behavior = scenario_arm(arm_node, grasp_timeout=30.0)
    await asyncio.wait_for(behavior.run(), timeout=60.0)

    snap = arm_node.snapshot()
    assert snap.compute_grasp_input == DETECTED_OBJECT
    assert snap.move_starts == [
        GRASP_PLAN["approach"],
        GRASP_PLAN["grasp"],
        GRASP_PLAN["place"],
    ]
