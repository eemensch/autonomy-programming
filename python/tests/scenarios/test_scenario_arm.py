"""Property validation for the arm pick-and-place scenario.

Each test drives a ``FakeWorldArm`` through the ``scenario_arm``
composition and asserts one framework guarantee:

    happy path                : bracket open/close + step progress
    bracket on cancellation   : open_gripper runs even when cancelled
                                during transport
    typed data flow           : compute_grasp receives detect result,
                                move_to_pose receives planned poses
    timeout on grasp approach : a hanging grasp is caught and raises
                                GraspTimeout
    sequence progress         : each step executes exactly once
"""

from __future__ import annotations

import asyncio

import pytest

from autonomy_programming.scenarios.fake_world_arm import (
    DETECTED_OBJECT,
    GRASP_PLAN,
    FakeWorldArm,
)
from autonomy_programming.scenarios.scenario_arm import GraspTimeout, scenario_arm


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


def _world(
    *,
    move_time: float = 0.02,
    move_time_overrides: dict[str, float] | None = None,
) -> FakeWorldArm:
    return FakeWorldArm(
        move_time=move_time,
        move_time_overrides=move_time_overrides,
    )


async def _build_and_start(world: FakeWorldArm, **kwargs):
    behavior = scenario_arm(world.node, **kwargs)
    await world.start()
    return behavior


# ---------------------------------------------------------------------------
# 1. Happy path: bracket lifecycle + step progress
# ---------------------------------------------------------------------------


async def test_happy_path_bracket_and_progress():
    """Clean pick-and-place run.

    * ``bracket`` acquires (close_gripper) once and releases
      (open_gripper) once.
    * Each step (detect → compute → approach → grasp → transport)
      executes exactly once.
    * Gripper is open at the end.
    """
    world = _world()
    behavior = await _build_and_start(world)
    try:
        result = await behavior.run()
    finally:
        await world.stop()

    snap = world.snapshot()

    # Bracket lifecycle.
    assert snap.close_gripper_count == 1
    assert snap.open_gripper_count == 1
    assert snap.gripper_closed is False

    # Perception steps.
    assert snap.detect_count == 1
    assert snap.compute_grasp_count == 1

    # Movement sequence: approach → grasp → place.
    assert snap.move_starts == ["pre_grasp", "grasp_pose", "place_pose"]

    # void(open_gripper) → None propagates through bracket.
    assert result is None


# ---------------------------------------------------------------------------
# 2. Bracket on external cancellation: open_gripper always runs
# ---------------------------------------------------------------------------


async def test_bracket_open_on_cancellation():
    """When the scenario is cancelled during transport, bracket still
    opens the gripper.

    Only the transport move (``"place_pose"``) is slow; the earlier
    steps complete quickly so we reach the bracket interior before
    cancelling.
    """
    world = _world(move_time_overrides={"place_pose": 5.0})
    behavior = await _build_and_start(world)

    task = asyncio.create_task(behavior.run())
    # Wait for the fast steps (detect, compute, approach, grasp,
    # close_gripper) to complete and enter the slow transport move.
    await asyncio.sleep(0.15)
    task.cancel()
    with pytest.raises(asyncio.CancelledError):
        await task

    await world.stop()
    snap = world.snapshot()

    assert snap.close_gripper_count == 1
    assert snap.open_gripper_count == 1  # bracket fired open despite cancel
    assert snap.gripper_closed is False


# ---------------------------------------------------------------------------
# 3. Typed data flow: detect → compute → move uses bind results
# ---------------------------------------------------------------------------


async def test_typed_data_flow():
    """compute_grasp_pose receives the detect_object result (not a
    hardcoded value), and move_to_pose receives the pose names from
    the plan (not hardcoded strings).

    This is the bind data-flow guarantee: values flow through typed
    bindings, not a blackboard.
    """
    world = _world()
    behavior = await _build_and_start(world)
    try:
        await behavior.run()
    finally:
        await world.stop()

    snap = world.snapshot()

    # compute_grasp received the exact dict that detect_object returned.
    assert snap.compute_grasp_input == DETECTED_OBJECT

    # move_to_pose received the exact pose names from the plan.
    assert snap.move_starts == [
        GRASP_PLAN["approach"],
        GRASP_PLAN["grasp"],
        GRASP_PLAN["place"],
    ]


# ---------------------------------------------------------------------------
# 4. Timeout on grasp approach: GraspTimeout raised
# ---------------------------------------------------------------------------


async def test_grasp_timeout():
    """If the grasp approach exceeds its timeout, GraspTimeout is
    raised instead of hanging.
    """
    world = _world(move_time_overrides={"grasp_pose": 10.0})  # grasp takes 10s
    # But timeout is 0.5s.
    behavior = await _build_and_start(world, grasp_timeout=0.5)

    with pytest.raises(GraspTimeout):
        await asyncio.wait_for(behavior.run(), timeout=5.0)

    await world.stop()
    snap = world.snapshot()

    # Detect and compute ran.
    assert snap.detect_count == 1
    assert snap.compute_grasp_count == 1

    # Pre-grasp succeeded; grasp started but timed out.
    assert "pre_grasp" in snap.move_starts
    assert "grasp_pose" in snap.move_starts

    # Gripper was never closed (timeout happened before bracket).
    assert snap.close_gripper_count == 0
    assert snap.open_gripper_count == 0


# ---------------------------------------------------------------------------
# 5. Sequence progress: no step runs more than once
# ---------------------------------------------------------------------------


async def test_sequence_progress():
    """Each step in the pick-and-place pipeline executes exactly once.

    This is the progress guarantee from ``bind``: the left argument
    runs once, and its result is passed to the right.
    """
    world = _world()
    behavior = await _build_and_start(world)
    try:
        await behavior.run()
    finally:
        await world.stop()

    snap = world.snapshot()

    assert snap.detect_count == 1
    assert snap.compute_grasp_count == 1
    assert snap.close_gripper_count == 1
    assert snap.open_gripper_count == 1
    # Each move runs exactly once.
    assert len(snap.move_starts) == 3
    assert len(set(snap.move_starts)) == 3  # all distinct
