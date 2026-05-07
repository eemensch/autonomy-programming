"""Empirical comparison of the py_trees arm pick-and-place baseline.

These tests are measurements, not pass/fail conformance checks:
they record the observable behaviour of an idiomatic py_trees
``Sequence`` encoding of a pick-and-place pipeline and compare it
against the framework-side ``scenario_arm`` under identical
conditions.

The headline measurement — ``test_bracket_totality_fails_under_cancel``
— is the empirical evidence for the paper's bracket-totality
claim. The idiomatic py_trees tree cannot guarantee that the
gripper opens if the sequence is halted mid-transport; the
framework can. The test asserts the *negative* outcome on the
py_trees side (gripper still closed) and pairs it with the
positive outcome for the framework (gripper opened) in the
companion scenario test-suite
(``tests/scenarios/test_scenario_arm.py::test_bracket_open_on_cancellation``).

Tests:

1. ``test_happy_path`` — uninterrupted run. Each leaf ticks once;
   gripper opens at the end. Matches the framework version's
   behaviour on the same trace.
2. ``test_bracket_totality_fails_under_cancel`` — external halt
   while ``transport`` is RUNNING. Expected on py_trees:
   ``open_gripper_count == 0``, ``gripper_closed is True``. This
   is the empirical gap the framework closes.
3. ``test_typed_data_flow_via_blackboard`` — confirms the
   idiomatic blackboard path (the only way py_trees ferries data
   between siblings) does route the detected object into
   ``compute_grasp`` and the plan into ``move_to_pose``. This
   reproduces the framework's typed-bind effect at the cost of
   explicit key declarations.
"""

from __future__ import annotations

import asyncio

import pytest
import py_trees

from autonomy_programming.comparisons.py_trees_impl.arm_scenario import (
    build_tree,
    halt_tree,
)
from autonomy_programming.comparisons.py_trees_impl.async_bridge import drive_async
from autonomy_programming.scenarios.fake_world_arm import (
    DETECTED_OBJECT,
    GRASP_PLAN,
    FakeWorldArm,
)


def _world(
    *,
    move_time: float = 0.02,
    move_time_overrides: dict[str, float] | None = None,
) -> FakeWorldArm:
    return FakeWorldArm(
        move_time=move_time,
        move_time_overrides=move_time_overrides,
    )


@pytest.fixture(autouse=True)
def _clear_blackboard():
    """py_trees' blackboard is process-global — reset between tests."""
    py_trees.blackboard.Blackboard.clear()
    yield
    py_trees.blackboard.Blackboard.clear()


# ---------------------------------------------------------------------------
# 1. Happy path
# ---------------------------------------------------------------------------


async def test_happy_path():
    world = _world()
    root = build_tree(world.node)
    await world.start()
    try:
        status = await drive_async(root, max_duration=5.0)
    finally:
        await world.stop()

    assert status == py_trees.common.Status.SUCCESS

    snap = world.snapshot()
    assert snap.detect_count == 1
    assert snap.compute_grasp_count == 1
    assert snap.close_gripper_count == 1
    assert snap.open_gripper_count == 1
    assert snap.gripper_closed is False
    assert snap.move_starts == ["pre_grasp", "grasp_pose", "place_pose"]


# ---------------------------------------------------------------------------
# 2. Bracket totality: fails under external cancel
# ---------------------------------------------------------------------------


async def test_bracket_totality_fails_under_cancel():
    """External halt mid-transport leaves the gripper closed.

    Idiomatic py_trees pairs close/open as sibling leaves of a
    ``Sequence``. There is no structural tie between the two:
    ``Sequence`` halts stop ticking the children, and siblings
    that have not yet been reached (``open_gripper`` here) are
    not initialised or updated. The result is that the gripper
    stays closed — the object remains clamped.

    The framework-side counterpart
    (``test_scenario_arm.test_bracket_open_on_cancellation``)
    runs the *same* pick-and-place against the *same* fake world
    and the framework version opens the gripper.
    """
    # Make only the transport slow so we can cancel during it.
    world = _world(move_time_overrides={"place_pose": 5.0})
    root = build_tree(world.node)
    await world.start()

    drive_task = asyncio.create_task(drive_async(root, max_duration=10.0))

    # Poll until close_gripper has fired and transport (place_pose)
    # has started — then we know we are inside the window the
    # framework's bracket would cover.
    async def _wait_for_transport(deadline: float = 5.0) -> None:
        t0 = asyncio.get_event_loop().time()
        while asyncio.get_event_loop().time() - t0 < deadline:
            snap = world.snapshot()
            if snap.close_gripper_count == 1 and "place_pose" in snap.move_starts:
                return
            await asyncio.sleep(0.01)
        raise AssertionError("transport never started")

    await _wait_for_transport()

    # External halt — what a supervisor would do to cancel the mission.
    halt_tree(root)
    drive_task.cancel()
    with pytest.raises((asyncio.CancelledError, asyncio.TimeoutError)):
        await drive_task

    # Give any scheduled background cancels a chance to run so that
    # the `move_to_pose(place_pose)` in-flight goal is aborted. This
    # is orthogonal to the gripper question — we are asking about
    # the *open_gripper* leaf, which should have run and did not.
    await asyncio.sleep(0.1)
    await world.stop()

    snap = world.snapshot()

    # The gripper was closed before cancellation.
    assert snap.close_gripper_count == 1
    # And was never reopened — the bracket-totality violation.
    assert snap.open_gripper_count == 0
    assert snap.gripper_closed is True


# ---------------------------------------------------------------------------
# 3. Typed data flow via blackboard
# ---------------------------------------------------------------------------


async def test_typed_data_flow_via_blackboard():
    """Data flows detect → compute_grasp → move via the blackboard.

    py_trees has no typed bind. Reproducing the framework's
    data-flow guarantee requires declaring blackboard keys on
    each leaf that reads or writes them. This test confirms the
    pathway *works* on the happy path; it does not and cannot
    confirm that every sibling on every variant correctly declares
    its keys (that is a static check py_trees does not provide).
    """
    world = _world()
    root = build_tree(world.node)
    await world.start()
    try:
        await drive_async(root, max_duration=5.0)
    finally:
        await world.stop()

    snap = world.snapshot()
    assert snap.compute_grasp_input == DETECTED_OBJECT
    assert snap.move_starts == [
        GRASP_PLAN["approach"],
        GRASP_PLAN["grasp"],
        GRASP_PLAN["place"],
    ]
