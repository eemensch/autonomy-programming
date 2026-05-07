"""Empirical tests of the py_trees implementation of Scenario 3.

Paired with `tests/scenarios/test_scenario_3.py` on the
framework side. The four measurements check that the
idiomatic blackboard-based py_trees implementation:

  1. runs end-to-end on the happy path and picks the right
     target;
  2. selects the nearest *graspable* object, skipping a
     closer but ungraspable one;
  3. fails cleanly when perception returns nothing;
  4. fails cleanly when perception returns only ungraspable
     objects.

These are pass/fail conformance checks, not paper-relevant
measurements per se. The paper-relevant output of Scenario 3
comes from the IFC helper that reports distinct-key counts
and Henry-Kafura sums; these tests exist to prove the tree
actually works under the four conditions the framework-side
tests cover, so the Phase 4.3 comparison is fair.
"""

from __future__ import annotations

import pytest

from autonomy_programming.comparisons.py_trees_impl.scenario_3 import build_tree
from autonomy_programming.comparisons.py_trees_impl.async_bridge import drive_async
from autonomy_programming.scenarios.fake_world_3 import (
    DetectedObject,
    FakeWorld3,
    Pose,
)


def _obj(
    object_id: str,
    *,
    x: float = 0.0,
    y: float = 0.0,
    graspable: bool = True,
    distance: float = 1.0,
) -> DetectedObject:
    return DetectedObject(
        id=object_id,
        pose=Pose(x=x, y=y),
        graspable=graspable,
        distance=distance,
    )


async def _build_and_drive(world: FakeWorld3, *, destination: str = "bin_A"):
    root = build_tree(world.node, destination=destination)
    await world.start()
    try:
        status = await drive_async(root, max_duration=3.0)
    finally:
        await world.stop()
    return status


# ---------------------------------------------------------------------------
# 1. Happy path
# ---------------------------------------------------------------------------


async def test_py_trees_s3_happy_path():
    world = FakeWorld3(objects=[_obj("widget_1", x=2.0, y=0.5, distance=2.1)])
    status = await _build_and_drive(world, destination="bin_A")

    print(f"\n[s3/happy] status={status.name}")

    assert status.name == "SUCCESS"
    snap = world.snapshot()
    assert snap.navigated_to == [Pose(x=2.0, y=0.5)]
    assert snap.grasped_ids == ["widget_1"]
    assert snap.placed == [("widget_1", "bin_A")]
    assert snap.reports == [("widget_1", True)]


# ---------------------------------------------------------------------------
# 2. Nearest-graspable selection
# ---------------------------------------------------------------------------


async def test_py_trees_s3_selects_nearest_graspable():
    world = FakeWorld3(
        objects=[
            _obj("sculpture", x=0.5, y=0.0, graspable=False, distance=0.5),
            _obj("mug", x=1.5, y=0.2, graspable=True, distance=1.6),
            _obj("book", x=3.0, y=0.8, graspable=True, distance=3.1),
        ]
    )
    status = await _build_and_drive(world)

    print(f"\n[s3/select] status={status.name}")

    assert status.name == "SUCCESS"
    snap = world.snapshot()
    assert snap.grasped_ids == ["mug"]
    assert snap.navigated_to == [Pose(x=1.5, y=0.2)]
    assert snap.placed == [("mug", "bin_A")]
    assert snap.reports == [("mug", True)]


# ---------------------------------------------------------------------------
# 3. Empty perception
# ---------------------------------------------------------------------------


async def test_py_trees_s3_empty_perception_fails():
    world = FakeWorld3(objects=[])
    status = await _build_and_drive(world)

    print(f"\n[s3/empty] status={status.name}")

    # py_trees cannot distinguish "no objects" from "no graspable";
    # both surface as FAILURE on SelectNearestGraspable. The
    # distinction exists in the framework-side error types but not
    # in the py_trees return channel — another data point for the
    # paper's Success/Failure-vs-exception discussion.
    assert status.name == "FAILURE"
    snap = world.snapshot()
    assert snap.navigated_to == []
    assert snap.grasped_ids == []
    assert snap.placed == []
    assert snap.reports == []


# ---------------------------------------------------------------------------
# 4. All ungraspable
# ---------------------------------------------------------------------------


async def test_py_trees_s3_all_ungraspable_fails():
    world = FakeWorld3(
        objects=[
            _obj("sculpture", graspable=False, distance=0.5),
            _obj("painting", graspable=False, distance=1.0),
        ]
    )
    status = await _build_and_drive(world)

    print(f"\n[s3/ungraspable] status={status.name}")

    assert status.name == "FAILURE"
    snap = world.snapshot()
    assert snap.navigated_to == []
    assert snap.grasped_ids == []
    assert snap.placed == []
    assert snap.reports == []
