"""Property validation for Scenario 3 (inspect-and-grasp).

Scenarios 1 and 2 exercise the framework's reactive story.
Scenario 3 exercises its *data* story: four typed values flow
through five consumers in a `bind` chain, with no reactive
machinery. The tests here check that:

  1. the pipeline runs end-to-end and the expected object is
     moved (happy path);
  2. the target selection picks the *nearest graspable* object,
     skipping nearer-but-ungraspable ones;
  3. missing-perception and no-graspable-object error paths
     raise the right `BehaviorFailed` subclasses;
  4. the destination — a constant bound at scenario build time,
     not read from the world — arrives at `place_at` unchanged.

Data integrity is the headline, not reactive control.
"""

from __future__ import annotations

import pytest

from autonomy_programming.scenarios.fake_world_3 import (
    DetectedObject,
    FakeWorld3,
    Pose,
)
from autonomy_programming.scenarios.scenario_3 import (
    NoGraspableObject,
    NoObjectsDetected,
    scenario_3,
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


async def _run(world: FakeWorld3, *, destination: str = "bin_A"):
    behaviour = scenario_3(world.node, destination=destination)
    await world.start()
    try:
        return await behaviour.run()
    finally:
        await world.stop()


# ---------------------------------------------------------------------------
# 1. Happy path
# ---------------------------------------------------------------------------


async def test_happy_path_single_graspable_object():
    world = FakeWorld3(objects=[_obj("widget_1", x=2.0, y=0.5, distance=2.1)])
    await _run(world, destination="bin_A")

    snap = world.snapshot()
    assert [o.id for o in snap.detected] == ["widget_1"]
    assert snap.navigated_to == [Pose(x=2.0, y=0.5)]
    assert snap.grasped_ids == ["widget_1"]
    assert snap.placed == [("widget_1", "bin_A")]
    assert snap.reports == [("widget_1", True)]


# ---------------------------------------------------------------------------
# 2. Nearest-graspable selection
# ---------------------------------------------------------------------------


async def test_selects_nearest_graspable_skipping_closer_ungraspable():
    """The target selection must pick the nearest *graspable* object,
    not the nearest overall. A closer ungraspable object (e.g. a
    fragile sculpture the robot cannot hold) must be ignored.
    """
    world = FakeWorld3(
        objects=[
            _obj("sculpture", x=0.5, y=0.0, graspable=False, distance=0.5),
            _obj("mug", x=1.5, y=0.2, graspable=True, distance=1.6),
            _obj("book", x=3.0, y=0.8, graspable=True, distance=3.1),
        ]
    )
    await _run(world)

    snap = world.snapshot()
    assert snap.grasped_ids == ["mug"]
    assert snap.navigated_to == [Pose(x=1.5, y=0.2)]
    assert snap.placed == [("mug", "bin_A")]
    assert snap.reports == [("mug", True)]


# ---------------------------------------------------------------------------
# 3. Error paths
# ---------------------------------------------------------------------------


async def test_empty_perception_raises_no_objects_detected():
    world = FakeWorld3(objects=[])
    with pytest.raises(NoObjectsDetected):
        await _run(world)

    snap = world.snapshot()
    # Detect was called (world recorded an empty snapshot) but
    # nothing downstream ran.
    assert snap.detected == []
    assert snap.navigated_to == []
    assert snap.grasped_ids == []
    assert snap.placed == []
    assert snap.reports == []


async def test_all_ungraspable_raises_no_graspable_object():
    world = FakeWorld3(
        objects=[
            _obj("sculpture", graspable=False, distance=0.5),
            _obj("painting", graspable=False, distance=1.0),
        ]
    )
    with pytest.raises(NoGraspableObject):
        await _run(world)

    snap = world.snapshot()
    assert snap.navigated_to == []
    assert snap.grasped_ids == []
    assert snap.placed == []
    assert snap.reports == []


# ---------------------------------------------------------------------------
# 4. Destination flows through the scenario intact
# ---------------------------------------------------------------------------


async def test_destination_constant_reaches_place_at():
    """The destination is not in the world and is not in any
    action result. It flows from scenario build time through
    closure capture into the `place_at` call. A blackboard
    implementation would have to write it to a shared key first
    and hope nothing else overwrote it.
    """
    world = FakeWorld3(objects=[_obj("widget", distance=1.0)])
    await _run(world, destination="loading_dock_7")

    snap = world.snapshot()
    assert snap.placed == [("widget", "loading_dock_7")]


# ---------------------------------------------------------------------------
# 5. Typed values do not leak between unrelated runs
# ---------------------------------------------------------------------------


async def test_two_sequential_runs_do_not_share_state():
    """Build two worlds with different object sets, run the
    scenario against each, and check the second run's grasp is
    the object from the *second* world. This is a negative
    control against accidental module-global sharing.
    """
    world_a = FakeWorld3(objects=[_obj("alpha", distance=1.0)])
    await _run(world_a)

    world_b = FakeWorld3(objects=[_obj("beta", distance=1.0)])
    await _run(world_b)

    assert world_a.snapshot().grasped_ids == ["alpha"]
    assert world_b.snapshot().grasped_ids == ["beta"]
