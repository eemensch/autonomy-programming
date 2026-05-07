"""py_trees implementation of Scenario 3 — idiomatic defensive.

Scenario 3 has no reactive control, no bracket, and no monitor.
It is a six-step linear pipeline whose purpose is to thread
four typed values (the detected-object list, the selected
target, the grasp result, and the destination constant)
through their consumers. The framework version does this with
`bind`, with no shared state. The py_trees version must do it
via the blackboard, which is py_trees' native inter-behaviour
communication channel.

This module encodes the idiomatic defensive form: a memory
sequence of six leaves, each reading and writing the blackboard
keys it needs. Every leaf attaches a `blackboard_client` and
declares READ/WRITE access explicitly — the standard py_trees
discipline for making data flow auditable. Three shared keys
are used:

  * ``objects``       : list[dict]                  (produced by DetectObjects,
                                                      consumed by SelectNearestGraspable)
  * ``target``        : dict                        (produced by SelectNearestGraspable,
                                                      consumed by NavigateToTargetPose,
                                                      GraspTarget, PlaceAtDestination,
                                                      ReportOutcome)
  * ``grasp_result``  : dict                        (produced by GraspTarget,
                                                      consumed by ReportOutcome)

Note the fan-out on ``target``: four leaves read it. This is
the Henry-Kafura pinch-point the N1 metric is designed to
surface. The framework version does not have this pinch — the
target flows through a single lambda binder.

What this module deliberately does *not* do:

  * It does not collapse the whole scenario into a single
    custom leaf that iterates internally. That would hide the
    data flow behind a Python loop and defeat the comparison.
  * It does not use `py_trees.blackboard.Blackboard` directly;
    it uses the Behaviour-attached `blackboard_client` discipline,
    which is what real py_trees_ros code does.
  * It does not wire the destination through the blackboard.
    The destination is a constant, captured by closure at tree
    build time in the framework version and by leaf field in
    this version. The scenario's point is about *flowing*
    values, not about constants.
"""

from __future__ import annotations

import math
from typing import Any, Dict, List, Optional

import py_trees

from autonomy_programming.comparisons.py_trees_impl.async_bridge import (
    AsyncActionGoal,
)
from autonomy_programming.ros2.protocol import NodeProtocol


BLACKBOARD_OBJECTS = "objects"
BLACKBOARD_TARGET = "target"
BLACKBOARD_GRASP_RESULT = "grasp_result"


# ---------------------------------------------------------------------------
# Detection leaf
# ---------------------------------------------------------------------------


class DetectObjects(AsyncActionGoal):
    """Call `detect_objects` and write the resulting list to the blackboard.

    The base `AsyncActionGoal` handles send-goal / await-result
    via the FakeNode action client. This subclass adds a
    post-success hook that copies the `objects` field out of
    the result dict and writes it to the shared blackboard key.
    """

    def __init__(self, node: NodeProtocol) -> None:
        super().__init__(
            name="detect_objects",
            node=node,
            action_name="detect_objects",
            goal_fn=lambda: {},
        )
        bb = self.attach_blackboard_client(name=self.name)
        bb.register_key(
            key=BLACKBOARD_OBJECTS, access=py_trees.common.Access.WRITE
        )
        self._bb = bb

    def update(self) -> py_trees.common.Status:
        status = super().update()
        if status == py_trees.common.Status.SUCCESS:
            # AsyncActionGoal does not expose the result directly;
            # the completed task on `self._task` carries it.
            task = getattr(self, "_task", None)
            result = task.result() if task is not None else None
            objects: List[Dict[str, Any]] = []
            if isinstance(result, dict):
                raw = result.get("objects", [])
                if isinstance(raw, list):
                    objects = list(raw)
            setattr(self._bb, BLACKBOARD_OBJECTS, objects)
        return status


# ---------------------------------------------------------------------------
# Selection leaf (pure)
# ---------------------------------------------------------------------------


class SelectNearestGraspable(py_trees.behaviour.Behaviour):
    """Read the objects list and write the nearest graspable one to `target`.

    Returns FAILURE if the objects list is missing, empty, or
    contains no graspable entries. Returns SUCCESS after writing
    the chosen target dict to the blackboard.

    This is the only non-action leaf in the scenario. It is pure
    Python logic — the equivalent in the framework version is the
    `select_nearest_graspable` function, which is a single
    `Behavior[DetectedObject]` that does not touch the world at
    all. The difference is structural: the framework version
    passes its output as a lambda parameter; this version writes
    it to a shared mutable cell.
    """

    def __init__(self, name: str = "select_nearest_graspable") -> None:
        super().__init__(name)
        bb = self.attach_blackboard_client(name=name)
        bb.register_key(
            key=BLACKBOARD_OBJECTS, access=py_trees.common.Access.READ
        )
        bb.register_key(
            key=BLACKBOARD_TARGET, access=py_trees.common.Access.WRITE
        )
        self._bb = bb

    def update(self) -> py_trees.common.Status:
        try:
            objects = getattr(self._bb, BLACKBOARD_OBJECTS)
        except KeyError:
            return py_trees.common.Status.FAILURE
        if not isinstance(objects, list) or not objects:
            return py_trees.common.Status.FAILURE

        best: Optional[Dict[str, Any]] = None
        best_dist = math.inf
        for obj in objects:
            if not isinstance(obj, dict):
                continue
            if not obj.get("graspable", False):
                continue
            dist = float(obj.get("distance", math.inf))
            if dist < best_dist:
                best = obj
                best_dist = dist

        if best is None:
            return py_trees.common.Status.FAILURE

        setattr(self._bb, BLACKBOARD_TARGET, best)
        return py_trees.common.Status.SUCCESS


# ---------------------------------------------------------------------------
# Navigation leaf
# ---------------------------------------------------------------------------


class NavigateToTargetPose(AsyncActionGoal):
    """Navigate to the pose of the target read from the blackboard.

    Reads `target` at `initialise()` time. If `target` is missing
    or has no pose field, the leaf returns FAILURE immediately.
    """

    def __init__(self, node: NodeProtocol) -> None:
        super().__init__(
            name="navigate_to_pose",
            node=node,
            action_name="navigate_to_pose",
            goal_fn=self._build_goal,
        )
        bb = self.attach_blackboard_client(name=self.name)
        bb.register_key(
            key=BLACKBOARD_TARGET, access=py_trees.common.Access.READ
        )
        self._bb = bb
        self._missing = False

    def _build_goal(self) -> dict:
        try:
            target = getattr(self._bb, BLACKBOARD_TARGET)
        except KeyError:
            self._missing = True
            return {}
        if not isinstance(target, dict) or "pose" not in target:
            self._missing = True
            return {}
        return {"pose": target["pose"]}

    def initialise(self) -> None:
        self._missing = False
        super().initialise()

    def update(self) -> py_trees.common.Status:
        if self._missing:
            return py_trees.common.Status.FAILURE
        return super().update()


# ---------------------------------------------------------------------------
# Grasp leaf
# ---------------------------------------------------------------------------


class GraspTarget(AsyncActionGoal):
    """Grasp the target by id and write the grasp result to the blackboard."""

    def __init__(self, node: NodeProtocol) -> None:
        super().__init__(
            name="grasp_target",
            node=node,
            action_name="grasp",
            goal_fn=self._build_goal,
        )
        bb = self.attach_blackboard_client(name=self.name)
        bb.register_key(
            key=BLACKBOARD_TARGET, access=py_trees.common.Access.READ
        )
        bb.register_key(
            key=BLACKBOARD_GRASP_RESULT, access=py_trees.common.Access.WRITE
        )
        self._bb = bb
        self._missing = False

    def _build_goal(self) -> dict:
        try:
            target = getattr(self._bb, BLACKBOARD_TARGET)
        except KeyError:
            self._missing = True
            return {}
        if not isinstance(target, dict) or "id" not in target:
            self._missing = True
            return {}
        return {"object_id": target["id"]}

    def initialise(self) -> None:
        self._missing = False
        super().initialise()

    def update(self) -> py_trees.common.Status:
        if self._missing:
            return py_trees.common.Status.FAILURE
        status = super().update()
        if status == py_trees.common.Status.SUCCESS:
            task = getattr(self, "_task", None)
            result = task.result() if task is not None else None
            if isinstance(result, dict):
                setattr(self._bb, BLACKBOARD_GRASP_RESULT, result)
            else:
                setattr(self._bb, BLACKBOARD_GRASP_RESULT, {})
        return status


# ---------------------------------------------------------------------------
# Place leaf
# ---------------------------------------------------------------------------


class PlaceAtDestination(AsyncActionGoal):
    """Place the target at the leaf's configured destination.

    The destination is a construction-time field, not a
    blackboard read. This is the fair comparison with the
    framework version, which captures `destination` by closure
    at scenario build time. Making the destination flow through
    the blackboard would be an accidental blackboard write that
    distorts the fan-out of the `target` key.
    """

    def __init__(self, node: NodeProtocol, destination: str) -> None:
        super().__init__(
            name=f"place_at({destination})",
            node=node,
            action_name="place_at",
            goal_fn=self._build_goal,
        )
        self._destination = destination
        bb = self.attach_blackboard_client(name=self.name)
        bb.register_key(
            key=BLACKBOARD_TARGET, access=py_trees.common.Access.READ
        )
        self._bb = bb
        self._missing = False

    def _build_goal(self) -> dict:
        try:
            target = getattr(self._bb, BLACKBOARD_TARGET)
        except KeyError:
            self._missing = True
            return {}
        if not isinstance(target, dict) or "id" not in target:
            self._missing = True
            return {}
        return {
            "object_id": target["id"],
            "destination": self._destination,
        }

    def initialise(self) -> None:
        self._missing = False
        super().initialise()

    def update(self) -> py_trees.common.Status:
        if self._missing:
            return py_trees.common.Status.FAILURE
        return super().update()


# ---------------------------------------------------------------------------
# Report leaf
# ---------------------------------------------------------------------------


class ReportOutcome(AsyncActionGoal):
    """Report the target id and grasp success to the report action."""

    def __init__(self, node: NodeProtocol) -> None:
        super().__init__(
            name="report",
            node=node,
            action_name="report",
            goal_fn=self._build_goal,
        )
        bb = self.attach_blackboard_client(name=self.name)
        bb.register_key(
            key=BLACKBOARD_TARGET, access=py_trees.common.Access.READ
        )
        bb.register_key(
            key=BLACKBOARD_GRASP_RESULT, access=py_trees.common.Access.READ
        )
        self._bb = bb
        self._missing = False

    def _build_goal(self) -> dict:
        try:
            target = getattr(self._bb, BLACKBOARD_TARGET)
            grasp = getattr(self._bb, BLACKBOARD_GRASP_RESULT)
        except KeyError:
            self._missing = True
            return {}
        if not isinstance(target, dict) or "id" not in target:
            self._missing = True
            return {}
        success = False
        if isinstance(grasp, dict):
            success = bool(grasp.get("success", False))
        return {
            "object_id": target["id"],
            "grasp_success": success,
        }

    def initialise(self) -> None:
        self._missing = False
        super().initialise()

    def update(self) -> py_trees.common.Status:
        if self._missing:
            return py_trees.common.Status.FAILURE
        return super().update()


# ---------------------------------------------------------------------------
# Tree builder
# ---------------------------------------------------------------------------


def build_tree(
    node: NodeProtocol,
    *,
    destination: str = "bin_A",
) -> py_trees.behaviour.Behaviour:
    """Build the Scenario 3 tree in idiomatic defensive form.

    Structure
    ---------

        Sequence(memory=True)
          DetectObjects                  -> writes `objects`
          SelectNearestGraspable         -> reads `objects`, writes `target`
          NavigateToTargetPose           -> reads `target`
          GraspTarget                    -> reads `target`, writes `grasp_result`
          PlaceAtDestination(destination)-> reads `target`
          ReportOutcome                  -> reads `target`, `grasp_result`

    The `target` key is read by four leaves — the pinch-point
    the Henry-Kafura metric is designed to surface. The
    framework version has no such pinch: the selected target
    flows through a single lambda binder.
    """
    return py_trees.composites.Sequence(
        name="scenario_3_root",
        memory=True,
        children=[
            DetectObjects(node),
            SelectNearestGraspable(),
            NavigateToTargetPose(node),
            GraspTarget(node),
            PlaceAtDestination(node, destination),
            ReportOutcome(node),
        ],
    )
