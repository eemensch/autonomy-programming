"""Deterministic fake world for Scenario 3 (inspect-and-grasp).

Scenario 3 exercises the framework's data-passing story rather
than its reactive control story. The scenario shape is:

  1. perception returns a list of detected objects with poses
     and graspability flags,
  2. a selection step picks the nearest graspable one,
  3. the robot navigates to its pose,
  4. grasps it by id,
  5. places it at a named destination,
  6. reports the identity of the moved object and the grasp
     outcome.

Four typed values flow through five consumers. The framework
passes them through `bind`; py_trees must pass them through a
blackboard; BT.CPP passes them through its port system. The
measurement Scenario 3 supports is structural: how many shared
state cells does each implementation touch, and how far apart
in the tree is each producer from its consumer?

The world is trimmed to exactly what those questions require.
No tick loop, no battery, no reactive signal — all of those
live in fake_world.py and fake_world_2.py. Every action
resolves deterministically in a fixed window and updates a
telemetry list the tests read.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional, Tuple

from autonomy_programming.ros2.fakes import FakeActionOutcome, FakeNode
from autonomy_programming.ros2.protocol import GoalStatus


# ---------------------------------------------------------------------------
# Value types
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Pose:
    """A 2D pose. Scenario 3 does not need orientation."""

    x: float
    y: float

    def as_dict(self) -> Dict[str, float]:
        return {"x": self.x, "y": self.y}

    @classmethod
    def from_dict(cls, d: Dict[str, float]) -> "Pose":
        return cls(x=float(d["x"]), y=float(d["y"]))


@dataclass(frozen=True)
class DetectedObject:
    """One entry in a perception result.

    Fields
    ------
    id:
        Stable identifier. Flows through the rest of the pipeline
        as the object's name.
    pose:
        World-frame pose the robot must reach before grasping.
    graspable:
        Whether the grasp planner believes it can be grasped.
        A consumer must respect this flag — the test world's
        `grasp` handler aborts if an ungraspable object is
        requested.
    distance:
        Metric distance from the robot's starting pose. Used by
        `select_nearest_graspable` to pick the target. This is a
        derived field the world pre-computes; in a real deployment
        it would be read from the pose.
    """

    id: str
    pose: Pose
    graspable: bool
    distance: float

    def as_dict(self) -> Dict[str, Any]:
        return {
            "id": self.id,
            "pose": self.pose.as_dict(),
            "graspable": self.graspable,
            "distance": self.distance,
        }

    @classmethod
    def from_dict(cls, d: Dict[str, Any]) -> "DetectedObject":
        return cls(
            id=str(d["id"]),
            pose=Pose.from_dict(d["pose"]),
            graspable=bool(d["graspable"]),
            distance=float(d["distance"]),
        )


@dataclass(frozen=True)
class GraspResult:
    """Outcome of a grasp action.

    Fields
    ------
    object_id:
        The id of the object that was (attempted to be) grasped.
    success:
        True iff the grasp actually closed on the object. False
        models a physical miss — a graspable object that slipped.
        The test world does not emit False in the happy-path
        configurations but the type carries the information so
        downstream steps can react.
    """

    object_id: str
    success: bool


# ---------------------------------------------------------------------------
# Snapshot
# ---------------------------------------------------------------------------


@dataclass
class Snapshot3:
    """Read-only view of telemetry for assertions."""

    detected: List[DetectedObject]
    navigated_to: List[Pose]
    grasped_ids: List[str]
    placed: List[Tuple[str, str]]
    reports: List[Tuple[str, bool]]


# ---------------------------------------------------------------------------
# FakeWorld3
# ---------------------------------------------------------------------------


class FakeWorld3:
    """A minimal robot world for Scenario 3.

    Actions exposed (all via the `NodeProtocol` action interface):

      * ``detect_objects`` — goal ``{}``. Succeeds instantly with
        result ``{"objects": [obj.as_dict() for obj in objects]}``.
      * ``navigate_to_pose`` — goal ``{"pose": {"x": ..., "y": ...}}``.
        Appends the pose to `navigated_to` and succeeds after
        `navigate_time`. Aborts if the pose is malformed.
      * ``grasp`` — goal ``{"object_id": str}``. Appends the id to
        `grasped_ids`. Succeeds with ``{"object_id": id, "success":
        True}`` if the id corresponds to a graspable object,
        otherwise aborts. The success/abort split is intentional:
        it lets tests distinguish a "wrong object selected"
        failure from a "grasp itself failed" failure.
      * ``place_at`` — goal ``{"object_id": str, "destination": str}``.
        Appends the tuple to `placed` and succeeds instantly.
      * ``report`` — goal ``{"object_id": str, "grasp_success":
        bool}``. Appends the tuple to `reports` and succeeds
        instantly.

    All actions are one-shot — they resolve in their own
    `result_after` window and do not publish telemetry on topics.
    Scenario 3 does not need a background tick loop.
    """

    def __init__(
        self,
        objects: List[DetectedObject],
        *,
        navigate_time: float = 0.01,
    ) -> None:
        self._objects: List[DetectedObject] = list(objects)
        self._objects_by_id: Dict[str, DetectedObject] = {
            o.id: o for o in objects
        }
        self._navigate_time = navigate_time

        self.node: FakeNode = FakeNode()

        # Telemetry.
        self.detected_snapshot: List[DetectedObject] = []
        self.navigated_to: List[Pose] = []
        self.grasped_ids: List[str] = []
        self.placed: List[Tuple[str, str]] = []
        self.reports: List[Tuple[str, bool]] = []

        self._register_actions()

    # ---- setup -------------------------------------------------------------

    def _register_actions(self) -> None:
        self.node.register_action("detect_objects", self._handle_detect)
        self.node.register_action("navigate_to_pose", self._handle_navigate)
        self.node.register_action("grasp", self._handle_grasp)
        self.node.register_action("place_at", self._handle_place)
        self.node.register_action("report", self._handle_report)

    async def start(self) -> None:
        """No background tasks — scenario 3 is purely action-driven."""

    async def stop(self) -> None:
        """No-op for symmetry with FakeWorld/FakeWorld2."""

    # ---- action handlers ---------------------------------------------------

    def _handle_detect(self, goal: Any) -> FakeActionOutcome:
        # Record what we handed out; tests read `detected_snapshot`
        # to check that perception was called exactly once.
        self.detected_snapshot = list(self._objects)
        return FakeActionOutcome(
            accept=True,
            result_after=0.0,
            result={"objects": [o.as_dict() for o in self._objects]},
            status_on_complete=GoalStatus.SUCCEEDED,
        )

    def _handle_navigate(self, goal: Any) -> FakeActionOutcome:
        if not isinstance(goal, dict) or "pose" not in goal:
            return FakeActionOutcome(
                accept=True,
                result_after=0.0,
                status_on_complete=GoalStatus.ABORTED,
            )
        try:
            pose = Pose.from_dict(goal["pose"])
        except (KeyError, TypeError, ValueError):
            return FakeActionOutcome(
                accept=True,
                result_after=0.0,
                status_on_complete=GoalStatus.ABORTED,
            )
        self.navigated_to.append(pose)
        return FakeActionOutcome(
            accept=True,
            result_after=self._navigate_time,
            result={},
            status_on_complete=GoalStatus.SUCCEEDED,
        )

    def _handle_grasp(self, goal: Any) -> FakeActionOutcome:
        object_id = goal.get("object_id") if isinstance(goal, dict) else None
        if object_id is None:
            return FakeActionOutcome(
                accept=True,
                result_after=0.0,
                status_on_complete=GoalStatus.ABORTED,
            )
        self.grasped_ids.append(object_id)
        obj = self._objects_by_id.get(object_id)
        if obj is None or not obj.graspable:
            return FakeActionOutcome(
                accept=True,
                result_after=0.0,
                status_on_complete=GoalStatus.ABORTED,
            )
        return FakeActionOutcome(
            accept=True,
            result_after=0.0,
            result={"object_id": object_id, "success": True},
            status_on_complete=GoalStatus.SUCCEEDED,
        )

    def _handle_place(self, goal: Any) -> FakeActionOutcome:
        if not isinstance(goal, dict):
            return FakeActionOutcome(
                accept=True,
                result_after=0.0,
                status_on_complete=GoalStatus.ABORTED,
            )
        object_id = goal.get("object_id")
        destination = goal.get("destination")
        if object_id is None or destination is None:
            return FakeActionOutcome(
                accept=True,
                result_after=0.0,
                status_on_complete=GoalStatus.ABORTED,
            )
        self.placed.append((str(object_id), str(destination)))
        return FakeActionOutcome(
            accept=True,
            result_after=0.0,
            result={},
            status_on_complete=GoalStatus.SUCCEEDED,
        )

    def _handle_report(self, goal: Any) -> FakeActionOutcome:
        if not isinstance(goal, dict):
            return FakeActionOutcome(
                accept=True,
                result_after=0.0,
                status_on_complete=GoalStatus.ABORTED,
            )
        object_id = goal.get("object_id")
        success = goal.get("grasp_success")
        if object_id is None or success is None:
            return FakeActionOutcome(
                accept=True,
                result_after=0.0,
                status_on_complete=GoalStatus.ABORTED,
            )
        self.reports.append((str(object_id), bool(success)))
        return FakeActionOutcome(
            accept=True,
            result_after=0.0,
            result={},
            status_on_complete=GoalStatus.SUCCEEDED,
        )

    # ---- introspection -----------------------------------------------------

    def snapshot(self) -> Snapshot3:
        return Snapshot3(
            detected=list(self.detected_snapshot),
            navigated_to=list(self.navigated_to),
            grasped_ids=list(self.grasped_ids),
            placed=list(self.placed),
            reports=list(self.reports),
        )
