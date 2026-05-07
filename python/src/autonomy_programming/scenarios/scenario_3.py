r"""Scenario 3: inspect-and-grasp.

The third paper scenario exercises the framework's data-passing
story. Scenarios 1 and 2 used `bind` mostly to thread a single
perception result into a reactive control block; Scenario 3
threads *four* typed values through five consumers in sequence,
with no reactive machinery at all. The shape is:

    detect_objects             : Behavior (List DetectedObject)
    >>= \objs ->   select_target objs
    >>= \target -> navigate_to_pose target.pose
    >>  grasp_object target.id
    >>= \result -> place_at target.id destination
    >>  report result

Four distinct typed values (`List[DetectedObject]`,
`DetectedObject`, `GraspResult`, and the constant `destination`)
flow from producer to consumer. In this framework they flow via
`bind`. In py_trees they flow via the blackboard. In BT.CPP
they flow via the port system — which is actually the closest
of the three libraries to what this framework does, a point
N4 in PAPER_NOTES acknowledges.

Composition (in rough Haskell):

    scenario_3 destination =
      detect_objects            >>= \objs ->
      select_nearest_graspable objs >>= \tgt ->
      navigate_to_pose tgt.pose >>
      grasp_object tgt.id       >>= \result ->
      place_at tgt.id destination >>
      report tgt.id result.success

Scenario 3 is deliberately non-reactive. If the scenario
needed a battery monitor it would just wrap the whole thing in
`monitor`, exactly as Scenario 1 does — no changes to the
data-passing chain. The point of Scenario 3 is to isolate the
data story, not to bundle it with the reactive story.
"""

from __future__ import annotations

from typing import Any, List

from autonomy_programming import (
    Behavior,
    BehaviorFailed,
    bind,
    fail,
    pure,
    sequence,
)
from autonomy_programming.ros2.actions import action_goal
from autonomy_programming.ros2.protocol import NodeProtocol
from autonomy_programming.scenarios.fake_world_3 import (
    DetectedObject,
    GraspResult,
)


# ---------------------------------------------------------------------------
# Scenario-specific error types
# ---------------------------------------------------------------------------


class NoObjectsDetected(BehaviorFailed):
    """Perception returned an empty object list."""


class NoGraspableObject(BehaviorFailed):
    """Perception returned objects but none of them are graspable."""


# ---------------------------------------------------------------------------
# Leaf behaviours
# ---------------------------------------------------------------------------


def detect_objects(node: NodeProtocol) -> Behavior[List[DetectedObject]]:
    """Call the perception action and parse the result into typed objects.

    The raw action result is a dict with an ``objects`` key whose
    value is a list of dicts. We decode it into `DetectedObject`
    instances at the boundary so the rest of the pipeline sees a
    strongly typed list. This is the "parse, don't validate"
    discipline — the decoding happens once, and everything
    downstream trusts the types.
    """
    client = node.action_client(None, "detect_objects")
    base = action_goal(
        client,
        {},
        wait_for_server_timeout=2.0,
        name="detect_objects",
    )

    async def _factory() -> List[DetectedObject]:
        raw = await base.run()
        raw_list = raw.get("objects", []) if isinstance(raw, dict) else []
        return [DetectedObject.from_dict(d) for d in raw_list]

    return Behavior(_factory, name="detect_objects")


def select_nearest_graspable(
    objects: List[DetectedObject],
) -> Behavior[DetectedObject]:
    """Pure selection over a list of detections.

    Returns the graspable object with the smallest `distance`. If
    no objects were detected, fails with `NoObjectsDetected`. If
    objects were detected but none are graspable, fails with
    `NoGraspableObject`. Both failures are `BehaviorFailed`
    subclasses so `fallback` can catch either if a caller wants
    to supply an alternative plan.

    Note this is a `Behavior[DetectedObject]`, not a plain
    function, because the surrounding chain is a `bind` chain and
    every step must produce a Behavior. The body is still pure —
    `pure(...)` lifts the selected object into the monad.
    """
    if not objects:
        return fail(NoObjectsDetected("perception returned no objects"))

    graspable = [o for o in objects if o.graspable]
    if not graspable:
        return fail(
            NoGraspableObject(
                f"no graspable objects among {len(objects)} detections"
            )
        )

    target = min(graspable, key=lambda o: o.distance)
    return pure(target)


def navigate_to_pose(
    node: NodeProtocol, target: DetectedObject
) -> Behavior[dict]:
    """Drive the robot to the pose of the selected target."""
    client = node.action_client(None, "navigate_to_pose")
    return action_goal(
        client,
        {"pose": target.pose.as_dict()},
        wait_for_server_timeout=2.0,
        name=f"navigate_to_pose({target.id})",
    )


def grasp_object(
    node: NodeProtocol, target: DetectedObject
) -> Behavior[GraspResult]:
    """Grasp the selected object by id and wrap the result in `GraspResult`."""
    client = node.action_client(None, "grasp")
    base = action_goal(
        client,
        {"object_id": target.id},
        wait_for_server_timeout=2.0,
        name=f"grasp({target.id})",
    )

    async def _factory() -> GraspResult:
        raw = await base.run()
        return GraspResult(
            object_id=str(raw.get("object_id", target.id)),
            success=bool(raw.get("success", False)),
        )

    return Behavior(_factory, name=f"grasp_object({target.id})")


def place_at(
    node: NodeProtocol, object_id: str, destination: str
) -> Behavior[dict]:
    """Place the object at the named destination."""
    client = node.action_client(None, "place_at")
    return action_goal(
        client,
        {"object_id": object_id, "destination": destination},
        wait_for_server_timeout=2.0,
        name=f"place_at({object_id}, {destination})",
    )


def report(
    node: NodeProtocol, object_id: str, grasp_success: bool
) -> Behavior[dict]:
    """Log the completed pick-and-place to the report action."""
    client = node.action_client(None, "report")
    return action_goal(
        client,
        {"object_id": object_id, "grasp_success": grasp_success},
        wait_for_server_timeout=2.0,
        name=f"report({object_id})",
    )


# ---------------------------------------------------------------------------
# Top-level scenario behaviour
# ---------------------------------------------------------------------------


def scenario_3(
    node: NodeProtocol,
    *,
    destination: str = "bin_A",
) -> Behavior[dict]:
    """Build the full Scenario 3 behaviour.

    Structure
    ---------

        detect_objects
        >>= select_nearest_graspable
        >>= \\target ->
              navigate_to_pose target
              >>  grasp_object target
              >>= \\result ->
                    place_at target.id destination
                    >>  report target.id result.success

    Every value that flows between steps is typed, and every bind
    is explicit in the composition. There is no shared state:
    `destination` is captured by closure at build time, and
    `target` / `result` are passed as function arguments. A reader
    can trace each value from its producer to its consumer by
    following the lambda binders, and the type checker will catch
    a miswire (e.g. trying to call `grasp_object` with the pose
    instead of the target) at composition time.
    """

    def _after_grasp(
        target: DetectedObject, result: GraspResult
    ) -> Behavior[dict]:
        return sequence(
            place_at(node, target.id, destination),
            report(node, target.id, result.success),
        )

    def _after_target(target: DetectedObject) -> Behavior[dict]:
        nav = navigate_to_pose(node, target)
        after_nav = bind(
            grasp_object(node, target),
            lambda result: _after_grasp(target, result),
        )
        return sequence(nav, after_nav)

    def _after_detect(
        objects: List[DetectedObject],
    ) -> Behavior[dict]:
        return bind(select_nearest_graspable(objects), _after_target)

    return bind(detect_objects(node), _after_detect)
