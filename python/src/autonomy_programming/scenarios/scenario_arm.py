r"""Scenario: pick-and-place with bracket-guaranteed gripper release.

A robotic arm detects an object, plans a grasp, approaches, grasps,
transports, and places.  The transport phase is wrapped in
``bracket(close_gripper, open_gripper, transport)``: if anything fails
or the scenario is externally cancelled while the gripper is closed,
the gripper opens.  Always.

Composition (rough Haskell):

    scenario = detect_object
              >>= compute_grasp_pose
              >>= \plan ->
                    move_to_pose (plan.approach)
                 >> timeout t (move_to_pose (plan.grasp))
                 >>= \result -> case result of
                       Nothing -> fail GraspTimeout
                       Just _  -> bracket close_gripper open_gripper
                                    (\_ -> move_to_pose (plan.place))

Properties demonstrated
-----------------------

* ``bracket``: guaranteed gripper release on any exit path.
* ``timeout``: the grasp approach is bounded; if it hangs, the
  scenario raises ``GraspTimeout`` (a ``BehaviorFailed``) instead of
  blocking indefinitely.
* ``bind``: the object description flows from ``detect_object`` into
  ``compute_grasp_pose`` into ``move_to_pose`` via typed bindings —
  no blackboard.
* Halt uniformity: external kill propagates cleanly through bracket.
"""

from __future__ import annotations

from typing import Any, Optional

from autonomy_programming import (
    Behavior,
    BehaviorFailed,
    Completed,
    TimedOut,
    bind,
    bracket,
    pure,
    sequence,
    timeout,
    void,
)
from autonomy_programming.ros2.actions import action_goal
from autonomy_programming.ros2.protocol import NodeProtocol


# ---------------------------------------------------------------------------
# Domain error
# ---------------------------------------------------------------------------


class GraspTimeout(BehaviorFailed):
    """The grasp approach motion exceeded its timeout."""


# ---------------------------------------------------------------------------
# Leaf behaviours
# ---------------------------------------------------------------------------


def detect_object(node: NodeProtocol) -> Behavior[dict]:
    """Detect the target object.  Returns its name and pose."""
    client = node.action_client(None, "detect")
    return action_goal(client, {}, wait_for_server_timeout=2.0, name="detect_object")


def compute_grasp_pose(
    node: NodeProtocol, obj: dict
) -> Behavior[dict]:
    """Plan grasp poses for the detected object.

    Returns a dict with keys ``"approach"``, ``"grasp"``, ``"place"``
    — each a pose name that ``move_to_pose`` can execute.
    """
    client = node.action_client(None, "compute_grasp")
    return action_goal(
        client,
        obj,
        wait_for_server_timeout=2.0,
        name=f"compute_grasp({obj.get('name', '?')})",
    )


def move_to_pose(node: NodeProtocol, pose_name: str) -> Behavior[dict]:
    """Move the arm to a named pose (or joint-angle set)."""
    client = node.action_client(None, "move_to_pose")
    return action_goal(
        client,
        {"pose": pose_name},
        wait_for_server_timeout=2.0,
        name=f"move_to_pose({pose_name})",
    )


def close_gripper(node: NodeProtocol) -> Behavior[dict]:
    """Close the gripper.  Used as bracket acquire."""
    client = node.action_client(None, "gripper")
    return action_goal(
        client,
        {"close": True},
        wait_for_server_timeout=2.0,
        name="close_gripper",
    )


def open_gripper(node: NodeProtocol, _resource: Any = None) -> Behavior[None]:
    """Open the gripper.  Used as bracket release.

    The ``_resource`` parameter is the bracket acquire result
    (ignored).  Returns None via ``void``.
    """
    client = node.action_client(None, "gripper")
    base = action_goal(
        client,
        {"close": False},
        wait_for_server_timeout=2.0,
        name="open_gripper",
    )
    return void(base)


# ---------------------------------------------------------------------------
# Top-level scenario behaviour
# ---------------------------------------------------------------------------


def scenario_arm(
    node: NodeProtocol,
    *,
    grasp_timeout: float = 10.0,
) -> Behavior[None]:
    """Build the full pick-and-place behaviour.

    Structure
    ---------

        detect_object
        >>= compute_grasp_pose
        >>= \\plan ->
              move_to_pose (plan.approach)
           >> timeout t (move_to_pose (plan.grasp))
           >>= \\result -> case result of
                 Nothing -> fail GraspTimeout
                 Just _  -> bracket close_gripper open_gripper
                              (\\_ -> move_to_pose (plan.place))

    * ``bind`` carries the detected object into grasp planning, and
      the planned poses into arm motion — typed data flow, no
      blackboard.
    * ``timeout`` bounds the grasp approach.  On timeout,
      ``GraspTimeout`` (a ``BehaviorFailed``) is raised so
      ``fallback`` can catch it if desired.
    * ``bracket`` owns the gripper lifecycle.  Its release
      (``open_gripper``) runs on any exit: successful completion,
      ``BehaviorFailed``, or external cancellation.
    """

    detect = detect_object(node)

    def _plan_and_execute(obj: dict) -> Behavior[None]:
        plan = compute_grasp_pose(node, obj)

        def _approach_and_grasp(plan_result: dict) -> Behavior[None]:
            approach = move_to_pose(node, plan_result["approach"])
            timed_grasp = timeout(
                grasp_timeout, move_to_pose(node, plan_result["grasp"])
            )

            def _check_and_transport(grasp_result) -> Behavior[None]:
                match grasp_result:
                    case TimedOut():
                        async def _raise_timeout() -> None:
                            raise GraspTimeout("grasp approach timed out")

                        return Behavior(_raise_timeout, name="grasp_timeout")
                    case Completed():
                        transport = bracket(
                            close_gripper(node),
                            lambda _res: open_gripper(node, _res),
                            lambda _res: move_to_pose(node, plan_result["place"]),
                        )
                        return void(transport)

            return bind(sequence(approach, timed_grasp), _check_and_transport)

        return bind(plan, _approach_and_grasp)

    return bind(detect, _plan_and_execute)
