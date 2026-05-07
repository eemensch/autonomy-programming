"""py_trees implementation of the arm pick-and-place scenario.

This is the *idiomatic* rendering — what a careful py_trees user
would write if asked to compose a pick-and-place pipeline with a
bounded grasp approach and a gripper open at the end.

Structure::

    Sequence(memory=True)
      detect          ---->  blackboard["object"]
      compute_grasp   (reads object, writes "plan")
      approach        (reads plan.approach)
      Timeout(grasp, t)     (reads plan.grasp)
      close_gripper
      transport       (reads plan.place)
      open_gripper

What this *does not* give you
-----------------------------

The pairing of ``close_gripper`` and ``open_gripper`` is purely by
position: both are leaves of the same Sequence. py_trees has no
primitive that guarantees the second runs if the first succeeded.

Specifically, if the tree is halted while ``transport`` is RUNNING
(e.g. a supervisor calls ``root.stop(Status.INVALID)`` to cancel
the mission):

* py_trees' halt semantics call ``terminate(INVALID)`` on the
  running leaf only.
* ``open_gripper`` is a *sibling* that has not yet started; it is
  never ``initialise()``-d and never ``update()``-d.
* Result: the gripper stays closed. The cube is still held. Any
  held object remains clamped until the operator issues an
  explicit reopen.

This failure mode is the empirical demonstration that underlies
the paper's bracket-totality claim. It is not a bug in this
implementation — it is the best an idiomatic py_trees tree can do
with the primitives the library ships.

Alternative with ``BracketComposite``
-------------------------------------

We *could* reuse the custom ``BracketComposite`` synthesised for
Scenario 2. That would patch the pairing, at the cost of:

* ~100 LOC of custom composite code users must maintain;
* the limitation that the composite cannot be halted from a
  parent while RUNNING (its synchronous ``terminate()`` cannot
  drive a multi-tick release to completion).

This module deliberately ships the *without-bracket-composite*
version, because that is the idiomatic baseline most py_trees
code in the wild resembles. The comparison test exercises it as
such.
"""

from __future__ import annotations

from typing import Any, Callable, Optional

import py_trees

from autonomy_programming.comparisons.py_trees_impl.async_bridge import (
    AsyncActionGoal,
)
from autonomy_programming.ros2.protocol import NodeProtocol


# Blackboard keys the sequence uses to ferry data between leaves.
BB_OBJECT = "arm/detected_object"
BB_PLAN = "arm/grasp_plan"


# ---------------------------------------------------------------------------
# Leaves
# ---------------------------------------------------------------------------


class Detect(AsyncActionGoal):
    """Call ``detect`` and write the result onto the blackboard."""

    def __init__(self, node: NodeProtocol) -> None:
        super().__init__(
            name="detect",
            node=node,
            action_name="detect",
            goal_fn=lambda: {},
        )
        self._bb = py_trees.blackboard.Client(name="detect")
        self._bb.register_key(
            BB_OBJECT, access=py_trees.common.Access.WRITE
        )

    def update(self) -> py_trees.common.Status:
        status = super().update()
        if status == py_trees.common.Status.SUCCESS:
            result = self._task.result() if self._task is not None else None
            if isinstance(result, dict):
                self._bb.set(BB_OBJECT, result)
        return status


class ComputeGrasp(AsyncActionGoal):
    """Read the detected object, call ``compute_grasp``, write the plan."""

    def __init__(self, node: NodeProtocol) -> None:
        self._bb = py_trees.blackboard.Client(name="compute_grasp")
        self._bb.register_key(
            BB_OBJECT, access=py_trees.common.Access.READ
        )
        self._bb.register_key(
            BB_PLAN, access=py_trees.common.Access.WRITE
        )
        super().__init__(
            name="compute_grasp",
            node=node,
            action_name="compute_grasp",
            goal_fn=self._goal_fn,
        )

    def _goal_fn(self) -> Any:
        # Read at the moment the leaf initialises — same timing as
        # bind-based data flow in the framework.
        try:
            return self._bb.get(BB_OBJECT)
        except KeyError:
            return {}

    def update(self) -> py_trees.common.Status:
        status = super().update()
        if status == py_trees.common.Status.SUCCESS:
            result = self._task.result() if self._task is not None else None
            if isinstance(result, dict):
                self._bb.set(BB_PLAN, result)
        return status


class MoveToPlannedPose(AsyncActionGoal):
    """Move to a pose named in the plan (approach, grasp, or place)."""

    def __init__(self, node: NodeProtocol, slot: str) -> None:
        self._slot = slot
        self._bb = py_trees.blackboard.Client(name=f"move_{slot}")
        self._bb.register_key(
            BB_PLAN, access=py_trees.common.Access.READ
        )
        super().__init__(
            name=f"move_to_pose({slot})",
            node=node,
            action_name="move_to_pose",
            goal_fn=self._goal_fn,
        )

    def _goal_fn(self) -> Any:
        try:
            plan = self._bb.get(BB_PLAN)
        except KeyError:
            plan = {}
        pose = plan.get(self._slot) if isinstance(plan, dict) else None
        return {"pose": pose}


class Gripper(AsyncActionGoal):
    """Open or close the gripper."""

    def __init__(self, node: NodeProtocol, *, close: bool) -> None:
        self._close = close
        super().__init__(
            name="close_gripper" if close else "open_gripper",
            node=node,
            action_name="gripper",
            goal_fn=lambda c=close: {"close": c},
        )


# ---------------------------------------------------------------------------
# Tree builder
# ---------------------------------------------------------------------------


def build_tree(
    node: NodeProtocol,
    *,
    grasp_timeout: float = 10.0,
) -> py_trees.behaviour.Behaviour:
    """Build the idiomatic py_trees pick-and-place tree.

    Parameters
    ----------
    node:
        The ROS/Fake node providing action clients.
    grasp_timeout:
        Seconds for the ``Timeout`` decorator wrapping the grasp
        approach. On timeout the sequence returns FAILURE and the
        later siblings are never ticked — same semantics as a
        ``BehaviorFailed`` in the framework version's
        ``move_to_pose(plan.grasp)`` path.
    """
    detect = Detect(node)
    compute_grasp = ComputeGrasp(node)
    approach = MoveToPlannedPose(node, "approach")
    grasp = MoveToPlannedPose(node, "grasp")
    grasp_timed = py_trees.decorators.Timeout(
        name="grasp_timeout",
        child=grasp,
        duration=grasp_timeout,
    )
    close = Gripper(node, close=True)
    transport = MoveToPlannedPose(node, "place")
    open_ = Gripper(node, close=False)

    return py_trees.composites.Sequence(
        name="arm_pick_place",
        memory=True,
        children=[
            detect,
            compute_grasp,
            approach,
            grasp_timed,
            close,
            transport,
            open_,
        ],
    )


# ---------------------------------------------------------------------------
# Cancellation helper
# ---------------------------------------------------------------------------


def halt_tree(root: py_trees.behaviour.Behaviour) -> None:
    """Externally halt a running py_trees tree.

    This mirrors a supervisor or higher-priority subtree preempting
    the mission. Calls ``stop(INVALID)`` on the root, which
    recursively invokes ``terminate(INVALID)`` on running leaves.
    *Non-running* siblings (including any later-position "cleanup"
    leaves) are not invoked — this is the structural gap the
    framework's ``bracket`` closes and py_trees does not.
    """
    root.stop(py_trees.common.Status.INVALID)
