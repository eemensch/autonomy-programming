"""Deterministic fake world for the arm pick-and-place scenario.

Same rationale as ``fake_world_drone.py``: a pure-Python world backed
by ``FakeNode`` lets the scenario exercise the framework's structural
guarantees without Gazebo or physics.

Actions exposed:
  * ``detect``        — instant success, returns a fixed object dict.
  * ``compute_grasp`` — instant success, returns a fixed pose plan.
  * ``move_to_pose``  — takes ``move_time`` seconds, returns the goal.
  * ``gripper``       — instant, opens or closes the gripper.

Telemetry
---------
``detect_count``, ``compute_grasp_count``: perception step counts.
``compute_grasp_input``: the goal passed to compute_grasp (data-flow
check — should match the detect result).
``move_starts``, ``move_completions``: pose names, in order.
``close_gripper_count``, ``open_gripper_count``: bracket lifecycle.
"""

from __future__ import annotations

import asyncio
from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional

from autonomy_programming.ros2.fakes import FakeActionOutcome, FakeNode
from autonomy_programming.ros2.protocol import GoalStatus


# ---------------------------------------------------------------------------
# Fixed perception outputs
# ---------------------------------------------------------------------------

DETECTED_OBJECT: dict = {
    "name": "box_A",
    "position": [0.3, 0.0, 0.1],
}

GRASP_PLAN: dict = {
    "approach": "pre_grasp",
    "grasp": "grasp_pose",
    "place": "place_pose",
}


# ---------------------------------------------------------------------------
# Snapshot
# ---------------------------------------------------------------------------


@dataclass
class ArmSnapshot:
    """Read-only view of world state for assertions."""

    detect_count: int
    compute_grasp_count: int
    compute_grasp_input: Optional[dict]
    move_starts: List[str]
    move_completions: List[str]
    close_gripper_count: int
    open_gripper_count: int
    gripper_closed: bool


# ---------------------------------------------------------------------------
# FakeWorldArm
# ---------------------------------------------------------------------------


class FakeWorldArm:
    """A minimal arm world for the pick-and-place scenario.

    Parameters
    ----------
    move_time:
        Default seconds each ``move_to_pose`` action takes.
    move_time_overrides:
        Per-pose overrides: ``{"grasp_pose": 10.0}`` makes the grasp
        approach take 10 s while other moves use ``move_time``.
    """

    def __init__(
        self,
        *,
        move_time: float = 0.02,
        move_time_overrides: Optional[Dict[str, float]] = None,
    ) -> None:
        self._move_time = move_time
        self._move_time_overrides: Dict[str, float] = move_time_overrides or {}

        self.node: FakeNode = FakeNode()

        # Telemetry.
        self.detect_count: int = 0
        self.compute_grasp_count: int = 0
        self.compute_grasp_input: Optional[dict] = None
        self.move_starts: List[str] = []
        self.move_completions: List[str] = []
        self.close_gripper_count: int = 0
        self.open_gripper_count: int = 0
        self.gripper_closed: bool = False

        self._register_actions()

    # ---- setup -------------------------------------------------------------

    def _register_actions(self) -> None:
        self.node.register_action("detect", self._handle_detect)
        self.node.register_action("compute_grasp", self._handle_compute_grasp)
        self.node.register_action("move_to_pose", self._handle_move_to_pose)
        self.node.register_action("gripper", self._handle_gripper)

    async def start(self) -> None:
        pass

    async def stop(self) -> None:
        pass

    # ---- action handlers ---------------------------------------------------

    def _handle_detect(self, goal: Any) -> FakeActionOutcome:
        self.detect_count += 1
        return FakeActionOutcome(
            accept=True,
            result_after=0.0,
            result=dict(DETECTED_OBJECT),
            status_on_complete=GoalStatus.SUCCEEDED,
        )

    def _handle_compute_grasp(self, goal: Any) -> FakeActionOutcome:
        self.compute_grasp_count += 1
        self.compute_grasp_input = goal
        return FakeActionOutcome(
            accept=True,
            result_after=0.0,
            result=dict(GRASP_PLAN),
            status_on_complete=GoalStatus.SUCCEEDED,
        )

    def _handle_move_to_pose(self, goal: Any) -> FakeActionOutcome:
        pose_name = goal.get("pose", "<unknown>") if isinstance(goal, dict) else "<unknown>"
        self.move_starts.append(pose_name)

        duration = self._move_time_overrides.get(pose_name, self._move_time)

        loop = asyncio.get_running_loop()
        loop.call_later(
            duration,
            lambda: self.move_completions.append(pose_name),
        )

        return FakeActionOutcome(
            accept=True,
            result_after=duration,
            result={"pose": pose_name},
            status_on_complete=GoalStatus.SUCCEEDED,
        )

    def _handle_gripper(self, goal: Any) -> FakeActionOutcome:
        closing = goal.get("close", False) if isinstance(goal, dict) else False
        if closing:
            self.close_gripper_count += 1
            self.gripper_closed = True
        else:
            self.open_gripper_count += 1
            self.gripper_closed = False

        return FakeActionOutcome(
            accept=True,
            result_after=0.0,
            result={"closed": closing},
            status_on_complete=GoalStatus.SUCCEEDED,
        )

    # ---- introspection -----------------------------------------------------

    def snapshot(self) -> ArmSnapshot:
        return ArmSnapshot(
            detect_count=self.detect_count,
            compute_grasp_count=self.compute_grasp_count,
            compute_grasp_input=self.compute_grasp_input,
            move_starts=list(self.move_starts),
            move_completions=list(self.move_completions),
            close_gripper_count=self.close_gripper_count,
            open_gripper_count=self.open_gripper_count,
            gripper_closed=self.gripper_closed,
        )
