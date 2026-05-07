"""GazeboArmNode: NodeProtocol over Gazebo physics for the arm demo.

The scenario code (scenario_arm.py) runs unchanged against this node.
It calls ``node.action_client(None, "move_to_pose")`` etc. and gets
back an ``ActionClientProtocol`` whose ``send_goal_async`` commands
real Gazebo joints via ros_gz_bridge.

Actions:
  * ``detect``        — returns a fixed object dict (no real vision).
  * ``compute_grasp`` — returns precomputed pose names.
  * ``move_to_pose``  — sends a JointTrajectory to the arm and waits
                        for the motion to complete.
  * ``gripper``       — sends a position command to the gripper joint.

Gazebo topics (via ros_gz_bridge):
  * ``/model/arm/joint_trajectory``  (JointTrajectory, ROS → Gazebo)
  * ``/arm/gripper/cmd``             (Double, ROS → Gazebo)

Telemetry:
  ``snapshot()`` returns an ``ArmSnapshot`` (same type as
  ``FakeWorldArm``) for assertion compatibility.

Requires a ROS 2 Jazzy environment with ros_gz_bridge running.
"""

from __future__ import annotations

import asyncio
import math
import threading
from typing import Any, Callable, Dict, List, Optional, Tuple

try:
    import rclpy
    from rclpy.executors import SingleThreadedExecutor
    from std_msgs.msg import Empty, Float64
    from trajectory_msgs.msg import JointTrajectory, JointTrajectoryPoint
    from builtin_interfaces.msg import Duration
except ImportError as e:
    raise ImportError(
        "gazebo_arm_node requires a ROS 2 environment. "
        "Source /opt/ros/<distro>/setup.bash before importing."
    ) from e

from autonomy_programming.ros2.protocol import (
    ActionClientProtocol,
    ActionFailed,
    GoalHandle,
    GoalStatus,
    NodeProtocol,
    SubscriptionProtocol,
)
from autonomy_programming.scenarios.fake_world_arm import (
    ArmSnapshot,
    DETECTED_OBJECT,
    GRASP_PLAN,
)


# ---------------------------------------------------------------------------
# Kinematics for the 3-DOF planar arm (shoulder, elbow, wrist)
# ---------------------------------------------------------------------------
# Geometry (from arm_pick_place.sdf):
#   * arm base at world (0, 0, 0.4); shoulder joint origin at (0, 0, 0.415).
#   * upper_arm L1 = 0.20 m (shoulder → elbow).
#   * forearm   L2 = 0.18 m (elbow → wrist).
#   * hand box   = 0.08 m along wrist +Z (wrist → hand bottom).
#   * fingers   = 0.06 m along hand +Z (hand bottom → fingertip).
#   * All three revolute joints rotate about +Y; when q1+q2+q3 = ±π the
#     hand +Z axis points straight down in world.
#   * box_A (cube) sits on the table at (0.28, 0, ~0.41).
#
# Motion plan (user-directed): every move is a smooth reference trajectory,
# not a single endpoint setpoint.  We sample a quintic-smoothed straight
# line in fingertip Cartesian coordinates (with the hand locked pointing
# down), run closed-form IK at each sample, and publish a dense
# JointTrajectory with zero reference velocity at both endpoints — so the
# JointTrajectoryController tracks a prescribed q(t) with an explicit
# come-to-rest at the target.  This removes the endpoint overshoot that
# plagued the one-point-endpoint formulation under PI-only control.
_BASE_Z = 0.415
_L1 = 0.20
_L2 = 0.18
_HAND_LEN = 0.08
_FINGER_LEN = 0.06

ARM_JOINT_NAMES = ["shoulder_joint", "elbow_joint", "wrist_joint"]

# Fingertip (x, z) in world for each pose; the hand is locked pointing
# straight down.  y is implicitly 0 (planar arm).
#   * pre_grasp: fingertip 3 cm above cube top → clear approach.
#   * grasp_pose: fingertip at cube mid-height → fingers straddle the cube,
#     with hand bottom 1 cm above cube top (safely clear of the table).
#   * place_pose: mirror of grasp over the green zone.
NAMED_POSES_CART: Dict[str, Tuple[float, float]] = {
    "pre_grasp":  (0.33,  0.44),
    "grasp_pose": (0.33,  0.41),
    "lift":       (0.33,  0.44),
    "place_pose": (-0.35, 0.402),
}

# Joint-space poses (used for 'home' where hand points up, not down).
NAMED_POSES_JOINT: Dict[str, Tuple[float, float, float]] = {
    "home": (0.0, 0.0, 0.0),
}


def _ik_hand_down(x: float, z: float) -> Tuple[float, float, float]:
    """Closed-form IK: fingertip at world (x, z) with the hand pointing
    straight down (q1+q2+q3 = ±π).  The sign of the orientation matches
    sign(x) so the arm bends naturally toward the target side."""
    # Wrist joint sits above the fingertip by (hand_len + finger_len).
    x_w = x
    z_w = z + _HAND_LEN + _FINGER_LEN

    dx = x_w
    dz = z_w - _BASE_Z
    D2 = dx * dx + dz * dz

    cos_q2 = (D2 - _L1 * _L1 - _L2 * _L2) / (2.0 * _L1 * _L2)
    cos_q2 = max(-1.0, min(1.0, cos_q2))
    q2_mag = math.acos(cos_q2)

    if x >= 0.0:
        q2 = q2_mag              # elbow-right branch; q1+q2+q3 =  π
        hand_total = math.pi
    else:
        q2 = -q2_mag             # elbow-left branch;  q1+q2+q3 = -π
        hand_total = -math.pi

    phi = math.atan2(dx, dz)
    alpha = math.atan2(_L2 * math.sin(q2), _L1 + _L2 * math.cos(q2))
    q1 = phi - alpha
    q3 = hand_total - q1 - q2
    return (q1, q2, q3)


def _s_curve(tau: float) -> float:
    """Quadratic deceleration profile: s(tau) = 2 tau - tau^2.  Starts at
    peak velocity (s'(0) = 2) and decelerates smoothly to rest at the
    target (s'(1) = 0).  A symmetric quintic S-curve makes the wrist
    visibly 'late' on the home→pre_grasp move — with zero start velocity
    it hardly moves for the first couple of seconds.  This front-loaded
    profile gets the hand rotating immediately while still arriving at
    the target at rest, so there is no overshoot."""
    tau = max(0.0, min(1.0, tau))
    return tau * (2.0 - tau)


def _s_curve_dot(tau: float) -> float:
    """Derivative s'(tau) = 2 - 2 tau.  Peaks at tau=0, drops to 0 at
    tau=1.  Shipped in the trajectory's velocities field for any
    controller that uses it as feedforward."""
    tau = max(0.0, min(1.0, tau))
    return 2.0 - 2.0 * tau

# Gripper positions (prismatic joint, [0, 0.03] travel).  The hand
# geometry makes the inner-edge gap 0.025 + joint, so with box_A at
# 0.02 m:
#   * open   joint=0.030 → gap 0.055 m (17.5 mm clearance per side)
#   * closed joint=0.005 → gap 0.030 m (  5 mm clearance per side)
# The closed target sits safely inside the joint limits so the
# position controller does not fight a hard stop.  Actual holding is
# done by the DetachableJoint plugin, not by pinch friction.
GRIPPER_OPEN = 0.030
GRIPPER_CLOSED = 0.005


# ---------------------------------------------------------------------------
# Internal protocol implementations (same pattern as gazebo_drone_node)
# ---------------------------------------------------------------------------


class _Subscription:
    """Latest-value subscription for synthetic topics."""

    def __init__(self) -> None:
        self._latest: Any = None
        self._has_received: bool = False

    def _receive(self, msg: Any) -> None:
        self._latest = msg
        self._has_received = True

    @property
    def latest(self) -> Any:
        return self._latest

    @property
    def has_received(self) -> bool:
        return self._has_received

    def unsubscribe(self) -> None:
        pass


class _GoalHandle:
    """GoalHandle backed by an asyncio.Task."""

    def __init__(self, task: asyncio.Task) -> None:
        self._task = task

    @property
    def accepted(self) -> bool:
        return True

    @property
    def status(self) -> int:
        if not self._task.done():
            return GoalStatus.EXECUTING
        if self._task.cancelled():
            return GoalStatus.CANCELED
        if self._task.exception():
            return GoalStatus.ABORTED
        return GoalStatus.SUCCEEDED

    async def result(self) -> Any:
        try:
            return await self._task
        except asyncio.CancelledError:
            raise
        except Exception as e:
            raise ActionFailed(GoalStatus.ABORTED, str(e)) from e

    async def cancel(self) -> None:
        if not self._task.done():
            self._task.cancel()
            try:
                await self._task
            except (asyncio.CancelledError, Exception):
                pass


class _ActionClient:
    """ActionClient that dispatches to an async handler coroutine."""

    def __init__(self, handler: Callable) -> None:
        self._handler = handler

    async def wait_for_server(self, timeout: Optional[float] = None) -> bool:
        return True

    async def send_goal_async(self, goal: Any) -> _GoalHandle:
        task = asyncio.create_task(self._handler(goal))
        return _GoalHandle(task)


# ---------------------------------------------------------------------------
# GazeboArmNode
# ---------------------------------------------------------------------------


class GazeboArmNode:
    """NodeProtocol implementation that drives a Gazebo arm.

    Uses an internal rclpy node to publish JointTrajectory messages
    (arm joints) and Float64 messages (gripper position) via
    ros_gz_bridge.

    Parameters
    ----------
    node_name:
        Name for the rclpy node.
    named_poses:
        ``{pose_name: [shoulder, elbow, wrist]}`` mapping.
        Defaults to precomputed angles for the inline arm model.
    motion_time:
        Seconds allowed for each arm trajectory to complete.
    gripper_time:
        Seconds to wait after commanding the gripper.
    """

    def __init__(
        self,
        node_name: str = "gazebo_arm_node",
        named_poses: Optional[Dict[str, List[float]]] = None,
        *,
        motion_time: float = 8.0,
        gripper_time: float = 0.5,
    ) -> None:
        # Allow tests to override with explicit joint angles; otherwise
        # we use NAMED_POSES_CART + IK for Cartesian-targeted poses and
        # NAMED_POSES_JOINT for 'home'.
        self._named_poses_joint_override = dict(named_poses) if named_poses else {}
        self._motion_time = motion_time
        self._gripper_time = gripper_time

        # Last commanded joint angles (arm is assumed to have settled at
        # this pose by the time the next move starts).  Used as the start
        # state for the next planned trajectory.
        self._last_joints: Tuple[float, float, float] = (0.0, 0.0, 0.0)

        # ---- rclpy node + executor ------------------------------------------
        if not rclpy.ok():
            rclpy.init()
        self._rclpy_node = rclpy.create_node(node_name)
        self._executor = SingleThreadedExecutor()
        self._executor.add_node(self._rclpy_node)
        self._spin_thread: Optional[threading.Thread] = None

        # ---- ROS 2 publishers -----------------------------------------------
        self._traj_pub = self._rclpy_node.create_publisher(
            JointTrajectory, "/model/arm/joint_trajectory", 10
        )
        self._gripper_pub = self._rclpy_node.create_publisher(
            Float64, "/arm/gripper/cmd", 10
        )
        self._attach_pub = self._rclpy_node.create_publisher(
            Empty, "/arm/gripper/attach", 10
        )
        self._detach_pub = self._rclpy_node.create_publisher(
            Empty, "/arm/gripper/detach", 10
        )

        # ---- Telemetry ------------------------------------------------------
        self.detect_count: int = 0
        self.compute_grasp_count: int = 0
        self.compute_grasp_input: Optional[dict] = None
        self.move_starts: List[str] = []
        self.move_completions: List[str] = []
        self.close_gripper_count: int = 0
        self.open_gripper_count: int = 0
        self.gripper_closed: bool = False

        # ---- Internal subscription registry ---------------------------------
        self._subscriptions: Dict[str, List[_Subscription]] = {}

        # ---- Action dispatch table ------------------------------------------
        self._action_handlers: Dict[str, Callable] = {
            "detect": self._handle_detect,
            "compute_grasp": self._handle_compute_grasp,
            "move_to_pose": self._handle_move_to_pose,
            "gripper": self._handle_gripper,
        }

    # ------------------------------------------------------------------
    # Lifecycle
    # ------------------------------------------------------------------

    async def start(self) -> None:
        """Start the rclpy spin thread."""
        self._spin_thread = threading.Thread(
            target=self._executor.spin, daemon=True
        )
        self._spin_thread.start()
        # Give the bridge time to establish connections.
        await asyncio.sleep(0.5)
        # Ensure the detachable joint is released at the start (the
        # DetachableJoint plugin creates the joint attached on spawn;
        # we want the cube to rest freely on the table until the
        # scenario issues close_gripper).  Publish several times — the
        # plugin only reacts on a message edge and the bridge may drop
        # the very first one while it is still establishing the link.
        for _ in range(3):
            self._detach_pub.publish(Empty())
            await asyncio.sleep(0.1)
        # Command home pose and open gripper as initial state.
        self._send_trajectory("home")
        self._send_gripper(GRIPPER_OPEN)
        await asyncio.sleep(self._motion_time)

    async def stop(
        self,
        *,
        reset_gripper: bool = True,
        reset_pose: bool = True,
    ) -> None:
        """Return to home pose and shut down.

        ``reset_gripper``: when ``True`` (default), publishes
        ``GRIPPER_OPEN`` during shutdown so the arm ends in a clean
        open state for the next run. Set to ``False`` when the
        *final gripper state* is part of what the recording needs to
        show — e.g. the py_trees bracket-totality counterexample,
        where the point is that an idiomatic tree leaves the gripper
        closed after mid-transport cancel. Re-opening here would
        overwrite that evidence.

        ``reset_pose``: when ``True`` (default), commands the arm
        back to the ``home`` joint pose. Set to ``False`` to leave
        the arm where the scenario left it — e.g. for a
        cancellation recording we want to preserve the halted pose
        on camera.
        """
        if reset_pose:
            self._send_trajectory("home")
        if reset_gripper:
            self._send_gripper(GRIPPER_OPEN)
        await asyncio.sleep(1.0)
        self._executor.shutdown()
        if self._spin_thread is not None:
            self._spin_thread.join(timeout=2.0)
        self._rclpy_node.destroy_node()

    # ------------------------------------------------------------------
    # NodeProtocol
    # ------------------------------------------------------------------

    def action_client(
        self, action_type: Any, action_name: str
    ) -> ActionClientProtocol[Any, Any]:
        handler = self._action_handlers.get(action_name)
        if handler is None:
            raise ValueError(f"Unknown action: {action_name}")
        return _ActionClient(handler)

    def subscription(
        self, msg_type: Any, topic_name: str, *, qos: int = 10
    ) -> SubscriptionProtocol[Any]:
        sub = _Subscription()
        self._subscriptions.setdefault(topic_name, []).append(sub)
        return sub

    # ------------------------------------------------------------------
    # Joint control helpers
    # ------------------------------------------------------------------

    def _target_joints(self, pose_name: str) -> Tuple[float, float, float]:
        """Resolve a pose name to target joint angles (q1, q2, q3).

        Preference order: explicit override passed to ``__init__``, then
        Cartesian target (IK, hand pointing down), then joint target
        (e.g. ``'home'``).
        """
        if pose_name in self._named_poses_joint_override:
            js = self._named_poses_joint_override[pose_name]
            return (float(js[0]), float(js[1]), float(js[2]))
        if pose_name in NAMED_POSES_CART:
            x, z = NAMED_POSES_CART[pose_name]
            return _ik_hand_down(x, z)
        if pose_name in NAMED_POSES_JOINT:
            return NAMED_POSES_JOINT[pose_name]
        raise ValueError(f"Unknown pose: {pose_name}")

    def _send_trajectory(self, pose_name: str, *, n_samples: int = 40) -> None:
        """Publish a dense reference trajectory to the named pose.

        Samples a quintic S-curve joint-space spline from the last
        commanded joint state to the target, so the controller receives
        a full q(t) reference with zero velocity at both endpoints.  The
        arm tracks an explicit plan rather than chasing a step setpoint.
        """
        q_start = self._last_joints
        q_end = self._target_joints(pose_name)

        msg = JointTrajectory()
        msg.joint_names = list(ARM_JOINT_NAMES)

        T = float(self._motion_time)
        dq = tuple(q_end[k] - q_start[k] for k in range(3))
        points: List[JointTrajectoryPoint] = []
        # i=0 anchors the trajectory at the current commanded state so the
        # controller interpolates from t=0 rather than jumping to the first
        # intermediate point.  i=n_samples is the target endpoint.
        for i in range(0, n_samples + 1):
            tau = i / float(n_samples)
            s = _s_curve(tau)
            s_dot = _s_curve_dot(tau) / T
            q = tuple(q_start[k] + s * dq[k] for k in range(3))
            qdot = tuple(s_dot * dq[k] for k in range(3))

            pt = JointTrajectoryPoint()
            pt.positions = [float(q[0]), float(q[1]), float(q[2])]
            pt.velocities = [float(qdot[0]), float(qdot[1]), float(qdot[2])]
            t_secs = tau * T
            sec = int(t_secs)
            nsec = int((t_secs - sec) * 1e9)
            pt.time_from_start = Duration(sec=sec, nanosec=nsec)
            points.append(pt)

        msg.points = points
        self._traj_pub.publish(msg)
        self._last_joints = q_end

    def _send_gripper(self, position: float) -> None:
        """Publish a position command for the gripper joint."""
        msg = Float64()
        msg.data = position
        self._gripper_pub.publish(msg)

    def freeze_mid_trajectory(
        self,
        from_pose: str,
        to_pose: str,
        fraction: float,
    ) -> None:
        """Publish a hold-at-current-position trajectory.

        Computes where the arm *should be* along the S-curve
        trajectory from ``from_pose`` to ``to_pose`` at the given
        ``fraction`` (0..1) of the nominal motion time, then commands
        that as a single waypoint with zero velocity. The controller
        abandons the prior trajectory and holds — approximating the
        physically halted pose without a joint-state subscription.
        """
        f = max(0.0, min(1.0, fraction))
        q_from = self._target_joints(from_pose)
        q_to = self._target_joints(to_pose)
        s = _s_curve(f)
        q_hold = tuple(q_from[k] + s * (q_to[k] - q_from[k]) for k in range(3))

        msg = JointTrajectory()
        msg.joint_names = list(ARM_JOINT_NAMES)
        pt = JointTrajectoryPoint()
        pt.positions = [float(q_hold[k]) for k in range(3)]
        pt.velocities = [0.0, 0.0, 0.0]
        pt.time_from_start = Duration(sec=0, nanosec=int(0.1 * 1e9))
        msg.points = [pt]
        self._traj_pub.publish(msg)
        self._last_joints = q_hold

    # ------------------------------------------------------------------
    # Action handlers
    # ------------------------------------------------------------------

    async def _handle_detect(self, goal: Any) -> dict:
        self.detect_count += 1
        # No real vision — return fixed known object.
        return dict(DETECTED_OBJECT)

    async def _handle_compute_grasp(self, goal: Any) -> dict:
        self.compute_grasp_count += 1
        self.compute_grasp_input = goal
        # Return precomputed pose plan.
        return dict(GRASP_PLAN)

    async def _handle_move_to_pose(self, goal: Any) -> dict:
        pose_name = goal.get("pose", "<unknown>") if isinstance(goal, dict) else "<unknown>"
        self.move_starts.append(pose_name)

        self._send_trajectory(pose_name)
        # Wait for the trajectory to complete + extra settling so the
        # soft PID controllers actually reach the commanded joint
        # angles before the next step (grasp, gripper close, etc.).
        # The integrator needs ~2 s to accumulate and cancel gravity
        # droop at the extended poses.
        await asyncio.sleep(self._motion_time + 4.0)

        self.move_completions.append(pose_name)
        return {"pose": pose_name}

    async def _handle_gripper(self, goal: Any) -> dict:
        closing = goal.get("close", False) if isinstance(goal, dict) else False
        if closing:
            self.close_gripper_count += 1
            self.gripper_closed = True
            # Attach BEFORE the fingers move so the DetachableJoint locks
            # the cube at its settled, table-centred pose. Closing first
            # lets finger contact nudge the cube off-axis, and the later
            # attach then freezes that perturbed pose — which manifests
            # as the cube "sliding out" during transport.
            for _ in range(3):
                self._attach_pub.publish(Empty())
                await asyncio.sleep(0.1)
            self._send_gripper(GRIPPER_CLOSED)
            await asyncio.sleep(self._gripper_time)
        else:
            self.open_gripper_count += 1
            self.gripper_closed = False
            # Release the attachment *before* the fingers open so the
            # cube does not get flicked by the opening motion.
            for _ in range(3):
                self._detach_pub.publish(Empty())
                await asyncio.sleep(0.1)
            self._send_gripper(GRIPPER_OPEN)
            await asyncio.sleep(self._gripper_time)

        return {"closed": closing}

    # ------------------------------------------------------------------
    # Telemetry
    # ------------------------------------------------------------------

    def snapshot(self) -> ArmSnapshot:
        """Return a snapshot compatible with FakeWorldArm assertions."""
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
