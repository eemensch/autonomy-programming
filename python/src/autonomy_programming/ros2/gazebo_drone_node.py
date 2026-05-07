"""GazeboDroneNode: NodeProtocol over Gazebo physics.

The scenario code (scenario_drone.py) runs unchanged against this
node.  It calls ``node.action_client(None, "fly_to")`` etc. and gets
back an ``ActionClientProtocol`` whose ``send_goal_async`` drives an
internal P-control loop against Gazebo odometry via ros_gz_bridge.

Actions:
  * ``takeoff``  — P-control climb to target altitude.
  * ``land``     — P-control return to origin and descend.
  * ``fly_to``   — P-control to named waypoint (3D position).
  * ``inspect``  — hover in place for the requested duration.

Synthetic topics:
  * ``/geofence_status`` — ``{"violated": bool}``, updated by
    ``violate_geofence()`` / ``clear_geofence()``.

Telemetry:
  ``snapshot()`` returns a ``DroneSnapshot`` (same type as
  ``FakeWorldDrone``) for assertion compatibility.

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
    from geometry_msgs.msg import Twist
    from nav_msgs.msg import Odometry
    from std_msgs.msg import Bool
except ImportError as e:
    raise ImportError(
        "gazebo_drone_node requires a ROS 2 environment. "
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
from autonomy_programming.scenarios.fake_world_drone import DroneSnapshot


# ---------------------------------------------------------------------------
# Default configuration matching drone_inspection.sdf
# ---------------------------------------------------------------------------

DEFAULT_WAYPOINTS: Dict[str, Tuple[float, float, float]] = {
    "W1": (5.0, 5.0, 2.0),
    "W2": (5.0, -5.0, 2.0),
    "W3": (-5.0, -5.0, 2.0),
    "W4": (-5.0, 5.0, 2.0),
}


# ---------------------------------------------------------------------------
# Internal protocol implementations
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
    """GoalHandle backed by an asyncio.Task running the action logic."""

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
# GazeboDroneNode
# ---------------------------------------------------------------------------


class GazeboDroneNode:
    """NodeProtocol implementation that drives Gazebo physics.

    Uses an internal rclpy node to subscribe to ``/X3/odom``
    (Odometry) and publish ``/X3/cmd_vel`` (Twist) via ros_gz_bridge.
    Actions are P-control loops, not real ROS 2 action servers.

    Parameters
    ----------
    node_name:
        Name for the rclpy node.
    waypoint_positions:
        ``{name: (x, y, z)}`` mapping.  Defaults to the four markers
        in ``drone_inspection.sdf``.
    control_period:
        Seconds between control-loop ticks (default 0.05 = 20 Hz).
    kp_xy, kp_z, kp_yaw:
        Proportional gains for position and heading.
    max_speed:
        Clamp on linear velocity magnitude (m/s).
    arrival_xy, arrival_z:
        Thresholds for declaring arrival (metres).
    hold_time:
        Seconds the drone must remain within threshold before the
        action succeeds (debounce against oscillation).
    """

    def __init__(
        self,
        node_name: str = "gazebo_drone_node",
        waypoint_positions: Optional[Dict[str, Tuple[float, float, float]]] = None,
        *,
        control_period: float = 0.05,
        kp_xy: float = 0.8,
        kp_z: float = 1.0,
        kp_yaw: float = 1.5,
        max_speed: float = 1.5,
        arrival_xy: float = 0.4,
        arrival_z: float = 0.25,
        hold_time: float = 0.3,
    ) -> None:
        self._waypoint_positions = waypoint_positions or dict(DEFAULT_WAYPOINTS)
        self._control_period = control_period
        self._kp_xy = kp_xy
        self._kp_z = kp_z
        self._kp_yaw = kp_yaw
        self._max_speed = max_speed
        self._arrival_xy = arrival_xy
        self._arrival_z = arrival_z
        self._hold_time = hold_time

        # ---- rclpy node + executor ------------------------------------------
        if not rclpy.ok():
            rclpy.init()
        self._rclpy_node = rclpy.create_node(node_name)
        self._executor = SingleThreadedExecutor()
        self._executor.add_node(self._rclpy_node)
        self._spin_thread: Optional[threading.Thread] = None

        # ---- ROS 2 pub/sub --------------------------------------------------
        # Topic names match Gazebo's native names (bridged by
        # ros_gz_bridge without remapping).
        self._cmd_pub = self._rclpy_node.create_publisher(
            Twist, "/X3/gazebo/command/twist", 10
        )
        self._enable_pub = self._rclpy_node.create_publisher(
            Bool, "/X3/enable", 10
        )
        self._odom_sub = self._rclpy_node.create_subscription(
            Odometry, "/model/x3/odometry", self._on_odom, 10
        )

        # ---- State (spin-thread writes, asyncio-thread reads) ---------------
        self._position: Tuple[float, float, float] = (0.0, 0.0, 0.0)
        self._yaw: float = 0.0
        self._odom_received: bool = False

        # ---- Continuous command loop ----------------------------------------
        # MulticopterVelocityControl requires continuous twist messages to
        # maintain altitude.  When no action is actively sending commands,
        # a background position-hold loop captures the current (x,y,z) and
        # P-controls the drone back to it at the control rate.  Actions
        # flip _active_control=True while they publish their own commands.
        # A zero twist is NOT sufficient to hold altitude — an active
        # position-hold controller is required.
        self._active_control: bool = False
        self._hold_position: Optional[Tuple[float, float, float]] = None
        self._keepalive_task: Optional[asyncio.Task] = None

        # ---- Geofence -------------------------------------------------------
        self._geofence_violated: bool = False

        # ---- Telemetry ------------------------------------------------------
        self.takeoff_count: int = 0
        self.land_count: int = 0
        self.fly_to_starts: List[str] = []
        self.fly_to_completions: List[str] = []
        self.fly_to_during_recovery: int = 0
        self.inspect_starts: List[str] = []
        self.inspect_completions: List[str] = []

        # ---- Internal subscription registry ---------------------------------
        self._subscriptions: Dict[str, List[_Subscription]] = {}

        # ---- Action dispatch table ------------------------------------------
        self._action_handlers: Dict[str, Callable] = {
            "takeoff": self._handle_takeoff,
            "land": self._handle_land,
            "fly_to": self._handle_fly_to,
            "inspect": self._handle_inspect,
        }

    # ------------------------------------------------------------------
    # Lifecycle
    # ------------------------------------------------------------------

    async def start(self) -> None:
        """Start the rclpy spin thread and wait for odometry."""
        self._spin_thread = threading.Thread(
            target=self._executor.spin, daemon=True
        )
        self._spin_thread.start()
        self._publish_geofence()

        deadline = 30.0
        elapsed = 0.0
        while not self._odom_received and elapsed < deadline:
            await asyncio.sleep(0.1)
            elapsed += 0.1
        if not self._odom_received:
            raise RuntimeError(
                "No odometry received within 30 s — is Gazebo running "
                "with ros_gz_bridge?"
            )

        # Enable MulticopterVelocityControl so it responds to twist commands.
        msg = Bool()
        msg.data = True
        self._enable_pub.publish(msg)

        # Start the keepalive loop that sends continuous hover commands
        # when no action is actively controlling.
        self._keepalive_task = asyncio.create_task(self._keepalive_loop())

    async def stop(self) -> None:
        """Cancel keepalive, disable motors, then shut down rclpy resources."""
        if self._keepalive_task is not None:
            self._keepalive_task.cancel()
            try:
                await self._keepalive_task
            except asyncio.CancelledError:
                pass
        self._send_hover()
        msg = Bool()
        msg.data = False
        self._enable_pub.publish(msg)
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
        if topic_name == "/geofence_status":
            sub._receive({"violated": self._geofence_violated})
        return sub

    # ------------------------------------------------------------------
    # Geofence control
    # ------------------------------------------------------------------

    def violate_geofence(self) -> None:
        """Manually trigger a geofence violation."""
        self._geofence_violated = True
        self._publish_geofence()

    def clear_geofence(self) -> None:
        """Manually clear a geofence violation."""
        self._geofence_violated = False
        self._publish_geofence()

    def _publish_geofence(self) -> None:
        msg = {"violated": self._geofence_violated}
        for sub in self._subscriptions.get("/geofence_status", []):
            sub._receive(msg)

    # ------------------------------------------------------------------
    # Odometry callback (runs in rclpy spin thread)
    # ------------------------------------------------------------------

    def _on_odom(self, msg: Odometry) -> None:
        p = msg.pose.pose.position
        self._position = (p.x, p.y, p.z)
        q = msg.pose.pose.orientation
        self._yaw = _yaw_from_quaternion(q)
        self._odom_received = True

    # ------------------------------------------------------------------
    # P-controller
    # ------------------------------------------------------------------

    async def _fly_to_position(
        self, tx: float, ty: float, tz: float
    ) -> None:
        """P-control to ``(tx, ty, tz)``.  Returns after hold-time."""
        self._active_control = True
        try:
            in_threshold_since: Optional[float] = None
            loop = asyncio.get_event_loop()

            while True:
                x, y, z = self._position
                dx, dy, dz = tx - x, ty - y, tz - z
                dist_xy = math.sqrt(dx * dx + dy * dy)
                dist_z = abs(dz)

                arrived = dist_xy < self._arrival_xy and dist_z < self._arrival_z

                if arrived:
                    now = loop.time()
                    if in_threshold_since is None:
                        in_threshold_since = now
                    elif now - in_threshold_since >= self._hold_time:
                        return
                else:
                    in_threshold_since = None

                # World-frame velocity
                vx_w = self._kp_xy * dx
                vy_w = self._kp_xy * dy
                vz = self._kp_z * dz

                # Clamp horizontal speed
                speed_xy = math.sqrt(vx_w * vx_w + vy_w * vy_w)
                if speed_xy > self._max_speed:
                    scale = self._max_speed / speed_xy
                    vx_w *= scale
                    vy_w *= scale
                vz = max(-self._max_speed, min(self._max_speed, vz))

                # Fly with fixed heading (no yaw commanding).  Yawing
                # while translating couples with attitude control and
                # destabilises thrust, causing altitude loss — keeping
                # yaw_rate at zero lets the drone strafe to the target.
                yaw_rate = 0.0

                # Body-frame transform
                vx_b, vy_b = _world_to_body(vx_w, vy_w, self._yaw)

                self._send_twist(vx_b, vy_b, vz, yaw_rate)
                await asyncio.sleep(self._control_period)
        finally:
            self._active_control = False

    def _send_twist(
        self, vx: float, vy: float, vz: float, yaw_rate: float
    ) -> None:
        msg = Twist()
        msg.linear.x = vx
        msg.linear.y = vy
        msg.linear.z = vz
        msg.angular.z = yaw_rate
        self._cmd_pub.publish(msg)

    def _send_hover(self) -> None:
        self._send_twist(0.0, 0.0, 0.0, 0.0)

    async def _keepalive_loop(self) -> None:
        """Active position-hold when no action is driving commands.

        Captures the current position on entry to idle and P-controls
        the drone back to it at the control rate.  MulticopterVelocity-
        Control does NOT hold altitude at zero twist — the controller
        needs a non-zero velocity command whenever the drone drifts.
        """
        while True:
            if self._active_control:
                # Action owns the command stream; release the captured hold.
                self._hold_position = None
            else:
                if self._hold_position is None:
                    self._hold_position = self._position
                self._publish_hold()
            await asyncio.sleep(self._control_period)

    def _publish_hold(self) -> None:
        """P-control one step toward the captured hold position."""
        assert self._hold_position is not None
        tx, ty, tz = self._hold_position
        x, y, z = self._position
        dx, dy, dz = tx - x, ty - y, tz - z

        vx_w = self._kp_xy * dx
        vy_w = self._kp_xy * dy
        vz = self._kp_z * dz

        speed_xy = math.sqrt(vx_w * vx_w + vy_w * vy_w)
        if speed_xy > self._max_speed:
            scale = self._max_speed / speed_xy
            vx_w *= scale
            vy_w *= scale
        vz = max(-self._max_speed, min(self._max_speed, vz))

        vx_b, vy_b = _world_to_body(vx_w, vy_w, self._yaw)
        self._send_twist(vx_b, vy_b, vz, 0.0)

    # ------------------------------------------------------------------
    # Action handlers
    # ------------------------------------------------------------------

    async def _handle_takeoff(self, goal: Any) -> dict:
        self.takeoff_count += 1
        alt = goal.get("altitude", 2.0) if isinstance(goal, dict) else 2.0
        x, y, _ = self._position
        await self._fly_to_position(x, y, alt)
        return {"altitude": alt}

    async def _handle_land(self, goal: Any) -> dict:
        self.land_count += 1
        await self._fly_to_position(0.0, 0.0, 0.5)
        await self._fly_to_position(0.0, 0.0, 0.08)
        self._send_hover()
        return {}

    async def _handle_fly_to(self, goal: Any) -> dict:
        name = goal.get("waypoint") if isinstance(goal, dict) else None
        self.fly_to_starts.append(name or "<unknown>")
        if self._geofence_violated:
            self.fly_to_during_recovery += 1

        target = self._waypoint_positions.get(name)
        if target is None:
            raise ValueError(f"Unknown waypoint: {name}")

        await self._fly_to_position(*target)
        self.fly_to_completions.append(name or "<unknown>")
        return {"waypoint": name}

    async def _handle_inspect(self, goal: Any) -> dict:
        name = (
            goal.get("waypoint", "<unknown>")
            if isinstance(goal, dict)
            else "<unknown>"
        )
        duration = goal.get("duration", 0.5) if isinstance(goal, dict) else 0.5
        self.inspect_starts.append(name)

        # Keepalive position-hold keeps the drone stationary during inspect.
        await asyncio.sleep(duration)

        self.inspect_completions.append(name)
        return {"waypoint": name, "inspected": True}

    # ------------------------------------------------------------------
    # Telemetry
    # ------------------------------------------------------------------

    @property
    def position(self) -> Tuple[float, float, float]:
        """Current (x, y, z) from odometry."""
        return self._position

    def snapshot(self) -> DroneSnapshot:
        """Return a snapshot compatible with FakeWorldDrone assertions."""
        return DroneSnapshot(
            takeoff_count=self.takeoff_count,
            land_count=self.land_count,
            fly_to_starts=list(self.fly_to_starts),
            fly_to_completions=list(self.fly_to_completions),
            fly_to_during_recovery=self.fly_to_during_recovery,
            inspect_starts=list(self.inspect_starts),
            inspect_completions=list(self.inspect_completions),
            geofence_violated=self._geofence_violated,
        )


# ---------------------------------------------------------------------------
# Pure math helpers (module-level for testability)
# ---------------------------------------------------------------------------


def _yaw_from_quaternion(q: Any) -> float:
    """Extract yaw (rotation about Z) from a quaternion message."""
    siny = 2.0 * (q.w * q.z + q.x * q.y)
    cosy = 1.0 - 2.0 * (q.y * q.y + q.z * q.z)
    return math.atan2(siny, cosy)


def _normalize_angle(a: float) -> float:
    """Wrap angle to (-pi, pi]."""
    return (a + math.pi) % (2.0 * math.pi) - math.pi


def _world_to_body(
    vx_w: float, vy_w: float, yaw: float
) -> Tuple[float, float]:
    """Rotate a world-frame (vx, vy) into body frame given yaw."""
    c, s = math.cos(yaw), math.sin(yaw)
    return c * vx_w + s * vy_w, -s * vx_w + c * vy_w
