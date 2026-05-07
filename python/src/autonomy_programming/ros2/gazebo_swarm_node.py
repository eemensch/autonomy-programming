"""GazeboSwarmNode: NodeProtocol facade for the multi-drone swarm SAR demo.

Wraps a single rclpy node that drives three multicopter drones in
``swarm_search.sdf`` -- ``x3_a`` (red sector marker), ``x3_b`` (green
sector marker), and ``x3_c`` (blue sector marker). Each drone is an
X3 UAV (Gazebo Fuel) with full multicopter motor + velocity control
physics, namespace-overridden so the three command topic streams are
independent. Each drone is exposed as its own ``NodeProtocol`` via
``GazeboSwarmNode.nodes``; the scenario_swarm composition runs
unchanged against this list.

Topics (per drone X = a, b, c):
  ROS -> Gazebo  : /x3_X/gazebo/command/twist  (geometry_msgs/Twist)
  ROS -> Gazebo  : /x3_X/enable                (std_msgs/Bool)
  Gazebo -> ROS  : /model/x3_X/odometry        (nav_msgs/Odometry)

Actions (exposed by every per-drone NodeProtocol):
  * takeoff -- arm motors and climb to target altitude.
  * land    -- descend to ground level.
  * fly_to  -- move to a 2D waypoint at fixed altitude.
  * scan    -- hover briefly, then succeed if beacon within
    ``sensor_range`` of the goal (x, y), else abort. The beacon
    position is configurable via ``set_beacon_position``.

The control discipline mirrors ``gazebo_drone_node.py``:
``MulticopterVelocityControl`` requires continuous twist messages
to maintain altitude, so each drone has a keepalive position-hold
loop that owns the cmd stream when no action is active.

Requires a ROS 2 Jazzy environment with ros_gz_bridge running.
"""

from __future__ import annotations

import asyncio
import math
import threading
from dataclasses import dataclass, field
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

try:
    import rclpy
    from rclpy.executors import SingleThreadedExecutor
    from geometry_msgs.msg import Twist
    from nav_msgs.msg import Odometry
    from std_msgs.msg import Bool
except ImportError as e:
    raise ImportError(
        "gazebo_swarm_node requires a ROS 2 environment. "
        "Source /opt/ros/<distro>/setup.bash before importing."
    ) from e

from autonomy_programming.ros2.protocol import (
    ActionClientProtocol,
    ActionFailed,
    GoalStatus,
    NodeProtocol,
    SubscriptionProtocol,
)


# ---------------------------------------------------------------------------
# Configuration
# ---------------------------------------------------------------------------


DEFAULT_DRONE_NAMES = ("x3_a", "x3_b", "x3_c")
DEFAULT_INITIAL_POSITIONS = {
    "x3_a": (-9.0, 0.0, 0.5),
    "x3_b": (0.0, 0.0, 0.5),
    "x3_c": (-6.0, -2.5, 0.5),
}


# ---------------------------------------------------------------------------
# Per-drone telemetry
# ---------------------------------------------------------------------------


@dataclass
class DroneTelemetry:
    name: str
    takeoff_count: int
    land_count: int
    fly_to_starts: List[str]
    scan_starts: List[str]
    scan_detections: List[str]
    command_times: List[float]


@dataclass
class SwarmSnapshot:
    drones: Dict[str, DroneTelemetry]


# ---------------------------------------------------------------------------
# Internal protocol implementations (mirror gazebo_drone_node patterns)
# ---------------------------------------------------------------------------


class _Subscription:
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
    def __init__(self, handler: Callable) -> None:
        self._handler = handler

    async def wait_for_server(self, timeout: Optional[float] = None) -> bool:
        return True

    async def send_goal_async(self, goal: Any) -> _GoalHandle:
        task = asyncio.create_task(self._handler(goal))
        return _GoalHandle(task)


# ---------------------------------------------------------------------------
# Per-drone controller
# ---------------------------------------------------------------------------


class _DroneController:
    """Owns one drone's pub/sub + P-control loop.

    Action handlers run as asyncio tasks owned by ``_GoalHandle``;
    they read shared position state populated by the rclpy spin
    thread and publish twist commands.
    """

    def __init__(
        self,
        rclpy_node,
        drone_name: str,
        initial_position: Tuple[float, float, float],
        *,
        control_period: float = 0.05,
        kp_xy: float = 0.8,
        kp_z: float = 1.0,
        max_speed: float = 1.5,
        arrival_xy: float = 0.4,
        arrival_z: float = 0.25,
        hold_time: float = 0.2,
        scan_hover_time: float = 0.3,
    ) -> None:
        self.name = drone_name
        self._initial_position = initial_position
        self._control_period = control_period
        self._kp_xy = kp_xy
        self._kp_z = kp_z
        self._max_speed = max_speed
        self._arrival_xy = arrival_xy
        self._arrival_z = arrival_z
        self._hold_time = hold_time
        self._scan_hover_time = scan_hover_time

        self._rclpy_node = rclpy_node

        # Pub/sub on per-drone topics (multicopter pattern).
        self._cmd_pub = rclpy_node.create_publisher(
            Twist, f"/{drone_name}/gazebo/command/twist", 10
        )
        self._enable_pub = rclpy_node.create_publisher(
            Bool, f"/{drone_name}/enable", 10
        )
        self._odom_sub = rclpy_node.create_subscription(
            Odometry,
            f"/model/{drone_name}/odometry",
            self._on_odom,
            10,
        )

        # State (spin-thread writes, asyncio-thread reads).
        self._position: Tuple[float, float, float] = initial_position
        self._odom_received: bool = False

        # Active-control flag (action ownership of cmd_vel stream).
        self._active_control: bool = False
        self._hold_position: Optional[Tuple[float, float, float]] = None
        self._keepalive_task: Optional[asyncio.Task] = None

        # Telemetry.
        self.takeoff_count: int = 0
        self.land_count: int = 0
        self.fly_to_starts: List[str] = []
        self.scan_starts: List[str] = []
        self.scan_detections: List[str] = []
        self.command_times: List[float] = []

        # Beacon configuration (set by parent GazeboSwarmNode).
        self.beacon_position: Tuple[float, float, float] = (0.0, 0.0, 0.5)
        self.sensor_range: float = 2.0

    @property
    def odom_received(self) -> bool:
        return self._odom_received

    # ---- callbacks -------------------------------------------------------

    def _on_odom(self, msg: Odometry) -> None:
        p = msg.pose.pose.position
        self._position = (p.x, p.y, p.z)
        self._odom_received = True

    # ---- async helpers ---------------------------------------------------

    async def start_keepalive(self) -> None:
        # Enable the multicopter velocity controller before any twist
        # commands are published.
        msg = Bool()
        msg.data = True
        self._enable_pub.publish(msg)
        self._keepalive_task = asyncio.create_task(self._keepalive_loop())

    async def stop_keepalive(self) -> None:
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

    async def _keepalive_loop(self) -> None:
        """Hold position when no action owns the command stream."""
        while True:
            if self._active_control:
                self._hold_position = None
            else:
                if self._hold_position is None:
                    self._hold_position = self._position
                self._publish_hold()
            await asyncio.sleep(self._control_period)

    def _publish_hold(self) -> None:
        assert self._hold_position is not None
        tx, ty, tz = self._hold_position
        x, y, z = self._position
        self._send_step(tx - x, ty - y, tz - z)

    async def _fly_to_position(
        self, tx: float, ty: float, tz: float
    ) -> None:
        self._active_control = True
        try:
            in_threshold_since: Optional[float] = None
            loop = asyncio.get_event_loop()
            while True:
                x, y, z = self._position
                dx, dy, dz = tx - x, ty - y, tz - z
                dist_xy = math.sqrt(dx * dx + dy * dy)
                dist_z = abs(dz)
                arrived = (
                    dist_xy < self._arrival_xy and dist_z < self._arrival_z
                )
                if arrived:
                    now = loop.time()
                    if in_threshold_since is None:
                        in_threshold_since = now
                    elif now - in_threshold_since >= self._hold_time:
                        return
                else:
                    in_threshold_since = None
                self._send_step(dx, dy, dz)
                await asyncio.sleep(self._control_period)
        finally:
            self._active_control = False

    def _send_step(self, dx: float, dy: float, dz: float) -> None:
        vx = self._kp_xy * dx
        vy = self._kp_xy * dy
        vz = self._kp_z * dz
        speed_xy = math.sqrt(vx * vx + vy * vy)
        if speed_xy > self._max_speed:
            scale = self._max_speed / speed_xy
            vx *= scale
            vy *= scale
        vz = max(-self._max_speed, min(self._max_speed, vz))
        msg = Twist()
        msg.linear.x = vx
        msg.linear.y = vy
        msg.linear.z = vz
        self._cmd_pub.publish(msg)

    def _send_hover(self) -> None:
        msg = Twist()
        self._cmd_pub.publish(msg)

    # ---- action handlers -------------------------------------------------

    async def handle_takeoff(self, goal: Any) -> dict:
        self.takeoff_count += 1
        loop = asyncio.get_running_loop()
        self.command_times.append(loop.time())
        alt = goal.get("altitude", 2.0) if isinstance(goal, dict) else 2.0
        x, y, _ = self._position
        await self._fly_to_position(x, y, alt)
        return {"altitude": alt}

    async def handle_land(self, goal: Any) -> dict:
        self.land_count += 1
        loop = asyncio.get_running_loop()
        self.command_times.append(loop.time())
        x, y, _ = self._position
        await self._fly_to_position(x, y, 0.5)
        self._send_hover()
        return {}

    async def handle_fly_to(self, goal: Any) -> dict:
        wp = goal.get("waypoint", "<unknown>") if isinstance(goal, dict) else "<unknown>"
        tx = goal.get("x", 0.0) if isinstance(goal, dict) else 0.0
        ty = goal.get("y", 0.0) if isinstance(goal, dict) else 0.0
        self.fly_to_starts.append(wp)
        loop = asyncio.get_running_loop()
        self.command_times.append(loop.time())
        _, _, cz = self._position
        await self._fly_to_position(tx, ty, cz)
        return {"waypoint": wp}

    async def handle_scan(self, goal: Any) -> dict:
        wp = goal.get("waypoint", "<unknown>") if isinstance(goal, dict) else "<unknown>"
        self.scan_starts.append(wp)
        loop = asyncio.get_running_loop()
        self.command_times.append(loop.time())
        # Hover briefly to settle.
        await asyncio.sleep(self._scan_hover_time)
        bx, by, _ = self.beacon_position
        x, y, _ = self._position
        distance = math.hypot(x - bx, y - by)
        if distance <= self.sensor_range:
            self.scan_detections.append(wp)
            return {"waypoint": wp, "detected": True}
        # Failure: ABORTED so action_goal raises ActionFailed
        # (a BehaviorFailed) for fallback's next branch to try.
        raise RuntimeError(f"beacon not detected at {wp}")


# ---------------------------------------------------------------------------
# Per-drone NodeProtocol facade
# ---------------------------------------------------------------------------


class _DroneNodeFacade:
    """NodeProtocol that routes action_client(name) to one drone's handlers."""

    def __init__(self, controller: _DroneController) -> None:
        self._c = controller

    def action_client(
        self, action_type: Any, action_name: str
    ) -> ActionClientProtocol[Any, Any]:
        if action_name == "takeoff":
            return _ActionClient(self._c.handle_takeoff)
        if action_name == "land":
            return _ActionClient(self._c.handle_land)
        if action_name == "fly_to":
            return _ActionClient(self._c.handle_fly_to)
        if action_name == "scan":
            return _ActionClient(self._c.handle_scan)
        raise ValueError(f"Unknown action: {action_name}")

    def subscription(
        self, msg_type: Any, topic_name: str, *, qos: int = 10
    ) -> SubscriptionProtocol[Any]:
        # The swarm scenario does not use subscriptions; stub for
        # interface compatibility.
        return _Subscription()


# ---------------------------------------------------------------------------
# GazeboSwarmNode -- top-level driver
# ---------------------------------------------------------------------------


class GazeboSwarmNode:
    """3-drone swarm driver with one shared rclpy node and executor.

    Parameters
    ----------
    node_name
        Name for the rclpy node.
    drone_names
        Iterable of drone identifiers. Default: ``("drone_a", "drone_b",
        "drone_c")``. Topic names follow the pattern ``/{name}/cmd_vel``
        and ``/model/{name}/odometry`` (matching ``swarm_search.sdf``).
    beacon_position
        Initial beacon (x, y, z). Used by ``handle_scan`` to determine
        whether a scan succeeds. ``set_beacon_position`` can be called
        before ``start()`` to override.
    sensor_range
        Detection radius for ``handle_scan``.
    """

    def __init__(
        self,
        node_name: str = "gazebo_swarm_node",
        drone_names: Sequence[str] = DEFAULT_DRONE_NAMES,
        *,
        beacon_position: Tuple[float, float, float] = (0.0, 0.0, 0.5),
        sensor_range: float = 2.0,
        initial_positions: Optional[
            Dict[str, Tuple[float, float, float]]
        ] = None,
    ) -> None:
        if not rclpy.ok():
            rclpy.init()
        self._rclpy_node = rclpy.create_node(node_name)
        self._executor = SingleThreadedExecutor()
        self._executor.add_node(self._rclpy_node)
        self._spin_thread: Optional[threading.Thread] = None

        positions = (
            dict(initial_positions)
            if initial_positions is not None
            else {
                n: DEFAULT_INITIAL_POSITIONS.get(n, (0.0, 0.0, 1.0))
                for n in drone_names
            }
        )
        self._controllers: Dict[str, _DroneController] = {
            n: _DroneController(
                self._rclpy_node, n, positions.get(n, (0.0, 0.0, 1.0))
            )
            for n in drone_names
        }
        self._drone_names: List[str] = list(drone_names)

        for c in self._controllers.values():
            c.beacon_position = beacon_position
            c.sensor_range = sensor_range

        self._facades: List[_DroneNodeFacade] = [
            _DroneNodeFacade(self._controllers[n]) for n in self._drone_names
        ]

    # ---- lifecycle ---------------------------------------------------------

    async def start(self, *, odom_timeout: float = 30.0) -> None:
        """Start spin thread, wait for first odometry from each drone."""
        self._spin_thread = threading.Thread(
            target=self._executor.spin, daemon=True
        )
        self._spin_thread.start()

        deadline = odom_timeout
        elapsed = 0.0
        while elapsed < deadline:
            if all(c.odom_received for c in self._controllers.values()):
                break
            await asyncio.sleep(0.1)
            elapsed += 0.1
        if elapsed >= deadline:
            missing = [
                n
                for n, c in self._controllers.items()
                if not c.odom_received
            ]
            raise RuntimeError(
                f"No odometry received from {missing} within "
                f"{odom_timeout}s -- is Gazebo running with ros_gz_bridge?"
            )
        for c in self._controllers.values():
            await c.start_keepalive()

    async def stop(self) -> None:
        for c in self._controllers.values():
            await c.stop_keepalive()
        self._executor.shutdown()
        if self._spin_thread is not None:
            self._spin_thread.join(timeout=2.0)
        self._rclpy_node.destroy_node()

    # ---- public surface ---------------------------------------------------

    @property
    def nodes(self) -> List[NodeProtocol]:
        """Per-drone NodeProtocol facades, in deterministic order."""
        return list(self._facades)

    @property
    def drone_names(self) -> List[str]:
        return list(self._drone_names)

    def set_beacon_position(
        self, x: float, y: float, z: float = 0.5
    ) -> None:
        """Update the beacon position seen by all drones' ``scan`` action.

        Call before ``start()`` (or between mission runs) to choose
        which drones can detect.
        """
        for c in self._controllers.values():
            c.beacon_position = (x, y, z)

    def snapshot(self) -> SwarmSnapshot:
        return SwarmSnapshot(
            drones={
                n: DroneTelemetry(
                    name=n,
                    takeoff_count=c.takeoff_count,
                    land_count=c.land_count,
                    fly_to_starts=list(c.fly_to_starts),
                    scan_starts=list(c.scan_starts),
                    scan_detections=list(c.scan_detections),
                    command_times=list(c.command_times),
                )
                for n, c in self._controllers.items()
            }
        )
