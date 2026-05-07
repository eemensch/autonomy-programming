"""Launch Gazebo + ros_gz_bridge for the swarm SAR demo (Phase 4b Demo C).

Usage (interactive, with GUI):
    ros2 launch gazebo_demo/launch/swarm_demo.launch.py

Usage (headless, for automated tests):
    ros2 launch gazebo_demo/launch/swarm_demo.launch.py headless:=true

This starts:
  1. Gazebo Harmonic with the swarm_search.sdf world (3 kinematic
     drones + yellow beacon + overhead camera).
  2. ros_gz_bridge forwarding (per drone X = a, b, c):
     - /drone_X/cmd_vel        (Twist, ROS -> Gazebo)
     - /model/drone_X/odometry (Odometry, Gazebo -> ROS)

The scenario is run separately via the GazeboSwarmNode +
scenario_swarm.py composition.
"""

import os

from launch import LaunchDescription
from launch.actions import (
    DeclareLaunchArgument,
    ExecuteProcess,
    OpaqueFunction,
)
from launch.substitutions import LaunchConfiguration


_DRONE_NAMES = ("x3_a", "x3_b", "x3_c")


def _bridge_topics():
    """Return the per-drone ros_gz_bridge topic argument list."""
    args = []
    for d in _DRONE_NAMES:
        # ROS -> Gazebo (twist commands consumed by MulticopterVelocityControl).
        args.append(
            f"/{d}/gazebo/command/twist"
            "@geometry_msgs/msg/Twist]gz.msgs.Twist"
        )
        # ROS -> Gazebo (boolean enable for the velocity controller).
        args.append(f"/{d}/enable@std_msgs/msg/Bool]gz.msgs.Boolean")
        # Gazebo -> ROS (odometry).
        args.append(
            f"/model/{d}/odometry"
            "@nav_msgs/msg/Odometry[gz.msgs.Odometry"
        )
    return args


def _launch_setup(context, *args, **kwargs):
    this_dir = os.path.dirname(os.path.abspath(__file__))
    default_world = os.path.normpath(
        os.path.join(this_dir, "..", "worlds", "swarm_search.sdf")
    )

    world = LaunchConfiguration("world").perform(context)
    if not world:
        world = default_world
    headless = (
        LaunchConfiguration("headless").perform(context).lower() == "true"
    )

    gz_cmd = ["gz", "sim"]
    if headless:
        gz_cmd.extend(["-s", "-r"])  # server only + auto-run on start
    gz_cmd.extend([world, "--force-version", "8"])

    gz_process = ExecuteProcess(
        cmd=gz_cmd,
        name="gazebo",
        output="screen",
    )

    bridge = ExecuteProcess(
        cmd=[
            "ros2",
            "run",
            "ros_gz_bridge",
            "parameter_bridge",
            *_bridge_topics(),
        ],
        name="ros_gz_bridge",
        output="screen",
    )

    return [gz_process, bridge]


def generate_launch_description():
    return LaunchDescription(
        [
            DeclareLaunchArgument(
                "world",
                default_value="",
                description=(
                    "Path to .sdf world file (default: swarm_search.sdf)"
                ),
            ),
            DeclareLaunchArgument(
                "headless",
                default_value="false",
                description="Run Gazebo in server-only mode (no GUI)",
            ),
            OpaqueFunction(function=_launch_setup),
        ]
    )
