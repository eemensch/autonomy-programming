"""Launch Gazebo + ros_gz_bridge for the drone inspection demo.

Usage (interactive, with GUI):
    ros2 launch gazebo_demo/launch/drone_demo.launch.py

Usage (headless, for automated tests):
    ros2 launch gazebo_demo/launch/drone_demo.launch.py headless:=true

This starts:
  1. Gazebo Harmonic with the drone_inspection.sdf world (X3 UAV,
     waypoint markers, geofence walls).
  2. ros_gz_bridge forwarding:
     - /X3/gazebo/command/twist  (Twist, ROS → Gazebo)
     - /model/x3/odometry        (Odometry, Gazebo → ROS)

The scenario itself is run separately via the GazeboDroneNode +
scenario_drone.py composition.
"""

import os

from launch import LaunchDescription
from launch.actions import (
    DeclareLaunchArgument,
    ExecuteProcess,
    OpaqueFunction,
)
from launch.substitutions import LaunchConfiguration


def _launch_setup(context, *args, **kwargs):
    this_dir = os.path.dirname(os.path.abspath(__file__))
    default_world = os.path.normpath(
        os.path.join(this_dir, "..", "worlds", "drone_inspection.sdf")
    )

    world = LaunchConfiguration("world").perform(context)
    if not world:
        world = default_world
    headless = LaunchConfiguration("headless").perform(context).lower() == "true"

    # Gazebo command
    gz_cmd = ["gz", "sim"]
    if headless:
        gz_cmd.append("-s")  # server only, no GUI
    gz_cmd.extend([world, "--force-version", "8"])

    gz_process = ExecuteProcess(
        cmd=gz_cmd,
        name="gazebo",
        output="screen",
    )

    # ros_gz_bridge: forward velocity commands and odometry
    bridge = ExecuteProcess(
        cmd=[
            "ros2",
            "run",
            "ros_gz_bridge",
            "parameter_bridge",
            # ROS → Gazebo (velocity commands)
            "/X3/gazebo/command/twist@geometry_msgs/msg/Twist]gz.msgs.Twist",
            # ROS → Gazebo (enable multicopter velocity control)
            "/X3/enable@std_msgs/msg/Bool]gz.msgs.Boolean",
            # Gazebo → ROS (odometry)
            "/model/x3/odometry@nav_msgs/msg/Odometry[gz.msgs.Odometry",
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
                description="Path to .sdf world file (default: drone_inspection.sdf)",
            ),
            DeclareLaunchArgument(
                "headless",
                default_value="false",
                description="Run Gazebo in server-only mode (no GUI)",
            ),
            OpaqueFunction(function=_launch_setup),
        ]
    )
