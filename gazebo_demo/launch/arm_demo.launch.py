"""Launch Gazebo + ros_gz_bridge for the arm pick-and-place demo.

Usage (interactive, with GUI):
    ros2 launch gazebo_demo/launch/arm_demo.launch.py

Usage (headless, for automated tests):
    ros2 launch gazebo_demo/launch/arm_demo.launch.py headless:=true

This starts:
  1. Gazebo Harmonic with the arm_pick_place.sdf world (3-DOF arm,
     prismatic gripper, table, pickup object, place zone).
  2. ros_gz_bridge forwarding:
     - /model/arm/joint_trajectory  (JointTrajectory, ROS → Gazebo)
     - /arm/gripper/cmd             (Float64 → Double, ROS → Gazebo)

The scenario itself is run separately via the GazeboArmNode +
scenario_arm.py composition.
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
        os.path.join(this_dir, "..", "worlds", "arm_pick_place.sdf")
    )

    world = LaunchConfiguration("world").perform(context)
    if not world:
        world = default_world
    headless = LaunchConfiguration("headless").perform(context).lower() == "true"

    gz_cmd = ["gz", "sim"]
    if headless:
        gz_cmd.append("-s")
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
            # ROS → Gazebo (arm joint trajectory)
            "/model/arm/joint_trajectory@trajectory_msgs/msg/JointTrajectory]gz.msgs.JointTrajectory",
            # ROS → Gazebo (gripper position command)
            "/arm/gripper/cmd@std_msgs/msg/Float64]gz.msgs.Double",
            # ROS → Gazebo (DetachableJoint attach/detach triggers)
            "/arm/gripper/attach@std_msgs/msg/Empty]gz.msgs.Empty",
            "/arm/gripper/detach@std_msgs/msg/Empty]gz.msgs.Empty",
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
                description="Path to .sdf world file (default: arm_pick_place.sdf)",
            ),
            DeclareLaunchArgument(
                "headless",
                default_value="false",
                description="Run Gazebo in server-only mode (no GUI)",
            ),
            OpaqueFunction(function=_launch_setup),
        ]
    )
