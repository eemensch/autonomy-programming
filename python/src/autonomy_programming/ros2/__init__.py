"""ROS2 bridge for autonomy_programming.

This subpackage wraps ROS2 action clients, service clients, and topic
subscriptions as `Behavior[T]` values. It does *not* depend on rclpy
at import time: the bridge code is written against a set of Protocol
classes in `protocol.py`, and the real-rclpy adapter is an optional
import.

Typical usage (real rclpy):

    import rclpy
    from rclpy.node import Node
    from autonomy_programming.ros2 import rclpy_adapter

    rclpy.init()
    node = Node("my_behavior_node")
    actions = rclpy_adapter.adapt_node(node)

    from nav2_msgs.action import NavigateToPose
    nav_to = actions.action_client(NavigateToPose, "navigate_to_pose")
    behavior = nav_to.goal(NavigateToPose.Goal(...))
    result = await behavior.run()

Typical usage (unit tests):

    from autonomy_programming.ros2.fakes import FakeNode
    node = FakeNode()
    # ... configure fake action server ...
"""

from autonomy_programming.ros2.protocol import (
    ActionClientProtocol,
    NodeProtocol,
    SubscriptionProtocol,
    GoalHandle,
    GoalStatus,
    GoalRejected,
    ActionFailed,
)

__all__ = [
    "ActionClientProtocol",
    "NodeProtocol",
    "SubscriptionProtocol",
    "GoalHandle",
    "GoalStatus",
    "GoalRejected",
    "ActionFailed",
]
