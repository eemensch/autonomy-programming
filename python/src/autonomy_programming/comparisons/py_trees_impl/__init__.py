"""py_trees comparative implementation of the scenarios.

Named `py_trees_impl` (not `py_trees`) to avoid shadowing the
installed `py_trees` package.

Design notes
------------

py_trees is synchronous: each tree `tick` is a blocking call that
walks the tree bottom-up, and behaviours return one of SUCCESS /
FAILURE / RUNNING. Our `FakeWorld` exposes asynchronous action
clients (matching the rclpy action API). Bridging the two requires
a leaf-level adapter that owns an `asyncio.Task` per action call
and polls it across ticks. `async_bridge.py` provides this adapter
plus an async tick-loop driver.

The adapter is not a contrivance for this project — it mirrors the
pattern used by real py_trees_ros integrations that call into
`rclpy.action.ActionClient`. We depart from py_trees_ros only in
talking to a `FakeNode` rather than a real rclpy node, so the same
scenario composition can run in the comparison suite without a
live ROS2 setup.

Tick cadence
------------

The driver ticks at 20 Hz (50 ms period) by default. This matches
`autonomy_programming.reactive.DEFAULT_POLL_INTERVAL` so the two
implementations observe the same world at the same rate. Any
difference in behaviour is then a difference in the *algebra*,
not a difference in timing resolution. Stating this explicitly is
part of the fair-comparison methodology.
"""
