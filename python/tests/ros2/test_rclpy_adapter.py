"""End-to-end tests for the rclpy adapter.

These run against a real rclpy context. They validate that the
adapter's Protocol implementations behave the same way as the fakes
for the same scenarios, so the bridge code above them does not care
which it is talking to.

Skipped automatically if rclpy cannot be imported.
"""

from __future__ import annotations

import asyncio

import pytest

rclpy = pytest.importorskip("rclpy")
from std_msgs.msg import Float32, String  # noqa: E402

from autonomy_programming.ros2.conditions import (  # noqa: E402
    NoMessageReceived,
    latest_value,
    predicate,
)
from autonomy_programming.ros2.rclpy_adapter import adapt_node  # noqa: E402

pytestmark = pytest.mark.ros2


async def test_adapter_subscription_reads_published_message(spinning_node):
    protocol_node = adapt_node(spinning_node)
    sub = protocol_node.subscription(Float32, "/test_battery", qos=10)

    pub = spinning_node.create_publisher(Float32, "/test_battery", 10)
    # Give the DDS discovery a moment.
    await asyncio.sleep(0.2)
    msg = Float32()
    msg.data = 42.5
    pub.publish(msg)

    result = await latest_value(
        sub, wait_timeout=1.0, poll_interval=0.01
    ).run()
    assert result.data == pytest.approx(42.5)

    sub.unsubscribe()
    spinning_node.destroy_publisher(pub)


async def test_adapter_subscription_times_out_without_publisher(spinning_node):
    protocol_node = adapt_node(spinning_node)
    sub = protocol_node.subscription(String, "/nothing_here", qos=10)

    with pytest.raises(NoMessageReceived):
        await latest_value(sub, wait_timeout=0.1, poll_interval=0.01).run()

    sub.unsubscribe()


async def test_adapter_predicate_sees_latest_published_value(spinning_node):
    protocol_node = adapt_node(spinning_node)
    sub = protocol_node.subscription(Float32, "/test_pct", qos=10)
    pub = spinning_node.create_publisher(Float32, "/test_pct", 10)
    await asyncio.sleep(0.2)  # discovery

    msg = Float32()
    msg.data = 10.0
    pub.publish(msg)
    await asyncio.sleep(0.05)

    low = predicate(sub, lambda m: m.data < 20.0)
    assert await low.run() is True

    msg.data = 80.0
    pub.publish(msg)
    await asyncio.sleep(0.05)
    assert await low.run() is False

    sub.unsubscribe()
    spinning_node.destroy_publisher(pub)
