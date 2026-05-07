"""Shared fixtures for rclpy integration tests.

These tests are skipped unless rclpy is importable. When they run,
each test gets its own rclpy context, node, and executor, so there is
no cross-test DDS state leakage.
"""

from __future__ import annotations

import asyncio
import threading
from typing import Iterator

import pytest

rclpy = pytest.importorskip("rclpy")
from rclpy.executors import SingleThreadedExecutor  # noqa: E402
from rclpy.node import Node  # noqa: E402


@pytest.fixture
def rclpy_context():
    """An isolated rclpy context per test."""
    ctx = rclpy.context.Context()
    rclpy.init(context=ctx)
    try:
        yield ctx
    finally:
        rclpy.shutdown(context=ctx)


@pytest.fixture
def spinning_node(rclpy_context) -> Iterator[Node]:
    """A Node with a background executor thread spinning it.

    This is the minimum needed for async rclpy operations
    (send_goal_async, subscription callbacks) to make progress.
    """
    node = Node("autonomy_programming_test_node", context=rclpy_context)
    executor = SingleThreadedExecutor(context=rclpy_context)
    executor.add_node(node)

    stop = threading.Event()

    def _spin() -> None:
        while not stop.is_set():
            executor.spin_once(timeout_sec=0.05)

    thread = threading.Thread(target=_spin, daemon=True)
    thread.start()
    try:
        yield node
    finally:
        stop.set()
        thread.join(timeout=2.0)
        executor.shutdown()
        node.destroy_node()
