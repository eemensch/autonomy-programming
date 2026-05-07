"""Unit tests for the ROS2 bridge, against in-memory fakes.

These tests run without ROS2 installed. They exercise every code path
of the action and condition bridges.
"""

from __future__ import annotations

import asyncio

import pytest

from autonomy_programming import BehaviorFailed, bind, fallback, pure
from autonomy_programming.ros2 import ActionFailed, GoalRejected
from autonomy_programming.ros2.actions import (
    ServerUnavailable,
    action_goal,
    action_goal_or_none,
)
from autonomy_programming.ros2.conditions import (
    NoMessageReceived,
    latest_value,
    predicate,
)
from autonomy_programming.ros2.fakes import FakeActionOutcome, FakeNode
from autonomy_programming.ros2.protocol import GoalStatus


# ---------------------------------------------------------------------------
# Action bridge tests
# ---------------------------------------------------------------------------


async def test_action_goal_success():
    node = FakeNode()

    def handle(goal):
        return FakeActionOutcome(
            accept=True,
            result_after=0.01,
            result={"pose": goal["target"]},
        )

    node.register_action("nav", handle)
    client = node.action_client(None, "nav")

    result = await action_goal(client, {"target": "door_A"}).run()
    assert result == {"pose": "door_A"}


async def test_action_goal_rejected_raises_GoalRejected():
    node = FakeNode()
    node.register_action("nav", lambda g: FakeActionOutcome(accept=False))
    client = node.action_client(None, "nav")

    with pytest.raises(GoalRejected):
        await action_goal(client, {}).run()


async def test_action_goal_aborted_raises_ActionFailed():
    node = FakeNode()
    node.register_action(
        "nav",
        lambda g: FakeActionOutcome(
            accept=True,
            result_after=0.005,
            status_on_complete=GoalStatus.ABORTED,
        ),
    )
    client = node.action_client(None, "nav")

    with pytest.raises(ActionFailed) as exc_info:
        await action_goal(client, {}).run()
    assert exc_info.value.status == GoalStatus.ABORTED


async def test_action_goal_server_unavailable():
    node = FakeNode()  # No handler registered.
    client = node.action_client(None, "nav")

    with pytest.raises(ServerUnavailable):
        await action_goal(client, {}, wait_for_server_timeout=0.05).run()


async def test_action_goal_server_available_after_delay():
    node = FakeNode()
    client = node.action_client(None, "nav")

    async def _register_later():
        await asyncio.sleep(0.02)
        node.register_action(
            "nav",
            lambda g: FakeActionOutcome(accept=True, result_after=0.0, result=42),
        )

    register_task = asyncio.create_task(_register_later())
    result = await action_goal(client, {}, wait_for_server_timeout=1.0).run()
    await register_task
    assert result == 42


async def test_action_goal_external_cancellation_cancels_server_goal():
    node = FakeNode()
    node.register_action(
        "nav",
        lambda g: FakeActionOutcome(
            accept=True,
            result_after=10.0,  # Long enough that cancellation fires first.
            result="unreachable",
        ),
    )
    client = node.action_client(None, "nav")
    behavior = action_goal(client, {})

    task = asyncio.create_task(behavior.run())
    await asyncio.sleep(0.05)
    task.cancel()
    with pytest.raises(asyncio.CancelledError):
        await task


async def test_action_goal_or_none_success():
    node = FakeNode()
    node.register_action(
        "nav", lambda g: FakeActionOutcome(accept=True, result="ok")
    )
    client = node.action_client(None, "nav")
    result = await action_goal_or_none(client, {}).run()
    assert result == "ok"


async def test_action_goal_or_none_maps_rejection_to_none():
    node = FakeNode()
    node.register_action("nav", lambda g: FakeActionOutcome(accept=False))
    client = node.action_client(None, "nav")
    result = await action_goal_or_none(client, {}).run()
    assert result is None


async def test_action_goal_or_none_does_not_swallow_cancellation():
    node = FakeNode()
    node.register_action(
        "nav",
        lambda g: FakeActionOutcome(accept=True, result_after=10.0, result=0),
    )
    client = node.action_client(None, "nav")
    task = asyncio.create_task(action_goal_or_none(client, {}).run())
    await asyncio.sleep(0.02)
    task.cancel()
    with pytest.raises(asyncio.CancelledError):
        await task


async def test_fallback_recovers_from_action_failure():
    """Composing action_goal with fallback recovers from rejection."""
    node = FakeNode()
    node.register_action("primary", lambda g: FakeActionOutcome(accept=False))
    node.register_action(
        "backup", lambda g: FakeActionOutcome(accept=True, result="backup-ok")
    )

    primary = action_goal(node.action_client(None, "primary"), {})
    backup = action_goal(node.action_client(None, "backup"), {})
    composed = fallback(primary, backup)
    assert await composed.run() == "backup-ok"


# ---------------------------------------------------------------------------
# Condition bridge tests
# ---------------------------------------------------------------------------


async def test_latest_value_returns_published_message():
    node = FakeNode()
    sub = node.subscription(None, "/battery")
    node.publish("/battery", {"percentage": 72.0})

    result = await latest_value(sub).run()
    assert result == {"percentage": 72.0}


async def test_latest_value_waits_for_first_message():
    node = FakeNode()
    sub = node.subscription(None, "/battery")

    async def _publish_later():
        await asyncio.sleep(0.03)
        node.publish("/battery", {"percentage": 50.0})

    pub_task = asyncio.create_task(_publish_later())
    result = await latest_value(
        sub, wait_timeout=1.0, poll_interval=0.005
    ).run()
    await pub_task
    assert result == {"percentage": 50.0}


async def test_latest_value_times_out_on_no_message():
    node = FakeNode()
    sub = node.subscription(None, "/battery")
    with pytest.raises(NoMessageReceived):
        await latest_value(sub, wait_timeout=0.02, poll_interval=0.005).run()


async def test_predicate_returns_false_on_no_message():
    node = FakeNode()
    sub = node.subscription(None, "/battery")
    b = predicate(sub, lambda m: m["percentage"] < 20.0)
    assert await b.run() is False


async def test_predicate_applies_to_latest_message():
    node = FakeNode()
    sub = node.subscription(None, "/battery")
    node.publish("/battery", {"percentage": 10.0})
    b = predicate(sub, lambda m: m["percentage"] < 20.0)
    assert await b.run() is True
    node.publish("/battery", {"percentage": 80.0})
    assert await b.run() is False


# ---------------------------------------------------------------------------
# Integration with bind: detected object feeds next action
# ---------------------------------------------------------------------------


async def test_detection_feeds_grasp_via_bind():
    """Classic pick-and-place: perception result flows to the grasp goal.

    No blackboard, no global state — the only coupling between
    perception and grasp is the typed bind.
    """
    node = FakeNode()
    sub = node.subscription(None, "/detections")
    node.publish("/detections", {"object": "cup", "pose": [0.3, 0.2, 0.1]})

    node.register_action(
        "grasp",
        lambda goal: FakeActionOutcome(
            accept=True, result={"grasped": goal["object"]}
        ),
    )
    grasp_client = node.action_client(None, "grasp")

    detected = latest_value(sub, wait_timeout=0.1, poll_interval=0.005)

    def go_grasp(detection: dict):
        return action_goal(grasp_client, {"object": detection["object"]})

    result = await bind(detected, go_grasp).run()
    assert result == {"grasped": "cup"}
