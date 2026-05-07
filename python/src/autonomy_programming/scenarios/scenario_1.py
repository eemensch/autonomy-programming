r"""Scenario 1: door navigation with battery monitoring.

The paper's running example, rewritten in the behaviour algebra.

What the scenario exercises
---------------------------

* `bind` passes the result of perception (list of detected doors) to
  the navigation step. No blackboard: the door list flows through a
  typed return value.
* `fallback` composed over a list attempts each door in sequence;
  the first that succeeds wins, the rest are not attempted. This is
  the non-reactive fallback from the paper — it means "try, then on
  BehaviorFailed try the alternative," never "keep switching based
  on a boolean test."
* `monitor` wraps the whole navigation in a one-sided reactive loop:
  while the battery is low, the navigation is interrupted and the
  recharge behaviour runs; once the recharge completes, the test is
  *not* re-checked until navigation has resumed. This is what makes
  the scenario chattering-free by construction.

Composition (in rough Haskell):

    scenario = perceive_doors >>= \doors ->
               monitor battery_low recharge (navigate_to_room doors)

    navigate_to_room []     = fail NoDoors
    navigate_to_room (d:ds) = navigate_through_door d ? navigate_to_room ds

The behaviour code below is directly translatable from this to the
Python syntax. The NodeProtocol instance it runs against may be a
`FakeWorld.node` (tests, CI) or `adapt_node(rclpy_node)` (real
deployment). The composition itself is the same either way.
"""

from __future__ import annotations

from typing import List

from autonomy_programming import (
    Behavior,
    BehaviorFailed,
    bind,
    fail,
    fallback,
    monitor,
    void,
)
from autonomy_programming.ros2.actions import action_goal
from autonomy_programming.ros2.conditions import latest_value, predicate
from autonomy_programming.ros2.protocol import NodeProtocol


# ---------------------------------------------------------------------------
# Scenario-specific error types
# ---------------------------------------------------------------------------


class NoDoorsAvailable(BehaviorFailed):
    """The perception step returned zero doors; nothing to try."""


class AllDoorsFailed(BehaviorFailed):
    """Every candidate door was attempted; none succeeded."""


# ---------------------------------------------------------------------------
# Leaf behaviours (each wraps one NodeProtocol primitive)
# ---------------------------------------------------------------------------


def perceive_doors(node: NodeProtocol) -> Behavior[List[str]]:
    """Return the most recently detected list of candidate doors.

    Reads the `/detected_doors` topic once. If no message has
    arrived after `wait_timeout`, fails with `NoDoorsAvailable`.
    """
    sub = node.subscription(None, "/detected_doors")

    base = latest_value(sub, wait_timeout=1.0, poll_interval=0.01)

    async def _factory() -> List[str]:
        msg = await base.run()
        doors = msg.get("doors", []) if isinstance(msg, dict) else []
        if not doors:
            raise NoDoorsAvailable("perception returned empty door list")
        return list(doors)

    return Behavior(_factory, name="perceive_doors")


def navigate_through_door(node: NodeProtocol, door_name: str) -> Behavior[dict]:
    """Drive the robot through a single named door."""
    client = node.action_client(None, "navigate_through_door")
    return action_goal(
        client,
        {"door": door_name},
        wait_for_server_timeout=2.0,
        name=f"navigate_through_door({door_name})",
    )


def dock_and_charge(node: NodeProtocol) -> Behavior[dict]:
    """Dock the robot and wait until the battery is full."""
    client = node.action_client(None, "dock_and_charge")
    return action_goal(
        client,
        {},
        wait_for_server_timeout=2.0,
        name="dock_and_charge",
    )


def battery_below(node: NodeProtocol, threshold: float) -> Behavior[bool]:
    """True iff the most recent `/battery_state` message is below `threshold`.

    Returns False if no battery message has been received yet — the
    monitor would otherwise spuriously think the battery was low at
    startup. The FakeWorld publishes an initial reading in `start()`
    so this branch is not actually reachable in the scenario tests,
    but it is the right default.
    """
    sub = node.subscription(None, "/battery_state")
    return predicate(
        sub,
        lambda msg: float(msg["percentage"]) < threshold,
        default_if_no_message=False,
        name=f"battery_below({threshold})",
    )


# ---------------------------------------------------------------------------
# Composite: sequential door attempts via fallback
# ---------------------------------------------------------------------------


def navigate_to_room(node: NodeProtocol, doors: List[str]) -> Behavior[dict]:
    """Try each door in order; first to succeed wins.

    Implemented as right-associated `fallback` over the list. The
    structural property is that after a door fails, the next door is
    tried *exactly once* — there is no re-ticking of earlier failed
    doors, which is exactly the BT progress problem this framework
    was designed to solve.
    """
    if not doors:
        return fail(AllDoorsFailed("no doors left to try"))

    head, *rest = doors
    return fallback(
        navigate_through_door(node, head),
        navigate_to_room(node, rest),
    )


# ---------------------------------------------------------------------------
# Top-level scenario behaviour
# ---------------------------------------------------------------------------


def scenario_1(
    node: NodeProtocol,
    *,
    battery_threshold: float = 20.0,
) -> Behavior[dict]:
    """Build the full Scenario 1 behaviour.

    Structure
    ---------

        perceive_doors >>= \\doors ->
            monitor(battery_below threshold,
                    dock_and_charge,
                    navigate_to_room doors)

    `monitor`'s one-sidedness is the chattering-freedom guarantee:
    once `dock_and_charge` starts, a noisy battery signal cannot
    interrupt it. The `predicate` inside `battery_below` is a pure
    Python function, so it is cheap to poll on the monitor's cadence.
    """

    def _after_perception(doors: List[str]) -> Behavior[dict]:
        return monitor(
            battery_below(node, battery_threshold),
            void(dock_and_charge(node)),
            navigate_to_room(node, doors),
            poll_interval=0.01,
        )

    return bind(perceive_doors(node), _after_perception)


