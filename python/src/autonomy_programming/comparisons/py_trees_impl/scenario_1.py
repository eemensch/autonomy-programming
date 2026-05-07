"""py_trees implementation of Scenario 1 — idiomatic defensive.

This is variant (b) from the Phase 4.3 comparison design:
"experienced py_trees user who has hit these problems before" —
not a strawman and not maximum defensiveness. Specifically:

* The root is a `Selector(memory=False)` so the battery branch can
  take over at any tick — this is the standard py_trees idiom for
  priority-based reactive switching.
* The door-attempt loop uses a `Selector(memory=True)` so a
  successfully-rejected door is not re-ticked on the next outer
  tick. This is the py_trees mechanism for encoding "try each
  alternative once" and is how a competent user would write this.
* The perception and battery-read leaves each write their result
  to the blackboard; downstream condition and action leaves read
  from it. This is py_trees' native inter-behaviour communication
  channel.

What (b) does *not* do:

* It does not wrap everything in `OneShot` / `StatusToBlackboard`
  decorators. That is the maximum-defensive variant (c), which
  will live in a separate module for the supplementary comparison.

Known structural properties (to be verified empirically by the
Phase 4.3 tests):

* **Progress.** Within a single continuous run of the door
  selector, `memory=True` prevents re-ticking a failed door. The
  naive form (memory=False) is expected to re-tick; the defensive
  form is expected *not* to. Running both quantifies the claim.
* **Chattering.** The root `Selector(memory=False)` re-evaluates
  the battery condition on every tick. An oscillating battery
  signal will flip the active branch on every flip of the test,
  sending `stop(INVALID)` to the docking subtree each time it is
  pre-empted and re-initialising it on each re-entry. Multiple
  dock invocations are expected.
* **Progress across interrupts.** When the root Selector switches
  priorities, the interrupted branch resets via `stop(INVALID)`,
  so re-entering the navigation branch starts the door Selector
  from the first child again. This is the same limitation as our
  framework's `monitor` (see RECONCILIATION.md R19) — demonstrated
  here in py_trees as a structural corollary of how priority
  switching interacts with memory.

Fixed-N door children
---------------------

We build the door Selector with a fixed maximum number of door
slots (default 4). Each `NavDoorByIndex(i)` leaf reads
`doors[i]` from the blackboard at run time; if the index is out
of range, it returns FAILURE immediately. This is the standard
py_trees pattern for "try each alternative" when the list of
alternatives is static at tree-build time.

The alternative — collapsing all door attempts into a single
custom leaf that iterates internally — is more compact but hides
the tree structure behind a Python loop, which defeats the point
of comparing a BT library against our framework. We do not use
that variant here.
"""

from __future__ import annotations

from typing import Any, List, Optional

import py_trees

from autonomy_programming.comparisons.py_trees_impl.async_bridge import (
    AsyncActionGoal,
)
from autonomy_programming.ros2.protocol import NodeProtocol


BLACKBOARD_DOORS = "doors"
BLACKBOARD_BATTERY = "battery"


# ---------------------------------------------------------------------------
# Subscription-reader leaves
# ---------------------------------------------------------------------------


class ReadTopicToBlackboard(py_trees.behaviour.Behaviour):
    """Read a `FakeNode` subscription and write its latest value to the blackboard.

    Returns RUNNING until the subscription has received at least one
    message, then SUCCESS. Subsequent re-entries (after being
    re-initialised by a parent) re-read and re-write — idempotent
    because `FakeNode` is latest-value.
    """

    def __init__(
        self,
        name: str,
        node: NodeProtocol,
        topic: str,
        blackboard_key: str,
    ) -> None:
        super().__init__(name)
        self._node = node
        self._topic = topic
        self._blackboard_key = blackboard_key

        # Create the subscription eagerly at tree-build time, not on
        # the first tick. If we deferred it to `initialise()` we
        # would miss any message `FakeNode.publish` sent between
        # `world.start()` and the first tick — `FakeNode` is not
        # latched. Real py_trees_ros integrations typically create
        # their subscriptions eagerly for exactly this reason.
        self._sub = node.subscription(None, topic)

        bb = self.attach_blackboard_client(name=name)
        bb.register_key(
            key=blackboard_key, access=py_trees.common.Access.WRITE
        )
        self._bb = bb

    def update(self) -> py_trees.common.Status:
        if self._sub is None or not self._sub.has_received:
            return py_trees.common.Status.RUNNING
        setattr(self._bb, self._blackboard_key, self._sub.latest)
        return py_trees.common.Status.SUCCESS


class BatteryLow(py_trees.behaviour.Behaviour):
    """Condition leaf: SUCCESS iff the blackboard battery is below threshold.

    FAILURE if the battery key has not yet been written or the
    reported value is at or above the threshold. This is a pure
    condition — it launches no action, only reads the blackboard.
    """

    def __init__(self, name: str, threshold: float) -> None:
        super().__init__(name)
        self._threshold = threshold
        bb = self.attach_blackboard_client(name=name)
        bb.register_key(
            key=BLACKBOARD_BATTERY, access=py_trees.common.Access.READ
        )
        self._bb = bb

    def update(self) -> py_trees.common.Status:
        try:
            msg = getattr(self._bb, BLACKBOARD_BATTERY)
        except KeyError:
            return py_trees.common.Status.FAILURE
        if not isinstance(msg, dict):
            return py_trees.common.Status.FAILURE
        percentage = msg.get("percentage")
        if percentage is None:
            return py_trees.common.Status.FAILURE
        return (
            py_trees.common.Status.SUCCESS
            if percentage < self._threshold
            else py_trees.common.Status.FAILURE
        )


# ---------------------------------------------------------------------------
# Door-index navigation leaf
# ---------------------------------------------------------------------------


class NavDoorByIndex(AsyncActionGoal):
    """Navigate through the door at the given index of the blackboard list.

    If the index is out of range at the moment the leaf starts
    running, the leaf returns FAILURE immediately without issuing
    a goal. Otherwise it defers to `AsyncActionGoal` for the
    actual send-goal / await-result plumbing.
    """

    def __init__(
        self,
        node: NodeProtocol,
        index: int,
    ) -> None:
        super().__init__(
            name=f"nav_door[{index}]",
            node=node,
            action_name="navigate_through_door",
            goal_fn=self._build_goal,
        )
        self._index = index
        self._out_of_range = False

        bb = self.attach_blackboard_client(name=self.name)
        bb.register_key(
            key=BLACKBOARD_DOORS, access=py_trees.common.Access.READ
        )
        self._bb = bb

    def _build_goal(self) -> dict:
        doors_msg = getattr(self._bb, BLACKBOARD_DOORS)
        doors: List[str] = []
        if isinstance(doors_msg, dict):
            doors = doors_msg.get("doors", []) or []
        if self._index >= len(doors):
            self._out_of_range = True
            return {}
        return {"door": doors[self._index]}

    def initialise(self) -> None:
        self._out_of_range = False
        # Peek at the list before starting the action: if the slot
        # is empty, don't even try.
        try:
            doors_msg = getattr(self._bb, BLACKBOARD_DOORS)
        except KeyError:
            doors_msg = None
        doors: List[str] = []
        if isinstance(doors_msg, dict):
            doors = doors_msg.get("doors", []) or []
        if self._index >= len(doors):
            self._out_of_range = True
            return
        super().initialise()

    def update(self) -> py_trees.common.Status:
        if self._out_of_range:
            return py_trees.common.Status.FAILURE
        return super().update()


# ---------------------------------------------------------------------------
# Action leaves
# ---------------------------------------------------------------------------


class DockAndCharge(AsyncActionGoal):
    """Dock the robot and charge. Goal payload is empty."""

    def __init__(self, node: NodeProtocol) -> None:
        super().__init__(
            name="dock_and_charge",
            node=node,
            action_name="dock_and_charge",
            goal_fn=lambda: {},
        )


# ---------------------------------------------------------------------------
# Tree builder
# ---------------------------------------------------------------------------


def build_tree(
    node: NodeProtocol,
    *,
    battery_threshold: float = 20.0,
    max_doors: int = 4,
    door_selector_memory: bool = True,
    battery_sequence_memory: bool = True,
) -> py_trees.behaviour.Behaviour:
    """Build the Scenario 1 tree in idiomatic defensive (b) form.

    Parameters
    ----------
    node:
        The `FakeNode` (or any `NodeProtocol`) to drive.
    battery_threshold:
        Percentage below which the battery branch activates.
    max_doors:
        Number of explicit `NavDoorByIndex` slots to build under
        the door selector. Slots whose index is out of range at
        run time return FAILURE.
    door_selector_memory:
        If True, the door selector uses `memory=True` — the
        sequential-try pattern the paper's (b) baseline targets.
        Setting this False produces the naive (a) form in which
        every tick re-attempts door 0; useful as a second data
        point for the progress measurement.
    battery_sequence_memory:
        If True (default), the battery branch is
        `Sequence(memory=True, [read_battery, battery_low, dock])`
        — once `dock` enters RUNNING the sequence will not re-tick
        the `battery_low` condition, so a noisy battery signal
        cannot pre-empt the docking action. This is the disciplined
        idiom that gives chattering-freedom as a compositional
        by-product. Setting this False gives the adjacent form
        `Sequence(memory=False, ...)`, which re-ticks the condition
        on every outer tick; flapping noise around the threshold
        will then cancel and re-enter `dock` repeatedly. The two
        settings let us measure how much of py_trees' chattering
        behaviour depends on this one parameter.

    Returns
    -------
    The root behaviour, ready to hand to `drive_async`.
    """
    read_doors = ReadTopicToBlackboard(
        name="perceive_doors",
        node=node,
        topic="/detected_doors",
        blackboard_key=BLACKBOARD_DOORS,
    )
    read_battery = ReadTopicToBlackboard(
        name="read_battery",
        node=node,
        topic="/battery_state",
        blackboard_key=BLACKBOARD_BATTERY,
    )

    battery_low = BatteryLow(name="battery_low", threshold=battery_threshold)
    dock = DockAndCharge(node=node)

    battery_branch = py_trees.composites.Sequence(
        name="battery_handler",
        memory=battery_sequence_memory,
        children=[read_battery, battery_low, dock],
    )

    door_children: List[py_trees.behaviour.Behaviour] = [
        NavDoorByIndex(node=node, index=i) for i in range(max_doors)
    ]
    door_selector = py_trees.composites.Selector(
        name="try_each_door",
        memory=door_selector_memory,
        children=door_children,
    )

    nav_branch = py_trees.composites.Sequence(
        name="navigation",
        memory=True,
        children=[read_doors, door_selector],
    )

    root = py_trees.composites.Selector(
        name="scenario_1_root",
        memory=False,  # reactive priority switching on every tick
        children=[battery_branch, nav_branch],
    )
    return root
