r"""Scenario 2: patrol loop with a safety interrupt.

The scenario exercises a different slice of the framework than
Scenario 1:

* `sequence` composes a list of waypoint goals into one pass. Each
  waypoint is visited exactly once per pass — the progress property
  `>>` gives us for free, which a BT Sequence node does not.
* `bracket` wraps the entire patrol in an acquire/release pair for
  a camera resource. The release is guaranteed to run on any exit
  path: successful completion, `BehaviorFailed`, or external
  cancellation. Critically, it runs *exactly once* even though the
  monitor may restart the patrol task many times internally.
* `monitor` provides a one-sided reactive interrupt: while the
  patrol runs, `/safety_clear` is polled; if it flips to False, the
  current patrol task is cancelled and `wait_until_clear` runs to
  completion (the one-sidedness means a flapping safety signal
  cannot interrupt the wait). When the wait returns, the monitor
  loop restarts the patrol task from scratch.

Composition (rough Haskell):

    scenario = bracket acquire_camera release_camera $ \cam ->
                 monitor safety_tripped wait_until_clear patrol_pass

    patrol_pass = goto A >> goto B >> goto C >> goto D

Known limitation (see RECONCILIATION.md R19)
---------------------------------------------

After a safety-induced interrupt, `monitor` restarts the patrol
task from the top: the robot re-visits waypoint A even if it was
already past B when the trip happened. This is the *current*
semantics of `monitor` — it treats its task as an opaque
`Behavior[A]` and has no notion of where that behaviour was when
cancelled.

For realistic patrol semantics the robot should *resume* at the
next unvisited waypoint. That requires a primitive that (a)
preserves the patrol state across interrupts and (b) exposes a
well-defined notion of "the step we stopped at". Scenario 2b will
demonstrate such a primitive once it lands in the core library.

Scenario 2 encodes the restart-from-top behaviour as a test so the
limitation is visible, not implicit.
"""

from __future__ import annotations

import asyncio
from typing import Any, List

from autonomy_programming import (
    Behavior,
    bracket,
    monitor,
    sequence,
    void,
)
from autonomy_programming.ros2.actions import action_goal
from autonomy_programming.ros2.conditions import predicate
from autonomy_programming.ros2.protocol import NodeProtocol


# ---------------------------------------------------------------------------
# Leaf behaviours
# ---------------------------------------------------------------------------


def goto_waypoint(node: NodeProtocol, waypoint: str) -> Behavior[dict]:
    """Drive to one named waypoint."""
    client = node.action_client(None, "goto_waypoint")
    return action_goal(
        client,
        {"waypoint": waypoint},
        wait_for_server_timeout=2.0,
        name=f"goto_waypoint({waypoint})",
    )


def acquire_camera(node: NodeProtocol) -> Behavior[dict]:
    """Acquire the camera resource via an action call."""
    client = node.action_client(None, "acquire_camera")
    return action_goal(
        client, {}, wait_for_server_timeout=2.0, name="acquire_camera"
    )


def release_camera(node: NodeProtocol, _camera: Any) -> Behavior[None]:
    """Release the camera resource. Result is discarded."""
    client = node.action_client(None, "release_camera")
    base = action_goal(
        client, {}, wait_for_server_timeout=2.0, name="release_camera"
    )
    return void(base)


def safety_tripped(node: NodeProtocol) -> Behavior[bool]:
    """True iff the most recent `/safety_clear` message reports not-clear.

    Default if no message has arrived: False (not tripped). That way
    the monitor does not spuriously fire at startup before the first
    publish reaches the subscription.
    """
    sub = node.subscription(None, "/safety_clear")
    return predicate(
        sub,
        lambda msg: not bool(msg.get("clear", True)),
        default_if_no_message=False,
        name="safety_tripped",
    )


def wait_until_clear(
    node: NodeProtocol, *, poll_interval: float = 0.01
) -> Behavior[None]:
    """Block until the most recent `/safety_clear` message reports clear.

    Returns immediately (and without raising) once the subscription's
    latest message has `clear == True`. Polls at `poll_interval`.
    This is a passive recovery: no actions are issued, the robot
    simply waits.

    `monitor`'s one-sidedness guarantees that this behaviour runs to
    completion without `safety_tripped` being re-evaluated, so a
    flapping safety signal cannot bounce us out of the wait.
    """
    sub = node.subscription(None, "/safety_clear")

    async def _factory() -> None:
        while True:
            msg = sub.latest
            if isinstance(msg, dict) and bool(msg.get("clear", False)):
                return
            await asyncio.sleep(poll_interval)

    return Behavior(_factory, name="wait_until_clear")


# ---------------------------------------------------------------------------
# Composite: one patrol pass as a left-associated sequence
# ---------------------------------------------------------------------------


def patrol_pass(node: NodeProtocol, waypoints: List[str]) -> Behavior[dict]:
    """Visit each waypoint in order, return the last result.

    Left-associated `sequence` over the waypoint list. The structural
    guarantee from `>>` is that each waypoint runs exactly once — the
    preceding waypoints are *not* re-ticked before the next one
    starts, which is the difference from a BT Sequence node.

    Requires a non-empty waypoint list. (Scenario 2 is pointless
    with an empty list, and the type cleanly reflects that.)
    """
    if not waypoints:
        raise ValueError("patrol_pass requires at least one waypoint")

    beh: Behavior[dict] = goto_waypoint(node, waypoints[0])
    for w in waypoints[1:]:
        beh = sequence(beh, goto_waypoint(node, w))
    return beh


# ---------------------------------------------------------------------------
# Top-level scenario behaviour
# ---------------------------------------------------------------------------


def scenario_2(
    node: NodeProtocol,
    waypoints: List[str],
    *,
    poll_interval: float = 0.01,
) -> Behavior[dict]:
    """Build the full Scenario 2 behaviour.

    Structure
    ---------

        bracket acquire_camera release_camera $ \\cam ->
            monitor safety_tripped wait_until_clear
                    (patrol_pass waypoints)

    * `bracket` owns the camera resource. Its `finally` runs the
      release on any exit from the monitored patrol (success,
      `BehaviorFailed`, cancellation).
    * `monitor` observes the safety signal while the patrol runs,
      cancels the patrol on a trip, drives the passive wait to
      completion, then restarts the patrol.
    * `patrol_pass` is a pure `sequence` composition, no reactive
      machinery inside.
    """

    def _use(_camera: dict) -> Behavior[dict]:
        return monitor(
            safety_tripped(node),
            wait_until_clear(node),
            patrol_pass(node, waypoints),
            poll_interval=poll_interval,
        )

    return bracket(
        acquire_camera(node),
        lambda cam: release_camera(node, cam),
        _use,
    )


