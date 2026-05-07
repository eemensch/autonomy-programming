r"""Scenario: drone inspection with bracket-guaranteed landing.

A quadrotor drone flies an inspection route over a set of waypoints.
The entire mission is wrapped in ``bracket(takeoff, land, mission)``:
if anything fails or the scenario is externally cancelled, the drone
returns to its launch position and lands.  Always.

The inspection route uses ``monitorIterate`` with the waypoint index
as checkpoint state: if a geofence violation triggers mid-route, the
drone hovers until the geofence clears, then resumes at the
*interrupted* waypoint — not waypoint 0.

Composition (rough Haskell):

    scenario = bracket takeoff land $ \_ ->
                 monitorIterate geofence_violated hover_and_wait
                                0 inspection_step

    inspection_step i
      | i >= length waypoints = Done ()
      | otherwise             = fly_to waypoints[i]
                                >> inspect_point i
                                >> Continue (i+1)

Properties demonstrated
-----------------------

* ``bracket``: guaranteed landing on any exit path.
* ``monitorIterate``: one-sided geofence recovery with checkpoint
  preservation — no chattering, no restart from zero.
* ``timeout``: each inspection point is bounded; hangs are skipped.
* Halt uniformity: external kill propagates cleanly through bracket.
"""

from __future__ import annotations

import asyncio
from typing import Any, List, Optional, Union

from autonomy_programming import (
    Behavior,
    Completed,
    Continue,
    Done,
    TimedOut,
    bind,
    bracket,
    monitor_iterate,
    pure,
    sequence,
    timeout,
    void,
)

# Note: monitor_iterate unwraps Done(value) → value internally,
# so the outer type is Behavior[A] not Behavior[Done[A] | Continue[S]].
from autonomy_programming.ros2.actions import action_goal
from autonomy_programming.ros2.conditions import predicate
from autonomy_programming.ros2.protocol import NodeProtocol


# ---------------------------------------------------------------------------
# Leaf behaviours
# ---------------------------------------------------------------------------


def takeoff(node: NodeProtocol, *, altitude: float = 2.0) -> Behavior[dict]:
    """Arm motors and climb to the specified altitude."""
    client = node.action_client(None, "takeoff")
    return action_goal(
        client,
        {"altitude": altitude},
        wait_for_server_timeout=2.0,
        name=f"takeoff({altitude})",
    )


def land(node: NodeProtocol, _resource: Any) -> Behavior[None]:
    """Return to launch position and land.  Used as bracket release."""
    client = node.action_client(None, "land")
    base = action_goal(
        client,
        {},
        wait_for_server_timeout=2.0,
        name="land",
    )
    return void(base)


def fly_to(node: NodeProtocol, waypoint: str) -> Behavior[dict]:
    """Fly to a named waypoint."""
    client = node.action_client(None, "fly_to")
    return action_goal(
        client,
        {"waypoint": waypoint},
        wait_for_server_timeout=2.0,
        name=f"fly_to({waypoint})",
    )


def inspect_point(
    node: NodeProtocol,
    waypoint: str,
    *,
    duration: float = 0.5,
    inspection_timeout: float = 2.0,
) -> Behavior[Union[Completed[dict], TimedOut]]:
    """Hover at the current waypoint and inspect.

    Bounded by ``timeout``: if the inspection hangs, returns
    ``TimedOut()`` and the patrol advances to the next waypoint;
    on completion the inspection result is wrapped in
    ``Completed(value=...)``.
    """
    client = node.action_client(None, "inspect")
    base = action_goal(
        client,
        {"waypoint": waypoint, "duration": duration},
        wait_for_server_timeout=2.0,
        name=f"inspect({waypoint})",
    )
    return timeout(inspection_timeout, base)


def geofence_violated(node: NodeProtocol) -> Behavior[bool]:
    """True iff the drone is outside the geofence.

    Reads the ``/geofence_status`` topic.  Default if no message
    has arrived: False (not violated).
    """
    sub = node.subscription(None, "/geofence_status")
    return predicate(
        sub,
        lambda msg: bool(msg.get("violated", False)),
        default_if_no_message=False,
        name="geofence_violated",
    )


def hover_and_wait(
    node: NodeProtocol, *, poll_interval: float = 0.01
) -> Behavior[None]:
    """Hover in place until the geofence clears.

    ``monitorIterate``'s one-sidedness guarantees this runs to
    completion without the geofence condition being re-evaluated.
    """
    sub = node.subscription(None, "/geofence_status")

    async def _factory() -> None:
        while True:
            msg = sub.latest
            if isinstance(msg, dict) and not bool(msg.get("violated", True)):
                return
            await asyncio.sleep(poll_interval)

    return Behavior(_factory, name="hover_and_wait")


# ---------------------------------------------------------------------------
# Step function for monitorIterate
# ---------------------------------------------------------------------------


def inspection_step(
    node: NodeProtocol,
    waypoints: List[str],
    *,
    inspect_duration: float = 0.5,
    inspect_timeout: float = 2.0,
):
    """Build a step function for ``monitorIterate`` over waypoints.

    Returns a callable ``int -> Behavior[Done[None] | Continue[int]]``.
    Each step flies to one waypoint, inspects it, and advances the
    checkpoint.
    """

    def _step(idx: int) -> Behavior[Union[Done[None], Continue[int]]]:
        if idx >= len(waypoints):
            return pure(Done(None))
        wp = waypoints[idx]

        nav = fly_to(node, wp)
        insp = inspect_point(
            node, wp,
            duration=inspect_duration,
            inspection_timeout=inspect_timeout,
        )

        # fly_to >> inspect >> Continue(idx + 1)
        after_inspect: Behavior[Union[Done[None], Continue[int]]] = bind(
            sequence(nav, insp),
            lambda _result: pure(Continue(idx + 1)),
        )
        return after_inspect

    return _step


# ---------------------------------------------------------------------------
# Top-level scenario behaviour
# ---------------------------------------------------------------------------


def scenario_drone(
    node: NodeProtocol,
    waypoints: List[str],
    *,
    altitude: float = 2.0,
    poll_interval: float = 0.01,
    inspect_duration: float = 0.5,
    inspect_timeout: float = 2.0,
) -> Behavior[None]:
    """Build the full drone inspection behaviour.

    Structure
    ---------

        bracket takeoff land $ \\_ ->
            monitorIterate geofence_violated hover_and_wait
                           0 (inspection_step waypoints)

    * ``bracket`` owns the flight lifecycle.  Its release (``land``)
      runs on any exit: successful completion, ``BehaviorFailed``,
      or external cancellation.
    * ``monitorIterate`` watches the geofence while the inspection
      runs.  On violation the drone hovers; when cleared, it
      resumes at the interrupted waypoint.
    * Each ``inspect_point`` is bounded by ``timeout``.
    """

    def _use(_takeoff_result: dict) -> Behavior[None]:
        return monitor_iterate(
            geofence_violated(node),
            hover_and_wait(node, poll_interval=poll_interval),
            0,
            inspection_step(
                node, waypoints,
                inspect_duration=inspect_duration,
                inspect_timeout=inspect_timeout,
            ),
            poll_interval=poll_interval,
        )

    return bracket(
        takeoff(node, altitude=altitude),
        lambda res: land(node, res),
        _use,
    )
