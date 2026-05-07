r"""Scenario 2b: patrol loop with resume-preserving monitor.

Same physical setup as Scenario 2 (patrol waypoints, safety interrupt,
bracketed camera resource), but uses `monitor_iterate` instead of
`monitor`. The patrol is decomposed into per-waypoint steps with
explicit checkpoint state (the waypoint index). On a safety trip:

* The current waypoint traversal is cancelled.
* Recovery (wait_until_clear) runs to completion.
* The patrol resumes at the *interrupted* waypoint, not at the start.

This resolves the restart-from-top limitation documented in
RECONCILIATION.md R19 and Scenario 2's docstring.

Composition (rough Haskell):

    scenario = bracket acquire_camera release_camera $ \cam ->
                 monitor_iterate safety_tripped wait_until_clear
                                 0 patrol_step

    patrol_step i
      | i >= length waypoints = Done ()
      | otherwise             = goto waypoints[i] >> Continue (i+1)
"""

from __future__ import annotations

from typing import Any, List, Union

from autonomy_programming import (
    Behavior,
    Continue,
    Done,
    bind,
    bracket,
    monitor_iterate,
    pure,
    void,
)
from autonomy_programming.ros2.actions import action_goal
from autonomy_programming.ros2.conditions import predicate
from autonomy_programming.ros2.protocol import NodeProtocol

from autonomy_programming.scenarios.scenario_2 import (
    acquire_camera,
    release_camera,
    safety_tripped,
    wait_until_clear,
)


def goto_waypoint(node: NodeProtocol, waypoint: str) -> Behavior[dict]:
    client = node.action_client(None, "goto_waypoint")
    return action_goal(
        client,
        {"waypoint": waypoint},
        wait_for_server_timeout=2.0,
        name=f"goto_waypoint({waypoint})",
    )


def patrol_step(
    node: NodeProtocol, waypoints: List[str]
):
    """Build a step function for monitor_iterate over waypoints.

    Returns a callable `int -> Behavior[Done[dict] | Continue[int]]`.
    Each step visits one waypoint and advances the checkpoint.
    """

    def _step(idx: int) -> Behavior[Union[Done[dict], Continue[int]]]:
        if idx >= len(waypoints):
            return pure(Done({"patrol": "complete"}))
        wp = waypoints[idx]
        b = goto_waypoint(node, wp)
        return bind(b, lambda _result: pure(Continue(idx + 1)))

    return _step


def scenario_2b(
    node: NodeProtocol,
    waypoints: List[str],
    *,
    poll_interval: float = 0.01,
) -> Behavior[Union[Done[dict], Continue[int]]]:
    """Build the full Scenario 2b behaviour.

    Structure:

        bracket acquire_camera release_camera $ \\cam ->
            monitor_iterate safety_tripped wait_until_clear
                            0 (patrol_step waypoints)

    Same as Scenario 2 but with resume-from-checkpoint on interrupt.
    """

    def _use(_camera: dict) -> Behavior[Union[Done[dict], Continue[int]]]:
        return monitor_iterate(
            safety_tripped(node),
            wait_until_clear(node),
            0,
            patrol_step(node, waypoints),
            poll_interval=poll_interval,
        )

    return bracket(
        acquire_camera(node),
        lambda cam: release_camera(node, cam),
        _use,
    )
