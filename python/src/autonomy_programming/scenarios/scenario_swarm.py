r"""Scenario: multi-drone search-and-rescue with M-of-N quorum confirmation.

Three (or more) drones search overlapping sectors of a disaster zone
for a heat-signature beacon. The mission declares **success** once at
least ``M`` drones independently confirm a sighting, and **failure**
once at least ``K`` drones complete their routes without finding the
beacon.

The brain shape is

    scenario = quorum M K $
                 [ search_and_confirm drone_i sector_i  | i = 1..N ]

with ``search_and_confirm`` itself wrapped in
``bracket(takeoff, land, search_route)`` so that each drone lands on
every exit path -- including the loser drones cancelled by the quorum
once a threshold is reached.

Composition (rough Haskell)::

    search_route ws = fallback [ fly_to wp >> scan_at wp | wp <- ws ]
                                ++ [ fail BeaconNotFound ]

    search_and_confirm node ws =
        bracket (takeoff node) (land node) (\\_ -> search_route node ws)

    scenario_swarm nodes sectors M K =
        quorum M K (zipWith search_and_confirm nodes sectors)

Properties demonstrated
-----------------------

* ``quorum`` M-of-N completion (paper Definition ``defn:quorum-completion``).
* Immediate cancellation of losers on threshold hit (paper § ``def:quorum``;
  the framework's structural commitment vs.\\ tick-deferred BT engines).
* Halt-order propagation across the variadic
  ``haltingAll`` phase (Lean ``Quorum_HaltOrder``, generalising the N=2
  Parallel/Both proofs).
* ``bracket`` totality replicated across N independent drones --
  every drone lands on every exit path.
* ``fallback``-chain search: first detection wins; route exhaustion
  raises ``BeaconNotFound``.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from typing import List, Sequence

from autonomy_programming import (
    Behavior,
    BehaviorFailed,
    bracket,
    fail,
    fallback,
    quorum,
    sequence,
    void,
)
from autonomy_programming.ros2.actions import action_goal
from autonomy_programming.ros2.protocol import NodeProtocol


# ---------------------------------------------------------------------------
# Domain types
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Waypoint:
    """A named (x, y) position the drone can fly to and scan from."""

    name: str
    x: float
    y: float


@dataclass(frozen=True)
class Beacon:
    """The position the search is looking for."""

    x: float
    y: float


class BeaconNotFound(BehaviorFailed):
    """A drone exhausted its sector route without detecting the beacon.

    Soft failure: the parent ``quorum`` may use this towards its
    ``fail_threshold``. If the failure quorum is reached, the first
    such ``BeaconNotFound`` propagates outward.
    """


class BeaconNotDetectedHere(BehaviorFailed):
    """The beacon was not within sensor range at this waypoint.

    Internal soft failure used to chain waypoints under ``fallback``;
    never propagates past ``search_route``.
    """


# ---------------------------------------------------------------------------
# Leaf behaviours (per-drone)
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


def land(node: NodeProtocol, _resource: object) -> Behavior[None]:
    """Return to launch position and land. Used as the bracket release."""
    client = node.action_client(None, "land")
    base = action_goal(
        client,
        {},
        wait_for_server_timeout=2.0,
        name="land",
    )
    return void(base)


def fly_to(node: NodeProtocol, wp: Waypoint) -> Behavior[dict]:
    """Fly to a waypoint."""
    client = node.action_client(None, "fly_to")
    return action_goal(
        client,
        {"waypoint": wp.name, "x": wp.x, "y": wp.y},
        wait_for_server_timeout=2.0,
        name=f"fly_to({wp.name})",
    )


def scan_at(node: NodeProtocol, wp: Waypoint) -> Behavior[dict]:
    """Scan at the current waypoint.

    The fake action returns ``SUCCEEDED`` if the beacon is within
    sensor range and ``ABORTED`` otherwise. ``action_goal`` raises
    ``ActionFailed`` (a ``BehaviorFailed``) on ``ABORTED``, which
    ``search_route``'s ``fallback`` catches to advance to the next
    waypoint.
    """
    client = node.action_client(None, "scan")
    return action_goal(
        client,
        {"waypoint": wp.name, "x": wp.x, "y": wp.y},
        wait_for_server_timeout=2.0,
        name=f"scan_at({wp.name})",
    )


# ---------------------------------------------------------------------------
# Per-drone composite: search a route, succeed on first detection
# ---------------------------------------------------------------------------


def search_route(
    node: NodeProtocol, waypoints: Sequence[Waypoint]
) -> Behavior[None]:
    """Walk the waypoint route; succeed on first detection, fail on exhaustion.

    Built as ``fallback(try_wp_1, ..., try_wp_N, raise BeaconNotFound)``:
    each ``try_wp_i`` flies to waypoint ``i`` and then scans.
    ``scan_at`` succeeds (returns the scan result) when the beacon is
    in range; otherwise it raises ``ActionFailed`` (soft failure),
    which ``fallback`` catches and tries the next waypoint. If none
    detect, the final child raises ``BeaconNotFound`` and the failure
    propagates upward.
    """
    if not waypoints:
        return fail(BeaconNotFound("empty sector"))

    # Each child: fly_to(wp) >> scan_at(wp). The sequence's terminal
    # value is whatever scan_at returns (a dict on success).
    per_wp: List[Behavior[dict]] = [
        sequence(fly_to(node, wp), scan_at(node, wp)) for wp in waypoints
    ]

    # Right-fold with `fallback` and a final BeaconNotFound terminator.
    # `fallback` is binary, so chain right-associatively:
    #   fallback(wp1, fallback(wp2, ..., fallback(wpN, fail(NotFound))))
    not_found: Behavior[dict] = fail(BeaconNotFound("route exhausted"))
    chain: Behavior[dict] = reduce(
        lambda rest, wp: fallback(wp, rest),
        reversed(per_wp),
        not_found,
    )

    # void: discard the per-waypoint scan dict; the swarm scenario
    # only needs success/failure, not the inner result.
    return void(chain)


def search_and_confirm(
    node: NodeProtocol,
    waypoints: Sequence[Waypoint],
    *,
    altitude: float = 2.0,
) -> Behavior[None]:
    """One drone's full SAR mission: takeoff, search, land (always).

    Wraps ``search_route`` in ``bracket(takeoff, land, .)`` so the
    drone lands no matter how the route exits -- successful detection,
    exhaustion failure, or external cancellation by the parent
    ``quorum``.
    """

    def _use(_takeoff_result: dict) -> Behavior[None]:
        return search_route(node, waypoints)

    return bracket(
        takeoff(node, altitude=altitude),
        lambda res: land(node, res),
        _use,
    )


# ---------------------------------------------------------------------------
# Top-level scenario behaviour
# ---------------------------------------------------------------------------


def scenario_swarm(
    nodes: Sequence[NodeProtocol],
    sectors: Sequence[Sequence[Waypoint]],
    *,
    succ_threshold: int = 2,
    fail_threshold: int = 2,
    altitude: float = 2.0,
) -> Behavior[None]:
    """Build the M-of-N swarm SAR behaviour.

    Parameters
    ----------
    nodes
        One ``NodeProtocol`` per drone. ``len(nodes) == N``.
    sectors
        One waypoint route per drone; ``sectors[i]`` is the route for
        ``nodes[i]``. ``len(sectors) == N``.
    succ_threshold (M)
        Number of independent confirmations required for mission
        success.
    fail_threshold (K)
        Number of route exhaustions tolerated before declaring
        mission failure.
    altitude
        Cruise altitude passed to each ``takeoff``.

    Well-formedness
    ---------------
    Inherited from ``quorum``: ``N >= 1``, ``1 <= M, K <= N``,
    ``M + K <= N + 1``. Violations raise ``ValueError`` at
    construction time, before any drone behaviour runs.
    """
    if len(nodes) != len(sectors):
        raise ValueError(
            f"scenario_swarm: nodes ({len(nodes)}) and sectors "
            f"({len(sectors)}) must have the same length"
        )

    per_drone: List[Behavior[None]] = [
        search_and_confirm(node, route, altitude=altitude)
        for node, route in zip(nodes, sectors)
    ]

    return quorum(succ_threshold, fail_threshold, *per_drone)
