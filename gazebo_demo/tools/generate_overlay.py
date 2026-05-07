#!/usr/bin/env python3
"""Composite a Gazebo recording with a framework event overlay.

Produces a 2400x1080 video: 1920x1080 simulation on the left, a 480x1080
panel on the right that visualises the combinator tree live.

The overlay is designed to make it **immediately clear which flow-control
combinator is active at each moment**.  The panel shows a nested-box
representation of the scenario's combinator stack, with the currently
executing region highlighted in bright colour and finished regions dimmed.
A waypoint progress row and property-guarantee badges underneath tie the
moment-to-moment combinator state back to the framework claims stated
in the paper (bracket totality, checkpoint preservation, bounded
inspection, one-sided monitor recovery).

Usage:
    python generate_overlay.py <video.mp4> <trace.json> -o output.mp4
    python generate_overlay.py <video.mp4> <trace.json> -o output.mp4 --offset 0.5

The --offset argument shifts the trace clock relative to the video clock
(positive = trace lags video, e.g. recorder.start() happened AFTER video
recording began).
"""

from __future__ import annotations

import argparse
import json
import sys
from dataclasses import dataclass, field
from pathlib import Path

try:
    import cv2
    import numpy as np
except ImportError:
    print("ERROR: opencv-python and numpy are required.", file=sys.stderr)
    print("  pip install opencv-python numpy", file=sys.stderr)
    sys.exit(1)


# ---------------------------------------------------------------------------
# Colour palette (BGR for OpenCV)
# ---------------------------------------------------------------------------

PANEL_BG = (28, 28, 32)
DIVIDER = (70, 70, 78)
TEXT = (235, 235, 235)
DIM = (130, 130, 140)
SUBTLE = (90, 90, 100)

# One colour per combinator class, saturated when active, desaturated idle.
COMBINATOR_COLOR = {
    "bracket":          ((220, 170, 60),  (90, 80, 55)),     # teal/blue
    "monitor_iterate":  ((60, 180, 230),  (70, 85, 95)),     # amber
    "monitor":          ((70, 140, 240),  (75, 85, 100)),    # orange
    "timeout":          ((90, 90, 240),   (80, 75, 100)),    # red
    "bind":             ((100, 200, 100), (70, 95, 70)),     # green
    "seq":              ((180, 180, 220), (85, 85, 95)),     # pale violet
    "fly_to":           ((200, 160, 230), (95, 85, 100)),    # lilac
    "inspect":          ((150, 200, 230), (85, 95, 100)),    # pale amber
    "fallback":         ((90, 220, 220),  (75, 100, 100)),   # cyan
    "default":          ((180, 180, 180), (80, 80, 80)),
}

BADGE_ACTIVE = (100, 200, 100)
BADGE_ARMED = (220, 170, 60)
BADGE_TRIGGERED = (50, 150, 240)
BADGE_OK = (140, 220, 140)
BADGE_ERROR = (70, 70, 240)
BADGE_IDLE = (90, 90, 100)

PANEL_WIDTH = 480
OUTPUT_WIDTH = 1920 + PANEL_WIDTH
OUTPUT_HEIGHT = 1080


# ---------------------------------------------------------------------------
# Trace event model
# ---------------------------------------------------------------------------

@dataclass
class Event:
    kind: str
    t: float
    combinator: str
    behavior: str
    detail: str


def load_trace(path: str) -> tuple[list[Event], float]:
    with open(path) as f:
        data = json.load(f)
    events = [Event(**e) for e in data["events"]]
    return events, float(data.get("t0_monotonic", 0.0))


# ---------------------------------------------------------------------------
# Scenario model
# ---------------------------------------------------------------------------
#
# The drone scenario structure is fixed (see scenarios/scenario_drone.py)
# so we hardcode the tree and light up nodes based on trace events.
#
#   bracket(takeoff, land,
#     monitor_iterate(geofence, hover_wait,
#       seq(fly_to, timeout(inspect))  -- repeated for each waypoint
#     )
#   )

@dataclass
class NodeState:
    """Status of a scenario tree node at a given instant."""
    key: str                 # identifier used by the state tracker
    label: str               # what to render in the panel
    kind: str                # combinator type (for colour lookup)
    depth: int               # indentation level
    status: str = "idle"     # idle | running | done | error
    detail: str = ""         # running-state label (e.g. current waypoint)


def scenario_tree() -> list[NodeState]:
    """Static node list rendered top-to-bottom in the panel."""
    return [
        NodeState("bracket",         "bracket",                 "bracket",         0),
        NodeState("bracket.acquire", "  acquire  takeoff(2 m)", "bracket",         1),
        NodeState("monitor_iter",    "  body",                  "monitor_iterate", 1),
        NodeState("monitor.check",   "    check  geofence",     "monitor_iterate", 2),
        NodeState("monitor.recov",   "    recov  hover+wait",   "monitor",         2),
        NodeState("seq",             "    step   bind: fly-then-inspect", "bind",  2),
        NodeState("fly_to",          "       flyTo",            "fly_to",          3),
        NodeState("timeout",         "       timeout 10 s",     "timeout",         3),
        NodeState("inspect",         "         inspect",        "inspect",         4),
        NodeState("bracket.release", "  release land",          "bracket",         1),
    ]


def swarm_scenario_tree() -> list[NodeState]:
    """Static node list for the multi-drone swarm SAR scenario.

    Mirrors ``scenarios/scenario_swarm.py``::

        scenario = quorum 2 2
            [ search_and_confirm node_i sector_i  | i = 1..3 ]

        search_and_confirm node ws =
            bracket (takeoff node) (land node) (search_route node ws)

        search_route ws =
            fallback [ fly_to wp >> scan_at wp | wp <- ws ]
                     ++ [ fail BeaconNotFound ]

    The panel shows the top-level ``quorum`` plus a per-drone bracket
    summary; the trace events do not distinguish drones, so all three
    bracket entries collectively reflect the 3-bracket lifecycle.
    """
    return [
        NodeState("quorum",        "quorum 2-of-3 (M=2, K=2)",   "default", 0),
        NodeState("drone_a.bkt",   "  drone_a  bracket(takeoff,land)", "bracket",  1),
        NodeState("drone_a.body",  "    body  search_route",     "fallback", 2),
        NodeState("drone_b.bkt",   "  drone_b  bracket(takeoff,land)", "bracket",  1),
        NodeState("drone_b.body",  "    body  search_route",     "fallback", 2),
        NodeState("drone_c.bkt",   "  drone_c  bracket(takeoff,land)", "bracket",  1),
        NodeState("drone_c.body",  "    body  search_route",     "fallback", 2),
    ]


def arm_scenario_tree() -> list[NodeState]:
    """Static node list for the arm pick-and-place scenario.

    Mirrors the composition in ``scenarios/scenario_arm.py``:

        bind detect $ \\obj ->
          bind compute_grasp $ \\plan ->
            bind (sequence approach (timeout grasp)) $ \\_ ->
              bracket close_gripper open_gripper (\\_ -> place)
    """
    return [
        NodeState("bind.detect",     "bind   detect \u2192 plan",    "bind",     0),
        NodeState("detect",          "  detect_object",            "default",  1),
        NodeState("bind.plan",       "  bind   plan \u2192 execute",  "bind",     1),
        NodeState("compute_grasp",   "    compute_grasp",          "default",  2),
        NodeState("bind.exec",       "    bind   approach\u2295grasp \u2192 transport", "bind", 2),
        NodeState("seq",             "      sequence",             "seq",      3),
        NodeState("approach",        "        move pre_grasp",     "fly_to",   4),
        NodeState("timeout_outer",   "        timeout 30 s",       "timeout",  4),
        NodeState("grasp",           "          move grasp_pose",  "fly_to",   5),
        NodeState("bracket",         "      bracket",              "bracket",  3),
        NodeState("bracket.acquire", "        acquire close",      "bracket",  4),
        NodeState("bracket.body",    "        body    move place", "fly_to",   4),
        NodeState("bracket.release", "        release open",       "bracket",  4),
    ]


# ---------------------------------------------------------------------------
# State tracker: replays events and maintains the current tree status.
# ---------------------------------------------------------------------------

class OverlayState:
    def __init__(self, events: list[Event], video_duration: float,
                 scenario: str = "drone") -> None:
        self.scenario = scenario
        self.events = events
        self.video_duration = video_duration
        self.trace_end = events[-1].t if events else 0.0
        self._idx = 0

        # Status for each tree node, keyed by NodeState.key
        self.node_status: dict[str, tuple[str, str]] = {}

        # Waypoint progression (0..4).  A checkpoint=N event means
        # waypoint index N-1 just finished.
        self.current_wp: int = 0          # index of the waypoint currently in progress
        self.waypoints_done: int = 0       # count that have completed
        self.total_waypoints: int = 4

        # Rolling event log for the bottom strip
        self.recent: list[tuple[float, str, str]] = []

        # Guarantee badges (per scenario)
        if scenario == "arm":
            self.badges: dict[str, tuple[str, tuple[int, int, int]]] = {
                "typed data flow":  ("idle",   BADGE_IDLE),
                "sequence progress": ("0/2",    BADGE_IDLE),
                "bounded grasp":     ("idle",   BADGE_IDLE),
                "bracket totality":  ("pending", BADGE_IDLE),
            }
        elif scenario == "swarm":
            self.badges = {
                "quorum completion":     ("0/2 succ, 0/2 fail", BADGE_IDLE),
                "immediate cancel":       ("armed",   BADGE_ARMED),
                "bracket totality x3":    ("pending", BADGE_IDLE),
                "halt-order propagation": ("armed",   BADGE_ARMED),
            }
            # Per-drone bracket status counters.
            self._swarm_acquires = 0
            self._swarm_releases = 0
            self._swarm_releases_err = 0
        else:
            self.badges = {
                "bracket totality":        ("pending", BADGE_IDLE),
                "checkpoint preservation": ("0/4",     BADGE_IDLE),
                "bounded inspection":      ("idle",    BADGE_IDLE),
                "one-sided recovery":      ("armed",   BADGE_ARMED),
            }

        # Phase inference: before first BRACKET_ACQUIRE we are inside
        # bracket.acquire() (takeoff); after BRACKET_RELEASE we are inside
        # bracket.release() (land).  The bracket combinator is "running"
        # from 0 to end; its acquire/release are shorter sub-phases.
        self._seen_bracket_acquire = False
        self._seen_bracket_release = False
        # Arm-specific: count BIND_STEP events, since the same combinator
        # (bind) fires three times with different behavior labels.
        self._bind_step_count = 0

    # ------------------------------------------------------------------
    # Replay
    # ------------------------------------------------------------------

    def advance_to(self, t: float) -> None:
        """Process events up to trace time ``t`` and update running status."""
        while self._idx < len(self.events) and self.events[self._idx].t <= t:
            if self.scenario == "arm":
                self._apply_arm(self.events[self._idx])
            elif self.scenario == "swarm":
                self._apply_swarm(self.events[self._idx])
            else:
                self._apply(self.events[self._idx])
            self._idx += 1
        if self.scenario == "arm":
            self._update_phase_arm(t)
        elif self.scenario == "swarm":
            self._update_phase_swarm(t)
        else:
            self._update_phase(t)

    def _apply(self, ev: Event) -> None:
        # Append to rolling log (use the most specific category)
        log_text = ev.kind.replace("_", " ").title()
        if ev.detail:
            log_text += f"  ({ev.detail})"
        elif ev.behavior:
            log_text += f"  [{_short(ev.behavior)}]"
        self.recent.append((ev.t, log_text, ev.combinator))
        self.recent = self.recent[-10:]

        if ev.kind == "BRACKET_ACQUIRE":
            self._seen_bracket_acquire = True
            self.node_status["bracket"] = ("running", "body active")
            self.node_status["bracket.acquire"] = ("done", "takeoff complete")
            self.badges["bracket totality"] = ("ACQUIRED", BADGE_ARMED)

        elif ev.kind == "BRACKET_RELEASE":
            self._seen_bracket_release = True
            self.node_status["bracket"] = ("done", "")
            self.node_status["bracket.release"] = ("running", "landing")
            self.badges["bracket totality"] = ("RELEASING", BADGE_OK)

        elif ev.kind == "BRACKET_RELEASE_ON_ERROR":
            self._seen_bracket_release = True
            self.node_status["bracket"] = ("error", "body faulted")
            self.node_status["bracket.release"] = ("running", "land on error")
            self.badges["bracket totality"] = ("RELEASING (err)", BADGE_ERROR)

        elif ev.kind == "MONITOR_ITERATE_CHECKPOINT":
            # detail like "checkpoint=1"
            n = _parse_int(ev.detail, key="checkpoint", default=0)
            self.waypoints_done = n
            self.current_wp = n  # next one in progress
            self.badges["checkpoint preservation"] = (
                f"{n}/{self.total_waypoints}", BADGE_ACTIVE
            )

        elif ev.kind == "MONITOR_ITERATE_DONE":
            self.waypoints_done = self.total_waypoints
            self.current_wp = self.total_waypoints
            self.node_status["monitor_iter"] = ("done", "all checkpoints")
            self.node_status["monitor.check"] = ("done", "")
            self.node_status["monitor.recov"] = ("idle", "")
            self.node_status["seq"] = ("done", "")
            self.node_status["fly_to"] = ("done", "")
            self.node_status["timeout"] = ("done", "")
            self.node_status["inspect"] = ("done", "")
            self.badges["checkpoint preservation"] = (
                f"{self.total_waypoints}/{self.total_waypoints} COMPLETE",
                BADGE_OK,
            )

        elif ev.kind == "MONITOR_TRIGGER":
            self.badges["one-sided recovery"] = ("TRIGGERED", BADGE_TRIGGERED)

        elif ev.kind == "MONITOR_RECOVERY_START":
            self.node_status["monitor.recov"] = ("running", "")
            self.badges["one-sided recovery"] = ("RECOVERING", BADGE_TRIGGERED)

        elif ev.kind == "MONITOR_RECOVERY_END":
            self.node_status["monitor.recov"] = ("idle", "")
            self.badges["one-sided recovery"] = ("resumed", BADGE_ARMED)

        elif ev.kind == "TIMEOUT_START":
            wp = _extract_wp(ev.behavior)
            # Reaching inspect implies fly_to has completed
            self.node_status["fly_to"] = ("done", wp)
            self.node_status["timeout"] = ("running", f"inspect {wp}".strip())
            self.node_status["inspect"] = ("running", wp)
            self.badges["bounded inspection"] = (f"inspect {wp}".strip(), BADGE_ACTIVE)

        elif ev.kind == "TIMEOUT_COMPLETED":
            self.node_status["timeout"] = ("done", "")
            self.node_status["inspect"] = ("done", "")
            self.badges["bounded inspection"] = ("ok", BADGE_OK)

        elif ev.kind == "TIMEOUT_FIRED":
            self.node_status["timeout"] = ("error", "expired")
            self.node_status["inspect"] = ("error", "timeout")
            self.badges["bounded inspection"] = ("TIMEOUT", BADGE_ERROR)

        elif ev.kind == "BIND_STEP":
            # The bind ran one step: fly_to completed, now inspect starts.
            self.node_status["seq"] = ("running", "")
            self.node_status["fly_to"] = ("done", "")

    def _update_phase(self, t: float) -> None:
        """Derive the running/idle status of nodes not directly flipped by events."""
        # Bracket spans the whole scenario
        if not self._seen_bracket_acquire:
            self.node_status.setdefault("bracket", ("running", "acquiring"))
            self.node_status.setdefault("bracket.acquire", ("running", "takeoff"))
        if self._seen_bracket_release and t > self.trace_end:
            # After trace ends, land is running; treat video tail as land phase
            pass

        # monitor_iterate is running from bracket acquire to monitor_iterate_done
        if self._seen_bracket_acquire and self.waypoints_done < self.total_waypoints:
            self.node_status.setdefault("monitor_iter", ("running", ""))
            self.node_status.setdefault("monitor.check", ("running", "polling"))
            self.node_status.setdefault("seq", ("running", ""))
            # If no timeout currently running, fly_to is in progress
            fly_status = self.node_status.get("fly_to", ("idle", ""))
            to_status = self.node_status.get("timeout", ("idle", ""))
            if to_status[0] != "running" and fly_status[0] != "done":
                wp_label = _wp_name(self.current_wp)
                self.node_status["fly_to"] = ("running", wp_label)
            # Reset fly_to when we enter a new leg (after BIND_STEP)
            # Actually fly_to is reset to "running" when a new waypoint begins,
            # which we detect by timeout transitioning away from running.
            if to_status[0] == "done" and fly_status[0] == "done":
                # Previous waypoint finished; next fly_to begins
                wp_label = _wp_name(self.current_wp)
                self.node_status["fly_to"] = ("running", wp_label)
                self.node_status["timeout"] = ("idle", "")
                self.node_status["inspect"] = ("idle", "")

    # ------------------------------------------------------------------
    # Arm scenario
    # ------------------------------------------------------------------

    def _apply_arm(self, ev: Event) -> None:
        log_text = ev.kind.replace("_", " ").title()
        if ev.detail:
            log_text += f"  ({ev.detail})"
        elif ev.behavior:
            log_text += f"  [{_short(ev.behavior)}]"
        self.recent.append((ev.t, log_text, ev.combinator))
        self.recent = self.recent[-10:]

        if ev.kind == "BIND_STEP":
            self._bind_step_count += 1
            beh = ev.behavior
            if "detect_object" in beh:
                # detect finished, plan starting
                self.node_status["detect"] = ("done", "box_A")
                self.node_status["bind.detect"] = ("running", "\u2192 plan")
                self.badges["typed data flow"] = ("detect \u2192 plan", BADGE_ARMED)
            elif "compute_grasp" in beh:
                # plan finished, execute starting
                self.node_status["compute_grasp"] = ("done", "")
                self.node_status["bind.plan"] = ("running", "\u2192 execute")
                self.badges["typed data flow"] = ("plan \u2192 motion", BADGE_OK)
            elif "seq" in beh:
                # the seq(approach, timeout(grasp)) returned: transport phase begins
                self.node_status["seq"] = ("done", "")
                self.node_status["approach"] = ("done", "")
                self.node_status["timeout_outer"] = ("done", "")
                self.node_status["grasp"] = ("done", "")
                self.node_status["bind.exec"] = ("running", "\u2192 transport")
                self.badges["sequence progress"] = ("2/2 ok", BADGE_OK)

        elif ev.kind == "TIMEOUT_START":
            # The grasp is wrapped by timeout; entering it implies approach
            # finished and the bounded grasp move is now running.
            self.node_status["seq"] = ("running", "")
            self.node_status["approach"] = ("done", "")
            self.node_status["timeout_outer"] = ("running", "30 s budget")
            self.node_status["grasp"] = ("running", "")
            self.badges["sequence progress"] = ("1/2 \u2192 grasp", BADGE_ACTIVE)
            self.badges["bounded grasp"] = ("running", BADGE_ARMED)

        elif ev.kind == "TIMEOUT_COMPLETED":
            self.node_status["timeout_outer"] = ("done", "")
            self.node_status["grasp"] = ("done", "")
            self.badges["bounded grasp"] = ("ok", BADGE_OK)

        elif ev.kind == "TIMEOUT_FIRED":
            self.node_status["timeout_outer"] = ("error", "expired")
            self.node_status["grasp"] = ("error", "timeout")
            self.badges["bounded grasp"] = ("TIMEOUT", BADGE_ERROR)

        elif ev.kind == "BRACKET_ACQUIRE":
            self._seen_bracket_acquire = True
            self.node_status["bracket"] = ("running", "owns gripper")
            self.node_status["bracket.acquire"] = ("done", "gripper closed")
            self.node_status["bracket.body"] = ("running", "transport")
            self.badges["bracket totality"] = ("ACQUIRED", BADGE_ARMED)

        elif ev.kind == "BRACKET_RELEASE":
            self._seen_bracket_release = True
            self.node_status["bracket"] = ("done", "")
            self.node_status["bracket.body"] = ("done", "")
            self.node_status["bracket.release"] = ("running", "opening")
            self.badges["bracket totality"] = ("RELEASED", BADGE_OK)

        elif ev.kind == "BRACKET_RELEASE_ON_ERROR":
            self._seen_bracket_release = True
            self.node_status["bracket"] = ("error", "body faulted")
            self.node_status["bracket.body"] = ("error", "")
            self.node_status["bracket.release"] = ("running", "release on err")
            self.badges["bracket totality"] = ("RELEASING (err)", BADGE_ERROR)

    def _update_phase_arm(self, t: float) -> None:
        # Default to detect running until any event flips it.
        if self._idx == 0:
            self.node_status.setdefault("bind.detect", ("running", ""))
            self.node_status.setdefault("detect", ("running", "scanning"))
        # Once we've seen the seq BIND_STEP (>=3 bind steps total),
        # the bracket region is the active focus; tail-end behaviour
        # after bracket release is the open_gripper phase.
        if self._seen_bracket_release and t > self.trace_end:
            self.node_status.setdefault("bracket.release", ("done", "gripper open"))

    # ------------------------------------------------------------------
    # Swarm scenario event handler
    # ------------------------------------------------------------------

    _SWARM_DRONES = ("drone_a", "drone_b", "drone_c")

    def _apply_swarm(self, ev: Event) -> None:
        """Update node status from the next bracket event (per-drone)."""
        log_text = ev.kind.replace("_", " ").title()
        if ev.detail:
            log_text += f"  ({ev.detail})"
        self.recent.append((ev.t, log_text, ev.combinator))
        self.recent = self.recent[-10:]

        # Per-drone bracket assignment: events arrive in roughly the
        # order the per-drone tasks fire. Acquires happen near
        # simultaneously at takeoff; releases happen as each drone
        # exits its search route. We assign by order so each acquire
        # / release lights up one drone slot in turn.
        if ev.kind == "BRACKET_ACQUIRE":
            idx = min(self._swarm_acquires, 2)
            drone = self._SWARM_DRONES[idx]
            self.node_status[f"{drone}.bkt"] = ("running", "body active")
            self.node_status[f"{drone}.body"] = ("running", "searching")
            self._swarm_acquires += 1

        elif ev.kind == "BRACKET_RELEASE":
            idx = min(self._swarm_releases + self._swarm_releases_err, 2)
            drone = self._SWARM_DRONES[idx]
            self.node_status[f"{drone}.bkt"] = ("done", "landed")
            self.node_status[f"{drone}.body"] = ("done", "detected")
            self._swarm_releases += 1

        elif ev.kind == "BRACKET_RELEASE_ON_ERROR":
            idx = min(self._swarm_releases + self._swarm_releases_err, 2)
            drone = self._SWARM_DRONES[idx]
            self.node_status[f"{drone}.bkt"] = ("error", "released")
            self.node_status[f"{drone}.body"] = ("error", "cancelled")
            self._swarm_releases_err += 1

        # Update badges based on counts.
        succ = self._swarm_releases
        fail_or_cancel = self._swarm_releases_err
        # Heuristic mapping: clean releases count toward success quorum.
        # In the M=2/K=2 scenario, 2 clean releases → quorum_completion;
        # 1 release_on_error after 2 successes → immediate cancel observed.
        self.badges["quorum completion"] = (
            f"{min(succ, 2)}/2 succ, {min(fail_or_cancel, 2)}/2 fail",
            BADGE_OK if succ >= 2 else (
                BADGE_ERROR if fail_or_cancel >= 2 else BADGE_ARMED
            ),
        )
        if fail_or_cancel >= 1 and succ >= 2:
            self.badges["immediate cancel"] = ("observed", BADGE_OK)
        if succ + fail_or_cancel >= 3:
            self.badges["bracket totality x3"] = ("3/3", BADGE_OK)
        else:
            self.badges["bracket totality x3"] = (
                f"{succ + fail_or_cancel}/3", BADGE_ARMED
            )

    def _update_phase_swarm(self, t: float) -> None:
        # Top-level quorum is "running" while any per-drone bracket
        # is still pending; "done" once all 3 have closed.
        closed = (
            self._swarm_releases + self._swarm_releases_err
        )
        opened = self._swarm_acquires
        if opened == 0:
            self.node_status.setdefault("quorum", ("idle", ""))
        elif closed >= 3:
            self.node_status["quorum"] = ("done", "")
            # halt-order propagation: holds once every drone has
            # closed its bracket cleanly.
            self.badges["halt-order propagation"] = ("upheld", BADGE_OK)
        else:
            self.node_status["quorum"] = ("running", "active")


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def _parse_int(detail: str, key: str, default: int = 0) -> int:
    for token in detail.replace(",", " ").split():
        if token.startswith(f"{key}="):
            try:
                return int(token.split("=", 1)[1])
            except ValueError:
                return default
    return default


def _extract_wp(behavior: str) -> str:
    """Extract a waypoint identifier like 'W1' from a behavior name."""
    for token in behavior.replace("(", " ").replace(")", " ").split():
        if token.startswith("W") and token[1:].isdigit():
            return token
    return ""


def _wp_name(idx: int) -> str:
    return f"W{idx + 1}" if 0 <= idx < 4 else ""


def _short(s: str, n: int = 32) -> str:
    return s if len(s) <= n else s[: n - 1] + "\u2026"


# ---------------------------------------------------------------------------
# Renderer: nested-box combinator stack
# ---------------------------------------------------------------------------

def _draw_text(img, text, pos, *, size=0.45, color=TEXT,
               font=cv2.FONT_HERSHEY_SIMPLEX, thickness=1) -> None:
    cv2.putText(img, text, pos, font, size, color, thickness, cv2.LINE_AA)


def _draw_section(img, y: int, title: str) -> int:
    cv2.line(img, (12, y), (PANEL_WIDTH - 12, y), DIVIDER, 1)
    y += 14
    _draw_text(img, title, (14, y + 14), size=0.55, color=TEXT)
    return y + 22


def render_panel(state: OverlayState, t: float) -> np.ndarray:
    panel = np.full((OUTPUT_HEIGHT, PANEL_WIDTH, 3), PANEL_BG, dtype=np.uint8)

    # --- Title ---
    y = 24
    if state.scenario == "arm":
        title = "Arm Pick-and-Place"
    elif state.scenario == "swarm":
        title = "Multi-Drone Swarm SAR"
    else:
        title = "Drone Inspection"
    _draw_text(panel, title,
               (14, y + 20), size=0.82, color=TEXT,
               font=cv2.FONT_HERSHEY_DUPLEX)
    y += 36
    _draw_text(panel, f"t = {t:6.2f}s", (14, y + 14), size=0.5, color=DIM)
    y += 26

    # --- Combinator stack (main feature) ---
    y = _draw_section(panel, y, "Combinator stack (live)")
    y = _render_tree(panel, y, state, t)
    y += 6

    # --- Per-scenario progress visualisation ---
    if state.scenario == "arm":
        y = _draw_section(panel, y, "Phase progress")
        y = _render_arm_phases(panel, y, state)
    elif state.scenario == "swarm":
        y = _draw_section(panel, y, "Quorum progress")
        y = _render_swarm_phases(panel, y, state)
    else:
        y = _draw_section(panel, y, "Waypoint progress")
        y = _render_waypoints(panel, y, state)
    y += 6

    # --- Framework guarantees ---
    y = _draw_section(panel, y, "Framework guarantees")
    y = _render_badges(panel, y, state)
    y += 6

    # --- Event log ---
    y = _draw_section(panel, y, "Recent events")
    _render_event_log(panel, y, state, t)

    return panel


def _render_tree(img, y: int, state: OverlayState, t: float) -> int:
    if state.scenario == "arm":
        tree = arm_scenario_tree()
    elif state.scenario == "swarm":
        tree = swarm_scenario_tree()
    else:
        tree = scenario_tree()
    # Row height
    ROW = 30
    # Left margin grows with depth
    for node in tree:
        status, detail = state.node_status.get(node.key, ("idle", ""))
        colour_active, colour_idle = COMBINATOR_COLOR.get(
            node.kind, COMBINATOR_COLOR["default"]
        )

        # Box region
        left = 14 + node.depth * 10
        right = PANEL_WIDTH - 14
        top = y
        bottom = y + ROW - 4

        # Background fill
        if status == "running":
            fill = colour_active
            border = colour_active
            text_col = (0, 0, 0)
            accent = (20, 20, 20)
        elif status == "done":
            fill = colour_idle
            border = colour_idle
            text_col = (230, 230, 230)
            accent = DIM
        elif status == "error":
            fill = (60, 60, 200)
            border = (90, 90, 220)
            text_col = (240, 240, 240)
            accent = (210, 210, 210)
        else:  # idle
            fill = (45, 45, 52)
            border = (65, 65, 75)
            text_col = (170, 170, 180)
            accent = SUBTLE

        cv2.rectangle(img, (left, top), (right, bottom), fill, -1)
        cv2.rectangle(img, (left, top), (right, bottom), border, 1)

        # Left colour bar (keeps combinator colour visible even when idle)
        bar_col = colour_active if status == "running" else colour_idle
        cv2.rectangle(img, (left, top), (left + 4, bottom), bar_col, -1)

        # Label
        _draw_text(img, node.label.strip(),
                   (left + 10, top + 18), size=0.43, color=text_col)

        # Detail / status on the right
        status_text = {
            "running": "ACTIVE",
            "done": "done",
            "error": "ERROR",
            "idle": "-",
        }[status]
        if detail and status == "running":
            status_text = detail
        elif detail and status in ("done", "error"):
            status_text = f"{status_text}: {detail}"

        (tw, _), _ = cv2.getTextSize(status_text,
                                     cv2.FONT_HERSHEY_SIMPLEX, 0.4, 1)
        _draw_text(img, status_text,
                   (right - tw - 10, top + 18), size=0.4, color=accent)

        y += ROW
    return y


def _render_waypoints(img, y: int, state: OverlayState) -> int:
    ROW = 70
    slot_w = (PANEL_WIDTH - 40) // state.total_waypoints
    for i in range(state.total_waypoints):
        cx = 20 + slot_w // 2 + i * slot_w
        cy = y + ROW // 2 - 6
        if i < state.waypoints_done:
            # Done: draw checkmark as two polylines
            cv2.circle(img, (cx, cy), 22, BADGE_OK, -1)
            cv2.circle(img, (cx, cy), 22, (20, 20, 20), 1)
            pts = np.array(
                [(cx - 9, cy + 1), (cx - 2, cy + 8), (cx + 10, cy - 7)],
                dtype=np.int32,
            )
            cv2.polylines(img, [pts], False, (20, 20, 20), 3, cv2.LINE_AA)
        elif i == state.current_wp and state.waypoints_done < state.total_waypoints:
            # Active
            cv2.circle(img, (cx, cy), 26, BADGE_TRIGGERED, -1)
            cv2.circle(img, (cx, cy), 26, (240, 240, 240), 2)
        else:
            # Pending
            cv2.circle(img, (cx, cy), 22, PANEL_BG, -1)
            cv2.circle(img, (cx, cy), 22, SUBTLE, 2)

        label = f"W{i + 1}"
        (tw, _), _ = cv2.getTextSize(label, cv2.FONT_HERSHEY_SIMPLEX, 0.55, 2)
        _draw_text(img, label, (cx - tw // 2, cy + 40),
                   size=0.55, color=TEXT, thickness=2)
    return y + ROW + 12


def _render_arm_phases(img, y: int, state: OverlayState) -> int:
    """Horizontal phase strip: detect \u2192 plan \u2192 approach \u2192 grasp \u2192 close \u2192 transport \u2192 release."""
    phases = [
        ("detect",    state.node_status.get("detect",          ("idle", ""))[0]),
        ("plan",      state.node_status.get("compute_grasp",   ("idle", ""))[0]),
        ("approach",  state.node_status.get("approach",        ("idle", ""))[0]),
        ("grasp",     state.node_status.get("grasp",           ("idle", ""))[0]),
        ("close",     state.node_status.get("bracket.acquire", ("idle", ""))[0]),
        ("transport", state.node_status.get("bracket.body",    ("idle", ""))[0]),
        ("release",   state.node_status.get("bracket.release", ("idle", ""))[0]),
    ]
    ROW = 60
    n = len(phases)
    margin = 14
    avail = PANEL_WIDTH - 2 * margin
    cell_w = avail // n
    pill_h = 22
    cy = y + ROW // 2 - 6

    for i, (name, status) in enumerate(phases):
        cx = margin + i * cell_w + cell_w // 2
        left = cx - cell_w // 2 + 4
        right = cx + cell_w // 2 - 4

        if status == "running":
            fill = BADGE_TRIGGERED
            border = (240, 240, 240)
            txt = (20, 20, 20)
        elif status == "done":
            fill = BADGE_OK
            border = (20, 20, 20)
            txt = (20, 20, 20)
        elif status == "error":
            fill = BADGE_ERROR
            border = (240, 240, 240)
            txt = (240, 240, 240)
        else:
            fill = (45, 45, 52)
            border = SUBTLE
            txt = (170, 170, 180)

        cv2.rectangle(img, (left, cy - pill_h // 2),
                      (right, cy + pill_h // 2), fill, -1)
        cv2.rectangle(img, (left, cy - pill_h // 2),
                      (right, cy + pill_h // 2), border, 1)

        (tw, _), _ = cv2.getTextSize(name, cv2.FONT_HERSHEY_SIMPLEX, 0.4, 1)
        _draw_text(img, name, (cx - tw // 2, cy + 5),
                   size=0.4, color=txt)

        # Connector arrow to next
        if i < n - 1:
            cv2.line(img, (right + 1, cy), (right + 4, cy), DIM, 1)

    return y + ROW + 12


def _render_swarm_phases(img, y: int, state: OverlayState) -> int:
    """3-drone status panel: per-drone bracket status as coloured pills."""
    drones = ("drone_a", "drone_b", "drone_c")
    palette = (
        (200, 80, 80),    # red
        (80, 200, 80),    # green
        (80, 110, 220),   # blue
    )
    ROW = 64
    n = len(drones)
    margin = 14
    avail = PANEL_WIDTH - 2 * margin
    cell_w = avail // n
    pill_h = 28
    cy = y + ROW // 2 - 4

    for i, name in enumerate(drones):
        status, detail = state.node_status.get(f"{name}.bkt", ("idle", ""))
        cx = margin + i * cell_w + cell_w // 2
        left = cx - cell_w // 2 + 4
        right = cx + cell_w // 2 - 4

        if status == "running":
            fill = palette[i]
            border = (240, 240, 240)
            txt = (20, 20, 20)
            badge_text = "FLYING"
        elif status == "done":
            fill = BADGE_OK
            border = (20, 20, 20)
            txt = (20, 20, 20)
            badge_text = "DETECTED"
        elif status == "error":
            fill = BADGE_ERROR
            border = (240, 240, 240)
            txt = (240, 240, 240)
            badge_text = "CANCELLED"
        else:
            fill = (45, 45, 52)
            border = SUBTLE
            txt = (170, 170, 180)
            badge_text = "idle"

        cv2.rectangle(img, (left, cy - pill_h // 2),
                      (right, cy + pill_h // 2), fill, -1)
        cv2.rectangle(img, (left, cy - pill_h // 2),
                      (right, cy + pill_h // 2), border, 1)

        (tw, _), _ = cv2.getTextSize(name, cv2.FONT_HERSHEY_SIMPLEX, 0.45, 1)
        _draw_text(img, name, (cx - tw // 2, cy - 2),
                   size=0.45, color=txt, thickness=1)
        (tw2, _), _ = cv2.getTextSize(badge_text, cv2.FONT_HERSHEY_SIMPLEX, 0.4, 1)
        _draw_text(img, badge_text, (cx - tw2 // 2, cy + 12),
                   size=0.4, color=txt, thickness=1)

    return y + ROW + 12


def _render_badges(img, y: int, state: OverlayState) -> int:
    ROW = 26
    for name, (label, colour) in state.badges.items():
        # Dot
        cv2.circle(img, (24, y + ROW // 2 - 2), 7, colour, -1)
        cv2.circle(img, (24, y + ROW // 2 - 2), 7, (20, 20, 20), 1)
        _draw_text(img, name, (42, y + ROW // 2 + 3),
                   size=0.42, color=TEXT)
        (tw, _), _ = cv2.getTextSize(label, cv2.FONT_HERSHEY_SIMPLEX, 0.4, 1)
        _draw_text(img, label, (PANEL_WIDTH - 14 - tw, y + ROW // 2 + 3),
                   size=0.4, color=colour)
        y += ROW
    return y


def _render_event_log(img, y: int, state: OverlayState, t: float) -> int:
    ROW = 20
    # Fill from bottom up: newest at top of the log box
    for ev_t, text, combinator in reversed(state.recent):
        if y > OUTPUT_HEIGHT - 16:
            break
        colour = COMBINATOR_COLOR.get(combinator, COMBINATOR_COLOR["default"])[0]
        _draw_text(img, f"{ev_t:6.1f}s", (14, y + 14),
                   size=0.38, color=DIM)
        _draw_text(img, _short(text, 36), (74, y + 14),
                   size=0.38, color=colour)
        y += ROW
    return y


# ---------------------------------------------------------------------------
# Main compositing loop
# ---------------------------------------------------------------------------

def composite(video_path: str, trace_path: str, output_path: str,
              time_offset: float = 0.0, scenario: str = "drone") -> None:
    events, _t0 = load_trace(trace_path)

    cap = cv2.VideoCapture(video_path)
    if not cap.isOpened():
        print(f"ERROR: Cannot open video: {video_path}", file=sys.stderr)
        sys.exit(1)

    fps = cap.get(cv2.CAP_PROP_FPS) or 30.0
    total_frames = int(cap.get(cv2.CAP_PROP_FRAME_COUNT))
    duration = total_frames / fps if fps > 0 else 0.0

    state = OverlayState(events, duration, scenario=scenario)

    fourcc = cv2.VideoWriter_fourcc(*"mp4v")
    writer = cv2.VideoWriter(output_path, fourcc, fps,
                             (OUTPUT_WIDTH, OUTPUT_HEIGHT))

    print(f"Input : {video_path}  ({total_frames} frames, {fps:.1f} fps)")
    print(f"Trace : {trace_path}  ({len(events)} events)")
    print(f"Offset: {time_offset:+.2f}s  (trace_t = video_t - offset)")
    print(f"Output: {output_path}")

    frame_idx = 0
    while True:
        ret, frame = cap.read()
        if not ret:
            break

        h, w = frame.shape[:2]
        if w != 1920 or h != 1080:
            frame = cv2.resize(frame, (1920, 1080))

        # Trace time for this frame.
        video_t = frame_idx / fps
        trace_t = video_t - time_offset
        state.advance_to(trace_t)

        panel = render_panel(state, trace_t)

        composed = np.zeros((OUTPUT_HEIGHT, OUTPUT_WIDTH, 3), dtype=np.uint8)
        composed[:, :1920] = frame
        composed[:, 1920:] = panel
        writer.write(composed)

        frame_idx += 1
        if frame_idx % 200 == 0:
            pct = frame_idx / total_frames * 100 if total_frames else 0
            print(f"  frame {frame_idx}/{total_frames}  ({pct:.0f}%)")

    cap.release()
    writer.release()
    print(f"Done: {frame_idx} frames  ({frame_idx / fps:.1f}s)")


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def main() -> None:
    parser = argparse.ArgumentParser(
        description="Composite Gazebo video with a live combinator overlay."
    )
    parser.add_argument("video", help="Input Gazebo MP4")
    parser.add_argument("trace", help="Input trace JSON")
    parser.add_argument("-o", "--output", required=True,
                        help="Output MP4 path")
    parser.add_argument("--offset", type=float, default=0.0,
                        help="Trace lag relative to video (seconds).")
    parser.add_argument(
        "--scenario", choices=["drone", "arm", "swarm"], default="drone",
        help="Scenario layout (drone, arm, or swarm).",
    )
    args = parser.parse_args()
    composite(args.video, args.trace, args.output, args.offset, args.scenario)


if __name__ == "__main__":
    main()
