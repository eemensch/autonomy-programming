#!/usr/bin/env python3
"""Generate a static timeline figure from a trace JSON for paper inclusion.

Produces a PDF showing:
  - X axis: time (seconds)
  - Y axis: combinator nesting / type
  - Colored horizontal bars for active spans
  - Vertical markers for events (trigger, checkpoint, timeout)
  - Annotations for key moments

Usage:
    python generate_timeline_figure.py <trace.json> -o timeline.pdf
    python generate_timeline_figure.py <trace.json> -o timeline.pdf --title "Drone inspection"
"""

from __future__ import annotations

import argparse
import json
import sys
from dataclasses import dataclass

try:
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    import matplotlib.patches as mpatches
    from matplotlib.patches import FancyBboxPatch
except ImportError:
    print("ERROR: matplotlib is required.", file=sys.stderr)
    print("  pip install matplotlib", file=sys.stderr)
    sys.exit(1)


# ---------------------------------------------------------------------------
# Color scheme
# ---------------------------------------------------------------------------

COLORS = {
    "bracket": "#3498db",
    "monitor": "#e67e22",
    "monitor_iterate": "#d35400",
    "timeout": "#e74c3c",
    "bind": "#2ecc71",
    "fallback": "#9b59b6",
    "default": "#95a5a6",
}

EVENT_MARKERS = {
    "BRACKET_ACQUIRE": {"color": "#3498db", "marker": "^", "label": "acquire"},
    "BRACKET_RELEASE": {"color": "#3498db", "marker": "v", "label": "release"},
    "BRACKET_RELEASE_ON_ERROR": {"color": "#e74c3c", "marker": "v", "label": "release (error)"},
    "MONITOR_TRIGGER": {"color": "#e67e22", "marker": "x", "label": "trigger"},
    "MONITOR_RECOVERY_START": {"color": "#e67e22", "marker": ">", "label": "recovery start"},
    "MONITOR_RECOVERY_END": {"color": "#e67e22", "marker": "<", "label": "recovery end"},
    "MONITOR_ITERATE_CHECKPOINT": {"color": "#d35400", "marker": "D", "label": "checkpoint"},
    "MONITOR_ITERATE_DONE": {"color": "#d35400", "marker": "*", "label": "done"},
    "TIMEOUT_START": {"color": "#e74c3c", "marker": "|", "label": "timeout start"},
    "TIMEOUT_FIRED": {"color": "#e74c3c", "marker": "X", "label": "timeout fired"},
    "TIMEOUT_COMPLETED": {"color": "#2ecc71", "marker": "|", "label": "timeout ok"},
    "BIND_STEP": {"color": "#2ecc71", "marker": ".", "label": "bind"},
}


# ---------------------------------------------------------------------------
# Data
# ---------------------------------------------------------------------------

@dataclass
class Event:
    kind: str
    t: float
    combinator: str
    behavior: str
    detail: str


def load_trace(path: str) -> list[Event]:
    with open(path) as f:
        data = json.load(f)
    return [Event(**e) for e in data["events"]]


# ---------------------------------------------------------------------------
# Span extraction
# ---------------------------------------------------------------------------

@dataclass
class Span:
    combinator: str
    behavior: str
    start: float
    end: float
    unclosed: bool = False  # True if the span has no matching close event


def extract_spans(events: list[Event], end_t: float | None = None) -> list[Span]:
    """Extract active spans from paired start/end events.

    Synthesizes a ``monitor_iterate`` span for traces that contain a
    ``MONITOR_ITERATE_DONE`` event, running from the first
    ``BRACKET_ACQUIRE`` (the natural start of the loop body in our
    drone scenario) to the ``DONE`` marker.
    """
    spans: list[Span] = []
    open_spans: dict[str, tuple[str, float]] = {}  # combinator -> (behavior, start_t)

    for ev in events:
        if ev.kind == "BRACKET_ACQUIRE":
            open_spans["bracket"] = (ev.behavior, ev.t)
        elif ev.kind in ("BRACKET_RELEASE", "BRACKET_RELEASE_ON_ERROR"):
            if "bracket" in open_spans:
                beh, start = open_spans.pop("bracket")
                spans.append(Span("bracket", beh, start, ev.t))
        elif ev.kind == "MONITOR_RECOVERY_START":
            open_spans["recovery"] = (ev.behavior, ev.t)
        elif ev.kind == "MONITOR_RECOVERY_END":
            if "recovery" in open_spans:
                beh, start = open_spans.pop("recovery")
                spans.append(Span("recovery", beh, start, ev.t))
        elif ev.kind == "TIMEOUT_START":
            open_spans["timeout"] = (ev.behavior, ev.t)
        elif ev.kind in ("TIMEOUT_FIRED", "TIMEOUT_COMPLETED"):
            if "timeout" in open_spans:
                beh, start = open_spans.pop("timeout")
                spans.append(Span("timeout", beh, start, ev.t))

    first_acq = next((e for e in events if e.kind == "BRACKET_ACQUIRE"), None)
    done = next((e for e in events if e.kind == "MONITOR_ITERATE_DONE"), None)
    if first_acq is not None and done is not None:
        spans.append(Span("monitor_iterate",
                          "monitorIterate(geofence)",
                          first_acq.t, done.t))

    # Unclosed spans: a combinator entered but never matched a closing
    # event. This is the signature of a cancellation-induced
    # cleanup-skip (e.g., an idiomatic py_trees tree halted
    # mid-transport leaves its bracket open). Carry the span to the
    # last observed event and mark it unclosed so the renderer can
    # distinguish it.
    if open_spans:
        fallback_end = max((ev.t for ev in events), default=0.0)
        span_end = end_t if end_t is not None else fallback_end
        for combinator, (beh, start) in open_spans.items():
            spans.append(Span(combinator, beh, start, span_end, unclosed=True))

    return spans


# ---------------------------------------------------------------------------
# Plotting
# ---------------------------------------------------------------------------

def plot_timeline(
    events: list[Event],
    output_path: str,
    title: str,
    duration: float | None = None,
) -> None:
    # Resolve the visible end time. `duration` (if provided) is the
    # wall-clock window of the recording — used to extend unclosed
    # spans past the last event so that a BRACKET_ACQUIRE-with-no-
    # release is rendered as a span visibly covering the post-halt
    # period captured on video.
    event_max = max((ev.t for ev in events), default=1.0)
    max_t = duration if duration is not None else event_max
    spans = extract_spans(events, end_t=max_t)

    # Only show lanes that actually contain spans for this trace.
    canonical_order = ["bracket", "monitor_iterate", "monitor", "timeout", "recovery", "bind"]
    used = {s.combinator for s in spans}
    combinator_order = [c for c in canonical_order if c in used]
    if not combinator_order:
        combinator_order = ["bracket"]
    y_map = {c: i for i, c in enumerate(combinator_order)}

    spans_h = max(1.4, 0.55 * len(combinator_order) + 0.4)
    fig, (ax_spans, ax_events) = plt.subplots(
        2, 1, figsize=(12, spans_h + 1.2), height_ratios=[spans_h, 1.0],
        sharex=True, gridspec_kw={"hspace": 0.12}
    )

    # Top panel: spans as horizontal bars
    for span in spans:
        y = y_map.get(span.combinator, len(combinator_order))
        color = COLORS.get(span.combinator, COLORS["default"])
        if span.unclosed:
            # Distinctive rendering: hatched fill + dashed right edge
            # indicating the span has no matching close event.
            ax_spans.barh(y, span.end - span.start, left=span.start,
                          height=0.6, color=color, alpha=0.45,
                          edgecolor=color, linewidth=1.2, hatch="//")
            # Dashed vertical line at the (unclosed) right edge to
            # visually call out the missing release.
            ax_spans.vlines(span.end, y - 0.30, y + 0.30,
                            colors=color, linestyles="dashed",
                            linewidth=1.5)
        else:
            ax_spans.barh(y, span.end - span.start, left=span.start,
                          height=0.6, color=color, alpha=0.8,
                          edgecolor="white", linewidth=0.5)
        # Label if span is wide enough
        if (span.end - span.start) > max_t * 0.05:
            mid = (span.start + span.end) / 2
            label = span.behavior if len(span.behavior) <= 15 else span.behavior[:12] + "..."
            suffix = " (unclosed)" if span.unclosed else ""
            text_color = color if span.unclosed else "white"
            text_weight = "bold"
            ax_spans.text(mid, y, label + suffix, ha="center", va="center",
                          fontsize=7, color=text_color, fontweight=text_weight)

    ax_spans.set_yticks(list(range(len(combinator_order))))
    ax_spans.set_yticklabels(combinator_order, fontsize=9)
    ax_spans.set_ylabel("Combinator", fontsize=10)
    ax_spans.set_title(title, fontsize=12, fontweight="bold")
    ax_spans.set_xlim(-0.5, max_t + 0.5)
    ax_spans.invert_yaxis()
    ax_spans.grid(axis="x", alpha=0.3, linestyle="--")

    # Bottom panel: event markers on a single timeline
    plotted_kinds: set[str] = set()
    for ev in events:
        marker_info = EVENT_MARKERS.get(ev.kind)
        if marker_info is None:
            continue
        label = marker_info["label"] if ev.kind not in plotted_kinds else None
        ax_events.scatter(ev.t, 0, marker=marker_info["marker"],
                          color=marker_info["color"], s=40, zorder=5,
                          label=label)
        plotted_kinds.add(ev.kind)

        # Annotate checkpoints
        if ev.kind == "MONITOR_ITERATE_CHECKPOINT" and ev.detail:
            ax_events.annotate(ev.detail, (ev.t, 0), textcoords="offset points",
                               xytext=(0, 12), fontsize=6, ha="center",
                               color=marker_info["color"])

    ax_events.set_yticks([])
    ax_events.set_xlabel("Time (s)", fontsize=10)
    ax_events.set_ylabel("Events", fontsize=10)
    ax_events.grid(axis="x", alpha=0.3, linestyle="--")
    if plotted_kinds:
        ax_events.legend(loc="upper left", bbox_to_anchor=(1.01, 1.0),
                         fontsize=7, ncol=1, framealpha=0.8,
                         borderaxespad=0.0)

    plt.tight_layout(rect=(0, 0, 0.86, 1))
    plt.savefig(output_path, dpi=300, bbox_inches="tight")
    plt.close()
    print(f"Saved: {output_path}")


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def main() -> None:
    parser = argparse.ArgumentParser(
        description="Generate timeline figure from trace JSON")
    parser.add_argument("trace", help="Input trace JSON")
    parser.add_argument("-o", "--output", required=True,
                        help="Output path (PDF or PNG)")
    parser.add_argument("--title", default="Framework Event Timeline",
                        help="Figure title")
    parser.add_argument("--duration", type=float, default=None,
                        help="Override visible time window in seconds "
                             "(extends unclosed spans past last event).")
    args = parser.parse_args()

    events = load_trace(args.trace)
    plot_timeline(events, args.output, args.title, duration=args.duration)


if __name__ == "__main__":
    main()
