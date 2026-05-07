"""Lightweight event tracing for framework combinators.

Provides a module-level callback mechanism that combinators use to emit
structured events at transition points (bracket acquire/release, monitor
trigger/recovery, checkpoint advance, timeout fire, etc.).

Zero cost when no listener is registered: emit() checks a module-level
variable and returns immediately if it is None.

Usage for recording:

    from autonomy_programming.tracing import TraceRecorder

    recorder = TraceRecorder()
    recorder.start()
    await scenario.run()
    recorder.stop()
    recorder.save("trace.json")
"""

from __future__ import annotations

import json
import time
from dataclasses import asdict, dataclass, field
from enum import Enum, auto
from typing import Callable, Optional


class EventKind(Enum):
    BRACKET_ACQUIRE = auto()
    BRACKET_RELEASE = auto()
    BRACKET_RELEASE_ON_ERROR = auto()
    MONITOR_TRIGGER = auto()
    MONITOR_RECOVERY_START = auto()
    MONITOR_RECOVERY_END = auto()
    MONITOR_ITERATE_CHECKPOINT = auto()
    MONITOR_ITERATE_DONE = auto()
    TIMEOUT_START = auto()
    TIMEOUT_FIRED = auto()
    TIMEOUT_COMPLETED = auto()
    ACTION_START = auto()
    ACTION_END = auto()
    BIND_STEP = auto()
    FALLBACK_TRY = auto()
    FALLBACK_CATCH = auto()


@dataclass(frozen=True)
class TraceEvent:
    kind: EventKind
    timestamp: float  # time.monotonic()
    combinator: str  # e.g. "bracket", "monitor_iterate"
    behavior_name: str  # from Behavior.name
    detail: str = ""  # e.g. "checkpoint=2", "resource=gripper"


# Module-level singleton — zero cost when None.
_listener: Optional[Callable[[TraceEvent], None]] = None


def set_listener(cb: Optional[Callable[[TraceEvent], None]]) -> None:
    """Register or clear the global trace listener."""
    global _listener
    _listener = cb


def emit(
    kind: EventKind,
    combinator: str,
    behavior_name: str,
    detail: str = "",
) -> None:
    """Emit a trace event if a listener is registered."""
    if _listener is not None:
        _listener(
            TraceEvent(kind, time.monotonic(), combinator, behavior_name, detail)
        )


class TraceRecorder:
    """Collects trace events and writes them to a JSON file."""

    def __init__(self) -> None:
        self.events: list[TraceEvent] = []
        self.t0: float = 0.0

    def start(self) -> None:
        self.events.clear()
        self.t0 = time.monotonic()
        set_listener(self._on_event)

    def stop(self) -> None:
        set_listener(None)

    def _on_event(self, ev: TraceEvent) -> None:
        self.events.append(ev)

    def save(self, path: str) -> None:
        """Write events as JSON with relative timestamps."""
        records = []
        for ev in self.events:
            records.append(
                {
                    "kind": ev.kind.name,
                    "t": round(ev.timestamp - self.t0, 6),
                    "combinator": ev.combinator,
                    "behavior": ev.behavior_name,
                    "detail": ev.detail,
                }
            )
        with open(path, "w") as f:
            json.dump({"t0_monotonic": self.t0, "events": records}, f, indent=2)
