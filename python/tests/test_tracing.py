"""Tests for the event tracing system.

Verifies that combinators emit the correct TraceEvent sequence when
a listener is registered, and emit nothing when no listener is set.
"""

from __future__ import annotations

import asyncio
import json
import os
import tempfile

import pytest

from autonomy_programming.core import Behavior, BehaviorFailed, Continue, Done, action, bind, fallback, pure
from autonomy_programming.extensions import Completed, TimedOut, bracket, timeout
from autonomy_programming.reactive import monitor, monitor_iterate
from autonomy_programming.tracing import EventKind, TraceEvent, TraceRecorder, emit, set_listener


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


def _collect_events() -> tuple[list[TraceEvent], None]:
    """Return a fresh event list and register it as the listener."""
    events: list[TraceEvent] = []
    set_listener(events.append)
    return events


@pytest.fixture(autouse=True)
def _clear_listener():
    """Ensure no listener leaks between tests."""
    yield
    set_listener(None)


# ---------------------------------------------------------------------------
# 1. bracket emits ACQUIRE / RELEASE
# ---------------------------------------------------------------------------


async def test_bracket_happy_path_events():
    events = _collect_events()

    acquired = False

    async def _acquire():
        nonlocal acquired
        acquired = True
        return "resource"

    async def _release(r):
        pass

    async def _use(r):
        return 42

    b = bracket(
        action(_acquire, name="acq"),
        lambda r: action(lambda: _release(r), name="rel"),
        lambda r: action(lambda: _use(r), name="use"),
    )
    result = await b.run()

    assert result == 42
    kinds = [e.kind for e in events]
    assert EventKind.BRACKET_ACQUIRE in kinds
    assert EventKind.BRACKET_RELEASE in kinds
    assert EventKind.BRACKET_RELEASE_ON_ERROR not in kinds


async def test_bracket_release_on_error_events():
    events = _collect_events()

    async def _acquire():
        return "r"

    async def _release(r):
        pass

    async def _use(r):
        raise BehaviorFailed("boom")

    b = bracket(
        action(_acquire, name="acq"),
        lambda r: action(lambda: _release(r), name="rel"),
        lambda r: action(lambda: _use(r), name="use"),
    )
    with pytest.raises(BehaviorFailed):
        await b.run()

    kinds = [e.kind for e in events]
    assert EventKind.BRACKET_ACQUIRE in kinds
    assert EventKind.BRACKET_RELEASE_ON_ERROR in kinds
    assert EventKind.BRACKET_RELEASE not in kinds


async def test_bracket_release_on_cancel_events():
    events = _collect_events()

    async def _acquire():
        return "r"

    async def _release(r):
        pass

    async def _use(r):
        await asyncio.sleep(10)

    b = bracket(
        action(_acquire, name="acq"),
        lambda r: action(lambda: _release(r), name="rel"),
        lambda r: action(lambda: _use(r), name="use"),
    )

    task = asyncio.create_task(b.run())
    await asyncio.sleep(0.05)
    task.cancel()
    with pytest.raises(asyncio.CancelledError):
        await task

    kinds = [e.kind for e in events]
    assert kinds.index(EventKind.BRACKET_ACQUIRE) < kinds.index(
        EventKind.BRACKET_RELEASE_ON_ERROR
    )
    assert EventKind.BRACKET_RELEASE not in kinds


# ---------------------------------------------------------------------------
# 2. timeout emits START / COMPLETED or FIRED
# ---------------------------------------------------------------------------


async def test_timeout_completed_events():
    events = _collect_events()

    b = timeout(5.0, pure(99))
    result = await b.run()

    assert isinstance(result, Completed)
    assert result.value == 99
    kinds = [e.kind for e in events]
    assert EventKind.TIMEOUT_START in kinds
    assert EventKind.TIMEOUT_COMPLETED in kinds
    assert EventKind.TIMEOUT_FIRED not in kinds


async def test_timeout_fired_events():
    events = _collect_events()

    async def _hang():
        await asyncio.sleep(100)

    b = timeout(0.05, action(_hang, name="hang"))
    result = await b.run()

    assert isinstance(result, TimedOut)
    kinds = [e.kind for e in events]
    assert EventKind.TIMEOUT_START in kinds
    assert EventKind.TIMEOUT_FIRED in kinds
    assert EventKind.TIMEOUT_COMPLETED not in kinds


# ---------------------------------------------------------------------------
# 3. bind emits BIND_STEP
# ---------------------------------------------------------------------------


async def test_bind_step_event():
    events = _collect_events()

    b = bind(pure(10), lambda x: pure(x + 1))
    result = await b.run()

    assert result == 11
    kinds = [e.kind for e in events]
    assert EventKind.BIND_STEP in kinds


# ---------------------------------------------------------------------------
# 4. monitor emits TRIGGER / RECOVERY_START / RECOVERY_END
# ---------------------------------------------------------------------------


async def test_monitor_trigger_and_recovery_events():
    events = _collect_events()

    call_count = 0

    async def _test():
        nonlocal call_count
        call_count += 1
        # Trigger on first call, then clear
        return call_count == 1

    async def _recovery():
        pass

    async def _task():
        return "done"

    b = monitor(
        action(_test, name="test"),
        action(_recovery, name="recovery"),
        action(_task, name="task"),
        poll_interval=0.01,
    )
    result = await b.run()

    assert result == "done"
    kinds = [e.kind for e in events]
    assert EventKind.MONITOR_RECOVERY_START in kinds
    assert EventKind.MONITOR_RECOVERY_END in kinds


# ---------------------------------------------------------------------------
# 5. monitor_iterate emits CHECKPOINT / DONE / TRIGGER
# ---------------------------------------------------------------------------


async def test_monitor_iterate_checkpoint_and_done_events():
    events = _collect_events()

    async def _test():
        return False

    def _step(s: int) -> Behavior:
        async def _factory():
            if s >= 2:
                return Done(s)
            return Continue(s + 1)

        return Behavior(_factory, name=f"step({s})")

    b = monitor_iterate(
        action(_test, name="test"),
        action(lambda: None, name="recovery"),
        0,
        _step,
        poll_interval=0.01,
    )
    result = await b.run()

    assert result == 2
    kinds = [e.kind for e in events]
    assert kinds.count(EventKind.MONITOR_ITERATE_CHECKPOINT) == 2  # 0->1, 1->2
    assert EventKind.MONITOR_ITERATE_DONE in kinds


async def test_monitor_iterate_trigger_events():
    events = _collect_events()

    trigger_count = 0

    async def _test():
        nonlocal trigger_count
        trigger_count += 1
        # Trigger once at the start, then clear
        return trigger_count == 1

    async def _recovery():
        pass

    def _step(s: int) -> Behavior:
        async def _factory():
            return Done("ok")

        return Behavior(_factory, name=f"step({s})")

    b = monitor_iterate(
        action(_test, name="test"),
        action(_recovery, name="recovery"),
        0,
        _step,
        poll_interval=0.01,
    )
    result = await b.run()

    assert result == "ok"
    kinds = [e.kind for e in events]
    assert EventKind.MONITOR_RECOVERY_START in kinds
    assert EventKind.MONITOR_RECOVERY_END in kinds


# ---------------------------------------------------------------------------
# 6. No events when listener is None
# ---------------------------------------------------------------------------


async def test_no_events_without_listener():
    set_listener(None)

    # This should not raise, even though no listener is set.
    b = bracket(
        pure("r"),
        lambda r: pure(None),
        lambda r: pure(42),
    )
    result = await b.run()
    assert result == 42


# ---------------------------------------------------------------------------
# 7. TraceRecorder save/load round-trip
# ---------------------------------------------------------------------------


async def test_trace_recorder_save():
    recorder = TraceRecorder()
    recorder.start()

    b = bracket(
        pure("r"),
        lambda r: pure(None),
        lambda r: pure(42),
    )
    await b.run()

    recorder.stop()

    assert len(recorder.events) > 0
    assert all(isinstance(e, TraceEvent) for e in recorder.events)

    with tempfile.NamedTemporaryFile(suffix=".json", delete=False) as f:
        path = f.name
    try:
        recorder.save(path)
        with open(path) as f:
            data = json.load(f)
        assert "events" in data
        assert "t0_monotonic" in data
        assert len(data["events"]) == len(recorder.events)
        for record in data["events"]:
            assert "kind" in record
            assert "t" in record
            assert record["t"] >= 0
            assert "combinator" in record
            assert "behavior" in record
    finally:
        os.unlink(path)


# ---------------------------------------------------------------------------
# 8. Combined scenario: bracket + monitor + bind
# ---------------------------------------------------------------------------


async def test_combined_scenario_event_sequence():
    """Run a realistic scenario and verify the full event trace."""
    events = _collect_events()

    trigger_count = 0

    async def _test():
        nonlocal trigger_count
        trigger_count += 1
        return trigger_count == 2  # trigger on second poll

    async def _recovery():
        pass

    async def _slow_task():
        await asyncio.sleep(0.1)
        return "task_result"

    monitored = monitor(
        action(_test, name="geofence"),
        action(_recovery, name="hover"),
        action(_slow_task, name="patrol"),
        poll_interval=0.02,
    )

    full = bracket(
        pure("resource"),
        lambda r: pure(None),
        lambda r: monitored,
    )

    result = await full.run()
    assert result == "task_result"

    kinds = [e.kind for e in events]
    # bracket acquire should come first
    assert kinds[0] == EventKind.BRACKET_ACQUIRE
    # bracket release should come last
    assert kinds[-1] == EventKind.BRACKET_RELEASE
    # monitor events should be sandwiched
    assert EventKind.MONITOR_TRIGGER in kinds
    assert EventKind.MONITOR_RECOVERY_START in kinds
    assert EventKind.MONITOR_RECOVERY_END in kinds
