"""Chattering-freedom: monitor's recovery runs to completion regardless of test.

The structural guarantee of `monitor` is that once `recovery` starts, the
test condition is no longer monitored. A noisy or oscillating test cannot
abort recovery partway through. This is the framework's answer to BT
chattering at fallback boundaries.
"""

from __future__ import annotations

import asyncio

import pytest

from autonomy_programming import (
    Continue,
    Done,
    action,
    hysteresis,
    monitor,
    monitor_iterate,
    pure,
    rSelect,
)


async def test_monitor_recovery_completes_under_oscillating_test():
    """Recovery's internal steps must all run, even with a flapping test.

    Property: each recovery cycle, once started, must run all five of its
    internal steps before anything else happens. The test oscillates
    rapidly during the task phase to try to provoke a mid-recovery
    interruption.
    """
    recovery_steps_completed: list[int] = []
    state = {
        "trigger": False,
        "recoveries_done": 0,
        "task_should_finish": False,
    }
    target_recoveries = 3

    async def _flapping_test() -> bool:
        # During the task phase, oscillate every call to try to break recovery.
        # (Recovery never reads this — that's the chattering-freedom property.)
        state["trigger"] = not state["trigger"]
        return state["trigger"]

    async def _multistep_recovery() -> None:
        # Snapshot length so we can verify steps appear contiguously.
        base = len(recovery_steps_completed)
        for i in range(5):
            await asyncio.sleep(0.005)
            recovery_steps_completed.append(i)
        # After enough recoveries, let the task finish next time it runs.
        state["recoveries_done"] += 1
        if state["recoveries_done"] >= target_recoveries:
            state["task_should_finish"] = True
        # Sanity: this recovery's steps were not interleaved with anything.
        assert recovery_steps_completed[base:] == [0, 1, 2, 3, 4]

    async def _task() -> str:
        # Spin until allowed to finish, yielding so the test can flap.
        while not state["task_should_finish"]:
            await asyncio.sleep(0.002)
        return "finished"

    result = await monitor(
        action(_flapping_test),
        action(_multistep_recovery),
        action(_task),
        poll_interval=0.001,
    ).run()

    assert result == "finished"
    # At least the target number of complete recovery cycles occurred.
    assert len(recovery_steps_completed) >= 5 * target_recoveries
    # Recovery steps appear in contiguous groups of 0..4.
    assert len(recovery_steps_completed) % 5 == 0
    for start in range(0, len(recovery_steps_completed), 5):
        assert recovery_steps_completed[start : start + 5] == [0, 1, 2, 3, 4]


async def test_monitor_returns_task_result_when_test_stays_false():
    async def _false_test() -> bool:
        return False

    async def _quick_task() -> int:
        await asyncio.sleep(0.01)
        return 99

    async def _never_recovery() -> None:
        raise AssertionError("recovery should not run")

    result = await monitor(
        action(_false_test),
        action(_never_recovery),
        action(_quick_task),
        poll_interval=0.005,
    ).run()
    assert result == 99


async def test_monitor_initial_true_runs_recovery_first():
    """If test is true at entry, recovery runs before task is started at all."""
    state = {"trigger": True, "recovery_ran": False}

    async def _test() -> bool:
        return state["trigger"]

    async def _recovery() -> None:
        state["recovery_ran"] = True
        state["trigger"] = False  # Clear so task can run.

    async def _task() -> str:
        assert state["recovery_ran"], "task started before recovery"
        return "ok"

    result = await monitor(
        action(_test),
        action(_recovery),
        action(_task),
        poll_interval=0.005,
    ).run()
    assert result == "ok"


async def test_hysteresis_debounces_oscillating_sensor():
    """A Schmitt trigger absorbs noise within the dead band."""
    readings = iter([0.0, 6.0, 4.0, 6.0, 4.0, 11.0, 7.0, 4.0, 0.0])

    async def _sensor() -> float:
        return next(readings)

    debounced = hysteresis(3.0, 10.0, action(_sensor))

    # 0.0 below lo: state stays False (initial).
    assert await debounced.run() is False
    # 6.0 in dead band: state stays False.
    assert await debounced.run() is False
    # 4.0 in dead band: still False.
    assert await debounced.run() is False
    # 6.0 in dead band: still False.
    assert await debounced.run() is False
    # 4.0 in dead band: still False.
    assert await debounced.run() is False
    # 11.0 above hi: flips to True.
    assert await debounced.run() is True
    # 7.0 in dead band: stays True.
    assert await debounced.run() is True
    # 4.0 in dead band: stays True.
    assert await debounced.run() is True
    # 0.0 below lo: flips to False.
    assert await debounced.run() is False


async def test_hysteresis_rejects_inverted_thresholds():
    with pytest.raises(ValueError):
        hysteresis(10.0, 3.0, pure(0.0))


async def test_rselect_switches_branches_on_test_change():
    state = {"left_active": True}
    left_runs = {"n": 0}
    right_runs = {"n": 0}

    async def _test() -> bool:
        return state["left_active"]

    async def _left() -> str:
        left_runs["n"] += 1
        await asyncio.sleep(10.0)  # cancelled
        return "left-done"

    async def _right() -> str:
        right_runs["n"] += 1
        await asyncio.sleep(0.05)
        return "right-done"

    async def _flipper():
        await asyncio.sleep(0.05)
        state["left_active"] = False

    flipper = asyncio.create_task(_flipper())
    result = await rSelect(
        action(_test), action(_left), action(_right), poll_interval=0.005
    ).run()
    await flipper

    assert result == "right-done"
    assert left_runs["n"] >= 1
    assert right_runs["n"] >= 1


# ---------------------------------------------------------------------------
# monitor_iterate: checkpoint-preserving reactive monitoring
# ---------------------------------------------------------------------------


async def test_monitor_iterate_completes_all_steps():
    """All steps complete in order when test never fires."""
    log: list[int] = []

    def _step(idx: int):
        async def _go():
            log.append(idx)
            await asyncio.sleep(0.005)
            if idx >= 3:
                return Done(f"done-at-{idx}")
            return Continue(idx + 1)
        return action(_go, name=f"step-{idx}")

    async def _false() -> bool:
        return False

    async def _never() -> None:
        raise AssertionError("recovery should not run")

    result = await monitor_iterate(
        action(_false), action(_never), 0, _step, poll_interval=0.005
    ).run()

    assert result == "done-at-3"
    assert log == [0, 1, 2, 3]


async def test_monitor_iterate_resumes_at_checkpoint_after_trigger():
    """After trigger + recovery, resumes at the last completed checkpoint."""
    log: list[str] = []
    trigger_at_step = 2
    triggered = False

    def _step(idx: int):
        async def _go():
            log.append(f"step-{idx}")
            await asyncio.sleep(0.05)
            if idx >= 3:
                return Done("complete")
            return Continue(idx + 1)
        return action(_go, name=f"step-{idx}")

    async def _test() -> bool:
        nonlocal triggered
        if not triggered and len(log) >= trigger_at_step + 1:
            triggered = True
            return True
        return False

    async def _recovery() -> None:
        log.append("recovery")

    result = await monitor_iterate(
        action(_test), action(_recovery), 0, _step, poll_interval=0.005
    ).run()

    assert result == "complete"
    assert "recovery" in log
    # After recovery, should resume at checkpoint 2 (last completed was 1,
    # step-2 was interrupted). Step-2 appears at least twice.
    step2_count = sum(1 for x in log if x == "step-2")
    assert step2_count >= 2, f"expected step-2 to re-run after trigger; log={log}"
    # Step-0 appears exactly once (never re-run after trigger).
    assert log.count("step-0") == 1


async def test_monitor_iterate_chattering_free_during_recovery():
    """Recovery's internal steps all run contiguously (not interrupted)."""
    recovery_steps: list[int] = []

    def _step(idx: int):
        async def _go():
            await asyncio.sleep(0.005)
            if idx >= 3:
                return Done("ok")
            return Continue(idx + 1)
        return action(_go, name=f"step-{idx}")

    trigger_once = True

    async def _test() -> bool:
        nonlocal trigger_once
        if trigger_once:
            trigger_once = False
            return True
        return False

    async def _multistep_recovery() -> None:
        base = len(recovery_steps)
        for i in range(3):
            await asyncio.sleep(0.002)
            recovery_steps.append(i)
        assert recovery_steps[base:] == [0, 1, 2]

    result = await monitor_iterate(
        action(_test), action(_multistep_recovery), 0, _step, poll_interval=0.005
    ).run()

    assert result == "ok"
    assert recovery_steps == [0, 1, 2]


async def test_monitor_iterate_checks_test_between_steps():
    """Test fires between step completions, not during a step."""
    log: list[str] = []
    fire_between = True

    def _step(idx: int):
        async def _go():
            log.append(f"step-{idx}")
            if idx >= 3:
                return Done("done")
            return Continue(idx + 1)
        return action(_go, name=f"step-{idx}")

    call_count = 0

    async def _test() -> bool:
        nonlocal call_count
        call_count += 1
        if fire_between and call_count == 2:
            return True
        return False

    async def _recovery() -> None:
        log.append("recovery")

    result = await monitor_iterate(
        action(_test), action(_recovery), 0, _step, poll_interval=0.005
    ).run()

    assert result == "done"
    assert "recovery" in log
