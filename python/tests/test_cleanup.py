"""Resource cleanup on interruption: bracket and on_cancel guarantee
that release / cleanup hooks run when a behavior is cancelled.

This is the structural answer to the BT problem of leaking resources
(grippers held, files open, motors energized) when a reactive parent
interrupts a child.
"""

from __future__ import annotations

import asyncio

import pytest

from autonomy_programming import (
    BehaviorFailed,
    Completed,
    TimedOut,
    action,
    bind,
    bracket,
    monitor,
    on_cancel,
    pure,
    timeout,
)


async def test_bracket_releases_on_success():
    log: list[str] = []

    def _acquire():
        async def _go() -> str:
            log.append("acquire")
            return "resource"
        return action(_go)

    def _release(r: str):
        async def _go() -> None:
            log.append(f"release({r})")
        return action(_go)

    def _use(r: str):
        async def _go() -> int:
            log.append(f"use({r})")
            return 42
        return action(_go)

    result = await bracket(_acquire(), _release, _use).run()
    assert result == 42
    assert log == ["acquire", "use(resource)", "release(resource)"]


async def test_bracket_releases_on_failure():
    log: list[str] = []

    class Boom(BehaviorFailed):
        pass

    def _acquire():
        async def _go() -> str:
            log.append("acquire")
            return "r"
        return action(_go)

    def _release(r: str):
        async def _go() -> None:
            log.append("release")
        return action(_go)

    def _use(r: str):
        async def _go() -> int:
            log.append("use")
            raise Boom("nope")
        return action(_go)

    with pytest.raises(Boom):
        await bracket(_acquire(), _release, _use).run()
    assert log == ["acquire", "use", "release"]


async def test_bracket_releases_on_external_cancellation():
    log: list[str] = []

    def _acquire():
        async def _go() -> str:
            log.append("acquire")
            return "r"
        return action(_go)

    def _release(r: str):
        async def _go() -> None:
            log.append("release")
        return action(_go)

    def _use(r: str):
        async def _go() -> int:
            log.append("use-start")
            await asyncio.sleep(10.0)
            log.append("use-end")
            return 0
        return action(_go)

    behavior = bracket(_acquire(), _release, _use)
    task = asyncio.create_task(behavior.run())
    await asyncio.sleep(0.05)
    task.cancel()
    with pytest.raises(asyncio.CancelledError):
        await task
    assert log == ["acquire", "use-start", "release"]


async def test_on_cancel_does_not_run_on_success():
    cleanup_ran = {"v": False}

    async def _ok() -> int:
        return 7

    async def _cleanup() -> None:
        cleanup_ran["v"] = True

    result = await on_cancel(action(_ok), action(_cleanup)).run()
    assert result == 7
    assert cleanup_ran["v"] is False


async def test_on_cancel_runs_on_external_cancellation():
    cleanup_ran = {"v": False}

    async def _slow() -> int:
        await asyncio.sleep(10.0)
        return 0

    async def _cleanup() -> None:
        cleanup_ran["v"] = True

    behavior = on_cancel(action(_slow), action(_cleanup))
    task = asyncio.create_task(behavior.run())
    await asyncio.sleep(0.02)
    task.cancel()
    with pytest.raises(asyncio.CancelledError):
        await task
    assert cleanup_ran["v"] is True


async def test_on_cancel_does_not_run_on_behavior_failure():
    cleanup_ran = {"v": False}

    class Boom(BehaviorFailed):
        pass

    async def _fail() -> int:
        raise Boom()

    async def _cleanup() -> None:
        cleanup_ran["v"] = True

    with pytest.raises(Boom):
        await on_cancel(action(_fail), action(_cleanup)).run()
    assert cleanup_ran["v"] is False


async def test_timeout_returns_completed_on_success():
    async def _quick() -> int:
        await asyncio.sleep(0.01)
        return 5

    result = await timeout(1.0, action(_quick)).run()
    assert isinstance(result, Completed)
    assert result.value == 5


async def test_timeout_returns_timed_out_on_expiry():
    async def _slow() -> int:
        await asyncio.sleep(10.0)
        return 0

    result = await timeout(0.05, action(_slow)).run()
    assert isinstance(result, TimedOut)


async def test_timeout_distinguishes_completed_none_from_timed_out():
    """A body returning ``None`` is reported as ``Completed(value=None)``,
    distinct from ``TimedOut()``. With the previous ``Optional[A]``
    signature both outcomes collapsed to the same Python ``None`` for
    unit-typed bodies.
    """
    async def _unit_body() -> None:
        await asyncio.sleep(0.005)

    result = await timeout(1.0, action(_unit_body)).run()
    assert isinstance(result, Completed)
    assert result.value is None
    # And distinct from the timed-out shape:
    assert not isinstance(result, TimedOut)


async def test_timeout_propagates_behavior_failure():
    class Boom(BehaviorFailed):
        pass

    async def _fail() -> int:
        raise Boom()

    with pytest.raises(Boom):
        await timeout(1.0, action(_fail)).run()


async def test_bind_external_cancellation_during_left_arg():
    """External `task.cancel()` arriving while `bind`'s left argument
    is still running. Exercises the `bind`-side halt discipline from
    Lemma H of `lean/CLAIMS.md` §1 in isolation: no bracket, no
    monitor, no on_cancel. The left argument enters exactly once, the
    right argument never runs, and `CancelledError` propagates out of
    `bind` cleanly.
    """
    log: list[str] = []

    async def _left() -> int:
        log.append("left-start")
        await asyncio.sleep(10.0)
        log.append("left-end")  # must not reach
        return 1

    def _right_for(x: int):
        async def _go() -> int:
            log.append(f"right-start({x})")
            return x + 1
        return action(_go)

    behavior = bind(action(_left), _right_for)
    task = asyncio.create_task(behavior.run())
    await asyncio.sleep(0.05)
    task.cancel()
    with pytest.raises(asyncio.CancelledError):
        await task

    assert log == ["left-start"]


async def test_bind_external_cancellation_during_right_arg():
    """External `task.cancel()` arriving *after* `bind`'s left argument
    has completed and control has passed to the right argument.
    Combines the structural no-re-entry content of T1 with Lemma H's
    halt discipline: once `b` has reached a final state, `f (result)`
    runs, and a halt during `f` propagates out without re-entering `b`.
    """
    log: list[str] = []

    async def _left() -> int:
        log.append("left-start")
        log.append("left-end")
        return 1

    def _right_for(x: int):
        async def _go() -> int:
            log.append(f"right-start({x})")
            await asyncio.sleep(10.0)
            log.append("right-end")  # must not reach
            return x + 1
        return action(_go)

    behavior = bind(action(_left), _right_for)
    task = asyncio.create_task(behavior.run())
    await asyncio.sleep(0.05)
    task.cancel()
    with pytest.raises(asyncio.CancelledError):
        await task

    assert log == ["left-start", "left-end", "right-start(1)"]
    # Structural no-re-entry: `b` is not revisited during the halt.
    assert log.count("left-start") == 1


async def test_bracket_inside_monitor_releases_on_recovery_trigger():
    """When monitor cancels its task, the inner bracket releases."""
    released = {"v": False}
    state = {"trigger": False}

    async def _test() -> bool:
        return state["trigger"]

    async def _recovery() -> None:
        # Clear the trigger so monitor restarts the task and (this test
        # cancels externally before it can re-acquire).
        state["trigger"] = False

    def _acquire():
        async def _go() -> str:
            return "gripper"
        return action(_go)

    def _release(r: str):
        async def _go() -> None:
            released["v"] = True
        return action(_go)

    def _use(r: str):
        async def _go() -> str:
            await asyncio.sleep(10.0)
            return "done"
        return action(_go)

    inner = bracket(_acquire(), _release, _use)

    async def _runner():
        try:
            await monitor(
                action(_test), action(_recovery), inner, poll_interval=0.005
            ).run()
        except asyncio.CancelledError:
            pass

    task = asyncio.create_task(_runner())
    await asyncio.sleep(0.05)
    state["trigger"] = True
    await asyncio.sleep(0.05)
    task.cancel()
    try:
        await task
    except asyncio.CancelledError:
        pass

    assert released["v"] is True


# ---------------------------------------------------------------------------
# R17: _cancel_and_wait must not swallow non-cancellation exceptions
# ---------------------------------------------------------------------------


async def test_cancel_and_wait_surfaces_stored_exception():
    """R17: if a task has already failed when _cancel_and_wait is called,
    the stored exception is re-raised, not silently lost."""
    from autonomy_programming.reactive import _cancel_and_wait

    async def _failing():
        raise BehaviorFailed("task broke")

    task = asyncio.create_task(_failing())
    await asyncio.sleep(0)  # let the task complete with exception

    assert task.done()
    with pytest.raises(BehaviorFailed, match="task broke"):
        await _cancel_and_wait(task)


async def test_cancel_and_wait_still_swallows_cancelled():
    """_cancel_and_wait continues to swallow CancelledError."""
    from autonomy_programming.reactive import _cancel_and_wait

    async def _slow():
        await asyncio.sleep(10.0)

    task = asyncio.create_task(_slow())
    await asyncio.sleep(0)  # let the task start
    await _cancel_and_wait(task)  # should not raise
    assert task.done()


async def test_monitor_propagates_task_failure_during_cancel():
    """R17: if the monitored task fails in the window between the last
    poll and the cancel, monitor propagates the failure instead of
    silently entering recovery."""
    failed_flag = asyncio.Event()

    async def _task():
        await failed_flag.wait()
        raise BehaviorFailed("real failure")

    check_count = 0

    async def _test() -> bool:
        nonlocal check_count
        check_count += 1
        if check_count <= 1:
            return False  # first check: start the task
        # On the second check the task has already failed, and
        # test returns True — so monitor tries to cancel a done task.
        failed_flag.set()
        await asyncio.sleep(0)  # yield so the task can raise
        return True

    async def _recovery() -> None:
        pass

    b = monitor(
        action(_test), action(_recovery),
        action(_task),
        poll_interval=0.01,
    )
    with pytest.raises(BehaviorFailed, match="real failure"):
        await b.run()


# ---------------------------------------------------------------------------
# R12: bracket release-failure discipline (Choice A / T3')
# ---------------------------------------------------------------------------


async def test_bracket_use_fails_release_fails_preserves_use_exception():
    """R12/T3': if use raises and release also raises, the use exception
    propagates and the release exception is suppressed."""

    class UseBoom(BehaviorFailed):
        pass

    class ReleaseBoom(Exception):
        pass

    def _acquire():
        async def _go() -> str:
            return "r"
        return action(_go)

    def _release(r: str):
        async def _go() -> None:
            raise ReleaseBoom("release broke")
        return action(_go)

    def _use(r: str):
        async def _go() -> int:
            raise UseBoom("use broke")
        return action(_go)

    with pytest.raises(UseBoom, match="use broke"):
        await bracket(_acquire(), _release, _use).run()


async def test_bracket_use_succeeds_release_fails_propagates_release():
    """If use succeeds and release fails, the release exception propagates."""

    class ReleaseBoom(Exception):
        pass

    def _acquire():
        async def _go() -> str:
            return "r"
        return action(_go)

    def _release(r: str):
        async def _go() -> None:
            raise ReleaseBoom("release broke")
        return action(_go)

    def _use(r: str):
        async def _go() -> int:
            return 42
        return action(_go)

    with pytest.raises(ReleaseBoom, match="release broke"):
        await bracket(_acquire(), _release, _use).run()


async def test_bracket_use_fails_release_succeeds():
    """If use raises and release succeeds, the use exception propagates."""

    class UseBoom(BehaviorFailed):
        pass

    log: list[str] = []

    def _acquire():
        async def _go() -> str:
            return "r"
        return action(_go)

    def _release(r: str):
        async def _go() -> None:
            log.append("released")
        return action(_go)

    def _use(r: str):
        async def _go() -> int:
            raise UseBoom("use broke")
        return action(_go)

    with pytest.raises(UseBoom, match="use broke"):
        await bracket(_acquire(), _release, _use).run()
    assert log == ["released"]


async def test_bracket_normal_path():
    """Both use and release succeed; result is returned."""

    def _acquire():
        async def _go() -> str:
            return "r"
        return action(_go)

    def _release(r: str):
        async def _go() -> None:
            pass
        return action(_go)

    def _use(r: str):
        async def _go() -> int:
            return 42
        return action(_go)

    result = await bracket(_acquire(), _release, _use).run()
    assert result == 42
