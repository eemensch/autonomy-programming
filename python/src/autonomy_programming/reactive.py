"""Reactive composition: ``rSelect``, ``monitor_iterate``, ``monitor``.

Two **primitive** combinators (Definition 5.2 of the paper):

* ``rSelect(test, left, right)`` -- PRIMITIVE.  Reactive switching
  triggered only by an explicit boolean test, never by a tick.
  Resolves the progress problem: the ``left`` and ``right`` branches
  are non-reactive internally, so they make progress as expected.

* ``monitor_iterate(test, recovery, initial, step)`` -- PRIMITIVE.
  Reactive monitoring with a checkpointed iterative task.  When
  ``test`` becomes true the current step is interrupted, ``recovery``
  runs to completion (without monitoring the test), and the iteration
  resumes from the checkpointed state.

One named defined combinator:

* ``monitor(test, recovery, task)`` -- NOT a primitive; defined as
  the unit-checkpoint special case of ``monitor_iterate`` composed
  with the ``mapResult task inl`` lift on the step-function argument.
  Formalised in Lean by Theorem 8.7 (iii) and the bisimulation
  ``monitor_strongBisim``.  Restarts ``task`` from scratch after each
  recovery cycle (no checkpoint preservation).

All are implemented in terms of asyncio tasks with explicit cancellation
of the inactive branch, and an explicit polling cadence for the test.
"""

from __future__ import annotations

import asyncio
from typing import Callable, TypeVar, Union

from autonomy_programming.core import Behavior, Continue, Done
from autonomy_programming.tracing import EventKind, emit

A = TypeVar("A")
S = TypeVar("S")

# Default polling interval for the boolean test, in seconds.
# 20 Hz is a reasonable default for robotics; tighter loops are achievable
# with explicit overrides at call sites.
DEFAULT_POLL_INTERVAL = 0.05


async def _cancel_and_wait(task: asyncio.Task) -> None:
    """Cancel a task and wait for it to actually finish.

    Swallows CancelledError but re-raises any other stored exception so
    non-cancellation failures are not silently lost (R17).

    NOTE: Deliberately duplicated from ``concurrency._cancel_and_wait``.
    The two modules must not take a dependency on each other, so the
    helper is kept local to each.
    """
    if task.done():
        if not task.cancelled():
            exc = task.exception()
            if exc is not None:
                raise exc
        return
    task.cancel()
    try:
        await task
    except asyncio.CancelledError:
        pass


async def _wait_for_done_or_timeout(
    task: asyncio.Task, timeout: float
) -> bool:
    """Wait until either task completes or timeout elapses.

    Returns True if the task completed, False if the timeout elapsed.
    Does not consume the task's result or exception.
    """
    done, _ = await asyncio.wait({task}, timeout=timeout)
    return task in done


def rSelect(
    test: Behavior[bool],
    left: Behavior[A],
    right: Behavior[A],
    *,
    poll_interval: float = DEFAULT_POLL_INTERVAL,
) -> Behavior[A]:
    """Reactive selection (symmetric, two-sided).

    Continuously evaluates `test`. While `test` is true, runs `left`;
    while false, runs `right`. When the test value changes, the active
    branch is cancelled and the other branch is started fresh. Completes
    and returns the result when whichever branch is currently active runs
    to completion.

    Both branches must have the same return type. They never run
    simultaneously.

    Note: rSelect is symmetric. Each branch can be interrupted by a
    flip of the test value, which can cause chattering if the test
    oscillates near its trigger condition. For one-sided interruption
    use `monitor` instead; for a noisy scalar sensor, condition the
    signal first (e.g. `autonomy_programming.signals.hysteresis`).
    """

    async def _factory() -> A:
        current_value = await test.run()
        current_branch = left if current_value else right
        current_task: asyncio.Task = asyncio.create_task(current_branch.run())

        try:
            while True:
                completed = await _wait_for_done_or_timeout(
                    current_task, poll_interval
                )
                if completed:
                    return current_task.result()

                new_value = await test.run()
                if new_value != current_value:
                    await _cancel_and_wait(current_task)
                    current_value = new_value
                    current_branch = left if new_value else right
                    current_task = asyncio.create_task(current_branch.run())
        except BaseException:
            if not current_task.done():
                try:
                    await _cancel_and_wait(current_task)
                except BaseException:
                    pass
            raise

    return Behavior(
        _factory, name=f"rSelect({test.name},{left.name},{right.name})"
    )


def monitor(
    test: Behavior[bool],
    recovery: Behavior[None],
    task: Behavior[A],
    *,
    poll_interval: float = DEFAULT_POLL_INTERVAL,
) -> Behavior[A]:
    """One-sided reactive monitoring.

    Runs `task` while continuously evaluating `test` in the background.
    When `test` becomes true, `task` is cancelled and `recovery` is run
    *to completion*, with the test NOT being monitored during recovery.
    Once recovery finishes, the cycle resumes: test is checked, and if
    false, task is restarted.

    The one-sided property---that recovery is never interrupted by test---
    is what gives monitor its structural chattering-freedom guarantee. A
    noisy or oscillating test can never cause recovery to be aborted
    partway through.

    monitor returns `task`'s result when `task` runs to completion.
    `recovery` returns None because its result is discarded.
    """

    async def _factory() -> A:
        task_run: asyncio.Task | None = None

        try:
            while True:
                # Drain any pending recovery before (re)starting task.
                # If test is true now, recovery must run to completion
                # before we attempt task again.
                while await test.run():
                    emit(EventKind.MONITOR_TRIGGER, "monitor", task.name)
                    emit(EventKind.MONITOR_RECOVERY_START, "monitor", recovery.name)
                    await recovery.run()
                    emit(EventKind.MONITOR_RECOVERY_END, "monitor", recovery.name)

                # test is false: start task and poll test in the background.
                task_run = asyncio.create_task(task.run())
                trigger = False

                while True:
                    completed = await _wait_for_done_or_timeout(
                        task_run, poll_interval
                    )
                    if completed:
                        return task_run.result()

                    if await test.run():
                        emit(EventKind.MONITOR_TRIGGER, "monitor", task.name)
                        trigger = True
                        await _cancel_and_wait(task_run)
                        task_run = None
                        break

                if trigger:
                    # Run recovery to completion. Test is NOT monitored
                    # during this call: this is the chattering-freedom
                    # property. The outer loop will restart task afterward.
                    emit(EventKind.MONITOR_RECOVERY_START, "monitor", recovery.name)
                    await recovery.run()
                    emit(EventKind.MONITOR_RECOVERY_END, "monitor", recovery.name)
        except BaseException:
            if task_run is not None and not task_run.done():
                try:
                    await _cancel_and_wait(task_run)
                except BaseException:
                    pass
            raise

    return Behavior(
        _factory, name=f"monitor({test.name},{recovery.name},{task.name})"
    )


def monitor_iterate(
    test: Behavior[bool],
    recovery: Behavior[None],
    initial: S,
    step: Callable[[S], Behavior[Union[Done[A], Continue[S]]]],
    *,
    poll_interval: float = DEFAULT_POLL_INTERVAL,
) -> Behavior[A]:
    """One-sided reactive monitoring with explicit checkpoint state.

    Like `monitor`, but the task is decomposed into a step function
    `step : S -> Behavior[Done[A] | Continue[S]]`. Each step takes a
    checkpoint and returns either `Done(value)` to terminate or
    `Continue(s')` to advance to the next checkpoint.

    On trigger: the current step is cancelled, recovery runs to
    completion, and the *last completed checkpoint* is reused — not
    the initial state. This gives resume-from-checkpoint semantics
    without breaking memorylessness: each call to `step(s)` is a pure
    function of `s`.

    The test is checked between steps (at natural checkpoints) as
    well as during steps (via polling), giving more responsive
    interruption than `monitor` alone.
    """

    async def _factory() -> A:
        checkpoint = initial
        task_run: asyncio.Task | None = None

        try:
            while True:
                while await test.run():
                    emit(EventKind.MONITOR_TRIGGER, "monitor_iterate", test.name)
                    emit(EventKind.MONITOR_RECOVERY_START, "monitor_iterate", recovery.name)
                    await recovery.run()
                    emit(EventKind.MONITOR_RECOVERY_END, "monitor_iterate", recovery.name)

                task_run = asyncio.create_task(step(checkpoint).run())
                trigger = False

                while True:
                    completed = await _wait_for_done_or_timeout(
                        task_run, poll_interval
                    )
                    if completed:
                        result = task_run.result()
                        task_run = None
                        match result:
                            case Done(value=v):
                                emit(EventKind.MONITOR_ITERATE_DONE, "monitor_iterate", test.name)
                                return v
                            case Continue(checkpoint=s):
                                emit(EventKind.MONITOR_ITERATE_CHECKPOINT, "monitor_iterate", test.name, f"checkpoint={s}")
                                checkpoint = s
                                break

                    if await test.run():
                        emit(EventKind.MONITOR_TRIGGER, "monitor_iterate", test.name)
                        trigger = True
                        await _cancel_and_wait(task_run)
                        task_run = None
                        break

                if trigger:
                    emit(EventKind.MONITOR_RECOVERY_START, "monitor_iterate", recovery.name)
                    await recovery.run()
                    emit(EventKind.MONITOR_RECOVERY_END, "monitor_iterate", recovery.name)
        except BaseException:
            if task_run is not None and not task_run.done():
                try:
                    await _cancel_and_wait(task_run)
                except BaseException:
                    pass
            raise

    return Behavior(
        _factory, name=f"monitor_iterate({test.name},{recovery.name})"
    )
