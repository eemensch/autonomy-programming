"""Property tests for the ``quorum`` concurrency primitive.

Structural properties:

    1. ``quorum(1, 1, fast, slow)`` returns on ``fast`` and the slow
       branch is cancelled (the parallel-race special case).
    2. ``quorum(2, 1, ok1, ok2)`` returns only after both finish; with a
       failing branch it raises that failure (the both-join case).
    2b. K >= 2: with two temporally ordered, distinct failures, the
       quorum-reaching (second) failure propagates, not the first
       (mirrors the Lean ``childFailQuorum`` rule).
    3. M-of-N: ``quorum(3, 3, *5_branches)`` succeeds when the third
       success arrives, regardless of whether the other two failed.
    4. Immediate cancellation: when a threshold is hit, every still-
       running branch transitions to cancelled within one event-loop
       step. This is the framework's distinguishing structural
       commitment vs.\\ tick-deferred BT engines (LimboAI's
       ``BTParallel`` defers cancellation by one tick).
    5. Well-formedness: each predicate violation raises
       ``ValueError`` at construction time.
    6. External halt drains every branch before the
       ``CancelledError`` propagates.
"""

from __future__ import annotations

import asyncio
import time

import pytest

from autonomy_programming import (
    BehaviorFailed,
    action,
    pure,
    quorum,
)


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


def _slow(seconds: float, value: int = 0):
    """A leaf that sleeps for ``seconds`` then returns ``value``."""

    async def _go():
        await asyncio.sleep(seconds)
        return value

    return action(_go, name=f"slow({seconds:.3f},{value})")


def _fast(value: int = 0):
    """A leaf that returns immediately."""

    async def _go():
        return value

    return action(_go, name=f"fast({value})")


def _failing(seconds: float = 0.0, msg: str = "boom"):
    """A leaf that fails after ``seconds`` with a ``BehaviorFailed``."""

    class _Boom(BehaviorFailed):
        pass

    async def _go():
        if seconds > 0:
            await asyncio.sleep(seconds)
        raise _Boom(msg)

    return action(_go, name=f"fail({seconds:.3f})")


def _slow_with_cancel_log(seconds: float, log: list, name: str):
    """A leaf that sleeps and records (name, "started"|"cancelled")."""

    async def _go():
        log.append((time.monotonic(), name, "started"))
        try:
            await asyncio.sleep(seconds)
        except asyncio.CancelledError:
            log.append((time.monotonic(), name, "cancelled"))
            raise
        return 0

    return action(_go, name=name)


# ---------------------------------------------------------------------------
# 1. quorum(1, 1, fast, slow) reproduces parallel race
# ---------------------------------------------------------------------------


async def test_quorum_subsumes_parallel():
    """``quorum(1, 1, fast, slow)`` returns when fast finishes; slow
    is cancelled before the call returns."""
    log: list = []
    fast = _fast(99)
    slow = _slow_with_cancel_log(10.0, log, "slow")

    result = await quorum(1, 1, fast, slow).run()
    assert result is None

    cancelled = [e for e in log if e[2] == "cancelled"]
    assert len(cancelled) == 1, log
    assert cancelled[0][1] == "slow"


# ---------------------------------------------------------------------------
# 2. quorum(2, 1, ...) reproduces both join semantics
# ---------------------------------------------------------------------------


async def test_quorum_subsumes_both_happy_path():
    """``quorum(2, 1, ok1, ok2)`` returns only after both succeed."""
    arrivals: list = []

    async def _go1():
        await asyncio.sleep(0.02)
        arrivals.append("ok1")

    async def _go2():
        await asyncio.sleep(0.04)
        arrivals.append("ok2")

    result = await quorum(2, 1, action(_go1), action(_go2)).run()
    assert result is None
    assert sorted(arrivals) == ["ok1", "ok2"]


async def test_quorum_subsumes_both_failure_path():
    """``quorum(2, 1, ok, fail)`` raises the failure; the success branch
    is cancelled."""

    class Boom(BehaviorFailed):
        pass

    log: list = []

    async def _slow_ok():
        log.append((time.monotonic(), "slow_ok", "started"))
        try:
            await asyncio.sleep(10.0)
        except asyncio.CancelledError:
            log.append((time.monotonic(), "slow_ok", "cancelled"))
            raise

    async def _fail():
        await asyncio.sleep(0.01)
        raise Boom("from fail branch")

    with pytest.raises(Boom):
        await quorum(2, 1, action(_slow_ok), action(_fail)).run()

    cancelled = [e for e in log if e[2] == "cancelled"]
    assert len(cancelled) == 1, log


# ---------------------------------------------------------------------------
# 2b. K >= 2: the quorum-reaching failure propagates
# ---------------------------------------------------------------------------


async def test_quorum_propagates_quorum_reaching_failure():
    """``quorum(2, 2, ...)`` with two distinct, temporally ordered
    failures raises the second (quorum-reaching) one, mirroring the
    Lean model's ``childFailQuorum`` rule; the first failure's payload
    is discarded."""
    result = quorum(
        2,
        2,
        _failing(0.01, msg="first-boom"),
        _failing(0.05, msg="second-boom"),
        _slow(10.0),
    )
    with pytest.raises(BehaviorFailed) as excinfo:
        await result.run()
    assert str(excinfo.value) == "second-boom"


# ---------------------------------------------------------------------------
# 3. M-of-N: 3-of-5 succeeds at the third success
# ---------------------------------------------------------------------------


async def test_quorum_M_of_N_3_of_5():
    """Three of five branches succeed at staggered times; the third
    success closes the quorum and the remaining two (one slow-success,
    one slow-failure) are cancelled."""
    arrivals: list = []

    async def _at(seconds, name):
        await asyncio.sleep(seconds)
        arrivals.append(name)

    class Boom(BehaviorFailed):
        pass

    async def _fail_at(seconds, name):
        await asyncio.sleep(seconds)
        arrivals.append(f"FAIL:{name}")
        raise Boom(name)

    # 5 branches: three quick successes, one slow success, one slow fail.
    # M=3 succ, K=3 fail.  The well-formedness M+K=6 <= N+1=6 is exactly
    # at the boundary -- the two quora are mutually exclusive.
    branches = [
        action(lambda: _at(0.01, "A")),
        action(lambda: _at(0.02, "B")),
        action(lambda: _at(0.03, "C")),
        action(lambda: _at(10.0, "D-slow")),
        action(lambda: _fail_at(10.0, "E-slow")),
    ]

    result = await quorum(3, 3, *branches).run()
    assert result is None
    # Three successes arrived; D-slow and E-slow were cancelled.
    assert "A" in arrivals and "B" in arrivals and "C" in arrivals
    assert "D-slow" not in arrivals
    assert "FAIL:E-slow" not in arrivals


# ---------------------------------------------------------------------------
# 4. Immediate cancellation -- the LimboAI-distinct property
# ---------------------------------------------------------------------------


async def test_quorum_immediate_cancel_on_threshold_hit():
    """When the success threshold is hit, every still-running branch
    enters its cancelled state within one event-loop tick of the
    deciding step.

    Concretely: ``quorum(1, 1, fast, slow_a, slow_b, slow_c)``. Once
    fast returns, the three slow branches must all be cancelled and
    awaited before quorum's ``run()`` resolves.
    """
    log: list = []
    fast = _fast()
    a = _slow_with_cancel_log(10.0, log, "a")
    b = _slow_with_cancel_log(10.0, log, "b")
    c = _slow_with_cancel_log(10.0, log, "c")

    t0 = time.monotonic()
    await quorum(1, 1, fast, a, b, c).run()
    elapsed = time.monotonic() - t0

    # Total wall-clock must be small (no sleeping the slow branches'
    # 10 s).  A generous bound: 200 ms.  In practice the loop returns
    # in single-digit milliseconds.
    assert elapsed < 0.2, f"elapsed={elapsed:.3f}s; threshold-hit not immediate"

    cancelled = sorted(e[1] for e in log if e[2] == "cancelled")
    assert cancelled == ["a", "b", "c"], log


# ---------------------------------------------------------------------------
# 5. Well-formedness rejection
# ---------------------------------------------------------------------------


def test_quorum_wellformedness_rejects_zero_n():
    with pytest.raises(ValueError, match="needs at least one"):
        quorum(1, 1)


def test_quorum_wellformedness_rejects_zero_succ():
    with pytest.raises(ValueError, match="succ_threshold"):
        quorum(0, 1, _fast(), _fast())


def test_quorum_wellformedness_rejects_zero_fail():
    with pytest.raises(ValueError, match="fail_threshold"):
        quorum(1, 0, _fast(), _fast())


def test_quorum_wellformedness_rejects_succ_too_large():
    with pytest.raises(ValueError, match="succ_threshold"):
        quorum(3, 1, _fast(), _fast())


def test_quorum_wellformedness_rejects_fail_too_large():
    with pytest.raises(ValueError, match="fail_threshold"):
        quorum(1, 3, _fast(), _fast())


def test_quorum_wellformedness_rejects_overlapping_quora():
    """``quorum(2, 2, b1, b2)`` would admit executions in which both
    quora are reached on the same execution; rejected at construction."""
    with pytest.raises(ValueError, match=r"<= N\+1=3"):
        quorum(2, 2, _fast(), _fast())


# ---------------------------------------------------------------------------
# 6. External halt drains all
# ---------------------------------------------------------------------------


async def test_quorum_external_halt_drains_all():
    """When the outer ``run()`` task is cancelled, every sub-behaviour
    is cancelled and awaited before ``CancelledError`` propagates."""
    log: list = []
    a = _slow_with_cancel_log(10.0, log, "a")
    b = _slow_with_cancel_log(10.0, log, "b")
    c = _slow_with_cancel_log(10.0, log, "c")

    task = asyncio.create_task(quorum(2, 1, a, b, c).run())
    await asyncio.sleep(0.02)
    task.cancel()
    with pytest.raises(asyncio.CancelledError):
        await task

    cancelled = sorted(e[1] for e in log if e[2] == "cancelled")
    assert cancelled == ["a", "b", "c"], log


# ---------------------------------------------------------------------------
# 7. Sanity: pure(...) alongside slow leaves
# ---------------------------------------------------------------------------


async def test_quorum_with_pure_leaf_resolves_immediately():
    """A ``pure(value)`` leaf completes synchronously; quorum(1,1)
    over ``[pure, slow]`` resolves on ``pure``."""
    log: list = []
    slow = _slow_with_cancel_log(10.0, log, "slow")
    await quorum(1, 1, pure(42), slow).run()
    assert any(e[2] == "cancelled" and e[1] == "slow" for e in log)
