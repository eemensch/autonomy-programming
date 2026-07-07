"""Concurrency: ``quorum`` (primitive) with named special cases.

The framework's primitive concurrency operator is::

    quorum :: Nat -> Nat -> [Behavior a] -> Behavior ()        # PRIMITIVE

``quorum(M, K, *bs)`` runs all sub-behaviours concurrently and:

* completes when ``M`` of them have succeeded (success quorum), or
* fails when ``K`` of them have failed (failure quorum), propagating
  the failure that reached the quorum (the K-th observed failure; at
  ``K = 1`` this is the first failure encountered).

Whichever quorum is reached first determines the outcome, and **every
remaining sub-behaviour is cancelled immediately**. This last point is
a deliberate structural commitment of this framework, distinct from
e.g.\\ LimboAI's ``BTParallel``, which defers cancellation by one tick.

Two named defined combinators (NOT primitives; defined as special
cases of ``quorum`` with fixed M, K, and a two-element behaviour list,
formalised in Lean by the bisimulation Theorem 8.7 in the paper)::

    parallel :: Behavior a -> Behavior b -> Behavior ()
    both     :: Behavior a -> Behavior b -> Behavior ()

The definitional equations are::

    parallel(b1, b2)  ==  quorum(1, 1, b1, b2)   # race
    both(b1, b2)      ==  quorum(2, 1, b1, b2)   # join

Results are discarded (return type ``None``). Users wanting to keep
per-branch results should thread them via ``action`` state or compose
with ``bind`` at the leaf.
"""

from __future__ import annotations

import asyncio
from typing import Any, TypeVar

from autonomy_programming.core import Behavior

A = TypeVar("A")
B = TypeVar("B")


async def _cancel_and_wait(task: asyncio.Task) -> None:
    """Cancel a task and wait for it to actually finish.

    Swallows CancelledError but re-raises any other stored exception so
    non-cancellation failures are not silently lost (R17).

    NOTE: Deliberately duplicated from ``reactive._cancel_and_wait``.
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


def _validate_quorum(succ: int, fail: int, n: int) -> None:
    """Well-formedness predicate for ``quorum``::

        N >= 1
        1 <= succ <= N
        1 <= fail <= N
        succ + fail <= N + 1   (mutual exclusion of the two quora)

    The fourth conjunct is load-bearing. Without it, configurations
    such as ``quorum(2, 2, b1, b2)`` admit executions in which both the
    success and failure quora are reached on the same execution; the
    outcome would be implementation-defined. The constructor rejects
    such configurations rather than baking a tie-break rule into the
    runtime.
    """
    if n < 1:
        raise ValueError(
            f"quorum: needs at least one behaviour, got N={n}"
        )
    if not (1 <= succ <= n):
        raise ValueError(
            f"quorum: succ_threshold ({succ}) must satisfy 1 <= succ <= N={n}"
        )
    if not (1 <= fail <= n):
        raise ValueError(
            f"quorum: fail_threshold ({fail}) must satisfy 1 <= fail <= N={n}"
        )
    if succ + fail > n + 1:
        raise ValueError(
            f"quorum: succ_threshold ({succ}) + fail_threshold ({fail}) "
            f"must be <= N+1={n + 1}; otherwise both quora are reachable"
        )


async def _drain_all(tasks: list) -> None:
    """Cancel and await every task that is not already done.

    Used twice in ``quorum``'s ``_factory``: once on the threshold-hit
    happy path (to enforce immediate cancellation of losers), and once
    in the ``except`` branch when a non-``BehaviorFailed`` exception
    propagates out (typically ``CancelledError`` from external halt).
    """
    for t in tasks:
        if not t.done():
            try:
                await _cancel_and_wait(t)
            except BaseException:
                # Other tasks may still need to be drained; swallow
                # cancellation-time exceptions.
                pass


def quorum(
    succ_threshold: int,
    fail_threshold: int,
    *behaviors: Behavior[Any],
) -> Behavior[None]:
    """Run all ``behaviors`` concurrently; resolve on the first quorum.

    Returns ``None`` once ``succ_threshold`` sub-behaviours have
    succeeded; raises the quorum-reaching ``BehaviorFailed`` (the one
    whose arrival tips the failure count to ``fail_threshold``) once
    ``fail_threshold`` have failed. The two quora are mutually
    exclusive by construction (see ``_validate_quorum``).

    On either quorum hit, every sub-behaviour that has not already
    terminated is cancelled and awaited before this combinator
    returns or raises. Cancellation is *immediate* in the sense that
    no further iterations of ``asyncio.as_completed``'s loop body run
    after the threshold-deciding step; see the framework's structural
    commitment vs.\\ tick-deferred BT engines documented in
    ``GAMES.md`` and ``LIMBOAI_COMPLIANCE.md``.

    External cancellation (``asyncio.CancelledError``) drains all
    sub-behaviours in arbitrary order and propagates.
    """
    _validate_quorum(succ_threshold, fail_threshold, len(behaviors))

    async def _factory() -> None:
        tasks = [asyncio.create_task(b.run()) for b in behaviors]
        succ_count = 0
        fail_count = 0
        quorum_failure: BaseException | None = None
        try:
            for fut in asyncio.as_completed(tasks):
                try:
                    await fut
                    succ_count += 1
                except asyncio.CancelledError:
                    # External halt: drain everything and re-raise.
                    raise
                except BaseException as e:
                    fail_count += 1
                    if fail_count == fail_threshold:
                        # Propagate the failure that reaches the quorum
                        # (mirrors the Lean `childFailQuorum` rule; at
                        # K = 1 it is the first failure).
                        quorum_failure = e

                if succ_count >= succ_threshold:
                    break
                if fail_count >= fail_threshold:
                    break
        except BaseException:
            await _drain_all(tasks)
            raise

        # Threshold reached: cancel every still-running task immediately.
        await _drain_all(tasks)

        if fail_count >= fail_threshold and quorum_failure is not None:
            raise quorum_failure
        return None

    name_inner = ",".join(b.name for b in behaviors)
    return Behavior(
        _factory,
        name=f"quorum({succ_threshold},{fail_threshold},{name_inner})",
    )


def parallel(b1: Behavior[A], b2: Behavior[B]) -> Behavior[None]:
    """Race: complete when the first behaviour completes, cancel the other.

    Equivalent to ``quorum(1, 1, b1, b2)`` and kept as an ergonomic
    alias; semantics identical to the previous standalone
    implementation.
    """
    return quorum(1, 1, b1, b2)


def both(b1: Behavior[A], b2: Behavior[B]) -> Behavior[None]:
    """Wait for both behaviours to complete.

    Equivalent to ``quorum(2, 1, b1, b2)`` and kept as an ergonomic
    alias; semantics identical to the previous standalone
    implementation.
    """
    return quorum(2, 1, b1, b2)
