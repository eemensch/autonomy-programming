"""Extension primitives and combinator wrappers.

Three **primitive** combinators (Definition 5.2 of the paper):

* ``timeout(d, b)``     -- PRIMITIVE.  Bound the execution time of any
  behaviour; expires as ``complete None`` (not a failure -- see paper
  Remark 8.8).
* ``bracket(acquire, release, use)`` -- PRIMITIVE.  Resource lifecycle
  with the guarantee that ``release`` runs on every exit path of
  ``use``.
* ``on_cancel(b, h)``   -- PRIMITIVE.  Cancellation handler that runs
  ``h`` only on external halt during ``b``.

Combinator wrappers (NOT primitives; defined helpers):

* ``label(name, b)``    -- attach a human-readable name for tracing.
* ``void(b)``           -- discard ``b``'s result.

Signal-conditioning helpers (Schmitt trigger / hysteresis) live in
``autonomy_programming.signals`` --- they sit below the framework, producing
clean booleans from noisy scalars, and are not memoryless.
"""

from __future__ import annotations

import asyncio
from dataclasses import dataclass
from typing import Awaitable, Callable, Generic, TypeVar, Union

from autonomy_programming.core import Behavior
from autonomy_programming.tracing import EventKind, emit

A = TypeVar("A")
R = TypeVar("R")


@dataclass(frozen=True)
class Completed(Generic[A]):
    """A timeout body that finished within the deadline.

    Carries the body's result in ``value``. Mirrors the Lean
    development's ``some a`` constructor of ``Option a`` for the
    result type of ``timeout``.
    """

    value: A


@dataclass(frozen=True)
class TimedOut:
    """The deadline expired before the body completed.

    An empty case (no payload). Mirrors the Lean development's
    ``none`` constructor of ``Option a`` for the result type of
    ``timeout``.
    """


def timeout(
    duration: float, b: Behavior[A]
) -> Behavior[Union[Completed[A], TimedOut]]:
    """Run a behavior with a deadline.

    If ``b`` completes within ``duration`` seconds, returns
    ``Completed(value=result)``. If the deadline expires first,
    ``b`` is cancelled and the result is ``TimedOut()``. The
    explicit sum type forces callers to handle the timeout case
    distinctly from any inhabitant of the body's return type.

    Why a sum type rather than ``Optional[A]``
    ------------------------------------------

    The paper's specification (Definition 8 in the IJRR draft)
    types ``timeout`` as ``Duration -> Behavior a -> Behavior
    (Option a)`` --- a true sum type with two distinct
    constructors ``some a`` and ``none``. In a language where the
    optional's absent marker collides with a value of the body's
    return type (Python's ``None`` doubles as the unit value and
    the absent marker, so ``Optional[None]`` collapses to a
    single inhabitant), ``Optional[A]`` cannot faithfully
    represent ``Option a`` for every ``a``. The explicit
    ``Completed[A] | TimedOut`` representation always
    distinguishes the two outcomes and brings the Python signature
    into 1:1 correspondence with the Lean model in
    ``lean/AutonomyProgramming/Combinators/Timeout.lean``.

    ``BehaviorFailed`` exceptions raised by ``b`` propagate
    normally; only deadline expiry produces ``TimedOut``.
    """

    async def _factory() -> Union[Completed[A], TimedOut]:
        emit(EventKind.TIMEOUT_START, "timeout", b.name, f"duration={duration}")
        try:
            result = await asyncio.wait_for(b.run(), timeout=duration)
            emit(EventKind.TIMEOUT_COMPLETED, "timeout", b.name)
            return Completed(value=result)
        except asyncio.TimeoutError:
            emit(EventKind.TIMEOUT_FIRED, "timeout", b.name, f"duration={duration}")
            return TimedOut()

    return Behavior(_factory, name=f"timeout({duration},{b.name})")


def bracket(
    acquire: Behavior[R],
    release: Callable[[R], Behavior[None]],
    use: Callable[[R], Behavior[A]],
) -> Behavior[A]:
    """Acquire a resource, use it, guarantee release on any exit.

    First runs `acquire` to obtain a resource of type R. Then runs
    `use(resource)`. Whether `use` completes successfully, fails with
    an exception, or is cancelled externally, `release(resource)` is
    guaranteed to run before the bracket exits.

    Release-failure discipline (Choice A, matching Lean T3'): if `use`
    raised and `release` also raises, the release exception is suppressed
    and the original use exception propagates. If `use` succeeded and
    `release` raises, the release exception propagates normally.
    """

    async def _factory() -> A:
        resource = await acquire.run()
        emit(EventKind.BRACKET_ACQUIRE, "bracket", acquire.name)
        exc_from_use = None
        try:
            result = await use(resource).run()
        except BaseException as e:
            exc_from_use = e
        if exc_from_use is not None:
            emit(EventKind.BRACKET_RELEASE_ON_ERROR, "bracket", acquire.name)
        else:
            emit(EventKind.BRACKET_RELEASE, "bracket", acquire.name)
        try:
            await release(resource).run()
        except BaseException:
            if exc_from_use is None:
                raise
        if exc_from_use is not None:
            raise exc_from_use
        return result

    return Behavior(_factory, name=f"bracket({acquire.name})")


def on_cancel(b: Behavior[A], cleanup: Behavior[None]) -> Behavior[A]:
    """Run cleanup only if the behavior is externally cancelled.

    If `b` completes (with success or any exception other than
    CancelledError), `cleanup` does NOT run. If `b` is cancelled by an
    outer task, `cleanup` runs to completion before the cancellation
    propagates.

    This is the lighter-weight cousin of `bracket` for behaviors that
    only need cleanup on interruption, not on every exit.
    """

    async def _factory() -> A:
        try:
            return await b.run()
        except asyncio.CancelledError:
            try:
                await cleanup.run()
            finally:
                raise

    return Behavior(_factory, name=f"on_cancel({b.name})")


def void(b: Behavior[A]) -> Behavior[None]:
    """Discard a behavior's result, returning None.

    Useful when feeding a result-producing behavior into a slot that
    expects Behavior[None], such as monitor's recovery or bracket's
    release.
    """

    async def _factory() -> None:
        await b.run()
        return None

    return Behavior(_factory, name=f"void({b.name})")


def label(name: str, b: Behavior[A]) -> Behavior[A]:
    """Attach a human-readable name to a behavior.

    Semantically the identity: `label(name, b)` runs exactly like `b`.
    The label is metadata for introspection, logging, and visualization.
    """
    return Behavior(b._factory, name=name)
