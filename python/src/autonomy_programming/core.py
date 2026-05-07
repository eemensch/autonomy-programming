"""Core types, primitive sequencing, and primitive action constructors.

This module defines the ``Behavior`` type and the two non-reactive
**primitive** combinators of the framework's eight-element primitive
set (Definition 5.2 of the paper):

* ``bind``      -- monadic sequencing (Haskell ``>>=``).  PRIMITIVE.
* ``fallback``  -- first-success alternation (Haskell ``?``).  PRIMITIVE.

It also exposes:

* ``sequence``  -- a defined helper that chains a list of behaviours
  with ``bind``; ergonomic sugar, not a primitive.
* ``pure``, ``fail``, ``action`` -- primitive-action constructors used
  to lift Python values, raise framework failures, and embed Python
  coroutines as one-shot behaviours.

Design notes
------------

A Behavior[T] is a *description* of an asynchronous computation that
returns a value of type T. It is not the running computation itself.
This distinction matters for two reasons:

1. Coroutines in Python can only be awaited once, but behaviors must
   be re-runnable (e.g. rSelect restarts a behavior after switching,
   attempt retries on failure).

2. Composition (bind, fallback, parallel, ...) should produce new
   behavior values without executing anything. Execution happens only
   when .run() is called on the composed value.

A Behavior wraps a coroutine *factory*: a zero-argument callable that
produces a fresh coroutine each time it is invoked. This is the Python
analog of Haskell's IO type as a value-of-type-program.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Awaitable, Callable, Generic, TypeVar

from autonomy_programming.tracing import EventKind, emit

T = TypeVar("T")
U = TypeVar("U")
S = TypeVar("S")

CoroFactory = Callable[[], Awaitable[T]]


class BehaviorFailed(Exception):
    """The base exception type for behavior failures.

    The fallback combinator (?) catches exceptions of this type only.
    Other exceptions (e.g. KeyboardInterrupt, programmer errors) propagate
    unchanged. User code should subclass this for domain-specific failures.
    """


@dataclass(frozen=True)
class Done(Generic[T]):
    """Step completed with a final result. Used by monitor_iterate."""
    value: T


@dataclass(frozen=True)
class Continue(Generic[S]):
    """Step completed; advance to next checkpoint. Used by monitor_iterate."""
    checkpoint: S


class Behavior(Generic[T]):
    """A description of an asynchronous computation returning T.

    Construct a Behavior by passing a zero-argument coroutine factory.
    Run it by calling .run(), which produces a fresh coroutine each
    time and awaits it. Compose it via bind, sequence, fallback,
    parallel, rSelect, monitor, etc.

    Behaviors are values, not running tasks. Constructing a Behavior
    has no side effects. Side effects occur only when .run() is awaited.
    """

    __slots__ = ("_factory", "name")

    def __init__(self, factory: CoroFactory[T], name: str = "") -> None:
        self._factory = factory
        self.name = name

    async def run(self) -> T:
        """Execute the behavior and return its result.

        Each call produces a fresh execution. May raise BehaviorFailed
        (or a subclass) to signal failure, or any other exception for
        programming or system errors.
        """
        return await self._factory()

    def __repr__(self) -> str:
        return f"Behavior({self.name!r})" if self.name else "Behavior(...)"


def action(coro_fn: Callable[[], Awaitable[T]], name: str = "") -> Behavior[T]:
    """Lift a zero-argument async function into a Behavior.

    This is the primary way to define a leaf behavior (an atomic action).
    The function is called fresh each time the behavior is run.

    Example:
        async def _read_battery() -> int:
            return await sensor.battery()

        battery_level = action(_read_battery, name="battery_level")
    """
    return Behavior(coro_fn, name=name)


def pure(value: T) -> Behavior[T]:
    """Create a behavior that immediately returns a value with no side effects.

    The Haskell analog is `return`. Useful for lifting plain values into
    the Behavior context, e.g. as the base case of recursive definitions.
    """

    async def _factory() -> T:
        return value

    return Behavior(_factory, name="pure")


def fail(exc: BehaviorFailed) -> Behavior[T]:
    """Create a behavior that immediately fails with the given exception.

    The exception must be a BehaviorFailed (or subclass) so that fallback
    can catch it. The Haskell analog is `throw`.
    """

    async def _factory() -> T:
        raise exc

    return Behavior(_factory, name="fail")


def bind(b: Behavior[T], f: Callable[[T], Behavior[U]]) -> Behavior[U]:
    """Non-reactive sequence with data passing (Haskell's >>=).

    Run b to completion, pass its result to f, then run the resulting
    behavior. The first behavior is *not* re-executed; this is the
    fundamental difference from BT reactive sequence and the structural
    resolution of the progress problem.

    Example:
        find_box = action(...)            # Behavior[Box]
        move_to: Callable[[Box], Behavior[None]] = ...
        bt = bind(find_box, move_to)      # Behavior[None]
    """

    async def _factory() -> U:
        first_result = await b.run()
        emit(EventKind.BIND_STEP, "bind", b.name)
        return await f(first_result).run()

    return Behavior(_factory, name=f"bind({b.name})")


def sequence(b1: Behavior[T], b2: Behavior[U]) -> Behavior[U]:
    """Non-reactive sequence without data passing (Haskell's >>).

    Run b1 to completion, discard its result, run b2, return b2's result.
    Equivalent to bind(b1, lambda _: b2).
    """

    async def _factory() -> U:
        await b1.run()
        return await b2.run()

    return Behavior(_factory, name=f"seq({b1.name},{b2.name})")


def fallback(b1: Behavior[T], b2: Behavior[T]) -> Behavior[T]:
    """Non-reactive fallback / catch (Haskell's ?).

    Run b1; if it raises BehaviorFailed, run b2 instead. b1 and b2 must
    return the same type.

    This is the analog of try/except, *not* the BT reactive Fallback
    node. Fallback here means error recovery, never reactive switching.
    """

    async def _factory() -> T:
        try:
            return await b1.run()
        except BehaviorFailed:
            return await b2.run()

    return Behavior(_factory, name=f"fallback({b1.name},{b2.name})")
