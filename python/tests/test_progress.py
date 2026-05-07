"""Progress property: bind/sequence run their first argument exactly once.

This is the structural answer to the BT progress problem. In a reactive
BT sequence, the first child is re-ticked on every cycle, so a child that
is no longer satisfied can prevent the second from running. In this
framework, `bind` and `sequence` await the first behavior to completion
and never re-execute it.
"""

from __future__ import annotations

import asyncio

import pytest

from autonomy_programming import (
    BehaviorFailed,
    action,
    bind,
    fallback,
    pure,
    sequence,
)


def _counting_action(name: str = "count"):
    """Returns (behavior, counter_dict). counter_dict['n'] increments per run."""
    counter = {"n": 0}

    async def _go() -> int:
        counter["n"] += 1
        return counter["n"]

    return action(_go, name=name), counter


async def test_bind_runs_first_exactly_once():
    first, counter = _counting_action()

    def use_result(value: int):
        async def _go() -> int:
            return value * 10

        return action(_go)

    composed = bind(first, use_result)
    result = await composed.run()

    assert counter["n"] == 1
    assert result == 10


async def test_sequence_runs_first_exactly_once():
    first, counter = _counting_action()
    second = pure("done")

    composed = sequence(first, second)
    result = await composed.run()

    assert counter["n"] == 1
    assert result == "done"


async def test_bind_passes_first_result_to_second():
    async def _produce() -> int:
        return 7

    def consume(x: int):
        async def _go() -> int:
            return x + 35

        return action(_go)

    result = await bind(action(_produce), consume).run()
    assert result == 42


async def test_bind_does_not_re_run_first_when_second_takes_time():
    """Even if the second behavior is slow, the first does not re-execute."""
    first, counter = _counting_action()

    def slow_second(_: int):
        async def _go() -> str:
            await asyncio.sleep(0.05)
            return "ok"

        return action(_go)

    await bind(first, slow_second).run()
    assert counter["n"] == 1


async def test_re_running_composed_behavior_re_runs_each_step():
    """Behaviors are values: each .run() invocation is a fresh execution."""
    first, counter = _counting_action()
    composed = sequence(first, pure(None))

    await composed.run()
    await composed.run()
    await composed.run()

    assert counter["n"] == 3


async def test_fallback_only_runs_second_on_failure():
    primary, primary_counter = _counting_action()
    backup, backup_counter = _counting_action()

    composed = fallback(primary, backup)
    await composed.run()

    assert primary_counter["n"] == 1
    assert backup_counter["n"] == 0


async def test_fallback_runs_second_when_first_fails():
    class Boom(BehaviorFailed):
        pass

    async def _failing() -> int:
        raise Boom("nope")

    backup, counter = _counting_action()
    composed = fallback(action(_failing), backup)
    result = await composed.run()

    assert counter["n"] == 1
    assert result == 1


async def test_fallback_does_not_catch_non_behavior_exceptions():
    async def _bug() -> int:
        raise RuntimeError("programmer error")

    backup, counter = _counting_action()
    composed = fallback(action(_bug), backup)

    with pytest.raises(RuntimeError):
        await composed.run()
    assert counter["n"] == 0
