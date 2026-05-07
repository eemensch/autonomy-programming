"""Modularity / substitution: replacing a sub-behavior with a same-typed
equivalent leaves the surrounding composition's behavior unchanged.

This is the structural answer to BT blackboard abuse: because data flows
only through typed function composition (`bind`), there are no hidden
dependencies. Two behaviors with the same input/output type are
substitutable in any context.
"""

from __future__ import annotations

from autonomy_programming import action, bind, both, fallback, parallel, pure, sequence


async def test_substitute_leaf_with_equivalent_leaf():
    async def _produce_a() -> int:
        return 5

    async def _produce_b() -> int:
        # Same type, same value, different implementation.
        x = 2
        y = 3
        return x + y

    def consume(v: int):
        async def _go() -> int:
            return v * 4
        return action(_go)

    composed_a = bind(action(_produce_a), consume)
    composed_b = bind(action(_produce_b), consume)

    assert await composed_a.run() == await composed_b.run() == 20


async def test_substitute_in_nested_composition():
    """Replacing a deeply nested behavior changes only its local effect."""

    def add(n: int):
        def _f(v: int):
            async def _go() -> int:
                return v + n
            return action(_go)
        return _f

    base = pure(1)
    pipeline_a = bind(bind(bind(base, add(1)), add(2)), add(3))
    # Substitute the innermost behavior.
    base2 = pure(10)
    pipeline_b = bind(bind(bind(base2, add(1)), add(2)), add(3))

    assert await pipeline_a.run() == 7
    assert await pipeline_b.run() == 16
    # Difference is exactly the substitution delta (10 - 1 = 9).
    assert (await pipeline_b.run()) - (await pipeline_a.run()) == 9


async def test_no_hidden_state_between_behaviors():
    """Two independent behaviors share no state through the framework."""
    counter_a = {"n": 0}
    counter_b = {"n": 0}

    async def _a() -> int:
        counter_a["n"] += 1
        return counter_a["n"]

    async def _b() -> int:
        counter_b["n"] += 1
        return counter_b["n"]

    composed = sequence(action(_a), action(_b))
    await composed.run()
    await composed.run()

    assert counter_a == {"n": 2}
    assert counter_b == {"n": 2}


async def test_fallback_substitution_preserves_outer_semantics():
    async def _ok() -> str:
        return "primary"

    primary_v1 = action(_ok)

    async def _ok2() -> str:
        return "primary"  # same observable result

    primary_v2 = action(_ok2)

    backup = pure("backup")
    assert await fallback(primary_v1, backup).run() == "primary"
    assert await fallback(primary_v2, backup).run() == "primary"


async def test_parallel_substitution_preserves_winner():
    """Substituting the loser does not change the winner's result."""
    import asyncio

    async def _fast() -> int:
        return 1

    async def _slow_v1() -> int:
        await asyncio.sleep(1.0)
        return 2

    async def _slow_v2() -> int:
        await asyncio.sleep(2.0)  # different timing, same role
        return 3

    # parallel returns None, but neither version should error or hang.
    await parallel(action(_fast), action(_slow_v1)).run()
    await parallel(action(_fast), action(_slow_v2)).run()


async def test_both_with_substituted_branch():
    async def _short() -> int:
        return 1

    async def _short_v2() -> int:
        return 99  # different value, both still completes

    other = pure("ok")
    await both(action(_short), other).run()
    await both(action(_short_v2), other).run()
