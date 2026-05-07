# `autonomy_programming` cheatsheet

One-page reference. For usage recipes see `HOWTO.md`; for the formal
specification see §4 of the paper.

The framework's surface is **eight primitive combinators** plus
**three named defined combinators**. The primitives are mutually
independent (Definition 5.2 of the paper); each named defined
combinator is a special case of one of the primitives via a
definitional equation (Remark 5.4).

| Primitive | Module | Sketch |
|---|---|---|
| `bind`            | core         | monadic sequencing |
| `fallback`        | core         | first-success alternation |
| `quorum`          | concurrency  | M-of-N concurrency |
| `rSelect`         | reactive     | reactive selection |
| `monitor_iterate` | reactive     | reactive monitoring with checkpoint |
| `timeout`         | extensions   | bounded execution |
| `bracket`         | extensions   | resource lifecycle |
| `on_cancel`       | extensions   | cancellation handler |

| Named defined combinator | Definitional equation                |
|---|---|
| `parallel(b1, b2)`       | `quorum(1, 1, b1, b2)`                |
| `both(b1, b2)`           | `quorum(2, 1, b1, b2)`                |
| `monitor(test, rec, t)`  | `monitor_iterate(test, rec, (), λ_. mapResult t inl)` |

---

## Types

| Type | Meaning |
|---|---|
| `Behavior[T]` | Description of an async computation returning `T`. Not running. Runs via `.run()`. |
| `BehaviorFailed` | Base exception for domain-level failures. Only `fallback` catches this. |
| `Done[T]` | `monitor_iterate` step signals "finished, value `T`". |
| `Continue[S]` | `monitor_iterate` step signals "advance to checkpoint `S`". |
| `Completed[A]` | `timeout` outcome: body finished within the deadline. Value is `value`. |
| `TimedOut` | `timeout` outcome: deadline expired. Empty case. |

`.run()` returns an awaitable. `asyncio.run(b.run())` at the top
level.

---

## Leaves

| Call | Signature | Runs |
|---|---|---|
| `action(fn, name="")` | `(() -> Awaitable[T]) -> Behavior[T]` | Fresh coroutine per `.run()`. |
| `pure(v)` | `T -> Behavior[T]` | Immediately returns `v`. |
| `fail(exc)` | `BehaviorFailed -> Behavior[T]` | Immediately raises. |

Inside a leaf:

- Raise `BehaviorFailed` subclass for domain failure.
- Let `asyncio.CancelledError` propagate for external halt.
- Keep captured state per-call, not module-global.

---

## Non-reactive composition

| Call | Signature | Semantics |
|---|---|---|
| `bind(b, f)` | `(Behavior[T], T -> Behavior[U]) -> Behavior[U]` | Run `b`, pass result to `f`, run. Non-reactive. |
| `sequence(b1, b2)` | `(Behavior[T], Behavior[U]) -> Behavior[U]` | `bind(b1, \_ -> b2)`. |
| `fallback(b1, b2)` | `(Behavior[T], Behavior[T]) -> Behavior[T]` | Run `b1`; on `BehaviorFailed`, run `b2`. |

Non-reactive means the first argument is never re-entered once the
second has started. This is the structural answer to the BT progress
problem.

`fallback` is `try/except`, never reactive switching.

---

## Reactive composition

| Call | Semantics |
|---|---|
| `rSelect(test, left, right, *, poll_interval=0.05)` | Symmetric. While `test` true, run `left`; while false, run `right`. Flip cancels active branch. Same return type. |
| `monitor_iterate(test, recovery, initial, step, *, poll_interval=0.05)` | `step : S -> Behavior[Done[A] | Continue[S]]`. Run `step(initial)` reactively under `test`; on `test` true, run `recovery` to completion without re-checking `test`; resume from last completed checkpoint. |
| `monitor(test, recovery, task, *, poll_interval=0.05)` | Special case of `monitor_iterate` at unit checkpoint: restarts `task` from scratch after each recovery cycle. |

`monitor` and `monitor_iterate` are chattering-free by construction.
`rSelect` is not; use `hysteresis` upstream of a noisy trigger.

---

## Concurrency

| Call | Semantics |
|---|---|
| `quorum(M, K, *bs)` | Run all `bs` concurrently. Succeed when `M` complete with success; fail when `K` complete with failure. First quorum reached wins; **all losers cancelled immediately**. Returns `Behavior[None]`. |
| `parallel(b1, b2)` | Special case of `quorum`: `quorum(1, 1, b1, b2)` — race. |
| `both(b1, b2)` | Special case of `quorum`: `quorum(2, 1, b1, b2)` — join. |

Well-formedness (constructor-time check): `N >= 1`,
`1 <= M, K <= N`, `M + K <= N + 1`. The last conjunct keeps the two
quora mutually exclusive.

Python impl discards results; if you need them, thread via `action`
state or `bind` at the leaf.

---

## Resource discipline

| Call | Semantics |
|---|---|
| `bracket(acquire, release, use)` | Run `acquire -> r`, run `use(r)`, always run `release(r)` on any exit. |
| `on_cancel(b, cleanup)` | Run `b`; if externally cancelled, run `cleanup` before propagating cancel. No-op on success or `BehaviorFailed`. |
| `timeout(duration, b)` | Run `b` with deadline. Returns `Behavior[Completed[A] \| TimedOut]`: `Completed(value=r)` or `TimedOut()`. Failures pass through. |

`bracket` release-failure policy: use-exception wins if both raise.

`timeout` uses an explicit sum type, not `Optional[A]`: timeout is not
failure, and the two outcomes must remain distinguishable for any `A`
(including `None`).

---

## Utilities

| Call | Semantics |
|---|---|
| `void(b)` | Discard `b`'s result. `Behavior[A] -> Behavior[None]`. |
| `label(name, b)` | Identity; attaches a name for tracing. |
| `hysteresis(lo, hi, sensor)` | Schmitt trigger: `Behavior[float] -> Behavior[bool]`. Stateful. Sensor layer, not framework. |

---

## Exit behaviour by combinator

| Combinator | Completion | `BehaviorFailed` | External halt |
|---|---|---|---|
| `action` | Normal return | Raise subclass | Let `CancelledError` propagate |
| `bind(b, f)` | `f`'s result | First to raise propagates | Cancels active child |
| `fallback(b1, b2)` | First to succeed | Both failed → second's `BehaviorFailed` | Cancels active child |
| `rSelect` | Active branch's result | Active branch's failure | Cancels active branch |
| `monitor` | `task`'s completion | `task` or `recovery` failure | Cancels active; no cleanup unless wrapped |
| `quorum(M,K,*bs)` | M-th success | First failure once K-th has raised; others cancelled | Cancels all, drains, propagates |
| `bracket` | `use`'s result | `use` failure, then `release` | Run `release`, then propagate |
| `on_cancel` | `b`'s result | `b`'s failure | Run `cleanup`, then propagate |
| `timeout` | `Completed(value=r)` | `b`'s failure | Cancels `b`, returns `TimedOut()` only on deadline |

---

## Common idioms

```python
# list-chained fallback
def fallback_list(bs):
    return bs[0] if len(bs) == 1 else fallback(bs[0], fallback_list(bs[1:]))

# bounded try-or-fail
def try_within(seconds, b, on_timeout):
    def after(r):
        match r:
            case TimedOut():       return on_timeout
            case Completed(value=v): return pure(v)
    return bind(timeout(seconds, b), after)

# safe outer wrapper for a mission
safe = monitor(battery_low, recharge, on_cancel(mission, park_safely))

# typed data flow between steps
pipeline = bind(detect_object, lambda obj:
           bind(plan_grasp(obj), lambda pose:
                execute_grasp(pose)))

# retry N times then give up
def retry(n, b):
    return b if n == 1 else fallback(b, retry(n - 1, b))
```

---

## Imports (single line)

```python
from autonomy_programming import (
    Behavior, BehaviorFailed, Completed, Continue, Done, TimedOut,
    action, pure, fail,
    bind, sequence, fallback,
    quorum, parallel, both,           # parallel/both are quorum special cases
    rSelect, monitor, monitor_iterate,
    bracket, on_cancel, timeout,
    hysteresis, void, label,
)
```
