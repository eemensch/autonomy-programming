# HOWTO: Design a system with `autonomy_programming`

A practical guide for using the reference Python implementation of the
framework to build an autonomous agent. This is a cookbook: short
recipes keyed to the concern each solves. It does not restate the
paper; where paper cross-references are useful they are given inline.

- Companion reference card: `CHEATSHEET.md`
- Full API surface: `autonomy_programming/__init__.py`
- End-to-end examples: `autonomy_programming/scenarios/`
- Integration templates: `autonomy_programming/ros2/` and
  `tests/ros2/`, `tests/gazebo/`

Prerequisite knowledge: Python 3.10+, `asyncio`, basic robotics
concepts. You do not need to have read the paper proofs.

---

## 1. What this is, what it is not

`autonomy_programming` is a *library of composition rules*. You write Python
`async` functions that do the actual work (read a sensor, send a
velocity command, call a planner). The library gives you a small set
of combinators for wiring those functions together with guarantees:
no progress problem, no chattering, typed data flow, disciplined
cleanup.

What it is not:

- **Not a tree engine.** There is no tick loop, no blackboard, no
  XML. The framework is a set of typed Python functions.
- **Not a planner.** The framework composes behaviours you have
  already designed; it does not synthesise them.
- **Not a runtime.** Execution is plain `asyncio`. The library adds
  composition rules on top of standard Python concurrency primitives.

---

## 2. Install and hello world

```bash
cd python
pip install -e .                       # library only
pip install -e ".[test]"              # + pytest / hypothesis
```

The smallest meaningful program composes two actions with `bind`:

```python
import asyncio
from autonomy_programming import action, bind

async def _read_goal():
    return (3.0, 4.0)

async def _move_to(goal):
    x, y = goal
    print(f"driving to ({x}, {y})")

read_goal = action(_read_goal, name="read_goal")       # Behavior[tuple]

def move_to(goal):                                      # tuple -> Behavior[None]
    async def _go():
        await _move_to(goal)
    return action(_go, name=f"move_to({goal})")

program = bind(read_goal, move_to)                      # Behavior[None]
asyncio.run(program.run())
```

Key points illustrated here:

1. A `Behavior[T]` is a *description*, not a running task. Construct
   freely; run exactly when you call `.run()`.
2. `bind(b, f)` runs `b`, passes its return value to `f`, then runs
   the resulting behaviour. This is the framework's typed data-flow
   channel. No shared blackboard.
3. `action(coro_fn)` lifts a zero-argument `async def` into a
   `Behavior`.

---

## 3. Mental model in one paragraph

Every combinator takes `Behavior` values (and possibly plain typed
values) and returns a new `Behavior` value. Nothing runs during
composition. When you eventually call `.run()` on the composed
behaviour, execution begins at the root; each combinator decides how
and when to invoke its children. The framework's structural
guarantees (progress, chattering-freedom, bracket totality) are
properties of this execution; they hold by construction because the
combinators are defined to enforce them. Your job is to pick the
right combinator for each composition step.

---

## 4. Three questions per sub-behaviour

Before you pick a combinator, answer these about each child:

1. **What does it return?** A typed value you need downstream
   (`Behavior[Pose]`, `Behavior[int]`), a boolean test
   (`Behavior[bool]`), or nothing informative (`Behavior[None]`).
   The return type determines which slot in which combinator the
   child can fill.
2. **How can it fail?** Domain-level failure must be raised as a
   `BehaviorFailed` (or subclass). These are caught by `fallback`.
   Anything else (a bug, a system error) is *not* a domain failure
   and should propagate.
3. **How can it be halted?** External cancellation arrives via
   `asyncio.CancelledError`. If the child holds a resource that must
   be released on halt, wrap it in `bracket` or `on_cancel`; if it
   just needs to stop, do nothing special (cancellation propagates).

If you cannot answer (1), (2), (3) for a sub-behaviour, you have not
specified it precisely enough to compose it.

---

## 5. Writing leaves with `action`

`action` is the only way to produce a `Behavior` from arbitrary
Python code.

```python
async def _open_door(door_id: int) -> None:
    await door_api.open(door_id)
    if not await door_api.is_open(door_id):
        raise DoorStuck(door_id)

def open_door(door_id: int):
    async def _go():
        await _open_door(door_id)
    return action(_go, name=f"open_door({door_id})")
```

Rules:

- The wrapped function must be `async def` and take zero arguments.
  Close over parameters by making the outer function return the
  `action` (as above).
- Raise a subclass of `BehaviorFailed` to signal domain-level
  failure. `fallback` only catches `BehaviorFailed` and subclasses.
- Let `asyncio.CancelledError` propagate on external halt. If you
  catch it, you must re-raise.
- Do not share mutable state across invocations unless the state is
  genuinely part of the sensor layer (i.e. a Schmitt trigger). If you
  share state, two independent runs of the same behaviour will
  interfere.
- Do not construct the inner coroutine at module import time. Each
  call to `.run()` produces a fresh coroutine via the factory.

Trivial leaves come pre-built:

- `pure(v)`: immediately completes with value `v`. Use as base case
  of recursive behaviours, or as a no-op continuation.
- `fail(BehaviorFailed("reason"))`: immediately raises that
  exception. Use as a leaf in `fallback` chains.

---

## 6. Non-reactive composition

### 6.1 `bind` — sequencing with typed data flow

```python
bind(b: Behavior[T], f: Callable[[T], Behavior[U]]) -> Behavior[U]
```

Runs `b` to completion, passes its return value to `f`, runs the
result. This is the framework's answer to the BT progress problem:
`b` is never re-entered once `f` has started.

Use when a later step needs data from an earlier step.

```python
plan_path = bind(compute_plan(start, goal), follow_path)
```

### 6.2 `sequence` — sequencing without data flow

```python
sequence(b1: Behavior[T], b2: Behavior[U]) -> Behavior[U]
```

Equivalent to `bind(b1, lambda _: b2)`. Use when the first step has
no informative return value.

```python
raise_arm_then_open = sequence(raise_arm, open_gripper)
```

### 6.3 `fallback` — domain-level failure recovery

```python
fallback(b1: Behavior[T], b2: Behavior[T]) -> Behavior[T]
```

Runs `b1`. If it raises `BehaviorFailed`, runs `b2` with the same
return type. Non-reactive: `b1` is not re-tried after `b2` starts.

This is the analogue of `try/except`, not the BT reactive Fallback
node.

```python
park_somewhere = fallback(park_in_slot(preferred),
                          fallback(park_in_slot(backup), park_on_street))
```

A list-chaining helper is worth writing once per project:

```python
from functools import reduce

def fallback_list(behaviours):
    if not behaviours:
        return fail(NoOptionAvailable())
    return reduce(lambda acc, b: fallback(acc, b), behaviours)
```

### 6.4 `pure` and `fail`

```python
pure(v)                          # immediately returns v
fail(BehaviorFailed("reason"))   # immediately raises
```

Use `pure` when you need a `Behavior[T]` slot filled with a known
value; use `fail` as the empty-case terminator of a list-chained
`fallback`.

---

## 7. Reactive composition

### 7.1 `rSelect` — symmetric reactive switch

```python
rSelect(test: Behavior[bool],
        left: Behavior[A],
        right: Behavior[A],
        *, poll_interval: float = 0.05) -> Behavior[A]
```

Continuously evaluates `test` (polled every `poll_interval` seconds).
While true, runs `left`; while false, runs `right`. When the test
flips, the active branch is cancelled and the other is started
afresh. Completes when whichever branch is currently active runs to
completion. Both branches share a return type.

Use for genuinely symmetric switching (both sides are interruptible
on equal terms).

```python
turn_or_forward = rSelect(too_close_to_wall, turn, drive_forward)
```

`rSelect` does not debounce. If `test` oscillates near threshold,
both branches will chatter. Condition the scalar signal first (see
§9), or use `monitor` for one-sided switching.

### 7.2 `monitor` — one-sided safety combinator

```python
monitor(test: Behavior[bool],
        recovery: Behavior[None],
        task: Behavior[A],
        *, poll_interval: float = 0.05) -> Behavior[A]
```

Runs `task` while polling `test` in the background. When `test`
becomes true, cancels `task` and runs `recovery` *to completion*,
without checking `test` during recovery. When recovery finishes,
restarts `task` from scratch. Completes when `task` runs to
completion uninterrupted.

One-sided: recovery never interrupted by a flipping test. This is
what makes `monitor` chattering-free even when `test` is noisy.

The canonical pattern:

```python
safe_navigation = monitor(battery_low, recharge, navigate_to_goal)
```

### 7.3 `monitor_iterate` — monitored task with checkpoints

```python
monitor_iterate(test: Behavior[bool],
                recovery: Behavior[None],
                initial: S,
                step: Callable[[S], Behavior[Done[A] | Continue[S]]],
                *, poll_interval: float = 0.05) -> Behavior[A]
```

Like `monitor`, but the task is a state-step function. On trigger,
the current step is cancelled and recovery runs; after recovery, the
step resumes from the *last completed checkpoint*, not from scratch.

Use for tasks whose semantics include progress (patrol, multi-stage
sequence, iterative refinement). Each `step(s)` must be a pure
function of `s` so memorylessness is preserved.

```python
from autonomy_programming import Continue, Done

def patrol_step(i: int):
    async def _go():
        if i >= len(waypoints):
            return Done(None)
        await go_to(waypoints[i]).run()
        return Continue(i + 1)
    return action(_go, name=f"patrol_step({i})")

safe_patrol = monitor_iterate(battery_low, recharge, 0, patrol_step)
```

---

## 8. Concurrency

```python
quorum(succ_threshold: int,
       fail_threshold: int,
       *behaviors: Behavior[Any]) -> Behavior[None]
```

Starts every behaviour concurrently. Completes when
`succ_threshold` of them have succeeded (success quorum); fails when
`fail_threshold` of them have failed (failure quorum), propagating
the *first* observed `BehaviorFailed`. Whichever quorum is reached
first determines the outcome, and **every still-running branch is
cancelled immediately** before the call returns or raises. Results
are discarded (return type `None`).

Well-formedness (raised at construction time):

```
N = len(behaviors) >= 1
1 <= succ_threshold <= N
1 <= fail_threshold <= N
succ_threshold + fail_threshold <= N + 1
```

The last conjunct keeps the two quora mutually exclusive: without it
(e.g.\ `quorum(2, 2, b1, b2)`) some executions reach both quora on
the same step and the outcome would be implementation-defined.

### Worked example: triple-redundant fix

Three independent GPS sensors; commit a fix when at least two agree,
abandon the attempt when at least two have failed:

```python
triple_fix = quorum(2, 2, gps_a, gps_b, gps_c)
```

Once two of `gps_a`, `gps_b`, `gps_c` succeed, the remaining sensor
is cancelled the same event-loop step. Once two have failed, the
remaining sensor is cancelled and the failure that reached the quorum
(the second one) propagates.

### Named special cases of `quorum`

Two classical concurrent operators are exposed as named special
cases of `quorum`, with the following definitional equations:

```python
parallel(b1, b2)  ==  quorum(1, 1, b1, b2)   # race
both(b1, b2)      ==  quorum(2, 1, b1, b2)   # join
```

`parallel` is the right call when "either outcome is acceptable and I
want the earlier one"; `both` when "I need two independent sub-tasks
to finish before proceeding."

```python
wait_for_any        = parallel(obstacle_detected, goal_reached)
calibrate_sensors   = both(calibrate_lidar, calibrate_camera)
full_mission        = sequence(calibrate_sensors, execute_plan)
```

### Note on return types

The Python implementation returns `Behavior[None]` for `quorum` (and
therefore for the two named special cases). The paper gives the
M-of-N case a quotient type over the per-branch outcomes; the Python
implementation discards them for simplicity. If you need the
per-branch results, thread them through `action` captured state or
compose with `bind` at the leaf.

### Distinguishing structural commitment

This framework cancels losers *immediately* on threshold hit. Other
mainstream BT engines that ship M-of-N parallel (notably LimboAI's
`BTParallel`) defer the loser cancellation to the next tick. The
distinction matters when the loser holds a resource whose release is
itself reactive: see ``GAMES.md`` and ``LIMBOAI_COMPLIANCE.md``.

---

## 9. Resource discipline

### 9.1 `bracket` — acquire, use, guaranteed release

```python
bracket(acquire: Behavior[R],
        release: Callable[[R], Behavior[None]],
        use:     Callable[[R], Behavior[A]]) -> Behavior[A]
```

Runs `acquire` to get a resource of type `R`. Runs `use(r)`. When
`use` exits (completion, failure, or external halt), runs
`release(r)` before returning.

This is the framework's answer to the "gripper still closed after
interruption" problem. Any resource whose release cannot be skipped
belongs in a `bracket`.

```python
def pick_and_place(obj, destination):
    return bracket(
        acquire=close_gripper(obj),
        release=lambda _: open_gripper(),
        use=lambda _: sequence(navigate_to(destination), release_at(destination)),
    )
```

Release-failure policy: if `use` raises and `release` also raises,
the `release` exception is suppressed and the original exception
from `use` propagates. If `use` succeeded and `release` raises, the
`release` exception propagates.

### 9.2 `on_cancel` — cleanup only on external halt

```python
on_cancel(b: Behavior[A], cleanup: Behavior[None]) -> Behavior[A]
```

Runs `b`. If `b` completes (success or `BehaviorFailed`), `cleanup`
does not run. If `b` is externally cancelled, `cleanup` runs to
completion, then the cancellation propagates.

Lighter than `bracket`. Use when there is no acquire step (the
resource is already held) and you only care about the halt path.

```python
emergency_aware = on_cancel(execute_plan, park_safely)
```

### 9.3 `timeout` — bounded execution

```python
timeout(duration: float, b: Behavior[A]) -> Behavior[Completed[A] | TimedOut]
```

Runs `b` with a deadline. If `b` finishes in time, returns
`Completed(value=result)`. If the deadline expires, cancels `b` and
returns `TimedOut()`. Domain failures from `b` propagate unchanged;
only deadline expiry produces `TimedOut`.

The explicit two-constructor sum type (`Completed[A]` and `TimedOut`)
is deliberate: callers must handle the timeout case, not silently
treat it as failure, and the two outcomes must remain distinguishable
for every body return type `A` -- including the unit type. See the
note at the end of this section for why an `Optional[A]` signature
will not do this in Python.

```python
from autonomy_programming import Completed, TimedOut, bind, fail, timeout

def try_grasp(obj):
    bounded = timeout(10.0, move_to_grasp(obj))

    def after(r):
        match r:
            case TimedOut():
                return fail(GraspTimeout(obj))
            case Completed():
                return close_gripper()

    return bind(bounded, after)
```

If you need the body's value, bind it inside the `Completed` case:

```python
def after(r):
    match r:
        case TimedOut():
            return fail(GraspTimeout(obj))
        case Completed(value=v):
            return record_pose(v)
```

#### Note: why not `Optional[A]`?

The framework specification types `timeout` as `Duration ->
Behavior a -> Behavior (Option a)` -- a sum type with two distinct
constructors `some a` and `none`. In Haskell or Lean, `Option Unit`
has two distinguishable inhabitants for every `a`. In Python, the
idiomatic spelling `Optional[A] = Union[A, None]` collides with the
language's use of `None` as the unit value: `Optional[None]`
collapses to `None`, and a body of type `Behavior[None]` (e.g. a
sequence of side-effecting actions whose result is irrelevant)
cannot be distinguished from a deadline expiry.

The `Completed[A] | TimedOut` representation always distinguishes
the two outcomes regardless of `A`, and brings the Python signature
into 1:1 correspondence with the Lean model in
`lean/AutonomyProgramming/Combinators/Timeout.lean`.

---

## 10. Signal conditioning with `hysteresis`

The reactive combinators guarantee *control-flow* chattering-freedom:
given a clean boolean trigger, they never oscillate. They make no
promise about a *signal-level* boolean derived from a noisy scalar
(`battery_level < 10` where the reading dithers). Condition the
scalar first:

```python
from autonomy_programming import hysteresis, action

async def _read_battery():
    return await sensor.battery_percent()

battery_level = action(_read_battery, name="battery")
battery_low   = hysteresis(lo=10.0, hi=20.0, sensor=battery_level)

safe_job = monitor(battery_low, recharge, main_task)
```

`hysteresis` is stateful by design. It lives in `autonomy_programming.signals`,
not among the framework combinators, for exactly this reason.

---

## 11. Running your system

Once you have a top-level `Behavior`, run it with `asyncio.run`:

```python
import asyncio
asyncio.run(program.run())
```

For long-running agents, wrap the top level in a `monitor` that
watches for an external stop signal, or in `on_cancel` so you can
deliver `SIGINT` cleanly:

```python
agent = on_cancel(mission, shutdown_cleanly)
try:
    asyncio.run(agent.run())
except KeyboardInterrupt:
    pass  # shutdown_cleanly already ran via on_cancel
```

### Tracing

`autonomy_programming.tracing` emits structured events at combinator
transitions (bracket acquire/release, monitor trigger, timeout fire,
etc.). It is zero-cost when no listener is registered.

```python
from autonomy_programming.tracing import TraceRecorder

recorder = TraceRecorder()
recorder.start()
asyncio.run(program.run())
recorder.stop()
recorder.save("trace.json")
```

Use for post-hoc debugging and for reproducing the event-activity
figures in the paper.

---

## 12. Testing

The test suite in `python/tests/` is the canonical source of
patterns. Three idioms recur:

1. **Deterministic fakes.** `autonomy_programming/scenarios/fake_world.py`
   and friends provide `NodeProtocol` implementations that return
   scripted values for each method. Compose your behaviours against
   a fake to verify the logic without a simulator.

2. **Counting actions.** `tests/test_progress.py` shows the pattern:
   an action that increments a counter, composed with the combinator
   under test, then asserted to run exactly once (or once per cycle,
   etc.). This is the template for any structural property.

3. **Async test functions.** `pyproject.toml` sets
   `asyncio_mode = "auto"`, so test functions can be `async def`
   directly without the `@pytest.mark.asyncio` decorator.

Minimum working test:

```python
from autonomy_programming import action, sequence, pure

async def test_sequence_preserves_second_result():
    side_effects = []
    async def _go(): side_effects.append("ran")
    first  = action(_go)
    second = pure(42)
    result = await sequence(first, second).run()
    assert result == 42
    assert side_effects == ["ran"]
```

Run:

```bash
cd python
pytest                                          # all tests
pytest tests/test_progress.py                   # one file
pytest -m "not ros2 and not gazebo"             # skip integration
```

---

## 13. ROS 2 and real deployment

The framework composes against any object implementing
`autonomy_programming.ros2.protocol.NodeProtocol`. For tests this is a
`FakeWorld` instance; for deployment it is a live `rclpy` node
wrapped by `adapt_node`.

```python
import rclpy
from autonomy_programming.ros2 import adapt_node
from autonomy_programming.scenarios.scenario_1 import build_scenario

rclpy.init()
rclpy_node = rclpy.create_node("agent")
proto_node = adapt_node(rclpy_node)

program = build_scenario(proto_node)
asyncio.run(program.run())
```

See:

- `autonomy_programming/scenarios/scenario_1.py` — door navigation with
  battery monitoring, in `monitor` + `bind` + `fallback` form.
- `autonomy_programming/scenarios/scenario_drone.py` and `scenario_arm.py`
  — Gazebo-backed scenarios using the same composition on a real
  physics simulator.
- `tests/ros2/` and `tests/gazebo/` — integration test patterns.

The composition itself is identical in fake-world tests and live
deployment. This is intentional: the framework separates the
behaviour structure from the node adapter.

---

## 14. Common mistakes

- **Using `fallback` for reactive switching.** `fallback` is
  `try/except`, not BT reactive Fallback. For switching on a
  condition, use `rSelect` or `monitor`.

- **Returning a result code instead of raising.** A leaf that
  "returns `False` on failure" cannot be caught by `fallback`. Raise
  a `BehaviorFailed` subclass.

- **Sharing state between `action` invocations.** Each `.run()`
  calls the factory fresh; if the factory captures mutable state,
  two concurrent runs will interfere. Keep leaf state local to
  `_go`, or put it in the sensor layer via `hysteresis` or similar.

- **Constructing the coroutine at import time.**
  `action(my_coroutine())` is wrong: it runs the coroutine once at
  import. Always pass a zero-argument function:
  `action(lambda: my_coroutine_factory())` or `action(_go)`.

- **Forgetting that `parallel` and `both` return `None`.** If you
  need the winner's or joined results, read the note in §8 and
  thread the value out through `bind` or captured state.

- **Assuming `monitor` re-checks `test` during `recovery`.** It does
  not: that is the chattering-free property. If you want the
  recovery to be interruptible, wrap recovery in a nested `monitor`
  or `rSelect`.

- **Writing a `BehaviorFailed` with no message.** Subclass per
  failure kind and include enough context to diagnose from a log:
  `raise DoorStuck(door_id, reason=resp.error)`.

- **Mixing `asyncio.sleep` with blocking calls in a leaf.** Use
  `asyncio.to_thread` or the appropriate async API. A blocking call
  freezes the entire framework: cancellation cannot preempt it.

---

## 15. Future additions to this HOWTO

Items deferred to a follow-up pass:

- **End-to-end narrative walkthrough.** A single full-scenario story
  from problem statement through leaf design, composition,
  deployment, and post-hoc trace analysis. Candidate source:
  `scenarios/scenario_1.py` (door navigation) or `scenario_arm.py`
  (arm pick-and-place in Gazebo). Length target: ~300 lines of
  narrative + code. Add as `python/WALKTHROUGH.md`, linked from §1
  of this file.
- **Performance and tuning.** Guidance on `poll_interval`, cost of
  the tracing layer, rough latency budget for `rSelect` / `monitor`
  at standard polling rates.
- **Patterns catalogue.** Named patterns (retry-with-backoff,
  watchdog, supervised-loop, etc.) built from the combinators, with
  one-paragraph rationale and example per pattern.
