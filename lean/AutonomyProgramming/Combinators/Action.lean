/-
`action` — the atomic leaf combinator.

Python runtime reference: `autonomy_programming.core.action(coro_fn)` wraps a
zero-argument async function into a `Behavior`. Operationally the leaf has
a simple two-state LTS: a `running` initial state from which exactly one
transition fires on each run — either `complete a` (success), `fail code`
(domain-level failure), or `halt` (external halt from above).

The outcome of the leaf in a given environment is captured by `Outcome`.
The step relation is indexed by an `Outcome` value so each environment
picks out a single completion/failure rule; the halt rule is always
available from `running` regardless of outcome.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior

namespace AutonomyProgramming
namespace Action

/-- States of an atomic-leaf LTS. `running` is the initial state; `done`
    is final (no rule leaves it). -/
inductive State (A : Type) where
  | running : State A
  | done    : State A

/-- The outcome of an atomic leaf in a given environment: success with a
    result, or domain-level failure with a `FailCode`. -/
inductive Outcome (A : Type) where
  | success : A → Outcome A
  | failure : FailCode → Outcome A

/-- Step relation for an atomic leaf whose outcome in the current
    environment is `o`. Three rule families leave `running`:

    * `complete` — fires when `o = success a`; emits `Label.complete a`.
    * `fail`     — fires when `o = failure c`; emits `Label.fail c`.
    * `halt`     — always available; emits `Label.halt` (inbound halt
                    from above, CLAIMS.md §0 *Halt*). -/
inductive step (A : Type) : Outcome A → State A → Label A → State A → Prop where
  | complete (a : A) :
      step A (Outcome.success a) State.running (Label.complete a) State.done
  | fail (c : FailCode) :
      step A (Outcome.failure c) State.running (Label.fail c) State.done
  | halt (o : Outcome A) :
      step A o State.running Label.halt State.done

/-- The pointed LTS of an atomic leaf in a given environment. -/
def lts {Env A : Type} (run : Env → Outcome A) (e : Env) : PointedLTS A :=
  { State := State A
    step  := step A (run e)
    init  := State.running }

end Action

/-- `action run` lifts an environment-dependent outcome function into a
    `Behavior`. Matches the Python runtime's `action(coro_fn)` at the level
    of the minimum primitive set. -/
def action {Env A : Type} (run : Env → Action.Outcome A) : Behavior Env A :=
  fun e => Action.lts run e

end AutonomyProgramming
