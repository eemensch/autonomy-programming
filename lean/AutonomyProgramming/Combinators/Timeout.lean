/-
`timeout` — deadline-bounded execution.

Python runtime reference: `autonomy_programming.extensions.timeout(duration, bhvr)`.
Runs `bhvr` for at most `duration` seconds. If `bhvr` completes within the
deadline, returns `some result`. If the deadline expires, `bhvr` is cancelled
and the result is `none`. Timeout is not failure — it is an expected outcome
encoded in the `Option` return type.

Two-state model:

* **inTask.** `bhvr` is running; the deadline has not yet fired. All inner
  labels are forwarded (with `complete a` lifted to `complete (some a)`).
  A non-deterministic `timeoutFire` rule may fire at any step where the
  inner task is non-final, producing `complete none` and transitioning to
  the terminal `timedOut` state.
* **timedOut.** Final state (no outgoing transitions). Reached only via
  `timeoutFire`.

Wall-clock duration is not part of the LTS. The `timeoutFire` rule is
non-deterministic, capturing "the deadline may expire at any point" without
committing to a time model. This matches R4/R18b: timing is an implementation
artifact.

The result type is `PointedLTS (Option A)` — the inner `PointedLTS A` is
lifted, analogous to bind's label-alphabet mismatch from `Label A` to
`Label B`.

Theorem Timeout_TypeSafety will prove:
  (i)  Every transition to `timedOut` carries `complete none` (timeout is
       not failure).
  (ii) Every `complete (some a)` originates from an inner `complete a`.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior

namespace AutonomyProgramming
namespace Timeout

/-- States of `timeout bhvr` in environment `e`. -/
inductive State {Env A : Type}
    (bhvr : Behavior Env A) (e : Env) : Type where
  | inTask   (ts : (bhvr e).State) : State bhvr e
  | timedOut                       : State bhvr e

/-- Step relation for `timeout bhvr` in environment `e`.
    Outer label alphabet is `Label (Option A)`. -/
inductive step {Env A : Type}
    (bhvr : Behavior Env A) (e : Env) :
    State bhvr e → Label (Option A) → State bhvr e → Prop where

  /-- Task takes a silent inner step. -/
  | taskTau (ts ts' : (bhvr e).State) :
      (bhvr e).step ts Label.tau ts' →
      step bhvr e (State.inTask ts) Label.tau (State.inTask ts')

  /-- Task completes with result `a`; timeout completes with `some a`. -/
  | taskComplete (ts ts' : (bhvr e).State) (a : A) :
      (bhvr e).step ts (Label.complete a) ts' →
      step bhvr e (State.inTask ts) (Label.complete (Option.some a)) (State.inTask ts')

  /-- Task fails; timeout propagates the failure. -/
  | taskFail (ts ts' : (bhvr e).State) (c : FailCode) :
      (bhvr e).step ts (Label.fail c) ts' →
      step bhvr e (State.inTask ts) (Label.fail c) (State.inTask ts')

  /-- Task receives external halt; timeout propagates. -/
  | taskHalt (ts ts' : (bhvr e).State) :
      (bhvr e).step ts Label.halt ts' →
      step bhvr e (State.inTask ts) Label.halt (State.inTask ts')

  /-- Task fires an internal observation; collapsed to tau. -/
  | taskObserve (ts ts' : (bhvr e).State) (x : Bool) :
      (bhvr e).step ts (Label.observe x) ts' →
      step bhvr e (State.inTask ts) Label.tau (State.inTask ts')

  /-- Deadline expires while task is non-final. Completes with `none`.
      Non-deterministic: may fire at any step. -/
  | timeoutFire (ts : (bhvr e).State) :
      ¬ (bhvr e).isFinal ts →
      step bhvr e (State.inTask ts) (Label.complete Option.none) State.timedOut

/-- The pointed LTS of `timeout bhvr` in environment `e`. -/
def lts {Env A : Type}
    (bhvr : Behavior Env A) (e : Env) : PointedLTS (Option A) :=
  { State := State bhvr e
    step  := step bhvr e
    init  := State.inTask (bhvr e).init }

end Timeout

/-- `timeout bhvr`: deadline-bounded execution returning `Option A`. -/
def timeout {Env A : Type}
    (bhvr : Behavior Env A) : Behavior Env (Option A) :=
  fun e => Timeout.lts bhvr e

end AutonomyProgramming
