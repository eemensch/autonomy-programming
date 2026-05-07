/-
`fallback` — non-reactive error recovery.

Python runtime reference: `autonomy_programming.core.fallback(p, q)` runs `p`; if
`p` raises `BehaviorFailed` it runs `q` instead. No reactive switching —
that is `rSelect` / `monitor`, which are out of scope and in scope
respectively for Phase 2.

Operationally, `fallback p q` has two phases:

* **inFirst.** Running `p`. Inner steps propagate with their labels, with
  one exception: a domain-level failure `Label.fail c` from `p` is caught
  by the combinator — it becomes a silent `tau` at the fallback level and
  transitions to `inSecond (q e).init` (a fresh execution of `q`).
* **inSecond.** Running `q`. All inner labels propagate unchanged,
  including `fail` (there is no third alternative to catch onto).

Both arguments and the combinator share the result type `A`, so no label-
alphabet lifting is needed (unlike `bind`). `tau` appears only on the
phase-transition rule.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior

namespace AutonomyProgramming
namespace Fallback

/-- States of `fallback p q` in environment `e`. -/
inductive State {Env A : Type} (p q : Behavior Env A) (e : Env) : Type where
  | inFirst  (ls : (p e).State) : State p q e
  | inSecond (rs : (q e).State) : State p q e

/-- Step relation for `fallback p q`. The `catchFailure` rule is the single
    place where domain-level failure is caught; all other failure
    transitions (including the second argument's) propagate outward. -/
inductive step {Env A : Type} (p q : Behavior Env A) (e : Env) :
    State p q e → Label A → State p q e → Prop where
  -- === First phase: running `p`, catching failures ==================

  | firstTau (ls ls' : (p e).State) :
      (p e).step ls Label.tau ls' →
      step p q e (State.inFirst ls) Label.tau (State.inFirst ls')

  | firstHalt (ls ls' : (p e).State) :
      (p e).step ls Label.halt ls' →
      step p q e (State.inFirst ls) Label.halt (State.inFirst ls')

  | firstObserve (ls ls' : (p e).State) (x : Bool) :
      (p e).step ls (Label.observe x) ls' →
      step p q e (State.inFirst ls) (Label.observe x) (State.inFirst ls')

  | firstComplete (ls ls' : (p e).State) (a : A) :
      (p e).step ls (Label.complete a) ls' →
      step p q e (State.inFirst ls) (Label.complete a) (State.inFirst ls')

  /-- **Catch**: `p` fires a domain-failure transition; fallback absorbs
      the failure into a silent `tau` and enters the second alternative
      at its initial state. -/
  | catchFailure (ls ls' : (p e).State) (c : FailCode) :
      (p e).step ls (Label.fail c) ls' →
      step p q e (State.inFirst ls) Label.tau (State.inSecond (q e).init)

  -- === Second phase: running `q`, no further catch ==================

  | secondTau (rs rs' : (q e).State) :
      (q e).step rs Label.tau rs' →
      step p q e (State.inSecond rs) Label.tau (State.inSecond rs')

  | secondHalt (rs rs' : (q e).State) :
      (q e).step rs Label.halt rs' →
      step p q e (State.inSecond rs) Label.halt (State.inSecond rs')

  | secondObserve (rs rs' : (q e).State) (x : Bool) :
      (q e).step rs (Label.observe x) rs' →
      step p q e (State.inSecond rs) (Label.observe x) (State.inSecond rs')

  | secondComplete (rs rs' : (q e).State) (a : A) :
      (q e).step rs (Label.complete a) rs' →
      step p q e (State.inSecond rs) (Label.complete a) (State.inSecond rs')

  | secondFail (rs rs' : (q e).State) (c : FailCode) :
      (q e).step rs (Label.fail c) rs' →
      step p q e (State.inSecond rs) (Label.fail c) (State.inSecond rs')

/-- The pointed LTS of `fallback p q` in environment `e`. -/
def lts {Env A : Type} (p q : Behavior Env A) (e : Env) : PointedLTS A :=
  { State := State p q e
    step  := step p q e
    init  := State.inFirst (p e).init }

end Fallback

/-- `fallback p q`: run `p`; if it fires a domain-level failure, run `q`. -/
def fallback {Env A : Type} (p q : Behavior Env A) : Behavior Env A :=
  fun e => Fallback.lts p q e

end AutonomyProgramming
