/-
`bind` — non-reactive monadic sequencing.

Python runtime reference: `autonomy_programming.core.bind(b, f)` runs `b` to
completion, then applies `f` to its result and runs the resulting behaviour.

Operationally, `bind b f` has two phases:

* **inLeft.** Running the left argument `b`. Inner steps of `(b e)` are
  exposed at the bind level. When `b` fires its completion transition
  `(Label.complete a)`, bind fires a silent `tau` and transitions to
  `inRight a ((f a) e).init` — a fresh execution of `f a` in the current
  environment.
* **inRight a.** Running `f a`. Inner steps propagate similarly. `f a`'s
  completion transition fires `Label.complete bResult` at the bind level
  and lands in a final state of `(f a) e`, which is also final in bind's
  own LTS (no outgoing rule).

The label-alphabet mismatch between `(b e)`'s `Label A` and bind's outer
`Label B` is handled per-rule: `halt`, `fail`, `observe`, `tau` are
type-independent constructors and are reconstructed at `Label B`;
`Label.complete a` is special-cased by the `handoff` rule (which fires
`tau` at the outer level because `a : A`, not `B`).

This file defines the operational shape only. Bind_NoReEntry's proof — "no transition
rule takes an `inRight` state to an `inLeft` state" — is Phase 2c.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior

namespace AutonomyProgramming
namespace Bind

/-- States of `bind b f` in environment `e`.

    * `inLeft ls`         — running `b`; `ls : (b e).State`
    * `inRight a rs`      — after `b` produced `a`, running `f a`;
                              `rs : ((f a) e).State`
-/
inductive State {Env A B : Type} (b : Behavior Env A) (f : A → Behavior Env B)
    (e : Env) : Type where
  | inLeft  (ls : (b e).State) : State b f e
  | inRight (a : A) (rs : ((f a) e).State) : State b f e

/-- Step relation for `bind b f` in environment `e`. Rule count is high
    because the outer label alphabet is `Label B` and the inner left LTS
    uses `Label A`; each inner-label kind gets its own propagation rule. -/
inductive step {Env A B : Type} (b : Behavior Env A) (f : A → Behavior Env B)
    (e : Env) : State b f e → Label B → State b f e → Prop where
  -- === Left phase: step through `(b e)` ==============================

  /-- Left takes a silent `tau` step. -/
  | leftTau (ls ls' : (b e).State) :
      (b e).step ls Label.tau ls' →
      step b f e (State.inLeft ls) Label.tau (State.inLeft ls')

  /-- Left takes a halt step; bind propagates halt outward-in-place. Lemma
      H will bind this rule to the halt discipline. -/
  | leftHalt (ls ls' : (b e).State) :
      (b e).step ls Label.halt ls' →
      step b f e (State.inLeft ls) Label.halt (State.inLeft ls')

  /-- Left takes a domain-failure step; bind propagates the failure. -/
  | leftFail (ls ls' : (b e).State) (c : FailCode) :
      (b e).step ls (Label.fail c) ls' →
      step b f e (State.inLeft ls) (Label.fail c) (State.inLeft ls')

  /-- Left takes an observation step (unusual at the bind level, but possible
      if `b` is itself a `monitor`); bind exposes the observation upward. -/
  | leftObserve (ls ls' : (b e).State) (x : Bool) :
      (b e).step ls (Label.observe x) ls' →
      step b f e (State.inLeft ls) (Label.observe x) (State.inLeft ls')

  /-- **Phase transition.** Left completes with result `a`; bind fires a
      silent `tau` and hands off to a fresh execution of `f a`. This is the
      rule Bind_NoReEntry's content quantifies over: it is the *only* rule whose target
      is an `inRight` state, and there is no rule that takes an `inRight`
      state back to an `inLeft` state. -/
  | handoff (ls ls' : (b e).State) (a : A) :
      (b e).step ls (Label.complete a) ls' →
      step b f e (State.inLeft ls) Label.tau (State.inRight a ((f a) e).init)

  -- === Right phase: step through `(f a) e` ===========================

  /-- Right takes a silent `tau` step. -/
  | rightTau (a : A) (rs rs' : ((f a) e).State) :
      ((f a) e).step rs Label.tau rs' →
      step b f e (State.inRight a rs) Label.tau (State.inRight a rs')

  /-- Right takes a halt step. -/
  | rightHalt (a : A) (rs rs' : ((f a) e).State) :
      ((f a) e).step rs Label.halt rs' →
      step b f e (State.inRight a rs) Label.halt (State.inRight a rs')

  /-- Right takes a domain-failure step. -/
  | rightFail (a : A) (rs rs' : ((f a) e).State) (c : FailCode) :
      ((f a) e).step rs (Label.fail c) rs' →
      step b f e (State.inRight a rs) (Label.fail c) (State.inRight a rs')

  /-- Right takes an observation step. -/
  | rightObserve (a : A) (rs rs' : ((f a) e).State) (x : Bool) :
      ((f a) e).step rs (Label.observe x) rs' →
      step b f e (State.inRight a rs) (Label.observe x) (State.inRight a rs')

  /-- Right completes with `bResult`; bind fires its own completion. The
      target state has no outgoing rule (it is final in `(f a) e`, and no
      Bind rule fires from an `inRight` state whose inner component is
      final), so this state is `isFinal` in bind's LTS. -/
  | complete (a : A) (rs rs' : ((f a) e).State) (bResult : B) :
      ((f a) e).step rs (Label.complete bResult) rs' →
      step b f e (State.inRight a rs) (Label.complete bResult) (State.inRight a rs')

/-- The pointed LTS of `bind b f` in environment `e`. -/
def lts {Env A B : Type} (b : Behavior Env A) (f : A → Behavior Env B)
    (e : Env) : PointedLTS B :=
  { State := State b f e
    step  := step b f e
    init  := State.inLeft (b e).init }

end Bind

/-- `bind b f`: the monadic sequencing combinator. -/
def bind {Env A B : Type} (b : Behavior Env A) (f : A → Behavior Env B) :
    Behavior Env B :=
  fun e => Bind.lts b f e

end AutonomyProgramming
