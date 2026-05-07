/-
`rSelect` — symmetric reactive selection (one branch active at a time).

Python runtime reference: `autonomy_programming.reactive.rSelect(test, left,
right, poll_interval=...)`. Operationally this is the four-state model
from CLAIMS.md §1 RSelect_Handoff:

* **inLeft.**  Left branch is running; `test` is observable.
  `observe true` confirms left, `observe false` triggers handoff.
* **inHandoffLeft.**  Left branch is draining its halt sub-trace after
  `test` observed false; `test` is **not** observable.
* **inRight.**  Right branch is running; `test` is observable.
  `observe false` confirms right, `observe true` triggers handoff.
* **inHandoffRight.**  Right branch is draining its halt sub-trace after
  `test` observed true; `test` is **not** observable.

The headline property RSelect_Handoff will prove: no step rule whose source state is
`inHandoffLeft` or `inHandoffRight` fires an `observe` label, and every
handoff-to-active transition targets `(branch e).init` (fresh restart).

`test` is treated as an oracle: `observeTrue` / `observeFalse` rules fire
non-deterministically from active states where the inner branch is
non-final. Same convention as `Monitor.lean`.

Left-biased initial state: `inLeft (left e).init`.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior

namespace AutonomyProgramming
namespace RSelect

/-- States of `rSelect test left right` in environment `e`. -/
inductive State {Env A : Type}
    (test : Behavior Env Bool) (left : Behavior Env A)
    (right : Behavior Env A) (e : Env) : Type where
  | inLeft          (ls : (left e).State)  : State test left right e
  | inHandoffLeft   (ls : (left e).State)  : State test left right e
  | inRight         (rs : (right e).State) : State test left right e
  | inHandoffRight  (rs : (right e).State) : State test left right e

/-- Step relation for `rSelect test left right` in environment `e`. -/
inductive step {Env A : Type}
    (test : Behavior Env Bool) (left : Behavior Env A)
    (right : Behavior Env A) (e : Env) :
    State test left right e → Label A → State test left right e → Prop where

  -- ===== inLeft: left branch running, test observable =================

  /-- Left branch takes a silent step. -/
  | leftTau (ls ls' : (left e).State) :
      (left e).step ls Label.tau ls' →
      step test left right e (State.inLeft ls) Label.tau (State.inLeft ls')

  /-- Left branch completes; rSelect completes with the same result. -/
  | leftComplete (ls ls' : (left e).State) (a : A) :
      (left e).step ls (Label.complete a) ls' →
      step test left right e (State.inLeft ls) (Label.complete a) (State.inLeft ls')

  /-- Left branch fails; rSelect propagates. -/
  | leftFail (ls ls' : (left e).State) (c : FailCode) :
      (left e).step ls (Label.fail c) ls' →
      step test left right e (State.inLeft ls) (Label.fail c) (State.inLeft ls')

  /-- Left branch accepts external halt; rSelect propagates. -/
  | leftHalt (ls ls' : (left e).State) :
      (left e).step ls Label.halt ls' →
      step test left right e (State.inLeft ls) Label.halt (State.inLeft ls')

  /-- Left branch fires an internal observation; collapsed to tau. -/
  | leftInnerObserve (ls ls' : (left e).State) (x : Bool) :
      (left e).step ls (Label.observe x) ls' →
      step test left right e (State.inLeft ls) Label.tau (State.inLeft ls')

  /-- Observe test = true while left is active: stay in left. -/
  | observeTrueLeft (ls : (left e).State) :
      ¬ (left e).isFinal ls →
      step test left right e (State.inLeft ls) (Label.observe true) (State.inLeft ls)

  /-- Observe test = false while left is active: begin handoff. -/
  | observeFalseLeft (ls : (left e).State) :
      ¬ (left e).isFinal ls →
      step test left right e (State.inLeft ls) (Label.observe false) (State.inHandoffLeft ls)

  -- ===== inHandoffLeft: draining left after test→false ================

  /-- Any inner step of left during handoff is collapsed to tau. -/
  | handoffLeftInner (ls ls' : (left e).State) (ℓ : Label A) :
      (left e).step ls ℓ ls' →
      step test left right e (State.inHandoffLeft ls) Label.tau (State.inHandoffLeft ls')

  /-- Left has reached a final state; switch to right with fresh start. -/
  | handoffLeftDone (ls : (left e).State) :
      (left e).isFinal ls →
      step test left right e (State.inHandoffLeft ls) Label.tau
        (State.inRight (right e).init)

  -- ===== inRight: right branch running, test observable ===============

  /-- Right branch takes a silent step. -/
  | rightTau (rs rs' : (right e).State) :
      (right e).step rs Label.tau rs' →
      step test left right e (State.inRight rs) Label.tau (State.inRight rs')

  /-- Right branch completes; rSelect completes with the same result. -/
  | rightComplete (rs rs' : (right e).State) (a : A) :
      (right e).step rs (Label.complete a) rs' →
      step test left right e (State.inRight rs) (Label.complete a) (State.inRight rs')

  /-- Right branch fails; rSelect propagates. -/
  | rightFail (rs rs' : (right e).State) (c : FailCode) :
      (right e).step rs (Label.fail c) rs' →
      step test left right e (State.inRight rs) (Label.fail c) (State.inRight rs')

  /-- Right branch accepts external halt; rSelect propagates. -/
  | rightHalt (rs rs' : (right e).State) :
      (right e).step rs Label.halt rs' →
      step test left right e (State.inRight rs) Label.halt (State.inRight rs')

  /-- Right branch fires an internal observation; collapsed to tau. -/
  | rightInnerObserve (rs rs' : (right e).State) (x : Bool) :
      (right e).step rs (Label.observe x) rs' →
      step test left right e (State.inRight rs) Label.tau (State.inRight rs')

  /-- Observe test = true while right is active: begin handoff. -/
  | observeTrueRight (rs : (right e).State) :
      ¬ (right e).isFinal rs →
      step test left right e (State.inRight rs) (Label.observe true) (State.inHandoffRight rs)

  /-- Observe test = false while right is active: stay in right. -/
  | observeFalseRight (rs : (right e).State) :
      ¬ (right e).isFinal rs →
      step test left right e (State.inRight rs) (Label.observe false) (State.inRight rs)

  -- ===== inHandoffRight: draining right after test→true ===============

  /-- Any inner step of right during handoff is collapsed to tau. -/
  | handoffRightInner (rs rs' : (right e).State) (ℓ : Label A) :
      (right e).step rs ℓ rs' →
      step test left right e (State.inHandoffRight rs) Label.tau (State.inHandoffRight rs')

  /-- Right has reached a final state; switch to left with fresh start. -/
  | handoffRightDone (rs : (right e).State) :
      (right e).isFinal rs →
      step test left right e (State.inHandoffRight rs) Label.tau
        (State.inLeft (left e).init)

/-- The pointed LTS of `rSelect test left right` in environment `e`. -/
def lts {Env A : Type}
    (test : Behavior Env Bool) (left : Behavior Env A)
    (right : Behavior Env A) (e : Env) : PointedLTS A :=
  { State := State test left right e
    step  := step test left right e
    init  := State.inLeft (left e).init }

end RSelect

/-- `rSelect test left right`: symmetric reactive selection. -/
def rSelect {Env A : Type}
    (test : Behavior Env Bool) (left : Behavior Env A)
    (right : Behavior Env A) : Behavior Env A :=
  fun e => RSelect.lts test left right e

end AutonomyProgramming
