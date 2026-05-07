/-
`parallel` — race composition (first-to-complete wins).

Python runtime reference: `autonomy_programming.parallel.parallel(b1, b2)`.
Result type is `Unit`: both sub-behaviour results are discarded.

This is the first combinator with **interleaving concurrency**: both
sub-behaviours are active simultaneously, and at each step either may
advance (non-deterministic interleaving). When one branch completes or
fails, the other is drained (all its inner steps absorbed to `tau`).
On external halt, branches are drained sequentially left-first.

Phase decomposition:

* **racing.**  Both branches active; either may step. Completion or
  failure of either branch transitions to a drain phase for the other.
* **leftWonOk / leftWonFail.**  Left completed/failed; draining right.
* **rightWonOk / rightWonFail.**  Right completed/failed; draining left.
* **haltingLeft.**  External halt received; draining left first.
* **haltingRight.**  Left drained; draining right.
* **halted.**  Both drained; final state under halt.

Left-biased simultaneous completion: if both branches reach completion
in the same racing state, the left-complete rule fires (non-determinism
permits either, but left is structurally first in the rule set).
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior

namespace AutonomyProgramming
namespace Parallel

/-- States of `parallel b1 b2` in environment `e`. -/
inductive State {Env A B : Type}
    (b1 : Behavior Env A) (b2 : Behavior Env B) (e : Env) : Type where
  | racing       (ls : (b1 e).State) (rs : (b2 e).State)
  | leftWonOk    (rs : (b2 e).State)
  | leftWonFail  (c : FailCode) (rs : (b2 e).State)
  | rightWonOk   (ls : (b1 e).State)
  | rightWonFail (c : FailCode) (ls : (b1 e).State)
  | haltingLeft  (ls : (b1 e).State) (rs : (b2 e).State)
  | haltingRight (rs : (b2 e).State)
  | halted

/-- Step relation for `parallel b1 b2` in environment `e`.
    Result type is `Unit`: both sub-behaviour results are discarded. -/
inductive step {Env A B : Type}
    (b1 : Behavior Env A) (b2 : Behavior Env B) (e : Env) :
    State b1 b2 e → Label Unit → State b1 b2 e → Prop where

  -- ===== racing: both branches active, interleaving ===================

  /-- Left branch takes a silent step. -/
  | leftTau (ls ls' : (b1 e).State) (rs : (b2 e).State) :
      (b1 e).step ls Label.tau ls' →
      step b1 b2 e (State.racing ls rs) Label.tau (State.racing ls' rs)

  /-- Left branch fires an observation (inner monitor etc.); absorbed. -/
  | leftObserve (ls ls' : (b1 e).State) (rs : (b2 e).State) (x : Bool) :
      (b1 e).step ls (Label.observe x) ls' →
      step b1 b2 e (State.racing ls rs) Label.tau (State.racing ls' rs)

  /-- Left branch completes; enter drain of right. -/
  | leftComplete (ls ls' : (b1 e).State) (rs : (b2 e).State) (a : A) :
      (b1 e).step ls (Label.complete a) ls' →
      step b1 b2 e (State.racing ls rs) Label.tau (State.leftWonOk rs)

  /-- Left branch fails; enter drain of right with stored failure. -/
  | leftFail (ls ls' : (b1 e).State) (rs : (b2 e).State) (c : FailCode) :
      (b1 e).step ls (Label.fail c) ls' →
      step b1 b2 e (State.racing ls rs) Label.tau (State.leftWonFail c rs)

  /-- Right branch takes a silent step. -/
  | rightTau (ls : (b1 e).State) (rs rs' : (b2 e).State) :
      (b2 e).step rs Label.tau rs' →
      step b1 b2 e (State.racing ls rs) Label.tau (State.racing ls rs')

  /-- Right branch fires an observation; absorbed. -/
  | rightObserve (ls : (b1 e).State) (rs rs' : (b2 e).State) (x : Bool) :
      (b2 e).step rs (Label.observe x) rs' →
      step b1 b2 e (State.racing ls rs) Label.tau (State.racing ls rs')

  /-- Right branch completes; enter drain of left. -/
  | rightComplete (ls : (b1 e).State) (rs rs' : (b2 e).State) (b : B) :
      (b2 e).step rs (Label.complete b) rs' →
      step b1 b2 e (State.racing ls rs) Label.tau (State.rightWonOk ls)

  /-- Right branch fails; enter drain of left with stored failure. -/
  | rightFail (ls : (b1 e).State) (rs rs' : (b2 e).State) (c : FailCode) :
      (b2 e).step rs (Label.fail c) rs' →
      step b1 b2 e (State.racing ls rs) Label.tau (State.rightWonFail c ls)

  /-- Left branch fires an inner halt; absorbed to outer tau.
      Mirrors Quorum's `childHalt` at the active phase. -/
  | leftHaltInner (ls ls' : (b1 e).State) (rs : (b2 e).State) :
      (b1 e).step ls Label.halt ls' →
      step b1 b2 e (State.racing ls rs) Label.tau (State.racing ls' rs)

  /-- Right branch fires an inner halt; absorbed to outer tau. -/
  | rightHaltInner (ls : (b1 e).State) (rs rs' : (b2 e).State) :
      (b2 e).step rs Label.halt rs' →
      step b1 b2 e (State.racing ls rs) Label.tau (State.racing ls rs')

  /-- External halt; begin draining left first. -/
  | haltEnter (ls : (b1 e).State) (rs : (b2 e).State) :
      step b1 b2 e (State.racing ls rs) Label.tau (State.haltingLeft ls rs)

  -- ===== leftWonOk: draining right, will fire complete () =============

  /-- Right draining step (any inner label absorbed). -/
  | drainRightOkInner (rs rs' : (b2 e).State) (ℓ : Label B) :
      (b2 e).step rs ℓ rs' →
      step b1 b2 e (State.leftWonOk rs) Label.tau (State.leftWonOk rs')

  /-- Right drained to final; fire completion. -/
  | drainRightOkDone (rs : (b2 e).State) :
      (b2 e).isFinal rs →
      step b1 b2 e (State.leftWonOk rs) (Label.complete ()) (State.leftWonOk rs)

  -- ===== leftWonFail: draining right, will fire fail c ================

  /-- Right draining step. -/
  | drainRightFailInner (c : FailCode) (rs rs' : (b2 e).State) (ℓ : Label B) :
      (b2 e).step rs ℓ rs' →
      step b1 b2 e (State.leftWonFail c rs) Label.tau (State.leftWonFail c rs')

  /-- Right drained to final; fire stored failure. -/
  | drainRightFailDone (c : FailCode) (rs : (b2 e).State) :
      (b2 e).isFinal rs →
      step b1 b2 e (State.leftWonFail c rs) (Label.fail c) (State.leftWonFail c rs)

  -- ===== rightWonOk: draining left, will fire complete () =============

  /-- Left draining step. -/
  | drainLeftOkInner (ls ls' : (b1 e).State) (ℓ : Label A) :
      (b1 e).step ls ℓ ls' →
      step b1 b2 e (State.rightWonOk ls) Label.tau (State.rightWonOk ls')

  /-- Left drained to final; fire completion. -/
  | drainLeftOkDone (ls : (b1 e).State) :
      (b1 e).isFinal ls →
      step b1 b2 e (State.rightWonOk ls) (Label.complete ()) (State.rightWonOk ls)

  -- ===== rightWonFail: draining left, will fire fail c ================

  /-- Left draining step. -/
  | drainLeftFailInner (c : FailCode) (ls ls' : (b1 e).State) (ℓ : Label A) :
      (b1 e).step ls ℓ ls' →
      step b1 b2 e (State.rightWonFail c ls) Label.tau (State.rightWonFail c ls')

  /-- Left drained to final; fire stored failure. -/
  | drainLeftFailDone (c : FailCode) (ls : (b1 e).State) :
      (b1 e).isFinal ls →
      step b1 b2 e (State.rightWonFail c ls) (Label.fail c) (State.rightWonFail c ls)

  -- ===== haltingLeft: draining left under halt ========================

  /-- Left draining step (any inner label absorbed). -/
  | haltLeftInner (ls ls' : (b1 e).State) (rs : (b2 e).State) (ℓ : Label A) :
      (b1 e).step ls ℓ ls' →
      step b1 b2 e (State.haltingLeft ls rs) Label.tau (State.haltingLeft ls' rs)

  /-- Left drained; proceed to drain right. -/
  | haltLeftDone (ls : (b1 e).State) (rs : (b2 e).State) :
      (b1 e).isFinal ls →
      step b1 b2 e (State.haltingLeft ls rs) Label.tau (State.haltingRight rs)

  -- ===== haltingRight: draining right under halt ======================

  /-- Right draining step. -/
  | haltRightInner (rs rs' : (b2 e).State) (ℓ : Label B) :
      (b2 e).step rs ℓ rs' →
      step b1 b2 e (State.haltingRight rs) Label.tau (State.haltingRight rs')

  /-- Right drained; fire outer halt. -/
  | haltRightDone (rs : (b2 e).State) :
      (b2 e).isFinal rs →
      step b1 b2 e (State.haltingRight rs) Label.halt (State.halted)

  -- ===== halted: final state, no rules ================================

/-- The pointed LTS of `parallel b1 b2` in environment `e`. -/
def lts {Env A B : Type}
    (b1 : Behavior Env A) (b2 : Behavior Env B) (e : Env) : PointedLTS Unit :=
  { State := State b1 b2 e
    step  := step b1 b2 e
    init  := State.racing (b1 e).init (b2 e).init }

end Parallel

/-- `parallel b1 b2`: race composition (first-to-complete wins). -/
def parallel {Env A B : Type}
    (b1 : Behavior Env A) (b2 : Behavior Env B) : Behavior Env Unit :=
  fun e => Parallel.lts b1 b2 e

end AutonomyProgramming
