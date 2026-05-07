/-
`both` — join composition (wait for both to complete).

Python runtime reference: `autonomy_programming.parallel.both(b1, b2)`.
Result type is `Unit`: both sub-behaviour results are discarded.

Like `parallel`, both sub-behaviours are active simultaneously with
non-deterministic interleaving.  The difference: `both` completes
only when BOTH branches have completed.  Failure of either branch
drains the other and propagates the failure.  External halt drains
left-first, same as `parallel`.

Phase decomposition (post-2026-04-30 restructure to align with
`quorum 2 1 [b₁, b₂]`):

* **running.**  Both branches active; either may step.

* **leftDoneOk / rightDoneOk.**  One branch has completed; the other
  is still active.  Inner taus / observations / halts on the active
  branch are absorbed to outer `tau`.  When the active branch fires
  inner `complete`, transition (with outer `tau`) to the abstract
  `bothCompleted` state.  When it fires inner `fail c`, transition
  (with outer `tau`) to the abstract `bothDoneFailed c` state.

* **bothCompleted.**  Both branches have fired inner `complete`.
  Self-loop firing outer `complete ()` (matches Quorum's
  `drainSuccDone` self-loop at `drainSucc (completed, completed, ())`).

* **leftBothFailed c / rightBothFailed c.**  One branch completed;
  the other failed with code `c`.  Distinguished by which side
  failed (so the bisim has functional state correspondence with
  Quorum's `drainFail c (failed c, completed, ())` vs
  `drainFail c (completed, failed c, ())`).  Self-loop firing outer
  `fail c`.

* **leftFailed / rightFailed.**  One branch failed before any
  completion; drain the other branch and propagate failure.

* **haltingLeft / haltingRight / halted.**  External halt drain.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior

namespace AutonomyProgramming
namespace Both

/-- States of `both b1 b2` in environment `e`. -/
inductive State {Env A B : Type}
    (b1 : Behavior Env A) (b2 : Behavior Env B) (e : Env) : Type where
  | running              (ls : (b1 e).State) (rs : (b2 e).State)
  | leftDoneOk           (rs : (b2 e).State)
  | rightDoneOk          (ls : (b1 e).State)
  | leftFailed           (c : FailCode) (rs : (b2 e).State)
  | rightFailed          (c : FailCode) (ls : (b1 e).State)
  | bothCompleted        : State b1 b2 e
  | leftBothFailed       (c : FailCode) : State b1 b2 e
  | rightBothFailed      (c : FailCode) : State b1 b2 e
  | haltingLeft          (ls : (b1 e).State) (rs : (b2 e).State)
  | haltingRight         (rs : (b2 e).State)
  /-- Halt phase reached from `rightDoneOk` (right done, halt
      signaled).  Drains left, then fires outer halt. -/
  | haltAfterRightDone   (ls : (b1 e).State) : State b1 b2 e
  | halted               : State b1 b2 e

/-- Step relation for `both b1 b2` in environment `e`. -/
inductive step {Env A B : Type}
    (b1 : Behavior Env A) (b2 : Behavior Env B) (e : Env) :
    State b1 b2 e → Label Unit → State b1 b2 e → Prop where

  -- ===== running: both branches active, interleaving ==================

  | leftTau (ls ls' : (b1 e).State) (rs : (b2 e).State) :
      (b1 e).step ls Label.tau ls' →
      step b1 b2 e (State.running ls rs) Label.tau (State.running ls' rs)

  | leftObserve (ls ls' : (b1 e).State) (rs : (b2 e).State) (x : Bool) :
      (b1 e).step ls (Label.observe x) ls' →
      step b1 b2 e (State.running ls rs) Label.tau (State.running ls' rs)

  | leftComplete (ls ls' : (b1 e).State) (rs : (b2 e).State) (a : A) :
      (b1 e).step ls (Label.complete a) ls' →
      step b1 b2 e (State.running ls rs) Label.tau (State.leftDoneOk rs)

  | leftFail (ls ls' : (b1 e).State) (rs : (b2 e).State) (c : FailCode) :
      (b1 e).step ls (Label.fail c) ls' →
      step b1 b2 e (State.running ls rs) Label.tau (State.leftFailed c rs)

  | rightTau (ls : (b1 e).State) (rs rs' : (b2 e).State) :
      (b2 e).step rs Label.tau rs' →
      step b1 b2 e (State.running ls rs) Label.tau (State.running ls rs')

  | rightObserve (ls : (b1 e).State) (rs rs' : (b2 e).State) (x : Bool) :
      (b2 e).step rs (Label.observe x) rs' →
      step b1 b2 e (State.running ls rs) Label.tau (State.running ls rs')

  | rightComplete (ls : (b1 e).State) (rs rs' : (b2 e).State) (b : B) :
      (b2 e).step rs (Label.complete b) rs' →
      step b1 b2 e (State.running ls rs) Label.tau (State.rightDoneOk ls)

  | rightFail (ls : (b1 e).State) (rs rs' : (b2 e).State) (c : FailCode) :
      (b2 e).step rs (Label.fail c) rs' →
      step b1 b2 e (State.running ls rs) Label.tau (State.rightFailed c ls)

  /-- Left branch fires an inner halt; absorbed to outer tau.
      Mirrors Quorum's `childHalt` at active. -/
  | leftHaltInner (ls ls' : (b1 e).State) (rs : (b2 e).State) :
      (b1 e).step ls Label.halt ls' →
      step b1 b2 e (State.running ls rs) Label.tau (State.running ls' rs)

  /-- Right branch fires an inner halt; absorbed to outer tau. -/
  | rightHaltInner (ls : (b1 e).State) (rs rs' : (b2 e).State) :
      (b2 e).step rs Label.halt rs' →
      step b1 b2 e (State.running ls rs) Label.tau (State.running ls rs')

  | haltEnter (ls : (b1 e).State) (rs : (b2 e).State) :
      step b1 b2 e (State.running ls rs) Label.tau (State.haltingLeft ls rs)

  /-- External halt from `leftDoneOk`: left already completed, drain
      right.  Mirrors Quorum's `haltEnter; haltAdvance i=0` from
      `active (completed, running rs, ())`. -/
  | haltEnterFromLeftDoneOk (rs : (b2 e).State) :
      step b1 b2 e (State.leftDoneOk rs) Label.tau (State.haltingRight rs)

  /-- External halt from `rightDoneOk`: right already completed, drain
      left. -/
  | haltEnterFromRightDoneOk (ls : (b1 e).State) :
      step b1 b2 e (State.rightDoneOk ls) Label.tau
                    (State.haltAfterRightDone ls)

  /-- Drain left under halt-after-right-done; absorb any inner label
      to outer tau. -/
  | haltAfterRightDoneInner (ls ls' : (b1 e).State) (ℓ : Label A) :
      (b1 e).step ls ℓ ls' →
      step b1 b2 e (State.haltAfterRightDone ls) Label.tau
                    (State.haltAfterRightDone ls')

  /-- Left drained; fire outer halt, transition to `halted`. -/
  | haltAfterRightDoneDone (ls : (b1 e).State) :
      (b1 e).isFinal ls →
      step b1 b2 e (State.haltAfterRightDone ls) Label.halt
                    (State.halted)

  -- ===== leftDoneOk: left completed, right still running ==============

  | waitRightTau (rs rs' : (b2 e).State) :
      (b2 e).step rs Label.tau rs' →
      step b1 b2 e (State.leftDoneOk rs) Label.tau (State.leftDoneOk rs')

  | waitRightObserve (rs rs' : (b2 e).State) (x : Bool) :
      (b2 e).step rs (Label.observe x) rs' →
      step b1 b2 e (State.leftDoneOk rs) Label.tau (State.leftDoneOk rs')

  /-- Right inner halt absorbed to outer tau.  Inner halt during wait
      is unusual in well-formed behaviours.  The bisim with
      `quorum 2 1 [b₁, b₂]` does not cover transitions reached via
      this rule (Quorum has no inner-halt rule at active). -/
  | waitRightHalt (rs rs' : (b2 e).State) :
      (b2 e).step rs Label.halt rs' →
      step b1 b2 e (State.leftDoneOk rs) Label.tau (State.leftDoneOk rs')

  /-- Right completes; both branches done.  Tau outer; transition to
      abstract `bothCompleted`. -/
  | waitRightCompleteEnter (rs rs' : (b2 e).State) (b : B) :
      (b2 e).step rs (Label.complete b) rs' →
      step b1 b2 e (State.leftDoneOk rs) Label.tau State.bothCompleted

  /-- Right fails after left completed; transition to
      `rightBothFailed c` (right is the side that failed). -/
  | waitRightFailEnter (rs rs' : (b2 e).State) (c : FailCode) :
      (b2 e).step rs (Label.fail c) rs' →
      step b1 b2 e (State.leftDoneOk rs) Label.tau (State.rightBothFailed c)

  -- ===== rightDoneOk: right completed, left still running =============

  | waitLeftTau (ls ls' : (b1 e).State) :
      (b1 e).step ls Label.tau ls' →
      step b1 b2 e (State.rightDoneOk ls) Label.tau (State.rightDoneOk ls')

  | waitLeftObserve (ls ls' : (b1 e).State) (x : Bool) :
      (b1 e).step ls (Label.observe x) ls' →
      step b1 b2 e (State.rightDoneOk ls) Label.tau (State.rightDoneOk ls')

  | waitLeftHalt (ls ls' : (b1 e).State) :
      (b1 e).step ls Label.halt ls' →
      step b1 b2 e (State.rightDoneOk ls) Label.tau (State.rightDoneOk ls')

  | waitLeftCompleteEnter (ls ls' : (b1 e).State) (a : A) :
      (b1 e).step ls (Label.complete a) ls' →
      step b1 b2 e (State.rightDoneOk ls) Label.tau State.bothCompleted

  /-- Left fails after right completed; transition to
      `leftBothFailed c` (left is the side that failed). -/
  | waitLeftFailEnter (ls ls' : (b1 e).State) (c : FailCode) :
      (b1 e).step ls (Label.fail c) ls' →
      step b1 b2 e (State.rightDoneOk ls) Label.tau (State.leftBothFailed c)

  -- ===== bothCompleted: both branches reached complete ================

  /-- Self-loop firing outer `complete ()`. -/
  | bothCompletedFire :
      step b1 b2 e State.bothCompleted (Label.complete ()) State.bothCompleted

  -- ===== leftBothFailed c: left completed, right failed ===============
  -- Wait, that's not right. Let me re-read the comment above.

  -- Actually `leftBothFailed c` per the docstring above means "the
  -- LEFT side is the failed side, so we entered via either
  -- `running --rightFail--> rightFailed --drain--> ...` or
  -- `running --leftComplete--> leftDoneOk --waitRightFailEnter -> ...`
  -- Hmm. Let me clarify: `leftBothFailed c` = "the left branch was
  -- the cause of failure, both branches now in terminal state".
  -- This is reached from `rightDoneOk ls` via `waitLeftFailEnter`
  -- (left fails after right completed).  Also from `leftFailed c rs`
  -- after rs is drained — but `leftFailed`'s drain rule fires fail c
  -- as a self-loop, no transition to bothFailed.  So
  -- `leftBothFailed` is only reached from `rightDoneOk` +
  -- `waitLeftFailEnter`.

  /-- Self-loop firing outer `fail c`. -/
  | leftBothFailedFire (c : FailCode) :
      step b1 b2 e (State.leftBothFailed c) (Label.fail c)
                   (State.leftBothFailed c)

  /-- Self-loop firing outer `fail c`. -/
  | rightBothFailedFire (c : FailCode) :
      step b1 b2 e (State.rightBothFailed c) (Label.fail c)
                   (State.rightBothFailed c)

  -- ===== leftFailed: left failed before any completion ===============

  | drainRightFailInner (c : FailCode) (rs rs' : (b2 e).State) (ℓ : Label B) :
      (b2 e).step rs ℓ rs' →
      step b1 b2 e (State.leftFailed c rs) Label.tau (State.leftFailed c rs')

  | drainRightFailDone (c : FailCode) (rs : (b2 e).State) :
      (b2 e).isFinal rs →
      step b1 b2 e (State.leftFailed c rs) (Label.fail c) (State.leftFailed c rs)

  -- ===== rightFailed: right failed before any completion =============

  | drainLeftFailInner (c : FailCode) (ls ls' : (b1 e).State) (ℓ : Label A) :
      (b1 e).step ls ℓ ls' →
      step b1 b2 e (State.rightFailed c ls) Label.tau (State.rightFailed c ls')

  | drainLeftFailDone (c : FailCode) (ls : (b1 e).State) :
      (b1 e).isFinal ls →
      step b1 b2 e (State.rightFailed c ls) (Label.fail c)
                    (State.rightFailed c ls)

  -- ===== haltingLeft: draining left under halt ========================

  | haltLeftInner (ls ls' : (b1 e).State) (rs : (b2 e).State) (ℓ : Label A) :
      (b1 e).step ls ℓ ls' →
      step b1 b2 e (State.haltingLeft ls rs) Label.tau (State.haltingLeft ls' rs)

  | haltLeftDone (ls : (b1 e).State) (rs : (b2 e).State) :
      (b1 e).isFinal ls →
      step b1 b2 e (State.haltingLeft ls rs) Label.tau (State.haltingRight rs)

  -- ===== haltingRight: draining right under halt ======================

  | haltRightInner (rs rs' : (b2 e).State) (ℓ : Label B) :
      (b2 e).step rs ℓ rs' →
      step b1 b2 e (State.haltingRight rs) Label.tau (State.haltingRight rs')

  | haltRightDone (rs : (b2 e).State) :
      (b2 e).isFinal rs →
      step b1 b2 e (State.haltingRight rs) Label.halt (State.halted)

  -- ===== halted: final state, no rules ================================

/-- The pointed LTS of `both b1 b2` in environment `e`. -/
def lts {Env A B : Type}
    (b1 : Behavior Env A) (b2 : Behavior Env B) (e : Env) : PointedLTS Unit :=
  { State := State b1 b2 e
    step  := step b1 b2 e
    init  := State.running (b1 e).init (b2 e).init }

end Both

/-- `both b1 b2`: join composition (wait for both to complete). -/
def both {Env A B : Type}
    (b1 : Behavior Env A) (b2 : Behavior Env B) : Behavior Env Unit :=
  fun e => Both.lts b1 b2 e

end AutonomyProgramming
