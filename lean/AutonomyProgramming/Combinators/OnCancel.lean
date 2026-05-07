/-
`onCancel` — cancellation cleanup.

Python runtime reference: `autonomy_programming.extensions.on_cancel(bhvr, cleanup)`.
Runs `bhvr` normally. If `bhvr` completes (success or domain failure),
`cleanup` does NOT run. If `bhvr` receives an external halt, `cleanup`
runs to completion before the halt propagates.

Two-phase model:

* **inTask.** `bhvr` is running. Success and failure propagate directly.
  An external halt transitions to the cleanup phase.
* **inCleanup.** `cleanup` is running after an external halt was received.
  When `cleanup` reaches any terminal transition (complete, fail, halt),
  the combinator fires `halt` — the original halt always propagates, and
  cleanup failure is suppressed (same discipline as bracket Bracket_UsePhaseInvariant' Choice A).

Theorem OnCancel_PhaseEntry will prove:
  (i)  Cleanup triggered only by halt (no complete/fail causes phase transition).
  (ii) Every non-tau label from inCleanup is halt.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior

namespace AutonomyProgramming
namespace OnCancel

/-- States of `onCancel bhvr cleanup` in environment `e`. -/
inductive State {Env A : Type}
    (bhvr : Behavior Env A) (cleanup : Behavior Env Unit)
    (e : Env) : Type where
  | inTask    (ts : (bhvr e).State)    : State bhvr cleanup e
  | inCleanup (cs : (cleanup e).State) : State bhvr cleanup e

/-- Step relation for `onCancel bhvr cleanup` in environment `e`. -/
inductive step {Env A : Type}
    (bhvr : Behavior Env A) (cleanup : Behavior Env Unit)
    (e : Env) :
    State bhvr cleanup e → Label A → State bhvr cleanup e → Prop where

  -- ===== inTask: bhvr running ==========================================

  /-- Task takes a silent inner step. -/
  | taskTau (ts ts' : (bhvr e).State) :
      (bhvr e).step ts Label.tau ts' →
      step bhvr cleanup e (State.inTask ts) Label.tau (State.inTask ts')

  /-- Task completes with result `a`; onCancel completes — cleanup NOT run. -/
  | taskComplete (ts ts' : (bhvr e).State) (a : A) :
      (bhvr e).step ts (Label.complete a) ts' →
      step bhvr cleanup e (State.inTask ts) (Label.complete a) (State.inTask ts')

  /-- Task fails; onCancel propagates failure — cleanup NOT run. -/
  | taskFail (ts ts' : (bhvr e).State) (c : FailCode) :
      (bhvr e).step ts (Label.fail c) ts' →
      step bhvr cleanup e (State.inTask ts) (Label.fail c) (State.inTask ts')

  /-- Task fires an internal observation; collapsed to tau. -/
  | taskObserve (ts ts' : (bhvr e).State) (x : Bool) :
      (bhvr e).step ts (Label.observe x) ts' →
      step bhvr cleanup e (State.inTask ts) Label.tau (State.inTask ts')

  /-- Task receives external halt while non-final. Transitions to cleanup
      with a fresh execution of `cleanup`. The halt is absorbed here (fires
      tau); it will be re-emitted when cleanup finishes. -/
  | taskHalt (ts : (bhvr e).State) :
      ¬ (bhvr e).isFinal ts →
      step bhvr cleanup e (State.inTask ts) Label.tau
        (State.inCleanup (cleanup e).init)

  -- ===== inCleanup: cleanup running after halt =========================

  /-- Cleanup takes a silent step. -/
  | cleanupTau (cs cs' : (cleanup e).State) :
      (cleanup e).step cs Label.tau cs' →
      step bhvr cleanup e (State.inCleanup cs) Label.tau (State.inCleanup cs')

  /-- Cleanup completes (with unit). Propagate the original halt. -/
  | cleanupDone (cs cs' : (cleanup e).State) :
      (cleanup e).step cs (Label.complete ()) cs' →
      step bhvr cleanup e (State.inCleanup cs) Label.halt (State.inCleanup cs')

  /-- Cleanup itself fails. Suppress the failure; propagate the original
      halt. Same discipline as bracket Bracket_UsePhaseInvariant' Choice A. -/
  | cleanupFail (cs cs' : (cleanup e).State) (c : FailCode) :
      (cleanup e).step cs (Label.fail c) cs' →
      step bhvr cleanup e (State.inCleanup cs) Label.halt (State.inCleanup cs')

  /-- Cleanup receives an external halt. Propagate halt. -/
  | cleanupHalt (cs cs' : (cleanup e).State) :
      (cleanup e).step cs Label.halt cs' →
      step bhvr cleanup e (State.inCleanup cs) Label.halt (State.inCleanup cs')

  /-- Cleanup fires an internal observation; collapsed to tau. -/
  | cleanupObserve (cs cs' : (cleanup e).State) (x : Bool) :
      (cleanup e).step cs (Label.observe x) cs' →
      step bhvr cleanup e (State.inCleanup cs) Label.tau (State.inCleanup cs')

/-- The pointed LTS of `onCancel bhvr cleanup` in environment `e`. -/
def lts {Env A : Type}
    (bhvr : Behavior Env A) (cleanup : Behavior Env Unit)
    (e : Env) : PointedLTS A :=
  { State := State bhvr cleanup e
    step  := step bhvr cleanup e
    init  := State.inTask (bhvr e).init }

end OnCancel

/-- `onCancel bhvr cleanup`: run cleanup only on external halt. -/
def onCancel {Env A : Type}
    (bhvr : Behavior Env A) (cleanup : Behavior Env Unit) : Behavior Env A :=
  fun e => OnCancel.lts bhvr cleanup e

end AutonomyProgramming
