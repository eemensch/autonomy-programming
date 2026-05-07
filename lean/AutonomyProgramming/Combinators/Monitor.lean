/-
`monitor` -- one-sided reactive switch.

Status note (2026-04-29).  In the paper's revised primitive-set
formulation (Definition `defn:primitive-set`, Remark
`rmk:minimality`), `monitor` is a *defined combinator* outside the
primitive set, with the definitional equation

    monitor test rec task
      = monitor_iterate test rec ()
                        (fun _ => Aliases.mapResult task Sum.inl)

captured in Lean by `monitor_via_iterate` in
`AutonomyProgramming.Combinators.Aliases`.  The bespoke dedicated LTS
below exposes the cleanest three-phase reading
(`sTask` / `sHandoff` / `sRecovery`) and the sharpest statement of
chattering-freedom (`Theorems/MonitorOneSided.lean`).  A
bisimulation lemma showing this LTS is observably equivalent to the
LTS induced by `monitor_via_iterate` (Lemma 3 of
`lean/CLAIMS.md` §1) is the formal bridge that transfers
`Monitor_OneSided` to the special-case LTS.

Operationally:

* **sTask.**  `task` is running with `test` monitored in parallel.
  Each tick re-evaluates `test`.  False -> stay in `sTask`,
  observe `false`.  True -> move to `sHandoff` to halt the task,
  observe `true`.
* **sHandoff.**  `task` is being halted.  Sub-steps absorbed to
  `tau` until `task` reaches a final state, then transition to
  `sRecovery`.  No observation labels fire.
* **sRecovery.**  `recovery` runs to completion.  Inner labels
  forwarded.  When `recovery` completes, transition to `sTask` with
  a *fresh* execution of `task` (init state, not the previously-
  halted state).  No observation labels fire.

The third state-component, fresh-task-execution on
recovery-to-task re-entry, is conjunct (ii) of `Monitor_OneSided`.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior

namespace AutonomyProgramming
namespace Monitor

/-- States of `monitor test recovery task` in environment `e`. -/
inductive State {Env A : Type}
    (test : Behavior Env Bool) (recovery : Behavior Env Unit)
    (task : Behavior Env A) (e : Env) : Type where
  | sTask     (ts : (task e).State) : State test recovery task e
  | sHandoff  (ts : (task e).State) : State test recovery task e
  | sRecovery (rs : (recovery e).State) : State test recovery task e

/-- Step relation. -/
inductive step {Env A : Type}
    (test : Behavior Env Bool) (recovery : Behavior Env Unit)
    (task : Behavior Env A) (e : Env) :
    State test recovery task e → Label A → State test recovery task e → Prop where

  -- ===== sTask: task running with test monitored ========================

  /-- `test` evaluates to `false`; stay in task with same state, fire
      `observe false`. (The test sub-behaviour is opaque; we observe
      its boolean outcome at the monitor level.) -/
  | observeFalse (ts : (task e).State) :
      ¬ (task e).isFinal ts →
      step test recovery task e
        (State.sTask ts) (Label.observe false) (State.sTask ts)

  /-- `test` evaluates to `true`; transition to handoff for halting
      the running task. -/
  | observeTrue (ts : (task e).State) :
      ¬ (task e).isFinal ts →
      step test recovery task e
        (State.sTask ts) (Label.observe true) (State.sHandoff ts)

  /-- Inner task step (silent, observed, fail, complete, halt) while in
      sTask: forward the label at outer level (except complete becomes
      tau-into-handoff via taskComplete). -/
  | taskTau (ts ts' : (task e).State) :
      (task e).step ts Label.tau ts' →
      step test recovery task e
        (State.sTask ts) Label.tau (State.sTask ts')

  | taskFail (ts ts' : (task e).State) (c : FailCode) :
      (task e).step ts (Label.fail c) ts' →
      step test recovery task e
        (State.sTask ts) (Label.fail c) (State.sTask ts')

  /-- Task fires an inner observation `observe x` (e.g. because `task`
      is itself a `monitor`); absorbed to outer `tau`.  This matches
      `MonitorIterate.stepInnerObserve`'s treatment and ensures
      observable equivalence with `monitor_via_iterate`.  Only the
      *outer* test's observations are exposed at the monitor level
      via `observeFalse` / `observeTrue` above. -/
  | taskInnerObserve (ts ts' : (task e).State) (x : Bool) :
      (task e).step ts (Label.observe x) ts' →
      step test recovery task e
        (State.sTask ts) Label.tau (State.sTask ts')

  | taskHalt (ts ts' : (task e).State) :
      (task e).step ts Label.halt ts' →
      step test recovery task e
        (State.sTask ts) Label.halt (State.sTask ts')

  | taskComplete (ts ts' : (task e).State) (a : A) :
      (task e).step ts (Label.complete a) ts' →
      step test recovery task e
        (State.sTask ts) (Label.complete a) (State.sTask ts')

  -- ===== sHandoff: halting the task =====================================

  /-- Task takes any inner step; absorbed to `tau` at outer level. -/
  | handoffInner (ts ts' : (task e).State) (ℓ : Label A) :
      (task e).step ts ℓ ts' →
      step test recovery task e
        (State.sHandoff ts) Label.tau (State.sHandoff ts')

  /-- Task reaches a final state; transition to recovery. -/
  | handoffDone (ts : (task e).State) :
      (task e).isFinal ts →
      step test recovery task e
        (State.sHandoff ts) Label.tau (State.sRecovery (recovery e).init)

  -- ===== sRecovery: recovery running ====================================

  /-- Recovery silent step. -/
  | recoveryTau (rs rs' : (recovery e).State) :
      (recovery e).step rs Label.tau rs' →
      step test recovery task e
        (State.sRecovery rs) Label.tau (State.sRecovery rs')

  /-- Recovery fails; outer fail label. -/
  | recoveryFail (rs rs' : (recovery e).State) (c : FailCode) :
      (recovery e).step rs (Label.fail c) rs' →
      step test recovery task e
        (State.sRecovery rs) (Label.fail c) (State.sRecovery rs')

  /-- Recovery inner observation: ABSORBED to `tau` at outer level
      (this is the rule that makes recovery one-sided -- the recovery
      sub-behaviour can have its own internal observations without
      breaking monitor's chattering-freedom). -/
  | recoveryInnerObserve (rs rs' : (recovery e).State) (x : Bool) :
      (recovery e).step rs (Label.observe x) rs' →
      step test recovery task e
        (State.sRecovery rs) Label.tau (State.sRecovery rs')

  /-- Recovery halt: outer halt label. -/
  | recoveryHalt (rs rs' : (recovery e).State) :
      (recovery e).step rs Label.halt rs' →
      step test recovery task e
        (State.sRecovery rs) Label.halt (State.sRecovery rs')

  /-- Recovery completes; transition to a *fresh* task execution.
      This is conjunct (ii) of Monitor_OneSided: re-entry to sTask
      is with `(task e).init`, not with whatever inner state task
      was in when handed off. -/
  | recoveryDone (rs rs' : (recovery e).State) :
      (recovery e).step rs (Label.complete ()) rs' →
      step test recovery task e
        (State.sRecovery rs) Label.tau (State.sTask (task e).init)

/-- The pointed LTS of `monitor test recovery task` in environment `e`. -/
def lts {Env A : Type}
    (test : Behavior Env Bool) (recovery : Behavior Env Unit)
    (task : Behavior Env A) (e : Env) : PointedLTS A :=
  { State := State test recovery task e
    step  := step test recovery task e
    init  := State.sTask (task e).init }

end Monitor

/-- `monitor test recovery task`: one-sided reactive monitoring.

    In the paper's revised primitive set
    (Definition `defn:primitive-set`, Remark `rmk:minimality`)
    `monitor` is a defined combinator: the no-checkpoint instance of
    `monitor_iterate`.  The definitional equation is captured by
    `monitor_via_iterate` in `AutonomyProgramming.Combinators.Aliases`.  The
    legacy bespoke LTS in this file remains in place; the
    bisimulation re-deriving `Monitor_OneSided` as a specialisation
    of `MonitorIterate_Checkpoint` is deferred follow-up work. -/
def monitor {Env A : Type}
    (test : Behavior Env Bool) (recovery : Behavior Env Unit)
    (task : Behavior Env A) : Behavior Env A :=
  fun e => Monitor.lts test recovery task e

end AutonomyProgramming
