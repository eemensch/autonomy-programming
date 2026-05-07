/-
`monitor_iterate` — one-sided reactive monitoring with checkpoint state.

Extends `monitor` with explicit checkpoint preservation. The task is
decomposed into a step function `step : S → Behavior Env (A ⊕ S)`:
  * `Sum.inl a` — step completed with final result (Done)
  * `Sum.inr s'` — step completed, advance checkpoint to s' (Continue)

Three states, each carrying the current checkpoint `s : S`:
  * **sStep s.** Running `step s`; `test` is observable.
  * **sHandoff s.** `test` was observed true; `step s` is running its
    halt sub-trace; `test` is NOT observable.
  * **sRecovery s.** Recovery is running; `test` is NOT observable.
    The checkpoint `s` is the value active when the trigger fired —
    the interrupted step did not advance it.

On recovery completion, the combinator enters `sStep s` with
`((step s) e).init` — a fresh execution of the checkpointed step.
This is the resume-at-checkpoint rule.

MonitorIterate_Checkpoint will prove three properties:
  (i)   No observation from sHandoff or sRecovery (same as Monitor_OneSided).
  (ii)  Checkpoint preservation: recovery→step re-entry uses the same s.
  (iii) Checkpoint advance only on successful step completion.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior

namespace AutonomyProgramming
namespace MonitorIterate

inductive State {Env A S : Type}
    (test : Behavior Env Bool) (recovery : Behavior Env Unit)
    (step : S → Behavior Env (A ⊕ S)) (e : Env) : Type where
  | sStep     (s : S) (ts : ((step s) e).State)
  | sHandoff  (s : S) (ts : ((step s) e).State)
  | sRecovery (s : S) (rs : (recovery e).State)

inductive step_rel {Env A S : Type}
    (test : Behavior Env Bool) (recovery : Behavior Env Unit)
    (step : S → Behavior Env (A ⊕ S)) (e : Env) :
    State test recovery step e → Label A → State test recovery step e → Prop where

  -- ===== sStep: step running, test observable ============================

  | stepTau (s : S) (ts ts' : ((step s) e).State) :
      ((step s) e).step ts Label.tau ts' →
      step_rel test recovery step e (State.sStep s ts) Label.tau (State.sStep s ts')

  | stepFail (s : S) (ts ts' : ((step s) e).State) (c : FailCode) :
      ((step s) e).step ts (Label.fail c) ts' →
      step_rel test recovery step e (State.sStep s ts) (Label.fail c) (State.sStep s ts')

  | stepInnerObserve (s : S) (ts ts' : ((step s) e).State) (x : Bool) :
      ((step s) e).step ts (Label.observe x) ts' →
      step_rel test recovery step e (State.sStep s ts) Label.tau (State.sStep s ts')

  | stepHalt (s : S) (ts ts' : ((step s) e).State) :
      ((step s) e).step ts Label.halt ts' →
      step_rel test recovery step e (State.sStep s ts) Label.halt (State.sStep s ts')

  | stepDone (s : S) (ts ts' : ((step s) e).State) (a : A) :
      ((step s) e).step ts (Label.complete (Sum.inl a)) ts' →
      step_rel test recovery step e (State.sStep s ts) (Label.complete a) (State.sStep s ts')

  | stepContinue (s : S) (ts ts' : ((step s) e).State) (s' : S) :
      ((step s) e).step ts (Label.complete (Sum.inr s')) ts' →
      step_rel test recovery step e (State.sStep s ts) Label.tau
        (State.sStep s' ((step s') e).init)

  | observeFalse (s : S) (ts : ((step s) e).State) :
      ¬ ((step s) e).isFinal ts →
      step_rel test recovery step e (State.sStep s ts) (Label.observe false) (State.sStep s ts)

  | observeTrue (s : S) (ts : ((step s) e).State) :
      ¬ ((step s) e).isFinal ts →
      step_rel test recovery step e (State.sStep s ts) (Label.observe true) (State.sHandoff s ts)

  -- ===== sHandoff: halt sub-trace running, test NOT observable ===========

  | handoffInner (s : S) (ts ts' : ((step s) e).State) (ℓ : Label (A ⊕ S)) :
      ((step s) e).step ts ℓ ts' →
      step_rel test recovery step e (State.sHandoff s ts) Label.tau (State.sHandoff s ts')

  | handoffDone (s : S) (ts : ((step s) e).State) :
      ((step s) e).isFinal ts →
      step_rel test recovery step e (State.sHandoff s ts) Label.tau
        (State.sRecovery s (recovery e).init)

  -- ===== sRecovery: recovery running, test NOT observable ================

  | recoveryTau (s : S) (rs rs' : (recovery e).State) :
      (recovery e).step rs Label.tau rs' →
      step_rel test recovery step e (State.sRecovery s rs) Label.tau (State.sRecovery s rs')

  | recoveryFail (s : S) (rs rs' : (recovery e).State) (c : FailCode) :
      (recovery e).step rs (Label.fail c) rs' →
      step_rel test recovery step e (State.sRecovery s rs) (Label.fail c) (State.sRecovery s rs')

  | recoveryInnerObserve (s : S) (rs rs' : (recovery e).State) (x : Bool) :
      (recovery e).step rs (Label.observe x) rs' →
      step_rel test recovery step e (State.sRecovery s rs) Label.tau (State.sRecovery s rs')

  | recoveryHalt (s : S) (rs rs' : (recovery e).State) :
      (recovery e).step rs Label.halt rs' →
      step_rel test recovery step e (State.sRecovery s rs) Label.halt (State.sRecovery s rs')

  | recoveryDone (s : S) (rs rs' : (recovery e).State) :
      (recovery e).step rs (Label.complete ()) rs' →
      step_rel test recovery step e (State.sRecovery s rs) Label.tau
        (State.sStep s ((step s) e).init)

def lts {Env A S : Type}
    (test : Behavior Env Bool) (recovery : Behavior Env Unit)
    (step : S → Behavior Env (A ⊕ S)) (e : Env) (initial : S) : PointedLTS A :=
  { State := State test recovery step e
    step  := step_rel test recovery step e
    init  := State.sStep initial ((step initial) e).init }

end MonitorIterate

def monitor_iterate {Env A S : Type}
    (test : Behavior Env Bool) (recovery : Behavior Env Unit)
    (initial : S) (step : S → Behavior Env (A ⊕ S)) : Behavior Env A :=
  fun e => MonitorIterate.lts test recovery step e initial

end AutonomyProgramming
