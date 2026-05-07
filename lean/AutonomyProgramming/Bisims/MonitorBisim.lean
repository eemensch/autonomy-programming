/-
**Lemma 3 of `lean/CLAIMS.md` §1.**  The dedicated `Monitor` LTS
(`Combinators/Monitor.lean`) is strongly bisimilar to the LTS induced
by the definitional equation
`monitor_via_iterate test recovery task`
   = `monitor_iterate test recovery () (λ_, mapResult task Sum.inl)`.

State-level mapping:

  Monitor.sTask     ts  ↔  MonitorIterate.sStep     () (running ts)
  Monitor.sHandoff  ts  ↔  MonitorIterate.sHandoff  () (running ts)
  Monitor.sRecovery rs  ↔  MonitorIterate.sRecovery () rs

The mapping is functional: a single-pass case analysis on each LTS's
step rules establishes both forward and backward simulation.  The
correspondence is strong because (a) `mapResult task Sum.inl` is a
single-state passthrough that preserves the structural shape of
`(task e)`, and (b) `Monitor.lean`'s `taskInnerObserve` rule was
revised to absorb inner observations to outer `tau`, matching
`MonitorIterate.stepInnerObserve`'s treatment.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior
import AutonomyProgramming.Bisimulation
import AutonomyProgramming.Combinators.Monitor
import AutonomyProgramming.Combinators.MonitorIterate
import AutonomyProgramming.Combinators.Aliases

namespace AutonomyProgramming
namespace MonitorBisim

open Aliases (MapResultState MapResultStep mapResultLTS mapResult)

variable {Env A : Type}
  (test : Behavior Env Bool) (recovery : Behavior Env Unit)
  (task : Behavior Env A) (e : Env)

/-- Helper: `(task e)`-finality is equivalent to mapResult-finality
    at the corresponding `running ts` state. -/
private theorem mapResult_isFinal_iff
    {Env A : Type} (task : Behavior Env A) (e : Env) (ts : (task e).State) :
    (mapResultLTS task (Sum.inl : A → A ⊕ Unit) e).isFinal
        (MapResultState.running ts)
      ↔ (task e).isFinal ts := by
  constructor
  · intro hMap ℓ s' hT
    cases ℓ with
    | tau =>
        exact hMap Label.tau (MapResultState.running s')
          (MapResultStep.tau ts s' hT)
    | fail c =>
        exact hMap (Label.fail c) (MapResultState.running s')
          (MapResultStep.fail ts s' c hT)
    | observe x =>
        exact hMap (Label.observe x) (MapResultState.running s')
          (MapResultStep.observe ts s' x hT)
    | halt =>
        exact hMap Label.halt (MapResultState.running s')
          (MapResultStep.halt ts s' hT)
    | complete a =>
        exact hMap (Label.complete (Sum.inl a)) (MapResultState.running s')
          (MapResultStep.complete ts s' a hT)
  · intro hTask ℓ ts_w' hM
    cases hM with
    | tau _ ts' h        => exact hTask Label.tau ts' h
    | fail _ ts' c h     => exact hTask (Label.fail c) ts' h
    | observe _ ts' x h  => exact hTask (Label.observe x) ts' h
    | halt _ ts' h       => exact hTask Label.halt ts' h
    | complete _ ts' a h => exact hTask (Label.complete a) ts' h

/-- Step function used by the special-case LTS.  Public so the
    relation statement below can refer to it; `Sum.inl`'s second
    type argument is fixed to `Unit` here so that downstream uses do
    not need to re-annotate.  Marked `@[reducible]` so the elaborator
    can unfold it during constructor unification. -/
@[reducible] def stepFn : Unit → Behavior Env (A ⊕ Unit) :=
  fun _ => mapResult task (Sum.inl : A → A ⊕ Unit)

/-- The state-level relation `R_mon`. -/
inductive R :
    Monitor.State test recovery task e →
    MonitorIterate.State test recovery (stepFn task) e → Prop where
  | sTask     (ts : (task e).State) :
      R (Monitor.State.sTask ts)
        (MonitorIterate.State.sStep () (MapResultState.running ts))
  | sHandoff  (ts : (task e).State) :
      R (Monitor.State.sHandoff ts)
        (MonitorIterate.State.sHandoff () (MapResultState.running ts))
  | sRecovery (rs : (recovery e).State) :
      R (Monitor.State.sRecovery rs)
        (MonitorIterate.State.sRecovery () rs)

/-- Forward simulation: every dedicated step is matched by a single
    `monitor_iterate` step with the same outer label. -/
private theorem forward
    {s : Monitor.State test recovery task e}
    {t : MonitorIterate.State test recovery (stepFn task) e}
    {s' : Monitor.State test recovery task e}
    {ℓ : Label A}
    (hR : R test recovery task e s t)
    (hStep : Monitor.step test recovery task e s ℓ s') :
    ∃ t' : MonitorIterate.State test recovery (stepFn task) e,
      R test recovery task e s' t'
      ∧ MonitorIterate.step_rel test recovery (stepFn task) e t ℓ t' := by
  cases hR with
  | sTask ts =>
    cases hStep with
    | observeFalse _ hNotFinal =>
        refine ⟨_, R.sTask _, ?_⟩
        exact @MonitorIterate.step_rel.observeFalse Env A Unit test recovery
          (stepFn task) e () (MapResultState.running ts)
          (fun h => hNotFinal ((mapResult_isFinal_iff task e ts).mp h))
    | observeTrue _ hNotFinal =>
        refine ⟨_, R.sHandoff _, ?_⟩
        exact @MonitorIterate.step_rel.observeTrue Env A Unit test recovery
          (stepFn task) e () (MapResultState.running ts)
          (fun h => hNotFinal ((mapResult_isFinal_iff task e ts).mp h))
    | taskTau ts ts' h =>
        refine ⟨_, R.sTask ts', ?_⟩
        exact @MonitorIterate.step_rel.stepTau Env A Unit test recovery
          (stepFn task) e () (MapResultState.running ts)
          (MapResultState.running ts') (MapResultStep.tau ts ts' h)
    | taskFail ts ts' c h =>
        refine ⟨_, R.sTask ts', ?_⟩
        exact @MonitorIterate.step_rel.stepFail Env A Unit test recovery
          (stepFn task) e () (MapResultState.running ts)
          (MapResultState.running ts') c (MapResultStep.fail ts ts' c h)
    | taskInnerObserve ts ts' x h =>
        refine ⟨_, R.sTask ts', ?_⟩
        exact @MonitorIterate.step_rel.stepInnerObserve Env A Unit test recovery
          (stepFn task) e () (MapResultState.running ts)
          (MapResultState.running ts') x (MapResultStep.observe ts ts' x h)
    | taskHalt ts ts' h =>
        refine ⟨_, R.sTask ts', ?_⟩
        exact @MonitorIterate.step_rel.stepHalt Env A Unit test recovery
          (stepFn task) e () (MapResultState.running ts)
          (MapResultState.running ts') (MapResultStep.halt ts ts' h)
    | taskComplete ts ts' a h =>
        refine ⟨_, R.sTask ts', ?_⟩
        exact @MonitorIterate.step_rel.stepDone Env A Unit test recovery
          (stepFn task) e () (MapResultState.running ts)
          (MapResultState.running ts') a (MapResultStep.complete ts ts' a h)
  | sHandoff ts =>
    cases hStep with
    | handoffInner ts ts' ℓ' h =>
        cases ℓ' with
        | tau =>
            refine ⟨_, R.sHandoff ts', ?_⟩
            exact @MonitorIterate.step_rel.handoffInner Env A Unit test recovery
              (stepFn task) e () (MapResultState.running ts)
              (MapResultState.running ts') Label.tau
              (MapResultStep.tau ts ts' h)
        | fail c =>
            refine ⟨_, R.sHandoff ts', ?_⟩
            exact @MonitorIterate.step_rel.handoffInner Env A Unit test recovery
              (stepFn task) e () (MapResultState.running ts)
              (MapResultState.running ts') (Label.fail c)
              (MapResultStep.fail ts ts' c h)
        | observe x =>
            refine ⟨_, R.sHandoff ts', ?_⟩
            exact @MonitorIterate.step_rel.handoffInner Env A Unit test recovery
              (stepFn task) e () (MapResultState.running ts)
              (MapResultState.running ts') (Label.observe x)
              (MapResultStep.observe ts ts' x h)
        | halt =>
            refine ⟨_, R.sHandoff ts', ?_⟩
            exact @MonitorIterate.step_rel.handoffInner Env A Unit test recovery
              (stepFn task) e () (MapResultState.running ts)
              (MapResultState.running ts') Label.halt
              (MapResultStep.halt ts ts' h)
        | complete a =>
            refine ⟨_, R.sHandoff ts', ?_⟩
            exact @MonitorIterate.step_rel.handoffInner Env A Unit test recovery
              (stepFn task) e () (MapResultState.running ts)
              (MapResultState.running ts') (Label.complete (Sum.inl a))
              (MapResultStep.complete ts ts' a h)
    | handoffDone ts hFin =>
        refine ⟨_, R.sRecovery _, ?_⟩
        exact @MonitorIterate.step_rel.handoffDone Env A Unit test recovery
          (stepFn task) e () (MapResultState.running ts)
          ((mapResult_isFinal_iff task e ts).mpr hFin)
  | sRecovery rs =>
    cases hStep with
    | recoveryTau rs rs' h =>
        refine ⟨_, R.sRecovery rs', ?_⟩
        exact @MonitorIterate.step_rel.recoveryTau Env A Unit test recovery
          (stepFn task) e () rs rs' h
    | recoveryFail rs rs' c h =>
        refine ⟨_, R.sRecovery rs', ?_⟩
        exact @MonitorIterate.step_rel.recoveryFail Env A Unit test recovery
          (stepFn task) e () rs rs' c h
    | recoveryInnerObserve rs rs' x h =>
        refine ⟨_, R.sRecovery rs', ?_⟩
        exact @MonitorIterate.step_rel.recoveryInnerObserve Env A Unit test recovery
          (stepFn task) e () rs rs' x h
    | recoveryHalt rs rs' h =>
        refine ⟨_, R.sRecovery rs', ?_⟩
        exact @MonitorIterate.step_rel.recoveryHalt Env A Unit test recovery
          (stepFn task) e () rs rs' h
    | recoveryDone rs rs' h =>
        refine ⟨_, R.sTask _, ?_⟩
        exact @MonitorIterate.step_rel.recoveryDone Env A Unit test recovery
          (stepFn task) e () rs rs' h

/-- Backward simulation: every `monitor_iterate` step is matched by
    a single dedicated step with the same outer label. -/
private theorem backward
    {s : Monitor.State test recovery task e}
    {t : MonitorIterate.State test recovery (stepFn task) e}
    {t' : MonitorIterate.State test recovery (stepFn task) e}
    {ℓ : Label A}
    (hR : R test recovery task e s t)
    (hStep : MonitorIterate.step_rel test recovery (stepFn task) e t ℓ t') :
    ∃ s' : Monitor.State test recovery task e,
      R test recovery task e s' t'
      ∧ Monitor.step test recovery task e s ℓ s' := by
  cases hR with
  | sTask ts =>
    cases hStep with
    | stepTau _ _ ts_w' h =>
        cases h with
        | tau _ ts0' hT =>
            exact ⟨_, R.sTask ts0', Monitor.step.taskTau ts ts0' hT⟩
    | stepFail _ _ ts_w' c h =>
        cases h with
        | fail _ ts0' _ hT =>
            exact ⟨_, R.sTask ts0', Monitor.step.taskFail ts ts0' c hT⟩
    | stepInnerObserve _ _ ts_w' x h =>
        cases h with
        | observe _ ts0' _ hT =>
            exact ⟨_, R.sTask ts0', Monitor.step.taskInnerObserve ts ts0' x hT⟩
    | stepHalt _ _ ts_w' h =>
        cases h with
        | halt _ ts0' hT =>
            exact ⟨_, R.sTask ts0', Monitor.step.taskHalt ts ts0' hT⟩
    | stepDone _ _ ts_w' a h =>
        cases h with
        | complete _ ts0' _ hT =>
            exact ⟨_, R.sTask ts0', Monitor.step.taskComplete ts ts0' a hT⟩
    | stepContinue _ _ _ s' h =>
        cases h
    | observeFalse _ _ hNotFinal =>
        refine ⟨_, R.sTask _, Monitor.step.observeFalse ts ?_⟩
        exact fun h => hNotFinal ((mapResult_isFinal_iff task e ts).mpr h)
    | observeTrue _ _ hNotFinal =>
        refine ⟨_, R.sHandoff _, Monitor.step.observeTrue ts ?_⟩
        exact fun h => hNotFinal ((mapResult_isFinal_iff task e ts).mpr h)
  | sHandoff ts =>
    cases hStep with
    | handoffInner _ _ ts_w' ℓ_inner h =>
        cases h with
        | tau _ ts0' hT =>
            exact ⟨_, R.sHandoff ts0',
              Monitor.step.handoffInner ts ts0' Label.tau hT⟩
        | fail _ ts0' c hT =>
            exact ⟨_, R.sHandoff ts0',
              Monitor.step.handoffInner ts ts0' (Label.fail c) hT⟩
        | observe _ ts0' x hT =>
            exact ⟨_, R.sHandoff ts0',
              Monitor.step.handoffInner ts ts0' (Label.observe x) hT⟩
        | halt _ ts0' hT =>
            exact ⟨_, R.sHandoff ts0',
              Monitor.step.handoffInner ts ts0' Label.halt hT⟩
        | complete _ ts0' a hT =>
            exact ⟨_, R.sHandoff ts0',
              Monitor.step.handoffInner ts ts0' (Label.complete a) hT⟩
    | handoffDone _ _ hFin =>
        refine ⟨_, R.sRecovery _, Monitor.step.handoffDone ts ?_⟩
        exact (mapResult_isFinal_iff task e ts).mp hFin
  | sRecovery rs =>
    cases hStep with
    | recoveryTau _ _ rs' h =>
        exact ⟨_, R.sRecovery rs', Monitor.step.recoveryTau rs rs' h⟩
    | recoveryFail _ _ rs' c h =>
        exact ⟨_, R.sRecovery rs', Monitor.step.recoveryFail rs rs' c h⟩
    | recoveryInnerObserve _ _ rs' x h =>
        exact ⟨_, R.sRecovery rs', Monitor.step.recoveryInnerObserve rs rs' x h⟩
    | recoveryHalt _ _ rs' h =>
        exact ⟨_, R.sRecovery rs', Monitor.step.recoveryHalt rs rs' h⟩
    | recoveryDone _ _ rs' h =>
        exact ⟨_, R.sTask _, Monitor.step.recoveryDone rs rs' h⟩

/-- **Lemma 3.**  The dedicated `Monitor` LTS and the LTS induced by
    the definitional equation `monitor_via_iterate test recovery task`
    are strongly bisimilar. -/
theorem monitor_strongBisim :
    StrongBisim (Monitor.lts test recovery task e)
                (MonitorIterate.lts test recovery (stepFn task) e ())
                (R test recovery task e) := by
  refine ⟨?_, ?_, ?_⟩
  · exact R.sTask (task e).init
  · intros s t s' ℓ hR hStep
    exact forward test recovery task e hR hStep
  · intros s t t' ℓ hR hStep
    exact backward test recovery task e hR hStep

/-- The special-case LTS induced by `monitor_via_iterate` equals the
    explicit `MonitorIterate.lts ... (stepFn task) e ()` form. -/
theorem definitionalLTS_eq :
    (monitor_via_iterate test recovery task) e =
      MonitorIterate.lts test recovery (stepFn task) e () := rfl

/-- **Lemma 3 (corollary).**  The same bisimulation, restated
    against the special-case LTS as accessed through
    `(monitor_via_iterate test recovery task) e`.  Definitionally
    equal to `monitor_strongBisim` since `definitionalLTS_eq` is
    `rfl`. -/
theorem monitor_strongBisim_via_definitional :
    StrongBisim (Monitor.lts test recovery task e)
                ((monitor_via_iterate test recovery task) e)
                (R test recovery task e) :=
  monitor_strongBisim test recovery task e

end MonitorBisim
end AutonomyProgramming
