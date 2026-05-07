/-
MonitorIterate_Checkpoint — monitor_iterate one-sidedness + checkpoint preservation.

Three conjuncts:

  (i)   No transition whose source is `sHandoff` or `sRecovery` fires an
        `observe` label. (Same structural property as Monitor_OneSided.)

  (ii)  Checkpoint preservation across trigger-recovery: every
        `sRecovery s → sStep s' ts` transition has `s' = s` and
        `ts = ((step s) e).init`. The checkpoint does not change during
        recovery, and re-entry is a fresh execution of the checkpointed step.

  (iii) Checkpoint advance only on step completion: the only rule whose
        source is `sStep s _` and whose target has a different checkpoint
        `s' ≠ s` is `stepContinue`, which requires the current step to
        have completed with `Sum.inr s'`.

Proof: case analysis on `MonitorIterate.step_rel`, same approach as Monitor_OneSided.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior
import AutonomyProgramming.Combinators.MonitorIterate

namespace AutonomyProgramming

/-- MonitorIterate_Checkpoint (monitor_iterate one-sidedness + checkpoint preservation).

    * Conjunct (i-sHandoff): no transition whose source is `sHandoff`
      fires an `observe` label.
    * Conjunct (i-sRecovery): no transition whose source is `sRecovery`
      fires an `observe` label.
    * Conjunct (ii): every `sRecovery s → sStep s' ts` transition has
      `s' = s ∧ ts = ((step s') e).init` — checkpoint preservation and
      fresh execution. (Combined with `s' = s`, this gives `ts = ((step s) e).init`.)
    * Conjunct (iii): every `sStep s _ → sStep s' _` transition where
      the target has `s' ≠ s` requires a `stepContinue` rule — i.e.,
      the step completed with `Sum.inr s'`. We state this as: for any
      transition from `sStep s ts` to `sStep s' ts'`, either `s' = s`
      (same checkpoint) or `ts' = ((step s') e).init` (fresh start from
      new checkpoint, which only `stepContinue` provides). -/
theorem MonitorIterate_Checkpoint {Env A S : Type}
    (test : Behavior Env Bool) (recovery : Behavior Env Unit)
    (step : S → Behavior Env (A ⊕ S)) (e : Env) :
    -- (i) No observe from sHandoff
    (∀ (s : S) (ts : ((step s) e).State) (x : Bool)
        (t : MonitorIterate.State test recovery step e),
        ¬ MonitorIterate.step_rel test recovery step e
            (MonitorIterate.State.sHandoff s ts) (Label.observe x) t)
    ∧
    -- (i) No observe from sRecovery
    (∀ (s : S) (rs : (recovery e).State) (x : Bool)
        (t : MonitorIterate.State test recovery step e),
        ¬ MonitorIterate.step_rel test recovery step e
            (MonitorIterate.State.sRecovery s rs) (Label.observe x) t)
    ∧
    -- (ii) Checkpoint preservation: sRecovery → sStep re-entry
    (∀ (s : S) (rs : (recovery e).State) (ℓ : Label A) (s' : S)
        (ts' : ((step s') e).State),
        MonitorIterate.step_rel test recovery step e
          (MonitorIterate.State.sRecovery s rs) ℓ (MonitorIterate.State.sStep s' ts') →
        s' = s ∧ ts' = ((step s') e).init)
    ∧
    -- (iii) Checkpoint advance: sStep s → sStep s' with s' ≠ s implies
    --       fresh init of step s'
    (∀ (s : S) (ts : ((step s) e).State) (ℓ : Label A) (s' : S)
        (ts' : ((step s') e).State),
        MonitorIterate.step_rel test recovery step e
          (MonitorIterate.State.sStep s ts) ℓ (MonitorIterate.State.sStep s' ts') →
        (∃ (h : s = s'), h ▸ ts' = ts') ∨ ts' = ((step s') e).init) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s ts x t h
    cases h
  · intro s rs x t h
    cases h
  · intro s rs ℓ s' ts' h
    cases h with
    | recoveryDone _ _ rs' hStep => exact ⟨rfl, rfl⟩
  · intro s ts ℓ s' ts' h
    cases h with
    | stepTau _ _ ts'' hStep => exact Or.inl ⟨rfl, rfl⟩
    | stepFail _ _ ts'' _ hStep => exact Or.inl ⟨rfl, rfl⟩
    | stepInnerObserve _ _ ts'' _ hStep => exact Or.inl ⟨rfl, rfl⟩
    | stepDone _ _ ts'' _ hStep => exact Or.inl ⟨rfl, rfl⟩
    | stepHalt _ _ ts'' hStep => exact Or.inl ⟨rfl, rfl⟩
    | observeFalse _ _ hNonFinal => exact Or.inl ⟨rfl, rfl⟩
    | stepContinue _ _ ts'' s'' hStep => exact Or.inr rfl

end AutonomyProgramming
