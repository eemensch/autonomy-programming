/-
Unconditional structural liveness for the closed primitive set.

`Live_term` proves: for every `t : BehTerm Env A` and every `e : Env`,
the denoted behaviour `denot t e` is live. Proof is by structural
induction on `t`, dispatching each constructor to its matching
`Live_*` theorem in `Theorems/Liveness.lean`.

The leaf-liveness assumption (paper `asm:leaf-liveness`) is discharged
internally at the `tAction` case by `Live_action`, which is itself a
theorem (not an axiom) because `Action.step` always admits a `halt`
transition from the running state. Extending the framework with a new
primitive leaf means adding a new `BehTerm` constructor and proving a
matching liveness lemma for that leaf's step relation — the assumption
remains visible at the paper / header-comment level but is not a
hypothesis of `Live_term`.

Together with Phase A's eleven `Live_*` lemmas, this discharges the
paper's framework-liveness claim (`prop:uncond-liveness`).
-/

import AutonomyProgramming.Term
import AutonomyProgramming.Theorems.Liveness

namespace AutonomyProgramming

/-- Every denoted term is live in every environment. Structural
    induction on the syntactic term `t`; each constructor dispatches
    to its Phase A compositional-liveness lemma. -/
theorem Live_term {Env A : Type} (t : BehTerm Env A) (e : Env) :
    Live (denot t e) := by
  induction t with
  | tAction run =>
      exact Live_action run e
  | tBind t f iht ihf =>
      exact Live_bind (denot t) (fun a => denot (f a)) e iht ihf
  | tFallback t₁ t₂ ih₁ ih₂ =>
      exact Live_fallback (denot t₁) (denot t₂) e ih₁ ih₂
  | tOnCancel task cleanup iht ihc =>
      exact Live_onCancel (denot task) (denot cleanup) e iht ihc
  | tTimeout task iht =>
      exact Live_timeout (denot task) e iht
  | tBracket acq rel use iha ihr ihu =>
      exact Live_bracket (denot acq)
              (fun r => denot (rel r)) (fun r => denot (use r))
              e iha ihu ihr
  | tMonitor test rec task _ ihr iht =>
      exact Live_monitor (denot test) (denot rec) (denot task) e iht ihr
  | tMonitorIterate test rec initial step _ ihr ihs =>
      exact Live_monitorIterate (denot test) (denot rec)
              (fun s => denot (step s)) e initial ihs ihr
  | tRSelect test l r _ ihl ihr =>
      exact Live_rSelect (denot test) (denot l) (denot r) e ihl ihr
  | tParallel b₁ b₂ ih₁ ih₂ =>
      exact Live_parallel (denot b₁) (denot b₂) e ih₁ ih₂
  | tBoth b₁ b₂ ih₁ ih₂ =>
      exact Live_both (denot b₁) (denot b₂) e ih₁ ih₂

/-- Framework-level liveness: every syntactic term denotes a live
    behaviour. Alias for `Live_term` exposed at the paper-facing name. -/
theorem Live_framework {Env A : Type} :
    ∀ (t : BehTerm Env A) (e : Env), Live (denot t e) := Live_term

end AutonomyProgramming
