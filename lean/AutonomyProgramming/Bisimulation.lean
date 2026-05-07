/-
Bisimulation infrastructure for the framework's labelled transition
systems.

This file introduces the relation-level vocabulary used by the
three bisimulation lemmas of `lean/CLAIMS.md` §1:

  Lemma 1: `Parallel.lts ⇄ (quorum 1 1 [b₁, b₂]).lts`
  Lemma 2: `Both.lts     ⇄ (quorum 2 1 [b₁, b₂]).lts`
  Lemma 3: `Monitor.lts  ⇄ (monitor_via_iterate ...).lts`

`StrongBisim` is the workhorse for Lemma 3 (both LTSs walk in
lockstep on every label). `WeakBisim` is needed for Lemmas 1 and 2,
where the LTS induced by the definitional equation takes one extra
`tau` step at each quorum-completion drain (it must first flip a
child status from `running` to `completed` before the `allDone`
predicate fires the outer terminal label).

Two transfer lemmas convert direct theorems proved against the
dedicated LTSs into corollaries on the LTS induced by the
definitional equation.

Naming conventions in this file. `l₁` is the "left" LTS (the
dedicated, bespoke one in our usage); `l₂` is the "right" LTS
(the LTS induced by the definitional equation).
`R : l₁.State → l₂.State → Prop` is the bisim relation.
`forward` simulates an `l₁`-step by an `l₂`-step;
`backward` is the symmetric direction.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior

namespace AutonomyProgramming

namespace PointedLTS

/-- Reflexive-transitive closure of `tau`-only steps. A `tau`-path
    `s ⇒_τ⋆ t` is either empty (`refl`) or extends an existing
    path with one more `tau` step on the front. -/
inductive TauStar {A : Type} (lts : PointedLTS A) :
    lts.State → lts.State → Prop where
  | refl (s : lts.State) : TauStar lts s s
  | step {s t u : lts.State} :
      lts.step s Label.tau t →
      TauStar lts t u →
      TauStar lts s u

/-- Transitivity of `TauStar`. -/
theorem TauStar.trans {A : Type} {lts : PointedLTS A}
    {s t u : lts.State}
    (hst : TauStar lts s t) (htu : TauStar lts t u) :
    TauStar lts s u := by
  induction hst with
  | refl _ => exact htu
  | step h _ ih => exact TauStar.step h (ih htu)

/-- One labelled step bracketed by `tau⋆` on each side. For
    `ℓ = tau` this collapses to `TauStar`; for an observable label
    it is `tau⋆ ; ℓ ; tau⋆`. The non-τ branches are written
    explicitly (rather than via a single wildcard) so the equation
    compiler does not discharge their disjointness through
    `propext`. -/
def WeakStep {A : Type} (lts : PointedLTS A)
    (s : lts.State) (ℓ : Label A) (s' : lts.State) : Prop :=
  match ℓ with
  | Label.tau =>
      TauStar lts s s'
  | Label.complete _ =>
      ∃ s₁ s₂ : lts.State,
        TauStar lts s s₁ ∧ lts.step s₁ ℓ s₂ ∧ TauStar lts s₂ s'
  | Label.fail _ =>
      ∃ s₁ s₂ : lts.State,
        TauStar lts s s₁ ∧ lts.step s₁ ℓ s₂ ∧ TauStar lts s₂ s'
  | Label.observe _ =>
      ∃ s₁ s₂ : lts.State,
        TauStar lts s s₁ ∧ lts.step s₁ ℓ s₂ ∧ TauStar lts s₂ s'
  | Label.halt =>
      ∃ s₁ s₂ : lts.State,
        TauStar lts s s₁ ∧ lts.step s₁ ℓ s₂ ∧ TauStar lts s₂ s'

/-- A single `tau` step witnesses a `WeakStep` at label `tau`. -/
theorem WeakStep.of_tauStep {A : Type} {lts : PointedLTS A}
    {s s' : lts.State} (h : lts.step s Label.tau s') :
    WeakStep lts s Label.tau s' := by
  unfold WeakStep
  exact TauStar.step h (TauStar.refl s')

/-- A single observable step (any `ℓ ≠ tau`) witnesses a `WeakStep`. -/
theorem WeakStep.of_obs_step {A : Type} {lts : PointedLTS A}
    {s s' : lts.State} {ℓ : Label A}
    (hne : ℓ ≠ Label.tau) (h : lts.step s ℓ s') :
    WeakStep lts s ℓ s' := by
  unfold WeakStep
  cases ℓ with
  | complete _ => exact ⟨s, s', TauStar.refl s, h, TauStar.refl s'⟩
  | fail _     => exact ⟨s, s', TauStar.refl s, h, TauStar.refl s'⟩
  | observe _  => exact ⟨s, s', TauStar.refl s, h, TauStar.refl s'⟩
  | halt       => exact ⟨s, s', TauStar.refl s, h, TauStar.refl s'⟩
  | tau        => exact absurd rfl hne

/-- A single step (any label) witnesses a `WeakStep`. -/
theorem WeakStep.of_step {A : Type} {lts : PointedLTS A}
    {s s' : lts.State} {ℓ : Label A}
    (h : lts.step s ℓ s') : WeakStep lts s ℓ s' := by
  cases ℓ with
  | tau        => exact WeakStep.of_tauStep h
  | complete _ => exact WeakStep.of_obs_step (by intro hbad; cases hbad) h
  | fail _     => exact WeakStep.of_obs_step (by intro hbad; cases hbad) h
  | observe _  => exact WeakStep.of_obs_step (by intro hbad; cases hbad) h
  | halt       => exact WeakStep.of_obs_step (by intro hbad; cases hbad) h

end PointedLTS

/-- Weak bisimulation. Each step on either side is matched by a
    `WeakStep` on the other (i.e. `tau⋆ ; matching label ; tau⋆`).
    `tau` steps need no matching observable label. -/
structure WeakBisim {A : Type} (l₁ l₂ : PointedLTS A)
    (R : l₁.State → l₂.State → Prop) : Prop where
  init       : R l₁.init l₂.init
  forward    : ∀ {s t s' ℓ},
      R s t → l₁.step s ℓ s' →
      ∃ t', R s' t' ∧ PointedLTS.WeakStep l₂ t ℓ t'
  backward   : ∀ {s t t' ℓ},
      R s t → l₂.step t ℓ t' →
      ∃ s', R s' t' ∧ PointedLTS.WeakStep l₁ s ℓ s'

/-- Strong bisimulation. Each step on either side is matched by a
    *single* step on the other side with the same label. -/
structure StrongBisim {A : Type} (l₁ l₂ : PointedLTS A)
    (R : l₁.State → l₂.State → Prop) : Prop where
  init       : R l₁.init l₂.init
  forward    : ∀ {s t s' ℓ},
      R s t → l₁.step s ℓ s' →
      ∃ t', R s' t' ∧ l₂.step t ℓ t'
  backward   : ∀ {s t t' ℓ},
      R s t → l₂.step t ℓ t' →
      ∃ s', R s' t' ∧ l₁.step s ℓ s'

/-- A strong bisim is also a weak bisim. -/
theorem StrongBisim.toWeak {A : Type} {l₁ l₂ : PointedLTS A}
    {R : l₁.State → l₂.State → Prop}
    (h : StrongBisim l₁ l₂ R) : WeakBisim l₁ l₂ R := by
  refine ⟨h.init, ?_, ?_⟩
  · intro s t s' ℓ hR hStep
    rcases h.forward hR hStep with ⟨t', hR', hStep'⟩
    exact ⟨t', hR', PointedLTS.WeakStep.of_step hStep'⟩
  · intro s t t' ℓ hR hStep
    rcases h.backward hR hStep with ⟨s', hR', hStep'⟩
    exact ⟨s', hR', PointedLTS.WeakStep.of_step hStep'⟩

/-- A relation `R` is **left-total** at `Q'` if every state in `Q'`
    has an `R`-pre-image: `∀ t ∈ Q', ∃ s, R s t`. -/
def LeftTotalOn {A : Type} {l₁ l₂ : PointedLTS A}
    (R : l₁.State → l₂.State → Prop) (Q' : l₂.State → Prop) : Prop :=
  ∀ t, Q' t → ∃ s, R s t

/-- **Backward step-tightness on observable labels.** Every
    observable `l₂`-side step from an `R`-related state is matched
    by a single `l₁`-side step (no `tau` prefix or suffix). This is
    a strengthening of the weak-bisim backward clause that holds in
    our concrete bisims for Parallel/Both ⇄ Quorum: extra `tau`
    steps appear only on the `l₂` side, never as a `tau` *prefix*
    on the `l₁` side. -/
def BackwardObsTight {A : Type} (l₁ l₂ : PointedLTS A)
    (R : l₁.State → l₂.State → Prop) : Prop :=
  ∀ {s t t' ℓ}, R s t → l₂.step t ℓ t' → ℓ ≠ Label.tau →
    ∃ s', R s' t' ∧ l₁.step s ℓ s'

/-- A `StrongBisim` is automatically backward-observable-tight. -/
theorem StrongBisim.backwardObsTight {A : Type} {l₁ l₂ : PointedLTS A}
    {R : l₁.State → l₂.State → Prop}
    (h : StrongBisim l₁ l₂ R) : BackwardObsTight l₁ l₂ R := by
  intro s t t' ℓ hR hStep _hne
  exact h.backward hR hStep

/-- TauStar transfers across a weak bisim (forward direction). -/
theorem WeakBisim.tauStar_forward {A : Type} {l₁ l₂ : PointedLTS A}
    {R : l₁.State → l₂.State → Prop}
    (hbisim : WeakBisim l₁ l₂ R)
    {s s' : l₁.State} (hT : PointedLTS.TauStar l₁ s s')
    {t : l₂.State} (hR : R s t) :
    ∃ t', PointedLTS.TauStar l₂ t t' ∧ R s' t' := by
  induction hT generalizing t with
  | refl _ => exact ⟨t, PointedLTS.TauStar.refl _, hR⟩
  | step h _ ih =>
      rcases hbisim.forward hR h with ⟨tmid, hRmid, hWS⟩
      have hT_t_tmid : PointedLTS.TauStar l₂ t tmid := hWS
      rcases ih hRmid with ⟨t', hT_tmid_t', hR'⟩
      exact ⟨t', PointedLTS.TauStar.trans hT_t_tmid hT_tmid_t', hR'⟩

/-- TauStar transfers across a weak bisim (backward direction). -/
theorem WeakBisim.tauStar_backward {A : Type} {l₁ l₂ : PointedLTS A}
    {R : l₁.State → l₂.State → Prop}
    (hbisim : WeakBisim l₁ l₂ R)
    {t t' : l₂.State} (hT : PointedLTS.TauStar l₂ t t')
    {s : l₁.State} (hR : R s t) :
    ∃ s', PointedLTS.TauStar l₁ s s' ∧ R s' t' := by
  induction hT generalizing s with
  | refl _ => exact ⟨s, PointedLTS.TauStar.refl _, hR⟩
  | step h _ ih =>
      rcases hbisim.backward hR h with ⟨smid, hRmid, hWS⟩
      have hT_s_smid : PointedLTS.TauStar l₁ s smid := hWS
      rcases ih hRmid with ⟨s', hT_smid_s', hR'⟩
      exact ⟨s', PointedLTS.TauStar.trans hT_s_smid hT_smid_s', hR'⟩

/-- WeakStep transfers across a weak bisim (forward direction).
    Generalises `WeakBisim.forward` from single steps to weak steps.
    Cases on `ℓ` directly rather than via `by_cases`, to avoid
    pulling in `Classical.choice`. -/
theorem WeakBisim.weakStep_forward {A : Type} {l₁ l₂ : PointedLTS A}
    {R : l₁.State → l₂.State → Prop}
    (hbisim : WeakBisim l₁ l₂ R)
    {s s' : l₁.State} {ℓ : Label A}
    (hWS : PointedLTS.WeakStep l₁ s ℓ s')
    {t : l₂.State} (hR : R s t) :
    ∃ t', PointedLTS.WeakStep l₂ t ℓ t' ∧ R s' t' := by
  cases ℓ with
  | tau =>
      have hT : PointedLTS.TauStar l₁ s s' := hWS
      rcases hbisim.tauStar_forward hT hR with ⟨t', hT', hR'⟩
      exact ⟨t', hT', hR'⟩
  | complete a =>
      obtain ⟨s₁, s₂, hT₁, hStep, hT₂⟩ := hWS
      rcases hbisim.tauStar_forward hT₁ hR with ⟨t₁, hT₁', hR₁⟩
      rcases hbisim.forward hR₁ hStep with ⟨t₂, hR₂, hWS₂⟩
      rcases hbisim.tauStar_forward hT₂ hR₂ with ⟨t', hT', hR'⟩
      obtain ⟨ta, tb, hTta, hStepM, hTtb⟩ := hWS₂
      refine ⟨t', ⟨ta, tb, ?_, hStepM, ?_⟩, hR'⟩
      · exact PointedLTS.TauStar.trans hT₁' hTta
      · exact PointedLTS.TauStar.trans hTtb hT'
  | fail c =>
      obtain ⟨s₁, s₂, hT₁, hStep, hT₂⟩ := hWS
      rcases hbisim.tauStar_forward hT₁ hR with ⟨t₁, hT₁', hR₁⟩
      rcases hbisim.forward hR₁ hStep with ⟨t₂, hR₂, hWS₂⟩
      rcases hbisim.tauStar_forward hT₂ hR₂ with ⟨t', hT', hR'⟩
      obtain ⟨ta, tb, hTta, hStepM, hTtb⟩ := hWS₂
      refine ⟨t', ⟨ta, tb, ?_, hStepM, ?_⟩, hR'⟩
      · exact PointedLTS.TauStar.trans hT₁' hTta
      · exact PointedLTS.TauStar.trans hTtb hT'
  | observe x =>
      obtain ⟨s₁, s₂, hT₁, hStep, hT₂⟩ := hWS
      rcases hbisim.tauStar_forward hT₁ hR with ⟨t₁, hT₁', hR₁⟩
      rcases hbisim.forward hR₁ hStep with ⟨t₂, hR₂, hWS₂⟩
      rcases hbisim.tauStar_forward hT₂ hR₂ with ⟨t', hT', hR'⟩
      obtain ⟨ta, tb, hTta, hStepM, hTtb⟩ := hWS₂
      refine ⟨t', ⟨ta, tb, ?_, hStepM, ?_⟩, hR'⟩
      · exact PointedLTS.TauStar.trans hT₁' hTta
      · exact PointedLTS.TauStar.trans hTtb hT'
  | halt =>
      obtain ⟨s₁, s₂, hT₁, hStep, hT₂⟩ := hWS
      rcases hbisim.tauStar_forward hT₁ hR with ⟨t₁, hT₁', hR₁⟩
      rcases hbisim.forward hR₁ hStep with ⟨t₂, hR₂, hWS₂⟩
      rcases hbisim.tauStar_forward hT₂ hR₂ with ⟨t', hT', hR'⟩
      obtain ⟨ta, tb, hTta, hStepM, hTtb⟩ := hWS₂
      refine ⟨t', ⟨ta, tb, ?_, hStepM, ?_⟩, hR'⟩
      · exact PointedLTS.TauStar.trans hT₁' hTta
      · exact PointedLTS.TauStar.trans hTtb hT'

/-- WeakStep transfers across a weak bisim (backward direction). -/
theorem WeakBisim.weakStep_backward {A : Type} {l₁ l₂ : PointedLTS A}
    {R : l₁.State → l₂.State → Prop}
    (hbisim : WeakBisim l₁ l₂ R)
    {t t' : l₂.State} {ℓ : Label A}
    (hWS : PointedLTS.WeakStep l₂ t ℓ t')
    {s : l₁.State} (hR : R s t) :
    ∃ s', PointedLTS.WeakStep l₁ s ℓ s' ∧ R s' t' := by
  cases ℓ with
  | tau =>
      have hT : PointedLTS.TauStar l₂ t t' := hWS
      rcases hbisim.tauStar_backward hT hR with ⟨s', hT', hR'⟩
      exact ⟨s', hT', hR'⟩
  | complete a =>
      obtain ⟨t₁, t₂, hT₁, hStep, hT₂⟩ := hWS
      rcases hbisim.tauStar_backward hT₁ hR with ⟨s₁, hT₁', hR₁⟩
      rcases hbisim.backward hR₁ hStep with ⟨s₂, hR₂, hWS₂⟩
      rcases hbisim.tauStar_backward hT₂ hR₂ with ⟨s', hT', hR'⟩
      obtain ⟨sa, sb, hTsa, hStepM, hTsb⟩ := hWS₂
      refine ⟨s', ⟨sa, sb, ?_, hStepM, ?_⟩, hR'⟩
      · exact PointedLTS.TauStar.trans hT₁' hTsa
      · exact PointedLTS.TauStar.trans hTsb hT'
  | fail c =>
      obtain ⟨t₁, t₂, hT₁, hStep, hT₂⟩ := hWS
      rcases hbisim.tauStar_backward hT₁ hR with ⟨s₁, hT₁', hR₁⟩
      rcases hbisim.backward hR₁ hStep with ⟨s₂, hR₂, hWS₂⟩
      rcases hbisim.tauStar_backward hT₂ hR₂ with ⟨s', hT', hR'⟩
      obtain ⟨sa, sb, hTsa, hStepM, hTsb⟩ := hWS₂
      refine ⟨s', ⟨sa, sb, ?_, hStepM, ?_⟩, hR'⟩
      · exact PointedLTS.TauStar.trans hT₁' hTsa
      · exact PointedLTS.TauStar.trans hTsb hT'
  | observe x =>
      obtain ⟨t₁, t₂, hT₁, hStep, hT₂⟩ := hWS
      rcases hbisim.tauStar_backward hT₁ hR with ⟨s₁, hT₁', hR₁⟩
      rcases hbisim.backward hR₁ hStep with ⟨s₂, hR₂, hWS₂⟩
      rcases hbisim.tauStar_backward hT₂ hR₂ with ⟨s', hT', hR'⟩
      obtain ⟨sa, sb, hTsa, hStepM, hTsb⟩ := hWS₂
      refine ⟨s', ⟨sa, sb, ?_, hStepM, ?_⟩, hR'⟩
      · exact PointedLTS.TauStar.trans hT₁' hTsa
      · exact PointedLTS.TauStar.trans hTsb hT'
  | halt =>
      obtain ⟨t₁, t₂, hT₁, hStep, hT₂⟩ := hWS
      rcases hbisim.tauStar_backward hT₁ hR with ⟨s₁, hT₁', hR₁⟩
      rcases hbisim.backward hR₁ hStep with ⟨s₂, hR₂, hWS₂⟩
      rcases hbisim.tauStar_backward hT₂ hR₂ with ⟨s', hT', hR'⟩
      obtain ⟨sa, sb, hTsa, hStepM, hTsb⟩ := hWS₂
      refine ⟨s', ⟨sa, sb, ?_, hStepM, ?_⟩, hR'⟩
      · exact PointedLTS.TauStar.trans hT₁' hTsa
      · exact PointedLTS.TauStar.trans hTsb hT'

/--
**Transfer of "no `Bad` label from `Q`".** Given a backward-
observable-tight relation `R` between `l₁` and `l₂`, an `R`-
saturated subset pair `(Q, Q')` with `R` left-total on `Q'`, and a
`Bad` label predicate that excludes `tau`. If no transition out of
`Q` in `l₁` fires a `Bad` label, the same holds for `Q'` in `l₂`.

This transfer lemma is the engine for `Monitor_OneSided` clauses (i),
`Parallel_NoObserve`, and `Both_NoObserve`. The `closure : Bad ℓ →
ℓ ≠ Label.tau` premise rules out the `tau` label, which is the only
label weak-bisim might absorb without preserving the property.
-/
theorem BackwardObsTight.no_label_from_transfer {A : Type}
    {l₁ l₂ : PointedLTS A}
    {R : l₁.State → l₂.State → Prop}
    (hT : BackwardObsTight l₁ l₂ R)
    (Q : l₁.State → Prop) (Q' : l₂.State → Prop)
    (hsat : ∀ {s t}, R s t → Q' t → Q s)
    (hltotal : LeftTotalOn R Q')
    (Bad : Label A → Prop)
    (closure : ∀ ℓ, Bad ℓ → ℓ ≠ Label.tau)
    (hL : ∀ s s' ℓ, Q s → l₁.step s ℓ s' → ¬ Bad ℓ) :
    ∀ t t' ℓ, Q' t → l₂.step t ℓ t' → ¬ Bad ℓ := by
  intro t t' ℓ hQ' hStep hBad
  obtain ⟨s, hRst⟩ := hltotal t hQ'
  have hne : ℓ ≠ Label.tau := closure ℓ hBad
  obtain ⟨s', _hR', hStepL⟩ := hT hRst hStep hne
  exact hL s s' ℓ (hsat hRst hQ') hStepL hBad

/--
**Transfer of "label `ℓ` from `Q` lands in `Q'`-image of L".**
Given a `BackwardObsTight` `R` and an `R`-saturated phase
predicate, "label `ℓ ≠ tau` from any `Q'` state lands in `Q''`"
transfers between sides. Used to discharge clauses like
`Monitor_OneSided` (ii): "every `sRecovery → sTask` transition
targets `sTask init`".
-/
theorem BackwardObsTight.label_target_transfer {A : Type}
    {l₁ l₂ : PointedLTS A}
    {R : l₁.State → l₂.State → Prop}
    (hT : BackwardObsTight l₁ l₂ R)
    (Q : l₁.State → Prop) (Q' : l₂.State → Prop)
    (Q'' : l₁.State → Prop) (Q''' : l₂.State → Prop)
    (hsat  : ∀ {s t}, R s t → Q' t → Q s)
    (hsat' : ∀ {s t}, R s t → Q'' s → Q''' t)
    (hltotal : LeftTotalOn R Q')
    (ℓ : Label A) (hne : ℓ ≠ Label.tau)
    (hL : ∀ s s', Q s → l₁.step s ℓ s' → Q'' s') :
    ∀ t t', Q' t → l₂.step t ℓ t' → Q''' t' := by
  intro t t' hQ' hStep
  obtain ⟨s, hRst⟩ := hltotal t hQ'
  obtain ⟨s', hR', hStepL⟩ := hT hRst hStep hne
  exact hsat' hR' (hL s s' (hsat hRst hQ') hStepL)

end AutonomyProgramming
