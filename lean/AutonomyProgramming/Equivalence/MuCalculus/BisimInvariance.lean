/-
The Hennessy-Milner-Stirling correspondence for the modal
μ-calculus fragment of `AutonomyProgramming/Equivalence/MuCalculus`.

**Theorem.**  Weakly bisimilar pointed LTSs satisfy the same
formulas:
  ∀ φ env₁ env₂, RCompat env₁ env₂ → ∀ s t, R s t →
    (sat l₁ φ env₁ s ↔ sat l₂ φ env₂ t).

The proof is by structural induction on the formula.  Modal cases
use forward/backward simulation extended from single steps to
TauStar/WeakStep paths.  Fixed-point cases use the
"R-image transport" technique: a pre-fixpoint of `F₂` is pulled
back along `R` to a pre-fixpoint of `F₁`, whose inclusion in `lfp F₁`
forces the desired implication.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior
import AutonomyProgramming.Bisimulation
import AutonomyProgramming.Equivalence.MuCalculus.Syntax
import AutonomyProgramming.Equivalence.MuCalculus.Semantics
import AutonomyProgramming.Equivalence.MuCalculus.Lattice

namespace AutonomyProgramming

namespace Equivalence
namespace MuCalculus

open MuFormula

/-- **Forward compatibility of environments under R.**  At every
    variable index, R-related states have an *implication*: the
    `env₁`-side predicate, applied to `s`, implies the `env₂`-side
    predicate, applied to `t`.

    Used by `sat_bisim_forward` (the forward half of the
    bisim-invariance theorem). -/
def REnvCompatFwd {A : Type} {l₁ l₂ : PointedLTS A}
    (R : l₁.State → l₂.State → Prop)
    (env₁ : List (l₁.State → Prop))
    (env₂ : List (l₂.State → Prop)) : Prop :=
  ∀ n s t, R s t → lookup env₁ n s → lookup env₂ n t

/-- **Backward compatibility of environments under R.**  At every
    variable index, R-related states have the converse implication. -/
def REnvCompatBwd {A : Type} {l₁ l₂ : PointedLTS A}
    (R : l₁.State → l₂.State → Prop)
    (env₁ : List (l₁.State → Prop))
    (env₂ : List (l₂.State → Prop)) : Prop :=
  ∀ n s t, R s t → lookup env₂ n t → lookup env₁ n s

/-- Cons preserves forward compatibility. -/
private theorem REnvCompatFwd.cons {A : Type} {l₁ l₂ : PointedLTS A}
    {R : l₁.State → l₂.State → Prop}
    {env₁ : List (l₁.State → Prop)} {env₂ : List (l₂.State → Prop)}
    {P₁ : l₁.State → Prop} {P₂ : l₂.State → Prop}
    (h : REnvCompatFwd R env₁ env₂)
    (hP : ∀ s t, R s t → P₁ s → P₂ t) :
    REnvCompatFwd R (P₁ :: env₁) (P₂ :: env₂) := by
  intro n s t hR
  cases n with
  | zero => exact hP s t hR
  | succ n' => exact h n' s t hR

/-- Cons preserves backward compatibility. -/
private theorem REnvCompatBwd.cons {A : Type} {l₁ l₂ : PointedLTS A}
    {R : l₁.State → l₂.State → Prop}
    {env₁ : List (l₁.State → Prop)} {env₂ : List (l₂.State → Prop)}
    {P₁ : l₁.State → Prop} {P₂ : l₂.State → Prop}
    (h : REnvCompatBwd R env₁ env₂)
    (hP : ∀ s t, R s t → P₂ t → P₁ s) :
    REnvCompatBwd R (P₁ :: env₁) (P₂ :: env₂) := by
  intro n s t hR
  cases n with
  | zero => exact hP s t hR
  | succ n' => exact h n' s t hR

/-- **Forward bisim-invariance.**  Weakly bisimilar LTSs preserve
    `sat` along R, given forward-compatible environments.

    Proof by structural induction on the formula.  Modal cases use
    both halves of bisim (forward bisim for diamond/exists, backward
    bisim for box/forall) but only the forward direction of the IH.
    Fixed-point cases use the standard R-pullback construction:
    a pre-fixpoint of `F₂` pulls back to a pre-fixpoint of `F₁`. -/
theorem sat_bisim_forward {A : Type} {l₁ l₂ : PointedLTS A}
    {R : l₁.State → l₂.State → Prop}
    (hbisim : WeakBisim l₁ l₂ R)
    (φ : MuFormula A) :
    ∀ env₁ env₂, REnvCompatFwd R env₁ env₂ →
    ∀ s t, R s t → sat l₁ φ env₁ s → sat l₂ φ env₂ t := by
  induction φ with
  | top => intro _ _ _ _ _ _ _; trivial
  | bot => intro _ _ _ _ _ _ h; exact h.elim
  | and_ φ ψ ihφ ihψ =>
      intro env₁ env₂ hcompat s t hR ⟨h1, h2⟩
      exact ⟨ihφ env₁ env₂ hcompat s t hR h1,
             ihψ env₁ env₂ hcompat s t hR h2⟩
  | or_ φ ψ ihφ ihψ =>
      intro env₁ env₂ hcompat s t hR h
      cases h with
      | inl h => exact Or.inl (ihφ env₁ env₂ hcompat s t hR h)
      | inr h => exact Or.inr (ihψ env₁ env₂ hcompat s t hR h)
  | tauStar φ ih =>
      intro env₁ env₂ hcompat s t hR ⟨s', hT, hsat⟩
      rcases hbisim.tauStar_forward hT hR with ⟨t', hT', hR'⟩
      exact ⟨t', hT', ih env₁ env₂ hcompat s' t' hR' hsat⟩
  | tauStarBox φ ih =>
      intro env₁ env₂ hcompat s t hR h t' hT
      rcases hbisim.tauStar_backward hT hR with ⟨s', hT', hR'⟩
      exact ih env₁ env₂ hcompat s' t' hR' (h s' hT')
  | weakDiamond ℓ φ ih =>
      intro env₁ env₂ hcompat s t hR ⟨s', hWS, hsat⟩
      rcases hbisim.weakStep_forward hWS hR with ⟨t', hWS', hR'⟩
      exact ⟨t', hWS', ih env₁ env₂ hcompat s' t' hR' hsat⟩
  | weakBox ℓ φ ih =>
      intro env₁ env₂ hcompat s t hR h t' hWS
      rcases hbisim.weakStep_backward hWS hR with ⟨s', hWS', hR'⟩
      exact ih env₁ env₂ hcompat s' t' hR' (h s' hWS')
  | var n =>
      intro env₁ env₂ hcompat s t hR h
      exact hcompat n s t hR h
  | mu φ ih =>
      intro env₁ env₂ hcompat s t hR hlfp
      -- Goal: lfp F₂ t (where F₂ X t := sat l₂ φ (X :: env₂) t).
      intro Q₂ hQ₂post
      let Q₁ : l₁.State → Prop :=
        fun s' => ∀ t', R s' t' → Q₂ t'
      have hQ₁post : ∀ s' : l₁.State,
          sat l₁ φ (Q₁ :: env₁) s' → Q₁ s' := by
        intro s' hsat t' hR'
        apply hQ₂post
        apply ih (Q₁ :: env₁) (Q₂ :: env₂) ?_ s' t' hR' hsat
        exact hcompat.cons (fun _ _ hR'' hQ₁ => hQ₁ _ hR'')
      exact hlfp Q₁ hQ₁post t hR
  | nu φ ih =>
      intro env₁ env₂ hcompat s t hR hgfp
      -- Goal: gfp F₂ t.
      rcases hgfp with ⟨P₁, hP₁post, hP₁s⟩
      let P₂ : l₂.State → Prop :=
        fun t' => ∃ s', R s' t' ∧ P₁ s'
      refine ⟨P₂, ?_, s, hR, hP₁s⟩
      -- P₂ is a post-fixpoint of F₂.
      intro t' ⟨s', hR', hP₁s'⟩
      apply ih (P₁ :: env₁) (P₂ :: env₂) ?_ s' t' hR' (hP₁post s' hP₁s')
      exact hcompat.cons (fun s'' t'' hR'' hP₁s'' => ⟨s'', hR'', hP₁s''⟩)

/-- **Backward bisim-invariance.**  The dual of
    `sat_bisim_forward`. -/
theorem sat_bisim_backward {A : Type} {l₁ l₂ : PointedLTS A}
    {R : l₁.State → l₂.State → Prop}
    (hbisim : WeakBisim l₁ l₂ R)
    (φ : MuFormula A) :
    ∀ env₁ env₂, REnvCompatBwd R env₁ env₂ →
    ∀ s t, R s t → sat l₂ φ env₂ t → sat l₁ φ env₁ s := by
  induction φ with
  | top => intro _ _ _ _ _ _ _; trivial
  | bot => intro _ _ _ _ _ _ h; exact h.elim
  | and_ φ ψ ihφ ihψ =>
      intro env₁ env₂ hcompat s t hR ⟨h1, h2⟩
      exact ⟨ihφ env₁ env₂ hcompat s t hR h1,
             ihψ env₁ env₂ hcompat s t hR h2⟩
  | or_ φ ψ ihφ ihψ =>
      intro env₁ env₂ hcompat s t hR h
      cases h with
      | inl h => exact Or.inl (ihφ env₁ env₂ hcompat s t hR h)
      | inr h => exact Or.inr (ihψ env₁ env₂ hcompat s t hR h)
  | tauStar φ ih =>
      intro env₁ env₂ hcompat s t hR ⟨t', hT, hsat⟩
      rcases hbisim.tauStar_backward hT hR with ⟨s', hT', hR'⟩
      exact ⟨s', hT', ih env₁ env₂ hcompat s' t' hR' hsat⟩
  | tauStarBox φ ih =>
      intro env₁ env₂ hcompat s t hR h s' hT
      rcases hbisim.tauStar_forward hT hR with ⟨t', hT', hR'⟩
      exact ih env₁ env₂ hcompat s' t' hR' (h t' hT')
  | weakDiamond ℓ φ ih =>
      intro env₁ env₂ hcompat s t hR ⟨t', hWS, hsat⟩
      rcases hbisim.weakStep_backward hWS hR with ⟨s', hWS', hR'⟩
      exact ⟨s', hWS', ih env₁ env₂ hcompat s' t' hR' hsat⟩
  | weakBox ℓ φ ih =>
      intro env₁ env₂ hcompat s t hR h s' hWS
      rcases hbisim.weakStep_forward hWS hR with ⟨t', hWS', hR'⟩
      exact ih env₁ env₂ hcompat s' t' hR' (h t' hWS')
  | var n =>
      intro env₁ env₂ hcompat s t hR h
      exact hcompat n s t hR h
  | mu φ ih =>
      intro env₁ env₂ hcompat s t hR hlfp
      intro Q₁ hQ₁post
      let Q₂ : l₂.State → Prop :=
        fun t' => ∀ s', R s' t' → Q₁ s'
      have hQ₂post : ∀ t' : l₂.State,
          sat l₂ φ (Q₂ :: env₂) t' → Q₂ t' := by
        intro t' hsat s' hR'
        apply hQ₁post
        apply ih (Q₁ :: env₁) (Q₂ :: env₂) ?_ s' t' hR' hsat
        exact hcompat.cons (fun _ _ hR'' hQ₂ => hQ₂ _ hR'')
      exact hlfp Q₂ hQ₂post s hR
  | nu φ ih =>
      intro env₁ env₂ hcompat s t hR hgfp
      rcases hgfp with ⟨P₂, hP₂post, hP₂t⟩
      let P₁ : l₁.State → Prop :=
        fun s' => ∃ t', R s' t' ∧ P₂ t'
      refine ⟨P₁, ?_, t, hR, hP₂t⟩
      intro s' ⟨t', hR', hP₂t'⟩
      apply ih (P₁ :: env₁) (P₂ :: env₂) ?_ s' t' hR' (hP₂post t' hP₂t')
      exact hcompat.cons (fun s'' t'' hR'' hP₂t'' => ⟨t'', hR'', hP₂t''⟩)

/-- **Combined R-compatibility:** both forward and backward. -/
def REnvCompat {A : Type} {l₁ l₂ : PointedLTS A}
    (R : l₁.State → l₂.State → Prop)
    (env₁ : List (l₁.State → Prop))
    (env₂ : List (l₂.State → Prop)) : Prop :=
  REnvCompatFwd R env₁ env₂ ∧ REnvCompatBwd R env₁ env₂

/-- **Bisim-invariance (Hennessy-Milner-Stirling correspondence).**
    Weakly bisimilar pointed LTSs satisfy the same μ-calculus
    formulas under R-compatible environments. -/
theorem sat_bisim {A : Type} {l₁ l₂ : PointedLTS A}
    {R : l₁.State → l₂.State → Prop}
    (hbisim : WeakBisim l₁ l₂ R)
    (φ : MuFormula A) (env₁ env₂)
    (hcompat : REnvCompat R env₁ env₂)
    (s t) (hR : R s t) :
    sat l₁ φ env₁ s ↔ sat l₂ φ env₂ t :=
  ⟨sat_bisim_forward hbisim φ env₁ env₂ hcompat.1 s t hR,
   sat_bisim_backward hbisim φ env₁ env₂ hcompat.2 s t hR⟩

/-- **Closed-formula bisim-invariance.**  Two weakly bisimilar
    pointed LTSs satisfy the same closed formulas (those with no
    free variables). -/
theorem satFormula_bisim {A : Type} {l₁ l₂ : PointedLTS A}
    {R : l₁.State → l₂.State → Prop}
    (hbisim : WeakBisim l₁ l₂ R) (φ : MuFormula A) :
    PointedLTS.satFormula l₁ φ ↔ PointedLTS.satFormula l₂ φ := by
  apply sat_bisim hbisim φ [] []
  · refine ⟨?_, ?_⟩ <;> intro n _ _ _ h <;> exact h.elim
  · exact hbisim.init

end MuCalculus
end Equivalence
end AutonomyProgramming
