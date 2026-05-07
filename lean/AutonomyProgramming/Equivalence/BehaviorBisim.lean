/-
Behavior-level weak bisimulation.

`Bisimulation.lean` defines `WeakBisim` between two `PointedLTS`es,
i.e.\ between two LTSs at a fixed environment. For the algebraic-
laws programme of `FutureWork.md` §1 the load-bearing object is a
relation on `Behavior Env A` itself: two behaviours are equivalent
when, in every environment, the LTSs they denote are weakly
bisimilar.

This file introduces that relation as `Bisim` and proves it is an
equivalence relation (`refl`, `symm`, `trans`). The equivalence-
relation proofs route through three new `WeakBisim`-level lemmas
also proved here:

* `WeakBisim.refl`  — any LTS is weakly bisimilar to itself via
  `Eq` on its states.
* `WeakBisim.symm`  — swap the two LTSs, reverse the relation.
* `WeakBisim.comp`  — relational composition of weak bisims is a
  weak bisim. Uses `WeakBisim.weakStep_forward` /
  `WeakBisim.weakStep_backward` from `Bisimulation.lean`.

This is Milestone A of `FutureWork.md` §6.5: the bisimulation
scaffolding that any algebraic-law statement in `BehTerm` will be
quotiented against.

All proofs are axiom-free; verified via `#print axioms` after
`lake build`.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior
import AutonomyProgramming.Bisimulation

namespace AutonomyProgramming

open PointedLTS

/-- The identity weak bisim: every LTS is weakly bisimilar to itself
    via the equality relation on its states. -/
theorem WeakBisim.refl {A : Type} (lts : PointedLTS A) :
    WeakBisim lts lts (fun s t => s = t) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro s t s' ℓ hEq hStep
    cases hEq
    exact ⟨s', rfl, WeakStep.of_step hStep⟩
  · intro s t t' ℓ hEq hStep
    cases hEq
    exact ⟨t', rfl, WeakStep.of_step hStep⟩

/-- Symmetry of weak bisim: swapping the two LTSs and reversing the
    relation gives a weak bisim in the other direction. -/
theorem WeakBisim.symm {A : Type} {l₁ l₂ : PointedLTS A}
    {R : l₁.State → l₂.State → Prop}
    (h : WeakBisim l₁ l₂ R) :
    WeakBisim l₂ l₁ (fun t s => R s t) := by
  refine ⟨h.init, ?_, ?_⟩
  · intro s t s' ℓ hR hStep
    -- hR : R t s ; hStep : l₂.step s ℓ s'.
    exact h.backward hR hStep
  · intro s t t' ℓ hR hStep
    -- hR : R s t ; hStep : l₁.step t ℓ t'.
    exact h.forward hR hStep

/-- Composition of weak bisims. If `R` is a weak bisim between
    `l₁` and `l₂` and `S` is a weak bisim between `l₂` and `l₃`,
    then their relational composition is a weak bisim between
    `l₁` and `l₃`. -/
theorem WeakBisim.comp {A : Type} {l₁ l₂ l₃ : PointedLTS A}
    {R : l₁.State → l₂.State → Prop}
    {S : l₂.State → l₃.State → Prop}
    (hR : WeakBisim l₁ l₂ R) (hS : WeakBisim l₂ l₃ S) :
    WeakBisim l₁ l₃ (fun s u => ∃ t, R s t ∧ S t u) := by
  refine ⟨⟨l₂.init, hR.init, hS.init⟩, ?_, ?_⟩
  · intro s u s' ℓ hRS hStep
    obtain ⟨t, hRst, hStu⟩ := hRS
    obtain ⟨t', hR', hWStep₂⟩ := hR.forward hRst hStep
    obtain ⟨u', hWStep₃, hS'⟩ := hS.weakStep_forward hWStep₂ hStu
    exact ⟨u', ⟨t', hR', hS'⟩, hWStep₃⟩
  · intro s u u' ℓ hRS hStep
    obtain ⟨t, hRst, hStu⟩ := hRS
    obtain ⟨t', hS', hWStep₂⟩ := hS.backward hStu hStep
    obtain ⟨s', hWStep₁, hR'⟩ := hR.weakStep_backward hWStep₂ hRst
    exact ⟨s', ⟨t', hR', hS'⟩, hWStep₁⟩

/-- Behavior-level weak bisimulation. Two behaviours are equivalent
    if, in every environment, the pointed LTSs they denote are
    weakly bisimilar (with the bisim relation allowed to depend on
    the environment). -/
def Bisim {Env A : Type} (b₁ b₂ : Behavior Env A) : Prop :=
  ∀ e : Env, ∃ R : (b₁ e).State → (b₂ e).State → Prop,
    WeakBisim (b₁ e) (b₂ e) R

namespace Bisim

/-- Reflexivity: every behaviour is bisimilar to itself. -/
theorem refl {Env A : Type} (b : Behavior Env A) : Bisim b b := by
  intro e
  exact ⟨_, WeakBisim.refl (b e)⟩

/-- Symmetry: bisimilarity is symmetric. -/
theorem symm {Env A : Type} {b₁ b₂ : Behavior Env A}
    (h : Bisim b₁ b₂) : Bisim b₂ b₁ := by
  intro e
  obtain ⟨R, hR⟩ := h e
  exact ⟨_, hR.symm⟩

/-- Transitivity: bisimilarity is transitive. -/
theorem trans {Env A : Type} {b₁ b₂ b₃ : Behavior Env A}
    (h₁₂ : Bisim b₁ b₂) (h₂₃ : Bisim b₂ b₃) : Bisim b₁ b₃ := by
  intro e
  obtain ⟨R, hR⟩ := h₁₂ e
  obtain ⟨S, hS⟩ := h₂₃ e
  exact ⟨_, hR.comp hS⟩

end Bisim

end AutonomyProgramming
