/-
Bisim-invariance / distinguishing framework for §6.7's
independence theorems.

Each `Indep_C` independence theorem follows the same shape: pick a
predicate `P_C : PointedLTS A → Prop`, show that some witness
`W_C : Comb` satisfies `P_C` after denotation, and that any C-free
term does not. The conclusion `¬ Bisim (denot W_C) (denot t)` then
follows from bisim-invariance of `P_C`.

This file packages the framework piece. The per-`P_C` invariance
proof remains an obligation of each independence theorem, but the
glue from "P holds on one side, fails on the other, P is bisim-
invariant" to "the two behaviours are not Bisim-related" is shared.

Two routes for proving `P_C` is bisim-invariant:

* **Generic.** State `BisimInvariant P` directly and prove it by
  hand. Required for predicates that mix LTS structure with
  meta-level information (e.g.\ a property of the *type* of the
  LTS's label alphabet, like `timeout`'s `Option`-typed completion).

* **Modal-logic-derived.** State `P_C` as a μ-calculus formula and
  inherit invariance from `MuCalculus.satFormula_bisim`. Helper
  `BisimInvariant.of_muFormula` packages the conversion. Required
  for branching/reachability properties expressible in the
  weak-modal fragment (most `P_C` candidates).

All proofs in this file are axiom-free.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior
import AutonomyProgramming.Bisimulation
import AutonomyProgramming.Equivalence.BehaviorBisim
import AutonomyProgramming.Equivalence.MuCalculus.Semantics
import AutonomyProgramming.Equivalence.MuCalculus.BisimInvariance

namespace AutonomyProgramming
namespace Equivalence

/-- A predicate `P` on pointed LTSs is **bisim-invariant** if it
    transports across weak bisimulations: any two LTSs related by
    a weak bisim satisfy `P` equivalently. -/
def BisimInvariant {A : Type} (P : PointedLTS A → Prop) : Prop :=
  ∀ {l₁ l₂ : PointedLTS A} {R : l₁.State → l₂.State → Prop},
    WeakBisim l₁ l₂ R → (P l₁ ↔ P l₂)

namespace BisimInvariant

/-- The trivially-true predicate is bisim-invariant. -/
theorem true_inv {A : Type} : BisimInvariant (fun _ : PointedLTS A => True) := by
  intro _ _ _ _; exact ⟨fun _ => trivial, fun _ => trivial⟩

/-- The trivially-false predicate is bisim-invariant. -/
theorem false_inv {A : Type} : BisimInvariant (fun _ : PointedLTS A => False) := by
  intro _ _ _ _; exact ⟨fun h => h.elim, fun h => h.elim⟩

/-- Conjunction of bisim-invariant predicates is bisim-invariant. -/
theorem and_inv {A : Type} {P Q : PointedLTS A → Prop}
    (hP : BisimInvariant P) (hQ : BisimInvariant Q) :
    BisimInvariant (fun lts => P lts ∧ Q lts) := by
  intro l₁ l₂ R hR
  refine ⟨?_, ?_⟩
  · intro ⟨h1, h2⟩
    exact ⟨(hP hR).mp h1, (hQ hR).mp h2⟩
  · intro ⟨h1, h2⟩
    exact ⟨(hP hR).mpr h1, (hQ hR).mpr h2⟩

/-- Disjunction of bisim-invariant predicates is bisim-invariant. -/
theorem or_inv {A : Type} {P Q : PointedLTS A → Prop}
    (hP : BisimInvariant P) (hQ : BisimInvariant Q) :
    BisimInvariant (fun lts => P lts ∨ Q lts) := by
  intro l₁ l₂ R hR
  refine ⟨?_, ?_⟩
  · intro h
    cases h with
    | inl h => exact Or.inl ((hP hR).mp h)
    | inr h => exact Or.inr ((hQ hR).mp h)
  · intro h
    cases h with
    | inl h => exact Or.inl ((hP hR).mpr h)
    | inr h => exact Or.inr ((hQ hR).mpr h)

/-- Negation of a bisim-invariant predicate is bisim-invariant. -/
theorem not_inv {A : Type} {P : PointedLTS A → Prop}
    (hP : BisimInvariant P) :
    BisimInvariant (fun lts => ¬ P lts) := by
  intro l₁ l₂ R hR
  refine ⟨?_, ?_⟩
  · intro h₁ h₂; exact h₁ ((hP hR).mpr h₂)
  · intro h₂ h₁; exact h₂ ((hP hR).mp h₁)

/-- A μ-calculus formula induces a bisim-invariant predicate via
    `satFormula`. This is the most common way to construct a `P_C`
    that is automatically bisim-invariant. -/
theorem of_muFormula {A : Type} (φ : MuCalculus.MuFormula A) :
    BisimInvariant (fun lts => MuCalculus.PointedLTS.satFormula lts φ) := by
  intro _ _ _ hR
  exact MuCalculus.satFormula_bisim hR φ

end BisimInvariant

/-- **Distinguishing lemma.** If a predicate `P` is bisim-invariant,
    holds on `b₁` at environment `e`, and does not hold on `b₂` at
    `e`, then `b₁` and `b₂` are not `Bisim`-equivalent.

    This is the closing step of every independence theorem in §6.7.
    The witness exhibition (`P (b₁ e)`) and the closure direction
    (`¬ P (b₂ e)`) are the per-combinator obligations; this lemma
    glues them once for all. -/
theorem nonBisim_of_distinguishing {Env A : Type}
    {P : PointedLTS A → Prop} (hInv : BisimInvariant P)
    {b₁ b₂ : Behavior Env A} (e : Env)
    (hP₁ : P (b₁ e)) (hNotP₂ : ¬ P (b₂ e)) :
    ¬ Bisim b₁ b₂ := by
  intro hBisim
  obtain ⟨R, hR⟩ := hBisim e
  exact hNotP₂ ((hInv hR).mp hP₁)

/-- Symmetric form: `P` holds on `b₂`, fails on `b₁`. Same conclusion. -/
theorem nonBisim_of_distinguishing' {Env A : Type}
    {P : PointedLTS A → Prop} (hInv : BisimInvariant P)
    {b₁ b₂ : Behavior Env A} (e : Env)
    (hNotP₁ : ¬ P (b₁ e)) (hP₂ : P (b₂ e)) :
    ¬ Bisim b₁ b₂ := by
  intro hBisim
  obtain ⟨R, hR⟩ := hBisim e
  exact hNotP₁ ((hInv hR).mpr hP₂)

/-- **Quantifier-free distinguishing lemma.** Same as
    `nonBisim_of_distinguishing` but without packaging the
    invariance witness through `BisimInvariant`. Useful when
    invariance is proved inline. -/
theorem nonBisim_of_separation {Env A : Type}
    {P : PointedLTS A → Prop}
    {b₁ b₂ : Behavior Env A} (e : Env)
    (hInv : ∀ {R : (b₁ e).State → (b₂ e).State → Prop},
            WeakBisim (b₁ e) (b₂ e) R → P (b₁ e) → P (b₂ e))
    (hP₁ : P (b₁ e)) (hNotP₂ : ¬ P (b₂ e)) :
    ¬ Bisim b₁ b₂ := by
  intro hBisim
  obtain ⟨R, hR⟩ := hBisim e
  exact hNotP₂ (hInv hR hP₁)

end Equivalence
end AutonomyProgramming
