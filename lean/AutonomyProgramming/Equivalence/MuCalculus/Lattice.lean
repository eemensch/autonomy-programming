/-
Knaster-Tarski fixed points for predicate-valued endomaps, used by
the modal μ-calculus semantics in
`AutonomyProgramming/Equivalence/MuCalculus/Semantics.lean`.

The development is deliberately Mathlib-free.  Sets are represented
directly as predicates `α → Prop`; the standard `⊆` is encoded as
`subset P Q := ∀ a, P a → Q a`; intersections, unions, and Knaster
or Tarski fixed-point machinery are built from first principles.
This is a small piece of order theory implemented locally so the
framework retains its zero-external-dependency build.

Scope.  We only need:

* Monotonicity of `f : (α → Prop) → (α → Prop)` (subset-monotonicity).
* `lfp f` (least fixed point) and `gfp f` (greatest fixed point).
* Defining identities `f (lfp f) = lfp f` and `f (gfp f) = gfp f`
  for monotone `f`.
* The least and greatest properties.
* Park induction for `gfp` (the coinduction principle).
* Scott induction for `lfp`.

These suffice for the bisim-invariance proof of the μ-calculus
fragment used by `Indep_quorum` and the other seven independence
claims.  No ordinals or transfinite approximant chains: the
intersection-of-pre-fixpoints definition of `lfp` is direct.
-/

import AutonomyProgramming.Basic

namespace AutonomyProgramming
namespace Equivalence
namespace MuCalculus

/-- Subset relation on predicate-valued "sets".  `Subset P Q` holds
    when every `a` satisfying `P` also satisfies `Q`. -/
def Subset {α : Type} (P Q : α → Prop) : Prop :=
  ∀ a, P a → Q a

/-- A predicate-valued endomap is `Monotone` if it preserves the
    subset relation. -/
def Monotone {α : Type} (f : (α → Prop) → (α → Prop)) : Prop :=
  ∀ P Q : α → Prop, Subset P Q → Subset (f P) (f Q)

/-- **Least fixed point** of a predicate-valued endomap.  Defined
    as the intersection of all pre-fixpoints (predicates `P` with
    `f P` ⊆ `P`).  No monotonicity is required to *define* `lfp`;
    the fixed-point identity requires it. -/
def lfp {α : Type} (f : (α → Prop) → (α → Prop)) : α → Prop :=
  fun a => ∀ P : α → Prop, Subset (f P) P → P a

/-- **Greatest fixed point** of a predicate-valued endomap.  Defined
    as the union of all post-fixpoints (predicates `P` with
    `P` ⊆ `f P`). -/
def gfp {α : Type} (f : (α → Prop) → (α → Prop)) : α → Prop :=
  fun a => ∃ P : α → Prop, Subset P (f P) ∧ P a

/-- **Least-ness of `lfp`.**  Every pre-fixpoint contains `lfp f`. -/
theorem lfp_least {α : Type} (f : (α → Prop) → (α → Prop))
    (P : α → Prop) (h : Subset (f P) P) : Subset (lfp f) P := by
  intro a ha
  exact ha P h

/-- **Pre-fixpoint property:** `f (lfp f)` ⊆ `lfp f` for monotone `f`. -/
theorem lfp_pre_fixed {α : Type} (f : (α → Prop) → (α → Prop))
    (mono : Monotone f) : Subset (f (lfp f)) (lfp f) := by
  intro a ha P hP
  apply hP
  exact mono _ _ (lfp_least f P hP) _ ha

/-- **Post-fixpoint property:** `lfp f` ⊆ `f (lfp f)` for monotone `f`.
    Together with `lfp_pre_fixed`, gives the fixed-point identity. -/
theorem lfp_post_fixed {α : Type} (f : (α → Prop) → (α → Prop))
    (mono : Monotone f) : Subset (lfp f) (f (lfp f)) := by
  apply lfp_least
  exact mono _ _ (lfp_pre_fixed f mono)

/-- **Fixed-point identity for `lfp`** (as a Prop equivalence). -/
theorem lfp_fixed {α : Type} (f : (α → Prop) → (α → Prop))
    (mono : Monotone f) (a : α) : lfp f a ↔ f (lfp f) a :=
  ⟨fun h => lfp_post_fixed f mono _ h,
   fun h => lfp_pre_fixed f mono _ h⟩

/-- **Greatest-ness of `gfp`.**  This is **Park induction** (the
    coinduction principle for greatest fixed points): to show
    `P` ⊆ `gfp f`, it suffices to show `P` is a post-fixpoint of `f`. -/
theorem gfp_park {α : Type} (f : (α → Prop) → (α → Prop))
    (P : α → Prop) (h : Subset P (f P)) : Subset P (gfp f) := by
  intro a ha
  exact ⟨P, h, ha⟩

/-- **Post-fixpoint property:** `gfp f` ⊆ `f (gfp f)` for monotone `f`. -/
theorem gfp_post_fixed {α : Type} (f : (α → Prop) → (α → Prop))
    (mono : Monotone f) : Subset (gfp f) (f (gfp f)) := by
  intro a ha
  rcases ha with ⟨P, hP, haP⟩
  exact mono _ _ (fun x hxP => ⟨P, hP, hxP⟩) _ (hP _ haP)

/-- **Pre-fixpoint property:** `f (gfp f)` ⊆ `gfp f` for monotone `f`. -/
theorem gfp_pre_fixed {α : Type} (f : (α → Prop) → (α → Prop))
    (mono : Monotone f) : Subset (f (gfp f)) (gfp f) := by
  apply gfp_park
  exact mono _ _ (gfp_post_fixed f mono)

/-- **Fixed-point identity for `gfp`** (as a Prop equivalence). -/
theorem gfp_fixed {α : Type} (f : (α → Prop) → (α → Prop))
    (mono : Monotone f) (a : α) : gfp f a ↔ f (gfp f) a :=
  ⟨fun h => gfp_post_fixed f mono _ h,
   fun h => gfp_pre_fixed f mono _ h⟩

/-- **Scott induction for `lfp`.**  To prove a property `P` holds of
    every `a` in `lfp f`, it suffices to show that `P` is closed
    under `f` (when `f` maps `P`-satisfying inputs to `P`-satisfying
    outputs). -/
theorem lfp_induct {α : Type} (f : (α → Prop) → (α → Prop))
    (P : α → Prop)
    (h : Subset (f P) P) :
    Subset (lfp f) P := by
  intro a ha
  exact ha P h

end MuCalculus
end Equivalence
end AutonomyProgramming
