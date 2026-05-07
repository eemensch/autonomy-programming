/-
Denotational semantics of the modal μ-calculus over `PointedLTS A`.

`MuFormula.sat lts φ env s` says: state `s` of LTS `lts` satisfies
formula `φ` under the variable environment `env`.  The environment
`env` is a list of predicates over `lts.State`, with `env[0]` the
innermost free variable (de Bruijn 0).

Fixed-point cases use `lfp`/`gfp` from
`AutonomyProgramming/Equivalence/MuCalculus/Lattice.lean`.  The
monotonicity-in-environment lemma needed for `lfp_fixed` is proved
by structural induction on the formula
(`sat_monotone_in_var`, below).
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior
import AutonomyProgramming.Bisimulation
import AutonomyProgramming.Equivalence.MuCalculus.Syntax
import AutonomyProgramming.Equivalence.MuCalculus.Lattice

namespace AutonomyProgramming
namespace Equivalence
namespace MuCalculus

/-- Look up a de Bruijn index in an environment of predicates,
    returning the trivially-false predicate for out-of-bounds
    indices (a free variable with no binder). -/
def lookup {S : Type} (env : List (S → Prop)) (n : Nat) : S → Prop :=
  match env, n with
  | [],         _      => fun _ => False
  | P :: _,     0      => P
  | _ :: env',  n + 1  => lookup env' n

namespace MuFormula

/-- Satisfaction of a μ-calculus formula at a state.

    Recursion is structural on the formula; the environment grows
    on entering binders (`mu`, `nu`).  Modal cases use `TauStar`
    and `WeakStep` from `AutonomyProgramming.Bisimulation`. -/
def sat {A : Type} (lts : PointedLTS A) :
    MuFormula A → List (lts.State → Prop) → lts.State → Prop
  | .top, _, _ => True
  | .bot, _, _ => False
  | .and_ φ ψ, env, s => sat lts φ env s ∧ sat lts ψ env s
  | .or_ φ ψ, env, s => sat lts φ env s ∨ sat lts ψ env s
  | .tauStar φ, env, s =>
      ∃ s', PointedLTS.TauStar lts s s' ∧ sat lts φ env s'
  | .tauStarBox φ, env, s =>
      ∀ s', PointedLTS.TauStar lts s s' → sat lts φ env s'
  | .weakDiamond ℓ φ, env, s =>
      ∃ s', PointedLTS.WeakStep lts s ℓ s' ∧ sat lts φ env s'
  | .weakBox ℓ φ, env, s =>
      ∀ s', PointedLTS.WeakStep lts s ℓ s' → sat lts φ env s'
  | .var n, env, s => lookup env n s
  | .mu φ, env, s =>
      lfp (fun X => fun t => sat lts φ (X :: env) t) s
  | .nu φ, env, s =>
      gfp (fun X => fun t => sat lts φ (X :: env) t) s

end MuFormula

namespace MuFormula
open MuFormula

/-- An environment-extension where variable 0 is replaced by `X`
    is the same as `lookup (X :: env)`.  Helper used by the
    monotonicity lemma. -/
@[simp] theorem lookup_zero {S : Type} (P : S → Prop)
    (env : List (S → Prop)) :
    lookup (P :: env) 0 = P := rfl

/-- Lookup at index `n+1` in `(P :: env)` is the same as lookup at
    index `n` in `env`. -/
@[simp] theorem lookup_succ {S : Type} (P : S → Prop)
    (env : List (S → Prop)) (n : Nat) :
    lookup (P :: env) (n + 1) = lookup env n := rfl

/-- **Monotonicity in the environment.**  Replacing one variable
    binding `env[n]` by a larger predicate (in the `Subset` order)
    only enlarges the satisfaction set.

    This is the key technical lemma backing well-definedness of the
    `mu` and `nu` semantic clauses.  Proved by structural induction
    on the formula. -/
theorem sat_monotone_in_var {A : Type} (lts : PointedLTS A)
    (φ : MuFormula A) :
    ∀ (env₁ env₂ : List (lts.State → Prop)),
      (∀ n, Subset (lookup env₁ n) (lookup env₂ n)) →
      ∀ s, sat lts φ env₁ s → sat lts φ env₂ s := by
  induction φ with
  | top =>
      intro env₁ env₂ _ s h; exact h
  | bot =>
      intro _ _ _ _ h; exact h
  | and_ φ ψ ihφ ihψ =>
      intro env₁ env₂ hsub s ⟨h1, h2⟩
      exact ⟨ihφ _ _ hsub _ h1, ihψ _ _ hsub _ h2⟩
  | or_ φ ψ ihφ ihψ =>
      intro env₁ env₂ hsub s h
      cases h with
      | inl h => exact Or.inl (ihφ _ _ hsub _ h)
      | inr h => exact Or.inr (ihψ _ _ hsub _ h)
  | tauStar φ ih =>
      intro env₁ env₂ hsub s ⟨s', hT, h⟩
      exact ⟨s', hT, ih _ _ hsub _ h⟩
  | tauStarBox φ ih =>
      intro env₁ env₂ hsub s h s' hT
      exact ih _ _ hsub _ (h s' hT)
  | weakDiamond ℓ φ ih =>
      intro env₁ env₂ hsub s ⟨s', hW, h⟩
      exact ⟨s', hW, ih _ _ hsub _ h⟩
  | weakBox ℓ φ ih =>
      intro env₁ env₂ hsub s h s' hW
      exact ih _ _ hsub _ (h s' hW)
  | var n =>
      intro env₁ env₂ hsub s h
      exact hsub n s h
  | mu φ ih =>
      intro env₁ env₂ hsub s h
      -- h : lfp (fun X => sat lts φ (X :: env₁)) s
      -- want: lfp (fun X => sat lts φ (X :: env₂)) s
      intro P hP
      apply h
      intro t ht
      apply hP
      apply ih (P :: env₁) (P :: env₂)
      · intro k
        cases k with
        | zero => intro _ hk; exact hk
        | succ k' => exact hsub k'
      · exact ht
  | nu φ ih =>
      intro env₁ env₂ hsub s h
      -- h : gfp (fun X => sat lts φ (X :: env₁)) s
      -- want: gfp (fun X => sat lts φ (X :: env₂)) s
      rcases h with ⟨P, hPpost, hPs⟩
      refine ⟨P, ?_, hPs⟩
      intro x hxP
      apply ih (P :: env₁) (P :: env₂)
      · intro k
        cases k with
        | zero => intro _ hk; exact hk
        | succ k' => exact hsub k'
      · exact hPpost x hxP

/-- **Monotonicity of the fixed-point body in the bound variable.**
    The function `X ↦ (s ↦ sat lts φ (X :: env) s)` is `Monotone`
    in the sense of `Lattice.Monotone`.  Direct corollary of
    `sat_monotone_in_var`. -/
theorem sat_body_monotone {A : Type} (lts : PointedLTS A)
    (φ : MuFormula A) (env : List (lts.State → Prop)) :
    Monotone (fun X => fun t => sat lts φ (X :: env) t) := by
  intro P Q hPQ s hP
  apply sat_monotone_in_var lts φ (P :: env) (Q :: env)
  · intro k
    cases k with
    | zero => exact hPQ
    | succ k' => intro _ h; exact h
  · exact hP

/-- **Fixed-point unfolding for `mu`** at the level of `sat`. -/
theorem sat_mu_unfold {A : Type} (lts : PointedLTS A)
    (φ : MuFormula A) (env : List (lts.State → Prop)) (s : lts.State) :
    sat lts (.mu φ) env s ↔
      sat lts φ (sat lts (.mu φ) env :: env) s := by
  have mono := sat_body_monotone lts φ env
  show lfp (fun X t => sat lts φ (X :: env) t) s ↔
       sat lts φ (lfp (fun X t => sat lts φ (X :: env) t) :: env) s
  exact lfp_fixed _ mono s

/-- **Fixed-point unfolding for `nu`** at the level of `sat`. -/
theorem sat_nu_unfold {A : Type} (lts : PointedLTS A)
    (φ : MuFormula A) (env : List (lts.State → Prop)) (s : lts.State) :
    sat lts (.nu φ) env s ↔
      sat lts φ (sat lts (.nu φ) env :: env) s := by
  have mono := sat_body_monotone lts φ env
  show gfp (fun X t => sat lts φ (X :: env) t) s ↔
       sat lts φ (gfp (fun X t => sat lts φ (X :: env) t) :: env) s
  exact gfp_fixed _ mono s

end MuFormula

/-- **A pointed LTS satisfies a closed formula** when the formula's
    initial state holds the formula under the empty environment. -/
def PointedLTS.satFormula {A : Type} (lts : PointedLTS A)
    (φ : MuFormula A) : Prop :=
  MuFormula.sat lts φ [] lts.init

end MuCalculus
end Equivalence
end AutonomyProgramming
