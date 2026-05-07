/-
Syntax of the modal μ-calculus over `PointedLTS A`, used by the
Path-B route to the eight independence theorems
(`thm:independence` in the paper, status documented in
`lean/CLAIMS.md` §1).

This file fixes the formula syntax only; the denotational semantics
lives in `AutonomyProgramming/Equivalence/MuCalculus/Semantics.lean`,
bisim-invariance in
`AutonomyProgramming/Equivalence/MuCalculus/BisimInvariance.lean`.

Variable handling.  Bound fixed-point variables are de Bruijn
indices (a `Nat`), where `MuFormula.var n` refers to the n-th
enclosing binder.  This avoids the substitution headache of named
variables and is robust under the kernel's universe restrictions.
The cost is a slightly verbose representation, but the framework
only needs a small fragment so the boilerplate is bounded.

Modalities.  We adopt the *weak* μ-calculus convention because the
target equivalence is weak bisimulation:

* `tauStar φ`        means "TauStar-reachable to a state satisfying φ",
                     i.e. ⟨τ⋆⟩φ.
* `tauStarBox φ`     means "every TauStar-reachable state satisfies φ",
                     i.e. [τ⋆]φ.
* `weakDiamond ℓ φ`  means "WeakStep ℓ-reachable to a state
                     satisfying φ", i.e. ⟨ℓ⟩_w φ in standard notation.
                     For ℓ = τ this collapses to τ-star reachability.
* `weakBox ℓ φ`      means "every WeakStep ℓ-successor satisfies φ".

Positive-occurrence restriction.  Standard μ-calculus requires
fixed-point variables to occur positively (under an even number of
negations) for monotonicity.  We avoid the issue by *not* including a
syntactic negation in the fragment; instead we have both `and`/`or`
and explicit dual modalities (`weakDiamond`/`weakBox`,
`tauStar`/`tauStarBox`).  Any formula in this fragment is
automatically positive in every variable, so `mu` and `nu` are
unconditionally well-formed.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior
import AutonomyProgramming.Bisimulation

namespace AutonomyProgramming
namespace Equivalence
namespace MuCalculus

/-- Modal μ-calculus formulas over the label set `Label A`.  Variables
    are de Bruijn indices; the fragment is positive (no syntactic
    negation), so monotonicity in fixed-point variables is automatic.

    Constructors:

    * `top` / `bot`         — the trivially-true and trivially-false
                              formulas.
    * `and` / `or`          — propositional combinators.
    * `tauStar φ`           — ⟨τ⋆⟩φ: some τ-reachable state satisfies φ.
    * `tauStarBox φ`        — [τ⋆]φ: every τ-reachable state satisfies φ.
    * `weakDiamond ℓ φ`     — ⟨ℓ⟩_w φ.
    * `weakBox ℓ φ`         — [ℓ]_w φ.
    * `var n`               — the n-th enclosing fixed-point variable.
    * `mu φ` / `nu φ`       — least / greatest fixed point: bind a
                              variable referenced in `φ` as
                              `var 0` (with outer variables shifted).

    The `Type 1` codomain is forced by `weakDiamond`/`weakBox` carrying
    a `Label A`, where `Label A : Type` once `A : Type`.  No HOAS;
    binders are de Bruijn so the type is in the small universe. -/
inductive MuFormula (A : Type) : Type where
  | top         : MuFormula A
  | bot         : MuFormula A
  | and_        : MuFormula A → MuFormula A → MuFormula A
  | or_         : MuFormula A → MuFormula A → MuFormula A
  | tauStar     : MuFormula A → MuFormula A
  | tauStarBox  : MuFormula A → MuFormula A
  | weakDiamond : Label A → MuFormula A → MuFormula A
  | weakBox     : Label A → MuFormula A → MuFormula A
  | var         : Nat → MuFormula A
  | mu          : MuFormula A → MuFormula A
  | nu          : MuFormula A → MuFormula A

end MuCalculus
end Equivalence
end AutonomyProgramming
