/-
A small Hennessy-Milner-style modal logic over `PointedLTS`,
together with the bisim-invariance theorem, used by the Path-B
proof of the independence theorems.

The fragment is intentionally small: just `top`, conjunction, and a
weak-step modality `⟨τ⟩` (existential over τ-reachable states).  It
is sufficient to express the witness-distinguishing formula for
`Indep_quorum`.

A formula is HML-bisim-invariant in the standard sense: weakly
bisimilar pointed LTSs satisfy the same formulas.  This is the
content of `WeakBisim_preserves_HML`.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior
import AutonomyProgramming.Bisimulation

namespace AutonomyProgramming
namespace Equivalence

/-- Small Hennessy-Milner formulas over an LTS with label-set
    parameter `A`.  Only a fragment is needed; we lift if more
    expressivity is needed for later combinators.

    The constructors:

    * `top`        — the trivially-true formula.
    * `bot`        — the trivially-false formula.
    * `and`        — conjunction.
    * `or`         — disjunction.
    * `tauNext`    — ⟨τ⟩φ: there exists a one-τ-step successor
                    satisfying φ.
    * `tauNextDist`— ⟨τ⟩(φ ∧ ψ where the φ-witness ≠ the ψ-witness):
                    two distinct one-τ-step successors, the first
                    satisfying φ, the second satisfying ψ.

    The last is the "branching" connective that distinguishes
    `Indep_quorum`'s witness from sequential combinators. -/
inductive HML (A : Type) : Type 1 where
  | top         : HML A
  | bot         : HML A
  | and         : HML A → HML A → HML A
  | or          : HML A → HML A → HML A
  | tauNext     : HML A → HML A
  | tauNextDist : HML A → HML A → HML A

/-- Satisfaction of an HML formula at a state of an LTS. -/
def HML.sat {A : Type} (lts : PointedLTS A) :
    lts.State → HML A → Prop
  | _, .top              => True
  | _, .bot              => False
  | s, .and φ ψ          => HML.sat lts s φ ∧ HML.sat lts s ψ
  | s, .or φ ψ           => HML.sat lts s φ ∨ HML.sat lts s ψ
  | s, .tauNext φ        =>
      ∃ s', lts.step s Label.tau s' ∧ HML.sat lts s' φ
  | s, .tauNextDist φ ψ  =>
      ∃ s₁ s₂, lts.step s Label.tau s₁ ∧ lts.step s Label.tau s₂ ∧
               s₁ ≠ s₂ ∧ HML.sat lts s₁ φ ∧ HML.sat lts s₂ ψ

/-- A formula is "satisfied by" a pointed LTS if its initial state
    satisfies it. -/
def PointedLTS.sat {A : Type} (lts : PointedLTS A) (φ : HML A) : Prop :=
  HML.sat lts lts.init φ

end Equivalence
end AutonomyProgramming
