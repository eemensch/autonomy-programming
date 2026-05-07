/-
Distinguishing LTS-structural invariants for the eight primitives
(Layer 3 of W7; see `lean/CLAIMS.md` §1 "Independence block").

Each `P_c : PointedLTS A → Prop` is a reachable-state-shape predicate
satisfied by some instance of the primitive `c` but provably failing
for every LTS built from the seven non-`c` primitives over
deterministic `action`-shape atoms.  The "satisfied by some
instance" direction is Layer 4 (witness exhibition); the "provably
failing for every closure-LTS" direction is Layer 5; the
combination is Layer 6, the `Indep_*` independence theorems.

This file collects the eight invariants in one place so the witness
files (Layer 4) and closure files (Layer 5) can refer to them by
name.  Each invariant is documented with its rationale and the
intended witness shape.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior
import AutonomyProgramming.Bisimulation

namespace AutonomyProgramming
namespace Equivalence

/-- "Reachable from init by τ-steps." -/
abbrev TauReachable {A : Type} (lts : PointedLTS A)
    (s : lts.State) : Prop :=
  PointedLTS.TauStar lts lts.init s

/-- **`P_quorum`: the τ-diamond.**
    An LTS satisfies `P_quorum` if some τ-reachable state has two
    distinct one-τ-step successors that re-converge under one more
    τ-step.

    Satisfied by `quorum 1 1 [b₁, b₂]` when both children can
    independently take a τ-step at the active phase: child 0's
    τ-step and child 1's τ-step commute, giving the diamond.  The
    canonical witness uses
    `bindC (atom action_succ) (fun _ => atom action_succ)`
    as each child, since `bind`'s handoff rule produces an internal
    τ-step at the bind level that the parent `quorum`'s `childTau`
    rule lifts.

    Not satisfied by any closure-LTS over the seven non-quorum
    primitives composed with deterministic `action` atoms (Layer 5
    closure lemma): such LTSs have linear τ-structure — at every
    reachable state, at most one τ-successor exists, so no
    τ-branching and a fortiori no diamond. -/
def P_quorum {A : Type} (lts : PointedLTS A) : Prop :=
  ∃ s : lts.State, TauReachable lts s ∧
  ∃ s₁ s₂ s' : lts.State,
    lts.step s Label.tau s₁ ∧
    lts.step s Label.tau s₂ ∧
    s₁ ≠ s₂ ∧
    lts.step s₁ Label.tau s' ∧
    lts.step s₂ Label.tau s'

end Equivalence
end AutonomyProgramming
