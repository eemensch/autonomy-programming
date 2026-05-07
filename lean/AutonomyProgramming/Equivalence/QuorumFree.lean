/-
The `quorumFree` predicate on `Comb` and `CombList` (Layer 5
infrastructure for `Indep_quorum`).

`quorumFree e` says: the syntactic combinator term `e` does not use
the `quorumC` constructor, anywhere.  The closure direction of
`Indep_quorum` is then "for every `quorumFree e`, the denoted LTS
does not have the τ-diamond shape captured by `P_quorum`."  See
`Equivalence/IndepQuorum.lean` for the closure theorem itself.

The predicate is mutually recursive with a list version
`quorumFreeList` because `Comb` and `CombList` are mutually defined.
For the higher-order constructors (`bindC`, `monitorIterateC`,
`bracketC`), the predicate quantifies over all sub-terms reachable
through the function arguments — for any input value, the resulting
sub-term must be quorum-free.
-/

import AutonomyProgramming.Equivalence.Syntax

namespace AutonomyProgramming
namespace Equivalence

mutual

/-- Syntactic predicate: `e` does not use `quorumC` anywhere.
    The base case is `atom`, which is trivially quorum-free; the
    inductive cases recurse into all sub-terms (including those
    reachable through HOAS function arguments). -/
def quorumFree {Env : Type} : {A : Type} → Comb Env A → Prop
  | _, .atom _ => True
  | _, .bindC b f =>
      quorumFree b ∧ ∀ a, quorumFree (f a)
  | _, .fallbackC p q =>
      quorumFree p ∧ quorumFree q
  | _, .quorumC _ _ _ => False
  | _, .rSelectC test left right =>
      quorumFree test ∧ quorumFree left ∧ quorumFree right
  | _, .monitorIterateC test recovery _ step =>
      quorumFree test ∧ quorumFree recovery ∧ ∀ s, quorumFree (step s)
  | _, .timeoutC bhvr =>
      quorumFree bhvr
  | _, .bracketC acquire release use =>
      quorumFree acquire ∧ (∀ r, quorumFree (release r))
        ∧ (∀ r, quorumFree (use r))
  | _, .onCancelC bhvr cleanup =>
      quorumFree bhvr ∧ quorumFree cleanup

/-- The list-level quorum-free predicate.  Note: this predicate is
    only ever invoked on `CombList` arguments of `quorumC`, which
    automatically makes the term not quorum-free; provided here for
    bookkeeping completeness so the mutual recursion type-checks. -/
def quorumFreeList {Env : Type} : {A : Type} → CombList Env A → Prop
  | _, .nil => True
  | _, .cons c rest => quorumFree c ∧ quorumFreeList rest

end

end Equivalence
end AutonomyProgramming
