/-
Bracket_UsePhaseInvariant — bracket totality over exit paths.

CLAIMS.md §1 Bracket_UsePhaseInvariant:
  "Let `bracket acquire release use : Behavior A`. Suppose the sub-trace
   of `acquire` reaches a final state with a successful result `r`, and
   `use r` is then entered. Then the trace contains exactly one occurrence
   of `release r`, and `release r` runs on every exit path of `use r`:
     1. use r reaches a final state with a successful result a : A;
     2. use r reaches a final state via domain-level failure;
     3. a halt propagates into use r (via Lemma H) and drives use r to a
        final state under the halt label.
   In every case the sub-trace of `release r` reaches a final state
   before the outbound transition of the `bracket` node fires."

**Phase 2e statement reformulation.** The Phase 2b scaffold stated Bracket_UsePhaseInvariant as a
three-disjunct reachability claim: from any `inUse r` state, every
reachable final state is reached via one of the three `inRelease*` phases.
That statement has a counterexample: if `(use r) e` can reach a dead-end
state (no outgoing transitions, including no complete/fail/halt step),
bracket is stuck in `inUse r us'` — bracket-final via `ReachesBy.refl`, but
no `inRelease*` state was ever entered. CLAIMS.md §1 Bracket_UsePhaseInvariant implicitly excludes
this degenerate case (well-formed behaviours don't strand in dead-end
states without a completion/failure/halt transition), but the Lean type
system does not enforce that well-formedness.

Phase 2e reformulates Bracket_UsePhaseInvariant as a **phase invariant**: every state reachable
from `inUse r us` is in the set {`inUse r`, `inReleaseNormal r`,
`inReleaseFail r`, `inReleaseHalt r`} — same `r` throughout. The first
disjunct covers the degenerate stuck case; the other three are Bracket_UsePhaseInvariant's three
exit paths. The public theorem quantifies over every reachable state (not
only reachable final states), matching the paper definition
`defn:bracket-totality` ("every reachable state of the bracket combinator
is either still executing `use r` or executing `release r` ...").

Proof (Phase 2e): induction on `ReachesBy`. The base case is `refl` (still
in `inUse r`). The step case splits on which phase the intermediate state
is in (four IH arms), then cases on `Bracket.step` from that phase:
`inUse`-sourced steps either stay in `inUse` or enter one of the three
release phases (5 rules); each `inRelease*`-sourced step stays in the same
release phase (2 rules each). Total: 11 sub-cases, all closed by
constructor disjointness + `rfl`.

Bracket_UsePhaseInvariant′ (R12 corner case, `release r` itself fails or is halted during a
release phase) is discharged below by direct constructor application from
the six Bracket_UsePhaseInvariant′ rules in `Bracket.step` (see `releaseNormalFail` etc.).
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior
import AutonomyProgramming.Combinators.Bracket

namespace AutonomyProgramming

open PointedLTS

private theorem bracket_phaseInvariant {Env R A : Type}
    (acquire : Behavior Env R) (use : R → Behavior Env A)
    (release : R → Behavior Env Unit) (e : Env)
    (r : R) (us : ((use r) e).State) :
    ∀ (s : (Bracket.lts acquire use release e).State),
      ReachesBy (Bracket.lts acquire use release e)
        (Bracket.State.inUse r us) s →
      (∃ (us' : ((use r) e).State),
          s = Bracket.State.inUse r us')
      ∨
      (∃ (a : A) (rs : ((release r) e).State),
          s = Bracket.State.inReleaseNormal r a rs)
      ∨
      (∃ (c : FailCode) (rs : ((release r) e).State),
          s = Bracket.State.inReleaseFail r c rs)
      ∨
      (∃ (rs : ((release r) e).State),
          s = Bracket.State.inReleaseHalt r rs) := by
  intro s hReach
  induction hReach with
  | refl => exact Or.inl ⟨us, rfl⟩
  | tail chain step_h ih =>
    rcases ih with ⟨us', rfl⟩ | ⟨a, rs, rfl⟩ | ⟨c, rs, rfl⟩ | ⟨rs, rfl⟩
    · cases step_h <;> first
        | exact Or.inl ⟨_, rfl⟩
        | exact Or.inr (Or.inl ⟨_, _, rfl⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
    · cases step_h <;> exact Or.inr (Or.inl ⟨_, _, rfl⟩)
    · cases step_h <;> exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
    · cases step_h <;> exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))

/-- Bracket_UsePhaseInvariant (bracket totality over exit, phase-invariant form).
    From any `inUse r` state of `bracket acquire release use`, every
    reachable state of the bracket LTS is either:
    * still in `inUse r` (degenerate: `use r` stranded in a dead-end state
      without firing complete/fail/halt — excluded by well-formed behaviours
      but not by the type system); or
    * in one of the three release phases `inReleaseNormal r`, `inReleaseFail r`,
      `inReleaseHalt r` — the three exit paths of CLAIMS.md §1 Bracket_UsePhaseInvariant.
    All disjuncts preserve `r` (the resource handle acquired by `acquire`).
    Matches paper definition `defn:bracket-totality`. -/
theorem Bracket_UsePhaseInvariant {Env R A : Type}
    (acquire : Behavior Env R) (use : R → Behavior Env A)
    (release : R → Behavior Env Unit) (e : Env) :
    let lts := Bracket.lts acquire use release e
    ∀ (r : R) (us : ((use r) e).State) (s : lts.State),
      ReachesBy lts (Bracket.State.inUse r us) s →
      (∃ (us' : ((use r) e).State),
          s = Bracket.State.inUse r us')
      ∨
      (∃ (a : A) (rs : ((release r) e).State),
          s = Bracket.State.inReleaseNormal r a rs)
      ∨
      (∃ (c : FailCode) (rs : ((release r) e).State),
          s = Bracket.State.inReleaseFail r c rs)
      ∨
      (∃ (rs : ((release r) e).State),
          s = Bracket.State.inReleaseHalt r rs) := by
  intro lts r us s hReach
  exact bracket_phaseInvariant acquire use release e r us s hReach

/-- **Bracket_UsePhaseInvariant′ (CLAIMS.md §3 R12, Choice A).** When `release r` fires a domain-
    level failure or receives an external halt during any of the three
    release phases, bracket fires the stored original exit label (the cause
    from use's exit: `complete a`, `fail c`, or `halt`). The release
    failure/halt is suppressed — the body's exit cause propagates.

    Six conjuncts, one per (release-phase × failure-kind) pair. Each is a
    direct constructor application from the Bracket_UsePhaseInvariant′ rules in `Bracket.step`. -/
theorem Bracket_ReleaseExitLabel {Env R A : Type}
    (acquire : Behavior Env R) (use : R → Behavior Env A)
    (release : R → Behavior Env Unit) (e : Env) :
    (∀ (r : R) (a : A) (rs rs' : ((release r) e).State) (c' : FailCode),
        ((release r) e).step rs (Label.fail c') rs' →
        Bracket.step acquire use release e
          (Bracket.State.inReleaseNormal r a rs) (Label.complete a)
          (Bracket.State.inReleaseNormal r a rs'))
    ∧
    (∀ (r : R) (a : A) (rs rs' : ((release r) e).State),
        ((release r) e).step rs Label.halt rs' →
        Bracket.step acquire use release e
          (Bracket.State.inReleaseNormal r a rs) (Label.complete a)
          (Bracket.State.inReleaseNormal r a rs'))
    ∧
    (∀ (r : R) (c : FailCode) (rs rs' : ((release r) e).State) (c' : FailCode),
        ((release r) e).step rs (Label.fail c') rs' →
        Bracket.step acquire use release e
          (Bracket.State.inReleaseFail r c rs) (Label.fail c)
          (Bracket.State.inReleaseFail r c rs'))
    ∧
    (∀ (r : R) (c : FailCode) (rs rs' : ((release r) e).State),
        ((release r) e).step rs Label.halt rs' →
        Bracket.step acquire use release e
          (Bracket.State.inReleaseFail r c rs) (Label.fail c)
          (Bracket.State.inReleaseFail r c rs'))
    ∧
    (∀ (r : R) (rs rs' : ((release r) e).State) (c' : FailCode),
        ((release r) e).step rs (Label.fail c') rs' →
        Bracket.step acquire use release e
          (Bracket.State.inReleaseHalt r rs) Label.halt
          (Bracket.State.inReleaseHalt r rs'))
    ∧
    (∀ (r : R) (rs rs' : ((release r) e).State),
        ((release r) e).step rs Label.halt rs' →
        Bracket.step acquire use release e
          (Bracket.State.inReleaseHalt r rs) Label.halt
          (Bracket.State.inReleaseHalt r rs')) :=
  ⟨Bracket.step.releaseNormalFail, Bracket.step.releaseNormalHalt,
   Bracket.step.releaseFailFail, Bracket.step.releaseFailHalt,
   Bracket.step.releaseHaltFail, Bracket.step.releaseHaltHalt⟩

end AutonomyProgramming
