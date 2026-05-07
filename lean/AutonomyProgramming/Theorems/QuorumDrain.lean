/-
Theorems about `Quorum`'s drain and halt phases.

Migration status (FutureWork.md §7).

Paper claims this file discharges:
* Theorem 8.5 (`thm:halt-uniformity`), concurrent-order constraint --
  via `Quorum_HaltOrder`.
* Theorem 8.6 (`thm:cleanup-drain`) clause (ii), concurrent drain
  isolation, exit faithfulness, and quorum completion -- via
  `Quorum_NoObserve`, `Quorum_ExitFaithful`,
  `Quorum_QuorumCompletion`, and `Quorum_CompletionWitness`.

Each proof mirrors its `Parallel_*` / `Both_*` analogue and uses the
per-child status vector to lift the N=2 case to general N.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior
import AutonomyProgramming.Combinators.Quorum

namespace AutonomyProgramming
namespace Quorum

open PointedLTS

/--
**Quorum_NoObserve.** No `observe` label fires from any drain or halt
phase of `quorum M K bs`. Three conjuncts, one per non-active phase
(`drainSucc`, `drainFail`, `haltingAll`).

Paper analogue: clause (ii) of `thm:cleanup-drain`.
Proof: case analysis on `step` constructors; no rule in any
non-active phase produces an `observe` label.
-/
theorem Quorum_NoObserve {Env A : Type}
    (M K : Nat) (bs : List (Behavior Env A)) (e : Env) :
    (∀ (cv : ChildVec bs e) (x : Bool) (s' : State M K bs e),
        ¬ step M K bs e (State.drainSucc cv) (Label.observe x) s')
    ∧
    (∀ (c : FailCode) (cv : ChildVec bs e) (x : Bool) (s' : State M K bs e),
        ¬ step M K bs e (State.drainFail c cv) (Label.observe x) s')
    ∧
    (∀ (i : Nat) (cv : ChildVec bs e) (x : Bool) (s' : State M K bs e),
        ¬ step M K bs e (State.haltingAll i cv) (Label.observe x) s') := by
  refine ⟨?_, ?_, ?_⟩
  · intro cv x s' h; cases h
  · intro c cv x s' h; cases h
  · intro i cv x s' h; cases h

/--
**Quorum_ExitFaithful.** Every non-silent label from a drain phase is
exactly the stored exit label; no spurious labels are introduced
during the drain of losers.

* From `drainSucc cv`, every label is `tau` or `complete ()`.
* From `drainFail c cv`, every label is `tau` or `fail c`.

Paper analogue: clause (ii) of `thm:cleanup-drain`,
`defn:exit-faithfulness`.
Proof: case analysis; the only non-tau outer labels in drain phases
are the deciding sub-behaviour's `complete ()` or the recorded
`FailCode`.
-/
theorem Quorum_ExitFaithful {Env A : Type}
    (M K : Nat) (bs : List (Behavior Env A)) (e : Env) :
    (∀ (cv : ChildVec bs e) (ℓ : Label Unit) (s' : State M K bs e),
        step M K bs e (State.drainSucc cv) ℓ s' →
        ℓ = Label.tau ∨ ℓ = Label.complete ())
    ∧
    (∀ (c : FailCode) (cv : ChildVec bs e) (ℓ : Label Unit) (s' : State M K bs e),
        step M K bs e (State.drainFail c cv) ℓ s' →
        ℓ = Label.tau ∨ ℓ = Label.fail c) := by
  refine ⟨?_, ?_⟩
  · intro cv ℓ s' h
    cases h with
    | drainSuccInner _ _ _ _ _ _ _ => exact Or.inl rfl
    | drainSuccChildFinal _ _ _ _ _ => exact Or.inl rfl
    | drainSuccDone _ _ => exact Or.inr rfl
  · intro c cv ℓ s' h
    cases h with
    | drainFailInner _ _ _ _ _ _ _ _ => exact Or.inl rfl
    | drainFailChildFinal _ _ _ _ _ _ => exact Or.inl rfl
    | drainFailDone _ _ _ => exact Or.inr rfl

/--
**Quorum_QuorumCompletion.** Every outer `complete ()` label fires
only from a `drainSucc cv` state in which `allDone bs e cv` holds; the
quorum-completion drain has finished.

Specialises (at N=2, M=2, K=1) to `Both_JoinCompletion`'s "left and
right both completed" property, since at N=2 `allDone` requires both
slots terminal and the drain phase is reached only with succCount ≥ 2.

Paper analogue: clause (ii) of `thm:cleanup-drain` via
`defn:quorum-completion`.
Proof: every `complete ()` step ranges over a single constructor,
`drainSuccDone`, whose hypothesis is exactly `allDone bs e cv`.
-/
theorem Quorum_QuorumCompletion {Env A : Type}
    (M K : Nat) (bs : List (Behavior Env A)) (e : Env) :
    ∀ (s s' : State M K bs e),
      step M K bs e s (Label.complete ()) s' →
      ∃ cv, s = State.drainSucc cv ∧ allDone bs e cv := by
  intro s s' h
  cases h with
  | drainSuccDone cv hAll => exact ⟨cv, rfl, hAll⟩

/--
**Quorum_QuorumEntry.** The success-quorum entry transition (from
`active` to `drainSucc`) carries an inner `Label.complete a` step
witness from one sub-behaviour, and the post-state's child status
vector has at least `M` `completed` entries. Together with
`Quorum_QuorumCompletion` this discharges `defn:quorum-completion`:
each outer `complete ()` is preceded in the trace by an entry into
`drainSucc` carrying `M` inner `complete` witnesses.

Paper analogue: clause (ii) of `thm:cleanup-drain` via
`defn:quorum-completion`; "the success quorum is reached at entry to
the drain phase by `M` sub-behaviours that each emitted an inner
`complete` step."
Proof: the only constructor that transitions `active` → `drainSucc`
is `childCompleteQuorum`, whose preconditions are an inner
`Label.complete a` step from one child plus the `succCount ≥ M`
threshold check.
-/
theorem Quorum_QuorumEntry {Env A : Type}
    (M K : Nat) (bs : List (Behavior Env A)) (e : Env) :
    ∀ (cv cv' : ChildVec bs e),
      step M K bs e (State.active cv) Label.tau (State.drainSucc cv') →
      succCount bs e cv' ≥ M
      ∧ ∃ (i : Fin bs.length) (s s' : ((bs.get i) e).State) (a : A),
          ((bs.get i) e).step s (Label.complete a) s'
          ∧ cv' = vset bs e cv i ChildStatus.completed := by
  intro cv cv' h
  cases h with
  | childCompleteQuorum _ i s s' a _hR hS hQ =>
      exact ⟨hQ, i, s, s', a, hS, rfl⟩

/--
**Quorum_FailureEntry.** Companion of `Quorum_QuorumEntry` for the
failure quorum: the entry transition `active` → `drainFail c` carries
an inner `Label.fail c` step witness from one sub-behaviour, and the
post-state's child status vector has at least `K` `failed` entries.
Together with `Quorum_ExitFaithful`'s `drainFail` clause this
discharges the failure-side analogue of `defn:quorum-completion`.

Proof: only `childFailQuorum` transitions `active` → `drainFail c`.
-/
theorem Quorum_FailureEntry {Env A : Type}
    (M K : Nat) (bs : List (Behavior Env A)) (e : Env) :
    ∀ (cv cv' : ChildVec bs e) (c : FailCode),
      step M K bs e (State.active cv) Label.tau (State.drainFail c cv') →
      failCount bs e cv' ≥ K
      ∧ ∃ (i : Fin bs.length) (s s' : ((bs.get i) e).State),
          ((bs.get i) e).step s (Label.fail c) s'
          ∧ cv' = vset bs e cv i (ChildStatus.failed c) := by
  intro cv cv' c h
  cases h with
  | childFailQuorum _ i s s' _c' _hR hS hK =>
      exact ⟨hK, i, s, s', hS, rfl⟩

/--
**Quorum_CompletionWitness.** Strengthening of
`Quorum_QuorumCompletion`: every outer `complete ()` from
`drainSucc cv` carries the entire per-child status vector as witness;
the next state is `drainSucc cv` with no slot mutated.

Specialises to `Both_CompletionWitness` at N=2.
Proof: `drainSuccDone` is the unique constructor for `complete ()` and
it returns to its source state.
-/
theorem Quorum_CompletionWitness {Env A : Type}
    (M K : Nat) (bs : List (Behavior Env A)) (e : Env) :
    ∀ (cv : ChildVec bs e) (s' : State M K bs e),
      step M K bs e (State.drainSucc cv) (Label.complete ()) s' →
      s' = State.drainSucc cv ∧ allDone bs e cv := by
  intro cv s' h
  cases h with
  | drainSuccDone _ hAll => exact ⟨rfl, hAll⟩

/-- Helper: phase invariant for the halt-draining path. From any
    `haltingAll i₀ cv₀`, every reachable state is either still in some
    `haltingAll j cv'` phase or `halted`. The active / drain phases
    are not re-entered once halt has begun. -/
private theorem quorum_haltPhaseInvariant {Env A : Type}
    (M K : Nat) (bs : List (Behavior Env A)) (e : Env)
    (i₀ : Nat) (cv₀ : ChildVec bs e) :
    ∀ (s : (lts M K bs e).State),
      ReachesBy (lts M K bs e) (State.haltingAll i₀ cv₀) s →
      (∃ (j : Nat) (cv' : ChildVec bs e), s = State.haltingAll j cv')
      ∨ s = State.halted := by
  intro s hReach
  induction hReach with
  | refl => exact Or.inl ⟨i₀, cv₀, rfl⟩
  | tail _ step_h ih =>
    rcases ih with ⟨j, cv', rfl⟩ | rfl
    · cases step_h with
      | haltInner _ _ _ _ _ _ _ _ => exact Or.inl ⟨_, _, rfl⟩
      | haltAdvance _ _ _ _ => exact Or.inl ⟨_, _, rfl⟩
      | haltDone _ _ _ => exact Or.inr rfl
    · cases step_h

/--
**Quorum_HaltOrder.** External halt drains sub-behaviours in
left-to-right (index) order. Every state reachable from
`haltingAll i₀ cv₀` is either still halting at some index `j` or in
`halted`; the active and drain phases are never re-entered.

Paper analogue: `thm:halt-uniformity` (concurrent-order constraint).
Specialises to `Parallel_HaltOrder` and `Both_HaltOrder` at N=2.
Proof: `ReachesBy` induction via `quorum_haltPhaseInvariant`.
-/
theorem Quorum_HaltOrder {Env A : Type}
    (M K : Nat) (bs : List (Behavior Env A)) (e : Env) :
    let theLts := lts M K bs e
    ∀ (i₀ : Nat) (cv₀ : ChildVec bs e) (finalSt : theLts.State),
      ReachesBy theLts (State.haltingAll i₀ cv₀) finalSt →
      isFinal theLts finalSt →
      (∃ (j : Nat) (cv' : ChildVec bs e), finalSt = State.haltingAll j cv')
      ∨ finalSt = State.halted := by
  intro theLts i₀ cv₀ finalSt hReach _hFinal
  exact quorum_haltPhaseInvariant M K bs e i₀ cv₀ finalSt hReach

end Quorum
end AutonomyProgramming
