/-
Both theorems — both (join) structural guarantees.

After the 2026-04-30 restructure of `Both.lean`, the post-quorum
states `bothCompleted`, `leftBothFailed c`, `rightBothFailed c` are
abstract (no inner-state parameter), matching Quorum's `drainSucc`
and `drainFail` at the post-quorum cv.

Four groups of conjuncts:

  (i) No `observe` label from any drain or post-quorum phase.

  (ii) Exit faithfulness for failure drains.  Every non-tau label
      from a failure-drain phase is exactly `fail c`.

  (iii) Join completion: outer `complete ()` fires only from the
      `bothCompleted` post-quorum state.

  (iv) Halt drains left before right.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior
import AutonomyProgramming.Combinators.Both

namespace AutonomyProgramming

open PointedLTS

/-- Both_NoObserve: no `observe` label from drain, post-quorum, or
    halt phases. -/
theorem Both_NoObserve {Env A B : Type}
    (b1 : Behavior Env A) (b2 : Behavior Env B) (e : Env) :
    (∀ (c : FailCode) (rs : (b2 e).State) (x : Bool) (s' : Both.State b1 b2 e),
        ¬ Both.step b1 b2 e (Both.State.leftFailed c rs) (Label.observe x) s')
    ∧
    (∀ (c : FailCode) (ls : (b1 e).State) (x : Bool) (s' : Both.State b1 b2 e),
        ¬ Both.step b1 b2 e (Both.State.rightFailed c ls) (Label.observe x) s')
    ∧
    (∀ (x : Bool) (s' : Both.State b1 b2 e),
        ¬ Both.step b1 b2 e Both.State.bothCompleted (Label.observe x) s')
    ∧
    (∀ (c : FailCode) (x : Bool) (s' : Both.State b1 b2 e),
        ¬ Both.step b1 b2 e (Both.State.leftBothFailed c) (Label.observe x) s')
    ∧
    (∀ (c : FailCode) (x : Bool) (s' : Both.State b1 b2 e),
        ¬ Both.step b1 b2 e (Both.State.rightBothFailed c) (Label.observe x) s')
    ∧
    (∀ (ls : (b1 e).State) (rs : (b2 e).State) (x : Bool) (s' : Both.State b1 b2 e),
        ¬ Both.step b1 b2 e (Both.State.haltingLeft ls rs) (Label.observe x) s')
    ∧
    (∀ (rs : (b2 e).State) (x : Bool) (s' : Both.State b1 b2 e),
        ¬ Both.step b1 b2 e (Both.State.haltingRight rs) (Label.observe x) s')
    ∧
    (∀ (ls : (b1 e).State) (x : Bool) (s' : Both.State b1 b2 e),
        ¬ Both.step b1 b2 e (Both.State.haltAfterRightDone ls) (Label.observe x) s') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c rs x s' h; cases h
  · intro c ls x s' h; cases h
  · intro x s' h; cases h
  · intro c x s' h; cases h
  · intro c x s' h; cases h
  · intro ls rs x s' h; cases h
  · intro rs x s' h; cases h
  · intro ls x s' h; cases h

/-- Both_JoinCompletion: outer `complete ()` fires only from
    `bothCompleted`.  The `*DoneOk` phases are silent on `complete ()`. -/
theorem Both_JoinCompletion {Env A B : Type}
    (b1 : Behavior Env A) (b2 : Behavior Env B) (e : Env) :
    (∀ (rs : (b2 e).State) (s' : Both.State b1 b2 e),
        ¬ Both.step b1 b2 e (Both.State.leftDoneOk rs)
          (Label.complete ()) s')
    ∧
    (∀ (ls : (b1 e).State) (s' : Both.State b1 b2 e),
        ¬ Both.step b1 b2 e (Both.State.rightDoneOk ls)
          (Label.complete ()) s') := by
  refine ⟨?_, ?_⟩
  · intro rs s' h; cases h
  · intro ls s' h; cases h

/-- Both_CompletionWitness: `complete ()` from `bothCompleted` is
    the unique post-quorum self-loop. -/
theorem Both_CompletionWitness {Env A B : Type}
    (b1 : Behavior Env A) (b2 : Behavior Env B) (e : Env) :
    ∀ (s' : Both.State b1 b2 e),
      Both.step b1 b2 e Both.State.bothCompleted (Label.complete ()) s' →
      s' = Both.State.bothCompleted := by
  intro s' h
  cases h
  rfl

/-- Both_ExitFaithful: every non-tau label from a stored-failure
    drain or post-quorum failed phase is exactly `fail c`. -/
theorem Both_ExitFaithful {Env A B : Type}
    (b1 : Behavior Env A) (b2 : Behavior Env B) (e : Env) :
    (∀ (c : FailCode) (rs : (b2 e).State) (ℓ : Label Unit)
        (s' : Both.State b1 b2 e),
        Both.step b1 b2 e (Both.State.leftFailed c rs) ℓ s' →
        ℓ = Label.tau ∨ ℓ = Label.fail c)
    ∧
    (∀ (c : FailCode) (ls : (b1 e).State) (ℓ : Label Unit)
        (s' : Both.State b1 b2 e),
        Both.step b1 b2 e (Both.State.rightFailed c ls) ℓ s' →
        ℓ = Label.tau ∨ ℓ = Label.fail c)
    ∧
    (∀ (c : FailCode) (ℓ : Label Unit) (s' : Both.State b1 b2 e),
        Both.step b1 b2 e (Both.State.leftBothFailed c) ℓ s' →
        ℓ = Label.fail c)
    ∧
    (∀ (c : FailCode) (ℓ : Label Unit) (s' : Both.State b1 b2 e),
        Both.step b1 b2 e (Both.State.rightBothFailed c) ℓ s' →
        ℓ = Label.fail c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c rs ℓ s' h
    cases h with
    | drainRightFailInner _ _ _ _ _ => exact Or.inl rfl
    | drainRightFailDone _ _ _ => exact Or.inr rfl
  · intro c ls ℓ s' h
    cases h with
    | drainLeftFailInner _ _ _ _ _ => exact Or.inl rfl
    | drainLeftFailDone _ _ _ => exact Or.inr rfl
  · intro c ℓ s' h
    cases h
    rfl
  · intro c ℓ s' h
    cases h
    rfl

/-- Helper: phase invariant for the halt-draining path. -/
private theorem both_haltPhaseInvariant {Env A B : Type}
    (b1 : Behavior Env A) (b2 : Behavior Env B) (e : Env)
    (ls : (b1 e).State) (rs : (b2 e).State) :
    ∀ (s : (Both.lts b1 b2 e).State),
      ReachesBy (Both.lts b1 b2 e)
        (Both.State.haltingLeft ls rs) s →
      (∃ (ls' : (b1 e).State) (rs' : (b2 e).State),
          s = Both.State.haltingLeft ls' rs')
      ∨
      (∃ (rs' : (b2 e).State),
          s = Both.State.haltingRight rs')
      ∨
      s = Both.State.halted := by
  intro s hReach
  induction hReach with
  | refl => exact Or.inl ⟨ls, rs, rfl⟩
  | tail _ step_h ih =>
    rcases ih with ⟨ls', rs', rfl⟩ | ⟨rs', rfl⟩ | rfl
    · cases step_h with
      | haltLeftInner _ ls1' _ _ _ => exact Or.inl ⟨ls1', _, rfl⟩
      | haltLeftDone _ _ _ => exact Or.inr (Or.inl ⟨_, rfl⟩)
    · cases step_h with
      | haltRightInner _ rs1' _ _ => exact Or.inr (Or.inl ⟨rs1', rfl⟩)
      | haltRightDone _ _ => exact Or.inr (Or.inr rfl)
    · cases step_h

/-- Both_HaltOrder: halt drains left before right. -/
theorem Both_HaltOrder {Env A B : Type}
    (b1 : Behavior Env A) (b2 : Behavior Env B) (e : Env) :
    let lts := Both.lts b1 b2 e
    ∀ (ls : (b1 e).State) (rs : (b2 e).State) (finalSt : lts.State),
      ReachesBy lts (Both.State.haltingLeft ls rs) finalSt →
      isFinal lts finalSt →
      (∃ (ls' : (b1 e).State) (rs' : (b2 e).State),
          finalSt = Both.State.haltingLeft ls' rs')
      ∨
      (∃ (rs' : (b2 e).State),
          finalSt = Both.State.haltingRight rs')
      ∨
      finalSt = Both.State.halted := by
  intro lts ls rs finalSt hReach _hFinal
  exact both_haltPhaseInvariant b1 b2 e ls rs finalSt hReach

end AutonomyProgramming
