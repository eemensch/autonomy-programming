/-
Parallel theorems — parallel (race) structural guarantees.

Three groups of conjuncts:

  (i) No `observe` label from any drain or halt phase. Six conjuncts,
      one per non-racing phase (leftWonOk, leftWonFail, rightWonOk,
      rightWonFail, haltingLeft, haltingRight).

  (ii) Winner's exit propagates faithfully. Every non-tau label from a
      drain phase is exactly the stored exit label. Four conjuncts.

  (iii) Halt drains left before right (phase invariant). Every state
      reachable from `haltingLeft ls rs` is in {haltingLeft, haltingRight,
      halted}. `ReachesBy` induction, same pattern as Bracket_UsePhaseInvariant.

Proof: (i) and (ii) by case analysis on `Parallel.step`.
       (iii) by induction on `ReachesBy`.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior
import AutonomyProgramming.Combinators.Parallel

namespace AutonomyProgramming

open PointedLTS

/-- Parallel_NoObserve: no `observe` label from any drain or halt phase. -/
theorem Parallel_NoObserve {Env A B : Type}
    (b1 : Behavior Env A) (b2 : Behavior Env B) (e : Env) :
    (∀ (rs : (b2 e).State) (x : Bool) (s' : Parallel.State b1 b2 e),
        ¬ Parallel.step b1 b2 e (Parallel.State.leftWonOk rs) (Label.observe x) s')
    ∧
    (∀ (c : FailCode) (rs : (b2 e).State) (x : Bool) (s' : Parallel.State b1 b2 e),
        ¬ Parallel.step b1 b2 e (Parallel.State.leftWonFail c rs) (Label.observe x) s')
    ∧
    (∀ (ls : (b1 e).State) (x : Bool) (s' : Parallel.State b1 b2 e),
        ¬ Parallel.step b1 b2 e (Parallel.State.rightWonOk ls) (Label.observe x) s')
    ∧
    (∀ (c : FailCode) (ls : (b1 e).State) (x : Bool) (s' : Parallel.State b1 b2 e),
        ¬ Parallel.step b1 b2 e (Parallel.State.rightWonFail c ls) (Label.observe x) s')
    ∧
    (∀ (ls : (b1 e).State) (rs : (b2 e).State) (x : Bool) (s' : Parallel.State b1 b2 e),
        ¬ Parallel.step b1 b2 e (Parallel.State.haltingLeft ls rs) (Label.observe x) s')
    ∧
    (∀ (rs : (b2 e).State) (x : Bool) (s' : Parallel.State b1 b2 e),
        ¬ Parallel.step b1 b2 e (Parallel.State.haltingRight rs) (Label.observe x) s') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro rs x s' h; cases h
  · intro c rs x s' h; cases h
  · intro ls x s' h; cases h
  · intro c ls x s' h; cases h
  · intro ls rs x s' h; cases h
  · intro rs x s' h; cases h

/-- Parallel_ExitFaithful: winner's exit label is the only non-tau label from a drain
    phase, and it matches the stored exit cause. -/
theorem Parallel_ExitFaithful {Env A B : Type}
    (b1 : Behavior Env A) (b2 : Behavior Env B) (e : Env) :
    (∀ (rs : (b2 e).State) (ℓ : Label Unit) (s' : Parallel.State b1 b2 e),
        Parallel.step b1 b2 e (Parallel.State.leftWonOk rs) ℓ s' →
        ℓ = Label.tau ∨ ℓ = Label.complete ())
    ∧
    (∀ (c : FailCode) (rs : (b2 e).State) (ℓ : Label Unit) (s' : Parallel.State b1 b2 e),
        Parallel.step b1 b2 e (Parallel.State.leftWonFail c rs) ℓ s' →
        ℓ = Label.tau ∨ ℓ = Label.fail c)
    ∧
    (∀ (ls : (b1 e).State) (ℓ : Label Unit) (s' : Parallel.State b1 b2 e),
        Parallel.step b1 b2 e (Parallel.State.rightWonOk ls) ℓ s' →
        ℓ = Label.tau ∨ ℓ = Label.complete ())
    ∧
    (∀ (c : FailCode) (ls : (b1 e).State) (ℓ : Label Unit) (s' : Parallel.State b1 b2 e),
        Parallel.step b1 b2 e (Parallel.State.rightWonFail c ls) ℓ s' →
        ℓ = Label.tau ∨ ℓ = Label.fail c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro rs ℓ s' h; cases h with
    | drainRightOkInner _ _ _ _ => exact Or.inl rfl
    | drainRightOkDone _ _ => exact Or.inr rfl
  · intro c rs ℓ s' h; cases h with
    | drainRightFailInner _ _ _ _ _ => exact Or.inl rfl
    | drainRightFailDone _ _ _ => exact Or.inr rfl
  · intro ls ℓ s' h; cases h with
    | drainLeftOkInner _ _ _ _ => exact Or.inl rfl
    | drainLeftOkDone _ _ => exact Or.inr rfl
  · intro c ls ℓ s' h; cases h with
    | drainLeftFailInner _ _ _ _ _ => exact Or.inl rfl
    | drainLeftFailDone _ _ _ => exact Or.inr rfl

/-- Helper: phase invariant for the halt-draining path. -/
private theorem parallel_haltPhaseInvariant {Env A B : Type}
    (b1 : Behavior Env A) (b2 : Behavior Env B) (e : Env)
    (ls : (b1 e).State) (rs : (b2 e).State) :
    ∀ (s : (Parallel.lts b1 b2 e).State),
      ReachesBy (Parallel.lts b1 b2 e)
        (Parallel.State.haltingLeft ls rs) s →
      (∃ (ls' : (b1 e).State) (rs' : (b2 e).State),
          s = Parallel.State.haltingLeft ls' rs')
      ∨
      (∃ (rs' : (b2 e).State),
          s = Parallel.State.haltingRight rs')
      ∨
      s = Parallel.State.halted := by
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

/-- Parallel_HaltOrder: halt drains left before right. Every state reachable from
    `haltingLeft ls rs` is either still halting left, halting right, or
    halted. -/
theorem Parallel_HaltOrder {Env A B : Type}
    (b1 : Behavior Env A) (b2 : Behavior Env B) (e : Env) :
    let lts := Parallel.lts b1 b2 e
    ∀ (ls : (b1 e).State) (rs : (b2 e).State) (finalSt : lts.State),
      ReachesBy lts (Parallel.State.haltingLeft ls rs) finalSt →
      isFinal lts finalSt →
      (∃ (ls' : (b1 e).State) (rs' : (b2 e).State),
          finalSt = Parallel.State.haltingLeft ls' rs')
      ∨
      (∃ (rs' : (b2 e).State),
          finalSt = Parallel.State.haltingRight rs')
      ∨
      finalSt = Parallel.State.halted := by
  intro lts ls rs finalSt hReach _hFinal
  exact parallel_haltPhaseInvariant b1 b2 e ls rs finalSt hReach

end AutonomyProgramming
