/-
Phase-entry theorems — phase-entry conditions.
Fallback_NoReEntry — fallback non-re-entry (Bind_NoReEntry analogue).

Phase-entry theorems: for each two-phase sequential combinator, the phase transition is
gated by exactly one label kind from the inner sub-behaviour:

  * bind (Bind_PhaseEntry): left-to-right requires inner `complete a`. Failure
    and halt in the left phase propagate directly without entering the
    continuation.
  * fallback (Fallback_PhaseEntry): first-to-second requires inner `fail c`.
    Completion and halt of the first argument propagate directly without
    entering the alternative.
  * onCancel: task-to-cleanup requires external halt. Already formalised
    as OnCancel_PhaseEntry(i).

Fallback_NoReEntry: no transition from fallback's second phase targets the first phase.
Once the alternative has been entered after a domain-level failure, the
first argument is never re-entered. This is the fallback analogue of Bind_NoReEntry.

Proof: case analysis on the step relation, same approach as Bind_NoReEntry and OnCancel_PhaseEntry.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior
import AutonomyProgramming.Combinators.Bind
import AutonomyProgramming.Combinators.Fallback

namespace AutonomyProgramming

/-- Bind_PhaseEntry (bind phase-entry condition). No transition from the left
    phase to the right phase carries a `fail`, `halt`, or `observe` outer
    label. The only left-to-right transition is `handoff`, which fires
    `tau` and requires an inner `complete a` step. -/
theorem Bind_PhaseEntry {Env A B : Type}
    (b : Behavior Env A) (f : A → Behavior Env B) (e : Env) :
    (∀ (ls : (b e).State) (c : FailCode) (a : A) (rs : ((f a) e).State),
        ¬ Bind.step b f e (Bind.State.inLeft ls) (Label.fail c)
            (Bind.State.inRight a rs))
    ∧
    (∀ (ls : (b e).State) (a : A) (rs : ((f a) e).State),
        ¬ Bind.step b f e (Bind.State.inLeft ls) Label.halt
            (Bind.State.inRight a rs))
    ∧
    (∀ (ls : (b e).State) (x : Bool) (a : A) (rs : ((f a) e).State),
        ¬ Bind.step b f e (Bind.State.inLeft ls) (Label.observe x)
            (Bind.State.inRight a rs)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ls c a rs h; cases h
  · intro ls a rs h; cases h
  · intro ls x a rs h; cases h

/-- Fallback_PhaseEntry (fallback phase-entry condition). No transition from
    the first phase to the second phase carries a `complete`, `halt`, or
    `observe` outer label. The only first-to-second transition is
    `catchFailure`, which fires `tau` and requires an inner `fail c`
    step. -/
theorem Fallback_PhaseEntry {Env A : Type}
    (p q : Behavior Env A) (e : Env) :
    (∀ (ls : (p e).State) (a : A) (rs : (q e).State),
        ¬ Fallback.step p q e (Fallback.State.inFirst ls) (Label.complete a)
            (Fallback.State.inSecond rs))
    ∧
    (∀ (ls : (p e).State) (rs : (q e).State),
        ¬ Fallback.step p q e (Fallback.State.inFirst ls) Label.halt
            (Fallback.State.inSecond rs))
    ∧
    (∀ (ls : (p e).State) (x : Bool) (rs : (q e).State),
        ¬ Fallback.step p q e (Fallback.State.inFirst ls) (Label.observe x)
            (Fallback.State.inSecond rs)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ls a rs h; cases h
  · intro ls rs h; cases h
  · intro ls x rs h; cases h

/-- Fallback_NoReEntry (fallback non-re-entry, Bind_NoReEntry analogue). In `Fallback.step p q e`,
    no transition leaves an `inSecond _` state for an `inFirst _` state.
    The first argument, once exited via domain-level failure, is never
    re-entered — regardless of what subsequently happens in `q`. -/
theorem Fallback_NoReEntry {Env A : Type}
    (p q : Behavior Env A) (e : Env) :
    ∀ (rs : (q e).State) (ℓ : Label A) (s' : Fallback.State p q e),
      Fallback.step p q e (Fallback.State.inSecond rs) ℓ s' →
      ∀ (ls : (p e).State), s' ≠ Fallback.State.inFirst ls := by
  intro rs ℓ s' h ls heq
  cases h <;> cases heq

end AutonomyProgramming
