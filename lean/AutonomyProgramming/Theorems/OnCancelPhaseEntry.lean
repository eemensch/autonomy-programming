/-
OnCancel_PhaseEntry — onCancel cleanup-only-on-halt + halt propagation from cleanup.

Two conjuncts:

  (i)  Cleanup triggered only by halt: no transition from `inTask` to
       `inCleanup` carries a `complete`, `fail`, or `observe` outer label.
       Three sub-conjuncts (one per label kind).

  (ii) Halt always propagates from cleanup: no transition from `inCleanup`
       carries a `complete`, `fail`, or `observe` label. All non-tau labels
       from the cleanup phase are `halt`. Three sub-conjuncts.

Proof: case analysis on `OnCancel.step`, same approach as Bind_NoReEntry/Monitor_OneSided.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior
import AutonomyProgramming.Combinators.OnCancel

namespace AutonomyProgramming

/-- OnCancel_PhaseEntry (onCancel cleanup-only-on-halt + halt propagation).

    * Conjunct (i-a): no `complete` from inTask to inCleanup.
    * Conjunct (i-b): no `fail` from inTask to inCleanup.
    * Conjunct (i-c): no `observe` from inTask to inCleanup.
    * Conjunct (ii-a): no `complete` from inCleanup.
    * Conjunct (ii-b): no `fail` from inCleanup.
    * Conjunct (ii-c): no `observe` from inCleanup. -/
theorem OnCancel_PhaseEntry {Env A : Type}
    (bhvr : Behavior Env A) (cleanup : Behavior Env Unit) (e : Env) :
    -- (i-a) No complete from inTask to inCleanup
    (∀ (ts : (bhvr e).State) (a : A) (cs : (cleanup e).State),
        ¬ OnCancel.step bhvr cleanup e
            (OnCancel.State.inTask ts) (Label.complete a)
            (OnCancel.State.inCleanup cs))
    ∧
    -- (i-b) No fail from inTask to inCleanup
    (∀ (ts : (bhvr e).State) (c : FailCode) (cs : (cleanup e).State),
        ¬ OnCancel.step bhvr cleanup e
            (OnCancel.State.inTask ts) (Label.fail c)
            (OnCancel.State.inCleanup cs))
    ∧
    -- (i-c) No observe from inTask to inCleanup
    (∀ (ts : (bhvr e).State) (x : Bool) (cs : (cleanup e).State),
        ¬ OnCancel.step bhvr cleanup e
            (OnCancel.State.inTask ts) (Label.observe x)
            (OnCancel.State.inCleanup cs))
    ∧
    -- (ii-a) No complete from inCleanup
    (∀ (cs : (cleanup e).State) (a : A)
        (t : OnCancel.State bhvr cleanup e),
        ¬ OnCancel.step bhvr cleanup e
            (OnCancel.State.inCleanup cs) (Label.complete a) t)
    ∧
    -- (ii-b) No fail from inCleanup
    (∀ (cs : (cleanup e).State) (c : FailCode)
        (t : OnCancel.State bhvr cleanup e),
        ¬ OnCancel.step bhvr cleanup e
            (OnCancel.State.inCleanup cs) (Label.fail c) t)
    ∧
    -- (ii-c) No observe from inCleanup
    (∀ (cs : (cleanup e).State) (x : Bool)
        (t : OnCancel.State bhvr cleanup e),
        ¬ OnCancel.step bhvr cleanup e
            (OnCancel.State.inCleanup cs) (Label.observe x) t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ts a cs h; cases h
  · intro ts c cs h; cases h
  · intro ts x cs h; cases h
  · intro cs a t h; cases h
  · intro cs c t h; cases h
  · intro cs x t h; cases h

end AutonomyProgramming
