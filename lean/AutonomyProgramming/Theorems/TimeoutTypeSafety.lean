/-
Timeout_TypeSafety — timeout is not failure + result preservation.

Two conjuncts:

  (i)  Timeout is not failure: no `fail` or `halt` label targets `timedOut`.
       Every transition to `timedOut` carries `complete none`.

  (ii) Result preservation: every `complete (some a)` label from `inTask`
       requires an inner `complete a` transition (the `taskComplete` rule).

Proof: case analysis on `Timeout.step`, same approach as Bind_NoReEntry/Monitor_OneSided/OnCancel_PhaseEntry.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior
import AutonomyProgramming.Combinators.Timeout

namespace AutonomyProgramming

/-- Timeout_TypeSafety (timeout is not failure + result preservation).

    * Conjunct (i-a): no `fail` targets `timedOut`.
    * Conjunct (i-b): no `halt` targets `timedOut`.
    * Conjunct (i-c): no `observe` targets `timedOut`.
    * Conjunct (i-d): no `tau` targets `timedOut`.
    * Conjunct (ii): every `complete (some a)` from `inTask` has an inner
      `complete a` witness. -/
theorem Timeout_TypeSafety {Env A : Type}
    (bhvr : Behavior Env A) (e : Env) :
    -- (i-a) No fail to timedOut
    (∀ (s : Timeout.State bhvr e) (c : FailCode),
        ¬ Timeout.step bhvr e s (Label.fail c) Timeout.State.timedOut)
    ∧
    -- (i-b) No halt to timedOut
    (∀ (s : Timeout.State bhvr e),
        ¬ Timeout.step bhvr e s Label.halt Timeout.State.timedOut)
    ∧
    -- (i-c) No observe to timedOut
    (∀ (s : Timeout.State bhvr e) (x : Bool),
        ¬ Timeout.step bhvr e s (Label.observe x) Timeout.State.timedOut)
    ∧
    -- (i-d) No tau to timedOut
    (∀ (s : Timeout.State bhvr e),
        ¬ Timeout.step bhvr e s Label.tau Timeout.State.timedOut)
    ∧
    -- (ii) Every complete (some a) from inTask witnesses inner complete a
    (∀ (ts : (bhvr e).State) (a : A)
        (t : Timeout.State bhvr e),
        Timeout.step bhvr e (Timeout.State.inTask ts)
          (Label.complete (Option.some a)) t →
        ∃ (ts' : (bhvr e).State),
          (bhvr e).step ts (Label.complete a) ts' ∧
          t = Timeout.State.inTask ts') := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s c h; cases h
  · intro s h; cases h
  · intro s x h; cases h
  · intro s h; cases h
  · intro ts a t h
    cases h with
    | taskComplete _ ts' _ hStep => exact ⟨ts', hStep, rfl⟩

end AutonomyProgramming
