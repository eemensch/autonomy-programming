/-
RSelect_Handoff — rSelect one-sidedness + fresh restart.

CLAIMS.md §1 RSelect_Handoff headline:
  "No transition whose source state is `inHandoffLeft` or `inHandoffRight`
   has a label that includes an observation of `test`. Every handoff-to-
   active transition targets the fresh initial state of the incoming
   branch."

Four conjuncts:

  (i-left)   No `observe` label from `inHandoffLeft`.
  (i-right)  No `observe` label from `inHandoffRight`.
  (ii-left)  Every `inHandoffLeft → inRight` transition targets
             `inRight (right e).init`.
  (ii-right) Every `inHandoffRight → inLeft` transition targets
             `inLeft (left e).init`.

Structural content:
* (i-left): the two rules with `inHandoffLeft` source — `handoffLeftInner`
  and `handoffLeftDone` — both fire `Label.tau`.
* (i-right): the two rules with `inHandoffRight` source —
  `handoffRightInner` and `handoffRightDone` — both fire `Label.tau`.
* (ii-left): only `handoffLeftDone` lands in `inRight _`, and its target
  is literally `inRight (right e).init`.
* (ii-right): only `handoffRightDone` lands in `inLeft _`, and its target
  is literally `inLeft (left e).init`.

Proof: case analysis on `RSelect.step`. Same approach as Monitor_OneSided.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior
import AutonomyProgramming.Combinators.RSelect

namespace AutonomyProgramming

/-- RSelect_Handoff (rSelect one-sidedness + fresh restart, structural form).

    * (i-left): no `observe` from `inHandoffLeft`.
    * (i-right): no `observe` from `inHandoffRight`.
    * (ii-left): every `inHandoffLeft → inRight` targets `(right e).init`.
    * (ii-right): every `inHandoffRight → inLeft` targets `(left e).init`. -/
theorem RSelect_Handoff {Env A : Type}
    (test : Behavior Env Bool) (left : Behavior Env A)
    (right : Behavior Env A) (e : Env) :
    (∀ (ls : (left e).State) (x : Bool) (s' : RSelect.State test left right e),
        ¬ RSelect.step test left right e
            (RSelect.State.inHandoffLeft ls) (Label.observe x) s')
    ∧
    (∀ (rs : (right e).State) (x : Bool) (s' : RSelect.State test left right e),
        ¬ RSelect.step test left right e
            (RSelect.State.inHandoffRight rs) (Label.observe x) s')
    ∧
    (∀ (ls : (left e).State) (ℓ : Label A) (rs : (right e).State),
        RSelect.step test left right e
          (RSelect.State.inHandoffLeft ls) ℓ (RSelect.State.inRight rs) →
        rs = (right e).init)
    ∧
    (∀ (rs : (right e).State) (ℓ : Label A) (ls : (left e).State),
        RSelect.step test left right e
          (RSelect.State.inHandoffRight rs) ℓ (RSelect.State.inLeft ls) →
        ls = (left e).init) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ls x s' h
    cases h
  · intro rs x s' h
    cases h
  · intro ls ℓ rs h
    cases h
    rfl
  · intro rs ℓ ls h
    cases h
    rfl

end AutonomyProgramming
