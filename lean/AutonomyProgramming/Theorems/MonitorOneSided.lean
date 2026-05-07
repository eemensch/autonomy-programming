/-
Monitor_OneSided — monitor one-sidedness (chattering-freedom) + fresh execution.

CLAIMS.md §1 Monitor_OneSided headline:
  "No transition whose source state is `S_handoff` or `S_recovery` has a
   label that includes an observation of `test`. Equivalently: once the
   combinator has committed to the recovery handoff, `test` is not
   observed again until the combinator has re-entered `S_task` with a
   fresh execution of `task`."

The CLAIMS.md §1 Monitor_OneSided headline has two load-bearing clauses:

  (i)  No transition from `sHandoff` or `sRecovery` fires an `observe`
       label.
  (ii) Re-entry to `sTask` from `sRecovery` is with a *fresh* execution
       of `task`.

Phase 2b stated only clause (i); Phase 2d strengthens the theorem to
assert clause (ii) as a third conjunct, then discharges the whole thing
by case analysis on `Monitor.step` in `Combinators/Monitor.lean`.

Structural content of the three conjuncts:
* Clause (i), `sHandoff` source. The two rules with `sHandoff` source —
  `handoffInner` and `handoffDone` — both fire `Label.tau`; no rule fires
  `Label.observe _`.
* Clause (i), `sRecovery` source. The five rules with `sRecovery` source
  fire `tau`, `fail c`, `tau`, `halt`, and `tau` respectively. Note
  `recoveryInnerObserve` collapses an inner `observe` of the recovery
  sub-behaviour to `tau` at the outer level, which is precisely why this
  rule does not break clause (i).
* Clause (ii). Four of the five `sRecovery`-sourced rules target
  `sRecovery _`; only `recoveryDone` lands in `sTask _`, and its target
  is literally `sTask (task e).init`. So every `sRecovery → sTask`
  transition is a fresh start.

Discharged by case analysis on `Monitor.step` (Phase 2d).
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior
import AutonomyProgramming.Combinators.Monitor

namespace AutonomyProgramming

/-- Monitor_OneSided (monitor one-sidedness + fresh execution, structural form).

    * Conjunct (i-sHandoff): no transition whose source is `sHandoff`
      fires an `observe` label.
    * Conjunct (i-sRecovery): no transition whose source is `sRecovery`
      fires an `observe` label.
    * Conjunct (ii): every `sRecovery → sTask` transition targets
      `sTask (task e).init` — the fresh-execution claim of CLAIMS.md §1
      Monitor_OneSided's "until the combinator has re-entered `S_task` with a fresh
      execution of `task`." -/
theorem Monitor_OneSided {Env A : Type}
    (test : Behavior Env Bool) (recovery : Behavior Env Unit)
    (task : Behavior Env A) (e : Env) :
    (∀ (ts : (task e).State) (x : Bool) (s' : Monitor.State test recovery task e),
        ¬ Monitor.step test recovery task e
            (Monitor.State.sHandoff ts) (Label.observe x) s')
    ∧
    (∀ (rs : (recovery e).State) (x : Bool) (s' : Monitor.State test recovery task e),
        ¬ Monitor.step test recovery task e
            (Monitor.State.sRecovery rs) (Label.observe x) s')
    ∧
    (∀ (rs : (recovery e).State) (ℓ : Label A) (ts : (task e).State),
        Monitor.step test recovery task e
          (Monitor.State.sRecovery rs) ℓ (Monitor.State.sTask ts) →
        ts = (task e).init) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ts x s' h
    cases h
  · intro rs x s' h
    cases h
  · intro rs ℓ ts h
    cases h
    rfl

end AutonomyProgramming
