/-
Bind_NoReEntry — bind single-execution (no re-entry of the left argument).

CLAIMS.md §1 Bind_NoReEntry:
  "Let `b : Behavior A` and `f : A → Behavior B`. In the operational
   semantics of `bind b f`, no trace contains two disjoint sub-traces
   both corresponding to an entry into `b`. Equivalently: once `b` has
   been entered, the transition relation has no rule that re-enters `b`,
   regardless of what subsequently happens in the continuation `f result`
   — success, domain failure, or a halt arising within `f`."

The Phase 2b scaffold states Bind_NoReEntry as the *structural* form: no rule in
`Bind.step` takes an `inRight _ _` state to an `inLeft _` state.
Inspection of `Bind.step` in `Combinators/Bind.lean` shows no rule with
target `State.inLeft _` and source `State.inRight _ _`; Phase 2c will
discharge the theorem by case analysis on `Bind.step`.

Note: Bind_NoReEntry's "no disjoint sub-traces" headline from CLAIMS.md is a trace-
level reformulation of this structural claim. The Phase 2b encoding has
no formal trace object (see plan D8), so the structural form is what
Phase 2c will prove. Phase 2f paper integration will carry the trace-
level reading into the manuscript.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior
import AutonomyProgramming.Combinators.Bind

namespace AutonomyProgramming

/-- Bind_NoReEntry (bind single-execution, structural form). In `Bind.step b f e`,
    no transition leaves an `inRight _ _` state for an `inLeft _` state.
    The left argument, once exited, is never re-entered — regardless of
    what subsequently happens in `f a`.

    Proof (Phase 2c): case analysis on the step hypothesis. `Bind.step` has
    ten constructors; the five sourced from `inLeft` are eliminated by
    source-index mismatch, and the five sourced from `inRight` all target
    an `inRight` state, so the equation with `inLeft _` is absurd by
    constructor disjointness of `Bind.State`. -/
theorem Bind_NoReEntry {Env A B : Type} (b : Behavior Env A) (f : A → Behavior Env B) (e : Env) :
    ∀ (a : A) (rs : ((f a) e).State) (ℓ : Label B) (s' : Bind.State b f e),
      Bind.step b f e (Bind.State.inRight a rs) ℓ s' →
      ∀ (ls : (b e).State), s' ≠ Bind.State.inLeft ls := by
  intro a rs ℓ s' h ls heq
  cases h <;> cases heq

end AutonomyProgramming
