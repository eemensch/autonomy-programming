/-
The atom (action) case of the closure direction for `Indep_quorum`
(Layer 5).

An `action`-shape LTS has only `running` and `done` states.  From
`running`, the only possible labels are `complete a`, `fail c`, and
`halt` — none of them `τ`.  From `done`, no transitions fire.  So
the LTS has zero τ-successors of every state, hence no
single-step τ-diamond and a fortiori `¬ P_quorum`.
-/

import AutonomyProgramming.Combinators.Action
import AutonomyProgramming.Bisimulation
import AutonomyProgramming.Equivalence.Invariants

namespace AutonomyProgramming
namespace Equivalence

/-- The action LTS has no τ-step from any state. -/
private theorem action_no_tau_step {Env A : Type}
    (run : Env → Action.Outcome A) (e : Env)
    (s s' : Action.State A)
    (h : (action run e).step s Label.tau s') :
    False := by
  -- Unfold the indexed step into the underlying `Action.step` form
  -- and generalise over `run e` so `cases` can rule out all
  -- constructors via the τ-label mismatch.
  have h' : Action.step A (run e) s Label.tau s' := h
  generalize hrun : run e = o at h'
  cases h'

/-- The action LTS does not satisfy `P_quorum`. -/
theorem Action_no_P_quorum {Env A : Type}
    (run : Env → Action.Outcome A) (e : Env) :
    ¬ P_quorum (action run e) := by
  intro ⟨_, _, _, _, _, hStep, _, _, _, _⟩
  exact action_no_tau_step run e _ _ hStep

end Equivalence
end AutonomyProgramming
