/-
`Behavior Env A`: a function from an environment to the pointed LTS whose
traces from `init` are the executions of the behaviour in that environment.

CLAIMS.md §0 *Behaviour / `Behavior A`*:
  "A behaviour is a function from an environment to the initial state of
   an LTS over that environment."

CLAIMS.md §0 *Memorylessness* (the R16 well-formedness condition):
  "In Lean this holds because `Behavior A` is modelled as a total function
   into a pointed LTS, with no place for per-invocation state."

Phase 2b's encoding discharges R16 structurally: since `Behavior Env A` is
a pure Lean function, it is referentially transparent, and there is no
place for per-invocation state to live. The runtime R16 enforcement in
`python/RECONCILIATION.md` becomes a type-level guarantee in Lean.
-/

import AutonomyProgramming.Basic

namespace AutonomyProgramming

/-- A behaviour over environment `Env` producing results of type `A`.
    The Phase 2 semantic commitment (§2 of CLAIMS.md): a total function
    from an environment to a pointed LTS. -/
def Behavior (Env : Type) (A : Type) : Type 1 :=
  Env → PointedLTS A

end AutonomyProgramming
