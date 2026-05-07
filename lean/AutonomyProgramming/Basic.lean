/-
Core vocabulary for the Phase 2 Lean development.

Every declaration below traces to a `lean/CLAIMS.md` §0 entry. Identifiers
are kept to the minimum the `Theorems/*.lean` files need to state H, Bind_NoReEntry, Monitor_OneSided,
and Bracket_UsePhaseInvariant against the combinator step relations in `Combinators/*.lean`.

Phase 2b makes NO commitment to a trace-object encoding. The theorem
statements are expressed directly on step relations and on a bespoke
reflexive-transitive closure of the step relation (`ReachesBy` below). If
Phase 2c's Bind_NoReEntry proof demands a concrete `Trace` type, it is introduced then.
-/

namespace AutonomyProgramming

/-- Opaque taxonomy of domain-level failure codes. CLAIMS.md §0
    *Domain-level failure* does not commit to a concrete set; Phase 2b
    treats it as an abstract inhabited type and downstream phases may
    refine. -/
inductive FailCode where
  | generic : FailCode

/-- The label alphabet of the operational semantics.

    Four *observable* constructors correspond to the four label kinds
    named in CLAIMS.md §0:

    * `complete a`  — ordinary completion with a result
    * `fail code`   — domain-level failure (CLAIMS.md §0 *Domain-level failure*)
    * `observe b`   — observation of a boolean test; produced only by
                      `monitor`'s rules (CLAIMS.md §0 *Observation of test*)
    * `halt`        — external halt (CLAIMS.md §0 *Halt (event / label)*)

    A fifth *internal* constructor `tau` is introduced to carry
    phase-transition steps inside combinators that decompose into multiple
    sub-behaviour phases — e.g. `bind`'s hand-off from its left argument to
    its right, `monitor`'s `S_task → S_handoff` move on a `test`-true
    observation followed by phase entry, `bracket`'s move from `Acquire` to
    `Use` to `Release`. `tau` is a standard silent label in process-calculus
    traditions (Milner 1989, CCS). CLAIMS.md §0's four-label list should be
    read as *observable* labels; `tau` is Phase 2b's bookkeeping and will be
    surfaced in §0 during Phase 2f paper integration.
-/
inductive Label (A : Type) where
  | complete : A → Label A
  | fail     : FailCode → Label A
  | observe  : Bool → Label A
  | halt     : Label A
  | tau      : Label A

/-- Pointed labelled transition system: a bundle of states, a labelled
    step relation, and a distinguished initial state. Matches CLAIMS.md §0
    *Pointed LTS* literally (Keller 1976; Plotkin 1981). Final states are
    derived from `step` via `isFinal` below, not given as a separate
    structure field. -/
structure PointedLTS (A : Type) : Type 1 where
  State : Type
  step  : State → Label A → State → Prop
  init  : State

namespace PointedLTS

/-- A state is **final** iff no transition leaves it in this LTS's step
    relation. CLAIMS.md §0 *Final state*: "derived from `→` by the predicate
    below, not given as a separate component." -/
def isFinal {A : Type} (lts : PointedLTS A) (s : lts.State) : Prop :=
  ∀ ℓ s', ¬ lts.step s ℓ s'

/-- Reflexive-transitive closure of the step relation, ignoring labels.
    Used by Bracket_UsePhaseInvariant to state "every path from `Use r` to a terminal state of
    `bracket` passes through `Release r`." Hand-rolled rather than imported
    from Mathlib to keep Phase 2b free of the Mathlib dependency (see
    plan D3 in `mossy-gliding-swing.md`). -/
inductive ReachesBy {A : Type} (lts : PointedLTS A) : lts.State → lts.State → Prop where
  | refl (s : lts.State) : ReachesBy lts s s
  | tail {s t u : lts.State} {ℓ : Label A} :
      ReachesBy lts s t → lts.step t ℓ u → ReachesBy lts s u

/-- A state is reachable from `lts.init` iff there is a step-chain from
    `init` to it. -/
def Reachable {A : Type} (lts : PointedLTS A) (s : lts.State) : Prop :=
  ReachesBy lts lts.init s

end PointedLTS

end AutonomyProgramming
