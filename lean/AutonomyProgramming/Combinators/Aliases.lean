/-
Definitional equations for the three named defined combinators of the
paper's `rmk:minimality`.

The framework's primitive set (Definition `defn:primitive-set`) consists
of eight mutually-independent combinators: `bind`, `fallback`, `quorum`,
`rSelect`, `monitor_iterate`, `timeout`, `bracket`, and `onCancel`.
Three named combinators sit outside that set as *defined* wrappers:

  parallel b₁ b₂      = quorum 1 1 [b₁, b₂]                  (race)
  both     b₁ b₂      = quorum 2 1 [b₁, b₂]                  (join)
  monitor  test rec t = monitor_iterate test rec ()
                          (fun _ => mapResult t Sum.inl)

The first two are constant-instantiation aliases.  The third uses a
single-state result-relabelling helper `mapResult` (defined here in
the `Aliases` namespace) that rewraps `task`'s `complete a` label as
`complete (Sum.inl a)` while passing every other label through
unchanged.  `mapResult` is a *defined helper*, not a primitive: it is
introduced solely to keep the definitional equation expressible as a
single LTS construction, and lives in `AutonomyProgramming.Aliases` for that
reason.  An earlier draft of this file used `bind task pureBehavior`
in place of `mapResult`; that lift exposed a spurious observable
window between the bind handoff and the pure-layer fire, which broke
observable equivalence with `Combinators/Monitor.lean`'s dedicated
LTS.  See `lean/BISIM_PLAN.md` §3.1 for the full explanation.

This file fixes the three definitional equations as **definitional Lean
artefacts**, exposed under the names `parallel_via_quorum`,
`both_via_quorum`, and `monitor_via_iterate`.  By definitional
unfolding, e.g. `parallel_via_quorum b₁ b₂ = quorum 1 1 [b₁, b₂]` is
`rfl`.

Status of the formal correspondence
-----------------------------------

The dedicated bespoke LTSs `Combinators/Parallel.lean`,
`Combinators/Both.lean`, `Combinators/Monitor.lean` are *also* in the
codebase, with their own direct proofs (`Parallel_HaltOrder`,
`Both_HaltOrder`, `Monitor_OneSided`, etc.).  The bisimulation lemmas
showing the dedicated LTSs are observably equivalent to the wrappers
defined here -- and hence that the dedicated theorems transfer to
the wrappers -- are in `AutonomyProgramming/Bisims/*.lean` (in progress per
`lean/BISIM_PLAN.md`).
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior
import AutonomyProgramming.Combinators.Quorum
import AutonomyProgramming.Combinators.MonitorIterate

namespace AutonomyProgramming
namespace Aliases

/-- States of `mapResult b f` in environment `e`.  A single
    constructor wrapping `(b e).State`: `mapResult` does not
    introduce any phase of its own. -/
inductive MapResultState {Env A : Type} (b : Behavior Env A) (e : Env)
    : Type where
  | running (s : (b e).State) : MapResultState b e

/-- Step relation of `mapResult b f` in environment `e`.  Every
    inner step of `(b e)` is mirrored at the outer level, with the
    sole rewrite that `complete a` becomes `complete (f a)`.  The
    other four label kinds (`tau`, `fail`, `observe`, `halt`) are
    type-independent and pass through unchanged.

    `MapResultState b e` is final iff its inner state is final in
    `(b e)`, because every rule below requires an outgoing inner
    step. This matches the dedicated `Monitor.sTask` post-completion
    behaviour: once `task` is at a final state, no further outer
    transitions are reachable. -/
inductive MapResultStep {Env A B : Type}
    (b : Behavior Env A) (f : A → B) (e : Env) :
    MapResultState b e → Label B → MapResultState b e → Prop where
  | tau (ts ts' : (b e).State) :
      (b e).step ts Label.tau ts' →
      MapResultStep b f e (.running ts) Label.tau (.running ts')
  | fail (ts ts' : (b e).State) (c : FailCode) :
      (b e).step ts (Label.fail c) ts' →
      MapResultStep b f e (.running ts) (Label.fail c) (.running ts')
  | observe (ts ts' : (b e).State) (x : Bool) :
      (b e).step ts (Label.observe x) ts' →
      MapResultStep b f e (.running ts) (Label.observe x) (.running ts')
  | halt (ts ts' : (b e).State) :
      (b e).step ts Label.halt ts' →
      MapResultStep b f e (.running ts) Label.halt (.running ts')
  | complete (ts ts' : (b e).State) (a : A) :
      (b e).step ts (Label.complete a) ts' →
      MapResultStep b f e (.running ts)
                          (Label.complete (f a)) (.running ts')

/-- Pointed LTS of `mapResult b f` in environment `e`. -/
def mapResultLTS {Env A B : Type}
    (b : Behavior Env A) (f : A → B) (e : Env) : PointedLTS B :=
  { State := MapResultState b e
    step  := MapResultStep b f e
    init  := .running (b e).init }

/-- `mapResult b f`: relabel `b`'s completion via `f`. Defined helper,
    not in the primitive set; introduced only to make the
    definitional equation for `monitor_via_iterate` construct a clean step
    function `Unit → Behavior Env (A ⊕ S)`.  The equation
    `monitor test rec task = monitor_iterate test rec () (λ_, mapResult task Sum.inl)`
    is `rfl` once both sides are unfolded; an observable equivalence
    with the dedicated `monitor` LTS is in `AutonomyProgramming/Bisims/`. -/
def mapResult {Env A B : Type}
    (b : Behavior Env A) (f : A → B) : Behavior Env B :=
  fun e => mapResultLTS b f e

end Aliases

/-- Definitional equation: `parallel = quorum 1 1`.

    Restricted to homogeneous sub-behaviour types
    (`Behavior Env A`).  The user-level Python `parallel` accepts
    heterogeneous types and projects through `void`; that
    projection lives in the runtime, not the formal layer.  The
    Lean definitional equation is the homogeneous one because the
    structural theorems do not depend on the heterogeneous
    surface ergonomics. -/
def parallel_via_quorum {Env A : Type}
    (b₁ b₂ : Behavior Env A) : Behavior Env Unit :=
  quorum 1 1 [b₁, b₂]

/-- Definitional equation: `both = quorum 2 1`.  Homogeneous, as for
    `parallel_via_quorum`. -/
def both_via_quorum {Env A : Type}
    (b₁ b₂ : Behavior Env A) : Behavior Env Unit :=
  quorum 2 1 [b₁, b₂]

/-- Definitional equation: `monitor = monitor_iterate ()` with the
    task lifted into a step function whose return is
    `Sum.inl a` for every completion of `task`.  The lift uses
    `Aliases.mapResult` (single-state passthrough that relabels
    `complete a` to `complete (Sum.inl a)`); see `Aliases` namespace
    docstring for why this is preferred to the earlier
    `bind task (fun a => pureBehavior (Sum.inl a))` formulation. -/
def monitor_via_iterate {Env A : Type}
    (test : Behavior Env Bool) (recovery : Behavior Env Unit)
    (task : Behavior Env A) : Behavior Env A :=
  monitor_iterate test recovery (S := Unit) ()
    (fun _ => Aliases.mapResult task Sum.inl)

/-- Sanity: `parallel_via_quorum` definitionally equals the wrapper. -/
theorem parallel_via_quorum_def {Env A : Type}
    (b₁ b₂ : Behavior Env A) :
    parallel_via_quorum b₁ b₂ = quorum 1 1 [b₁, b₂] := rfl

/-- Sanity: `both_via_quorum` definitionally equals the wrapper. -/
theorem both_via_quorum_def {Env A : Type}
    (b₁ b₂ : Behavior Env A) :
    both_via_quorum b₁ b₂ = quorum 2 1 [b₁, b₂] := rfl

/-- Sanity: `monitor_via_iterate` definitionally equals the wrapper. -/
theorem monitor_via_iterate_def {Env A : Type}
    (test : Behavior Env Bool) (recovery : Behavior Env Unit)
    (task : Behavior Env A) :
    monitor_via_iterate test recovery task =
      monitor_iterate test recovery (S := Unit) ()
        (fun _ => Aliases.mapResult task Sum.inl) :=
  rfl

end AutonomyProgramming
