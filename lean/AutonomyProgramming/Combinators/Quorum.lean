/-
`quorum` -- the framework's primitive concurrency operator.

Python runtime reference: `autonomy_programming.concurrency.quorum(M, K, *bs)`.
Paper reference: Definition `def:quorum` in `main.tex` / `main_ijrr.tex`,
which replaces the prior Definitions 5.1 (Parallel) and 5.2 (Both); the
named race / join cases live in `Remark rmk:race-and-join`.

Semantics. `quorum M K [b_1, ..., b_N]` (with `N >= 1`, `1 <= M, K <= N`,
`M + K <= N + 1`) executes all sub-behaviours concurrently and
completes when `M` of them have succeeded (success quorum) or fails
when `K` have failed (failure quorum), propagating the failure that
reached the quorum (the K-th observed failure, whose code the
`childFailQuorum` rule stores; at `K = 1` this is the first failure
observed). The Python runtime commits to the same convention
(`test_quorum_propagates_quorum_reaching_failure`).
Whichever quorum is reached first determines the outcome,
and **every still-running sub-behaviour is halted immediately on the
same step** -- the framework's structural commitment that distinguishes
it from BT engines that defer cancellation by a tick.

Phase decomposition.

* **active.**  All `N` sub-behaviours running, with per-child status
  tracked by a vector indexed by child position. Either child taking
  any inner step interleaves non-deterministically.
* **drainSucc cv.**  Success quorum reached; remaining branches are
  drained (their inner labels absorbed to outer `tau`) until they all
  reach final, then outer `complete ()` fires.
* **drainFail c cv.**  Failure quorum reached, carrying the
  quorum-reaching failure cause `c`. Same drain pattern; emits outer
  `fail c`.
* **haltingAll i cv.**  External halt; sub-behaviours indexed `j >= i`
  are still being drained. Drains in left-to-right (index) order.
* **halted.**  Final state under halt.

Variadic encoding. The framework's parallel + both worked at N=2 with
bespoke phase enumerations; this file uses an index-based recursive
vector (`ChildVec`) that scales to arbitrary N. The `Parallel.lean` and
`Both.lean` LTSs remain in place; `parallel_weakBisim` and
`both_weakBisim` (in `Bisims/`) establish weak bisimilarity with
`quorum 1 1 [b1, b2]` and `quorum 2 1 [b1, b2]`, so theorems transfer
between the bespoke LTSs and these instantiations.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior

namespace AutonomyProgramming
namespace Quorum

/-- Per-child status tracked by `Quorum.State`'s active and drain phases.
    A child is `running` carrying its inner LTS state, `completed`, or
    `failed` carrying its failure cause. -/
inductive ChildStatus {Env A : Type} (b : Behavior Env A) (e : Env) where
  | running   (s : (b e).State) : ChildStatus b e
  | completed                   : ChildStatus b e
  | failed    (c : FailCode)    : ChildStatus b e

/-- The vector of per-child statuses for a list `bs` of behaviours.
    Recursively defined so each entry's status type matches that
    behaviour. -/
def ChildVec {Env A : Type} : (bs : List (Behavior Env A)) → (e : Env) → Type
  | [],        _ => Unit
  | b :: bs',  e => ChildStatus b e × ChildVec bs' e

/-- The all-running initial childvec. -/
def initVec {Env A : Type} : (bs : List (Behavior Env A)) → (e : Env) → ChildVec bs e
  | [],       _ => ()
  | b :: bs', e => (ChildStatus.running (b e).init, initVec bs' e)

/-- Lookup the status of child `i`. Prefix form (no `.method` syntax) so
    the recursion on `bs` is unambiguous to the elaborator. -/
def vget {Env A : Type} :
    (bs : List (Behavior Env A)) → (e : Env) →
    ChildVec bs e → (i : Fin bs.length) → ChildStatus (bs.get i) e
  | [],       _, _,       i        => Fin.elim0 i
  | _ :: _,   _, (s, _),  ⟨0, _⟩   => s
  | _ :: bs', e, (_, cv), ⟨i+1, h⟩ => vget bs' e cv ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- Update child `i`'s status. -/
def vset {Env A : Type} :
    (bs : List (Behavior Env A)) → (e : Env) →
    ChildVec bs e → (i : Fin bs.length) → ChildStatus (bs.get i) e → ChildVec bs e
  | [],       _, _,        i,        _ => Fin.elim0 i
  | _ :: _,   _, (_, cv),  ⟨0, _⟩,   x => (x, cv)
  | _ :: bs', e, (s, cv),  ⟨i+1, h⟩, x =>
      (s, vset bs' e cv ⟨i, Nat.lt_of_succ_lt_succ h⟩ x)

/-- Count completed children in `cv`. The inner match on the head's
    status is written explicitly, rather than via overlapping
    wildcards, so that the Lean equation compiler does not discharge
    its disjointness obligations through `propext`. -/
def succCount {Env A : Type} :
    (bs : List (Behavior Env A)) → (e : Env) → ChildVec bs e → Nat
  | [],       _, _ => 0
  | _ :: bs', e, (st, cv) =>
      match st with
      | ChildStatus.completed => 1 + succCount bs' e cv
      | ChildStatus.running _ => succCount bs' e cv
      | ChildStatus.failed _  => succCount bs' e cv

/-- Count failed children in `cv`. Explicit-nested-match form, see
    `succCount` for the rationale. -/
def failCount {Env A : Type} :
    (bs : List (Behavior Env A)) → (e : Env) → ChildVec bs e → Nat
  | [],       _, _ => 0
  | _ :: bs', e, (st, cv) =>
      match st with
      | ChildStatus.failed _  => 1 + failCount bs' e cv
      | ChildStatus.running _ => failCount bs' e cv
      | ChildStatus.completed => failCount bs' e cv

/-- Predicate: every child in `cv` is in a terminal status (i.e., no
    `running` child remains). Drain-completion rules use this to gate
    the outer terminal label. Explicit-nested-match form, see
    `succCount` for the rationale. -/
def allDone {Env A : Type} :
    (bs : List (Behavior Env A)) → (e : Env) → ChildVec bs e → Prop
  | [],       _, _ => True
  | _ :: bs', e, (st, cv) =>
      match st with
      | ChildStatus.running _ => False
      | ChildStatus.completed => allDone bs' e cv
      | ChildStatus.failed _  => allDone bs' e cv

/-- Predicate: child at index `i` cannot take a further inner step
    in `e`. Either it has already flipped to a terminal status, or it
    is `running s` with `s` itself final in the child's LTS. The halt
    drain advances to the next index when this holds; the active and
    drain phases use the explicit `childCompleteX` / `childFailX`
    rules that flip status. -/
def childAtRest {Env A : Type}
    (bs : List (Behavior Env A)) (e : Env)
    (cv : ChildVec bs e) (i : Fin bs.length) : Prop :=
  match vget bs e cv i with
  | ChildStatus.running s => ((bs.get i) e).isFinal s
  | ChildStatus.completed => True
  | ChildStatus.failed _  => True

/-- States of `quorum M K bs` in environment `e`. -/
inductive State {Env A : Type}
    (M K : Nat)
    (bs : List (Behavior Env A))
    (e : Env) : Type where
  | active     (cv : ChildVec bs e)                : State M K bs e
  | drainSucc  (cv : ChildVec bs e)                : State M K bs e
  | drainFail  (c : FailCode) (cv : ChildVec bs e) : State M K bs e
  | haltingAll (idx : Nat) (cv : ChildVec bs e)    : State M K bs e
  | halted                                         : State M K bs e

/-- Step relation for `quorum M K bs` in environment `e`.
    Outer label alphabet is `Label Unit`; per-child results are
    discarded, in keeping with the framework's choice for the
    concurrency primitive. -/
inductive step {Env A : Type}
    (M K : Nat)
    (bs : List (Behavior Env A))
    (e : Env) :
    State M K bs e → Label Unit → State M K bs e → Prop where

  -- ===== active phase =====================================================

  /-- Child `i` (running with state `s`) takes a silent step. -/
  | childTau
      (cv : ChildVec bs e)
      (i : Fin bs.length)
      (s s' : ((bs.get i) e).State) :
      vget bs e cv i = ChildStatus.running s →
      ((bs.get i) e).step s Label.tau s' →
      step M K bs e
        (State.active cv) Label.tau
        (State.active (vset bs e cv i (ChildStatus.running s')))

  /-- Child `i` fires an observation; absorbed to outer tau. -/
  | childObserve
      (cv : ChildVec bs e)
      (i : Fin bs.length)
      (s s' : ((bs.get i) e).State)
      (x : Bool) :
      vget bs e cv i = ChildStatus.running s →
      ((bs.get i) e).step s (Label.observe x) s' →
      step M K bs e
        (State.active cv) Label.tau
        (State.active (vset bs e cv i (ChildStatus.running s')))

  /-- Child `i` fires an inner halt; absorbed to outer tau.  Inner
      halts at the active phase are unusual in primitive Action
      behaviours, but combinator behaviours like `monitor` may fire
      them; this rule keeps the LTS responsive and matches Both's
      `waitRight/LeftHalt` and Parallel's `left/rightHaltInner` rules. -/
  | childHalt
      (cv : ChildVec bs e)
      (i : Fin bs.length)
      (s s' : ((bs.get i) e).State) :
      vget bs e cv i = ChildStatus.running s →
      ((bs.get i) e).step s Label.halt s' →
      step M K bs e
        (State.active cv) Label.tau
        (State.active (vset bs e cv i (ChildStatus.running s')))

  /-- Child `i` completes; with this completion the success quorum has
      not yet been reached. Stay active. -/
  | childCompleteContinue
      (cv : ChildVec bs e)
      (i : Fin bs.length)
      (s s' : ((bs.get i) e).State)
      (a : A) :
      vget bs e cv i = ChildStatus.running s →
      ((bs.get i) e).step s (Label.complete a) s' →
      succCount bs e (vset bs e cv i ChildStatus.completed) < M →
      step M K bs e
        (State.active cv) Label.tau
        (State.active (vset bs e cv i ChildStatus.completed))

  /-- Child `i` completes; success quorum reached. Transition to drain. -/
  | childCompleteQuorum
      (cv : ChildVec bs e)
      (i : Fin bs.length)
      (s s' : ((bs.get i) e).State)
      (a : A) :
      vget bs e cv i = ChildStatus.running s →
      ((bs.get i) e).step s (Label.complete a) s' →
      succCount bs e (vset bs e cv i ChildStatus.completed) ≥ M →
      step M K bs e
        (State.active cv) Label.tau
        (State.drainSucc (vset bs e cv i ChildStatus.completed))

  /-- Child `i` fails; failure quorum not yet reached. Stay active. -/
  | childFailContinue
      (cv : ChildVec bs e)
      (i : Fin bs.length)
      (s s' : ((bs.get i) e).State)
      (c : FailCode) :
      vget bs e cv i = ChildStatus.running s →
      ((bs.get i) e).step s (Label.fail c) s' →
      failCount bs e (vset bs e cv i (ChildStatus.failed c)) < K →
      step M K bs e
        (State.active cv) Label.tau
        (State.active (vset bs e cv i (ChildStatus.failed c)))

  /-- Child `i` fails; failure quorum reached. Carry `c` into the drain. -/
  | childFailQuorum
      (cv : ChildVec bs e)
      (i : Fin bs.length)
      (s s' : ((bs.get i) e).State)
      (c : FailCode) :
      vget bs e cv i = ChildStatus.running s →
      ((bs.get i) e).step s (Label.fail c) s' →
      failCount bs e (vset bs e cv i (ChildStatus.failed c)) ≥ K →
      step M K bs e
        (State.active cv) Label.tau
        (State.drainFail c (vset bs e cv i (ChildStatus.failed c)))

  /-- External halt; begin draining sub-behaviour 0 first. -/
  | haltEnter
      (cv : ChildVec bs e) :
      step M K bs e
        (State.active cv) Label.tau
        (State.haltingAll 0 cv)

  -- ===== drainSucc cv: success quorum reached, draining remaining =========

  /-- Drain step for child `i` in `drainSucc`: any inner label absorbed. -/
  | drainSuccInner
      (cv : ChildVec bs e)
      (i : Fin bs.length)
      (s s' : ((bs.get i) e).State)
      (ℓ : Label A) :
      vget bs e cv i = ChildStatus.running s →
      ((bs.get i) e).step s ℓ s' →
      step M K bs e
        (State.drainSucc cv) Label.tau
        (State.drainSucc (vset bs e cv i (ChildStatus.running s')))

  /-- Child `i` reaches an inner final state during drain; flip to
      `completed`. -/
  | drainSuccChildFinal
      (cv : ChildVec bs e)
      (i : Fin bs.length)
      (s : ((bs.get i) e).State) :
      vget bs e cv i = ChildStatus.running s →
      ((bs.get i) e).isFinal s →
      step M K bs e
        (State.drainSucc cv) Label.tau
        (State.drainSucc (vset bs e cv i ChildStatus.completed))

  /-- All remaining children have drained; fire outer completion. -/
  | drainSuccDone
      (cv : ChildVec bs e) :
      allDone bs e cv →
      step M K bs e
        (State.drainSucc cv) (Label.complete ())
        (State.drainSucc cv)

  -- ===== drainFail c cv: failure quorum reached =================

  /-- Drain step in `drainFail`. -/
  | drainFailInner
      (c : FailCode)
      (cv : ChildVec bs e)
      (i : Fin bs.length)
      (s s' : ((bs.get i) e).State)
      (ℓ : Label A) :
      vget bs e cv i = ChildStatus.running s →
      ((bs.get i) e).step s ℓ s' →
      step M K bs e
        (State.drainFail c cv) Label.tau
        (State.drainFail c (vset bs e cv i (ChildStatus.running s')))

  /-- Drain-time terminal flip in `drainFail`. -/
  | drainFailChildFinal
      (c : FailCode)
      (cv : ChildVec bs e)
      (i : Fin bs.length)
      (s : ((bs.get i) e).State) :
      vget bs e cv i = ChildStatus.running s →
      ((bs.get i) e).isFinal s →
      step M K bs e
        (State.drainFail c cv) Label.tau
        (State.drainFail c (vset bs e cv i ChildStatus.completed))

  /-- All remaining children have drained; fire stored failure. -/
  | drainFailDone
      (c : FailCode)
      (cv : ChildVec bs e) :
      allDone bs e cv →
      step M K bs e
        (State.drainFail c cv) (Label.fail c)
        (State.drainFail c cv)

  -- ===== haltingAll i cv: external halt, draining child i =================

  /-- Drain step on the currently-targeted child `i`. -/
  | haltInner
      (i : Nat)
      (cv : ChildVec bs e)
      (hi : i < bs.length)
      (s s' : ((bs.get ⟨i, hi⟩) e).State)
      (ℓ : Label A) :
      vget bs e cv ⟨i, hi⟩ = ChildStatus.running s →
      ((bs.get ⟨i, hi⟩) e).step s ℓ s' →
      step M K bs e
        (State.haltingAll i cv) Label.tau
        (State.haltingAll i (vset bs e cv ⟨i, hi⟩ (ChildStatus.running s')))

  /-- Child `i` is at rest (cannot take a further inner step); advance
      the drain to child `i + 1`. -/
  | haltAdvance
      (i : Nat)
      (cv : ChildVec bs e)
      (hi : i < bs.length) :
      childAtRest bs e cv ⟨i, hi⟩ →
      step M K bs e
        (State.haltingAll i cv) Label.tau
        (State.haltingAll (i + 1) cv)

  /-- The drain has reached past the last child; fire outer halt. The
      "all children at rest" invariant holds by induction on
      `haltAdvance`'s preconditions and is not re-stated here. -/
  | haltDone
      (i : Nat)
      (cv : ChildVec bs e) :
      i ≥ bs.length →
      step M K bs e
        (State.haltingAll i cv) Label.halt
        State.halted

  -- ===== halted: no rules ================================================

/-- The pointed LTS of `quorum M K bs` in environment `e`. -/
def lts {Env A : Type}
    (M K : Nat) (bs : List (Behavior Env A)) (e : Env) :
    PointedLTS Unit :=
  { State := State M K bs e
    step  := step M K bs e
    init  := State.active (initVec bs e) }

/-- Well-formedness predicate for `quorum`. Identical statement to the
    Python runtime check in `concurrency._validate_quorum`. -/
def Wf (M K N : Nat) : Prop :=
  N ≥ 1 ∧ 1 ≤ M ∧ M ≤ N ∧ 1 ≤ K ∧ K ≤ N ∧ M + K ≤ N + 1

/-- Dichotomy lemma. For any `cv`, either every child is at terminal
    status (`allDone`) or some child still carries a `running` inner
    state. Used by `Live_quorum` to discharge the drain phases. -/
theorem allDone_or_running {Env A : Type}
    (bs : List (Behavior Env A)) (e : Env) :
    ∀ cv : ChildVec bs e,
      allDone bs e cv
      ∨
      (∃ (i : Fin bs.length) (s : ((bs.get i) e).State),
          vget bs e cv i = ChildStatus.running s) := by
  induction bs with
  | nil =>
      intro _
      left
      trivial
  | cons _ bs' ih =>
      intro cv
      match cv with
      | (ChildStatus.running s, _) =>
          right
          exact ⟨⟨0, Nat.succ_pos _⟩, s, rfl⟩
      | (ChildStatus.completed, cv') =>
          rcases ih cv' with hAll | ⟨⟨i, hi⟩, s, hs⟩
          · left; exact hAll
          · right
            exact ⟨⟨i + 1, Nat.succ_lt_succ hi⟩, s, hs⟩
      | (ChildStatus.failed _, cv') =>
          rcases ih cv' with hAll | ⟨⟨i, hi⟩, s, hs⟩
          · left; exact hAll
          · right
            exact ⟨⟨i + 1, Nat.succ_lt_succ hi⟩, s, hs⟩

/-- For any `cv` and starting index `i₀`, either `i₀ ≥ bs.length`
    (drain is past the end) or there is some index `i ≥ i₀` such that
    child `i` is at rest *or* child `i` carries a running inner state.
    A constructive case-by-case lookup used by `Live_quorum` for the
    halt phase. -/
theorem haltingAll_step_witness {Env A : Type}
    (bs : List (Behavior Env A)) (e : Env)
    (cv : ChildVec bs e) (i : Nat) :
    i ≥ bs.length
    ∨ (∃ (hi : i < bs.length) (s : ((bs.get ⟨i, hi⟩) e).State),
        vget bs e cv ⟨i, hi⟩ = ChildStatus.running s)
    ∨ (∃ (hi : i < bs.length), childAtRest bs e cv ⟨i, hi⟩) := by
  by_cases hi : i < bs.length
  · -- i is in range; inspect vget at ⟨i, hi⟩
    cases h : vget bs e cv ⟨i, hi⟩ with
    | running s => exact Or.inr (Or.inl ⟨hi, s, h⟩)
    | completed =>
        refine Or.inr (Or.inr ⟨hi, ?_⟩)
        simp [childAtRest, h]
    | failed _ =>
        refine Or.inr (Or.inr ⟨hi, ?_⟩)
        simp [childAtRest, h]
  · left; exact Nat.le_of_not_lt hi

end Quorum

/-- `quorum M K bs`: M-of-N concurrency. -/
def quorum {Env A : Type}
    (M K : Nat) (bs : List (Behavior Env A)) : Behavior Env Unit :=
  fun e => Quorum.lts M K bs e

end AutonomyProgramming
