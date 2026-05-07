/-
Minimal liveness (progress without deadlock) — `FutureWork.md` §6.4.

`Live lts` says every state of `lts` is either *final* (no outgoing
transition) or has at least one successor. Constructively this is
strictly stronger than the negation form `¬ isFinal → ∃ successor`: we
directly assert the dichotomy, so the proof does not hide an appeal to
excluded middle on the step relation.

**Scope of the framework's liveness claim.** The theorems below are
*compositional*: each states that a combinator's LTS is live *given*
liveness of its sub-behaviours. Whether any particular primitive leaf
is itself live is a property of that primitive's step relation, not of
the combinator rules. The framework makes no general claim that
arbitrary behaviours are live --- that would conflate a structural
guarantee with an extensional property of primitive semantics. Users
who introduce new primitive leaves (or wrap external LTSs as
`Behavior` values) own the liveness argument for those leaves.

**Assumption (leaf liveness).** In this development the only
primitive leaf is `action`. Its liveness is a theorem
(`Live_action`, below) and holds because `Action.step` always admits
a `halt` transition from the running state. Any future primitive
leaf must either carry a proof of `Live` (to enter the closed
primitive set) or be guarded by an explicit `Live ⟦·⟧` hypothesis
at its use site. The eventual unconditional structural theorem
(see `FutureWork.md` §6.4) will take this assumption explicitly in
its signature rather than discharge it silently.

**What this file proves.** The *conditional* form of minimal liveness
for all eleven combinators: if each sub-behaviour is live in the current
environment, the combinator's LTS is live.
  * `action`       — unconditional (leaf-liveness discharged by
                      `Action.step`'s always-available halt rule).
  * `bind`, `fallback` — conditional on both sub-behaviours.
  * `onCancel`     — conditional on task and cleanup.
  * `timeout`      — conditional on the task.
  * `bracket`      — conditional on acquire, use, and release.
  * `monitor`      — conditional on task and recovery (test oracle).
  * `monitorIterate` — conditional on each `step s` and recovery.
  * `rSelect`      — conditional on left and right (test oracle).
  * `parallel`     — conditional on both sub-behaviours.
  * `both`         — conditional on both sub-behaviours.

**What it does not prove.** The *unconditional* form — that every term
built from the primitive set is live in every environment — requires
induction over a syntactic term type and is discharged in
`Theorems/LiveTerm.lean` (`Live_term`, `Live_framework`) against the
leaf-liveness assumption.

**Note on bracket.** An earlier draft of the rule set had no
observation-forwarding rule in bracket's release phases, leaving a
structural gap: a `release` that embedded a `monitor` would leave
bracket stuck at its first `observe` label. Three rules
(`releaseNormalObserve`, `releaseFailObserve`, `releaseHaltObserve`)
were added to `Combinators/Bracket.lean` to close this gap, matching
the observation-absorption pattern used by `onCancel.cleanupObserve`
and `monitor.taskInnerObserve` — bracket is not reactive, so
observations collapse to `tau` at its outer boundary. Bracket_UsePhaseInvariant's phase-
invariant proof absorbs the new cases automatically (all observation
rules preserve the release phase).

**Role.** No downstream theorem in the development imports `Live` or
these proofs; they stand as structural sanity checks that the step
relations admit progress from every non-final state. Each proof is a
direct case analysis on the combinator's step rules, with no reliance
on LemmaH or on Bind_NoReEntry–Fallback_NoReEntry.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior
import AutonomyProgramming.Combinators.Action
import AutonomyProgramming.Combinators.Bind
import AutonomyProgramming.Combinators.Fallback
import AutonomyProgramming.Combinators.OnCancel
import AutonomyProgramming.Combinators.Timeout
import AutonomyProgramming.Combinators.Bracket
import AutonomyProgramming.Combinators.Monitor
import AutonomyProgramming.Combinators.MonitorIterate
import AutonomyProgramming.Combinators.RSelect
import AutonomyProgramming.Combinators.Parallel
import AutonomyProgramming.Combinators.Both
import AutonomyProgramming.Combinators.Quorum

namespace AutonomyProgramming

/-- Minimal liveness of a pointed LTS. Every state is either final
    (no outgoing transition) or has at least one successor. -/
def Live {A : Type} (lts : PointedLTS A) : Prop :=
  ∀ s : lts.State, lts.isFinal s ∨ ∃ ℓ s', lts.step s ℓ s'

/-- `action`'s LTS is unconditionally live. From `running`, a halt
    transition is always available (regardless of outcome); from `done`,
    no rule fires. -/
theorem Live_action {Env A : Type} (run : Env → Action.Outcome A) (e : Env) :
    Live (Action.lts run e) := by
  intro s
  cases s with
  | running =>
      exact Or.inr ⟨Label.halt, Action.State.done, Action.step.halt (run e)⟩
  | done =>
      apply Or.inl
      intro ℓ s' h
      -- h : (Action.lts run e).step Action.State.done ℓ s'
      -- reduces to Action.step A (run e) Action.State.done ℓ s'
      have h' : Action.step A (run e) Action.State.done ℓ s' := h
      generalize hrun : run e = o at h'
      cases h'

/-- `bind b f` is live whenever `b` is live in `e` and `f a` is live in
    `e` for every `a : A`. The forwarding rules of `bind` cover every
    inner label kind, so each sub-successor yields an outer successor. -/
theorem Live_bind {Env A B : Type}
    (b : Behavior Env A) (f : A → Behavior Env B) (e : Env)
    (hb : Live (b e))
    (hf : ∀ a : A, Live ((f a) e)) :
    Live (Bind.lts b f e) := by
  intro s
  cases s with
  | inLeft ls =>
      rcases hb ls with hFin | ⟨ℓ, ls', hs⟩
      · apply Or.inl
        intro ℓ' s' h
        cases h with
        | leftTau _ _ hs' => exact hFin Label.tau _ hs'
        | leftHalt _ _ hs' => exact hFin Label.halt _ hs'
        | leftFail _ _ c hs' => exact hFin (Label.fail c) _ hs'
        | leftObserve _ _ x hs' => exact hFin (Label.observe x) _ hs'
        | handoff _ _ a hs' => exact hFin (Label.complete a) _ hs'
      · apply Or.inr
        cases ℓ with
        | complete a =>
            exact ⟨Label.tau, _, Bind.step.handoff ls ls' a hs⟩
        | fail c =>
            exact ⟨Label.fail c, _, Bind.step.leftFail ls ls' c hs⟩
        | observe x =>
            exact ⟨Label.observe x, _, Bind.step.leftObserve ls ls' x hs⟩
        | halt =>
            exact ⟨Label.halt, _, Bind.step.leftHalt ls ls' hs⟩
        | tau =>
            exact ⟨Label.tau, _, Bind.step.leftTau ls ls' hs⟩
  | inRight a rs =>
      rcases hf a rs with hFin | ⟨ℓ, rs', hs⟩
      · apply Or.inl
        intro ℓ' s' h
        cases h with
        | rightTau _ _ _ hs' => exact hFin Label.tau _ hs'
        | rightHalt _ _ _ hs' => exact hFin Label.halt _ hs'
        | rightFail _ _ _ c hs' => exact hFin (Label.fail c) _ hs'
        | rightObserve _ _ _ x hs' => exact hFin (Label.observe x) _ hs'
        | complete _ _ _ bResult hs' => exact hFin (Label.complete bResult) _ hs'
      · apply Or.inr
        cases ℓ with
        | complete bResult =>
            exact ⟨Label.complete bResult, _,
                   Bind.step.complete a rs rs' bResult hs⟩
        | fail c =>
            exact ⟨Label.fail c, _, Bind.step.rightFail a rs rs' c hs⟩
        | observe x =>
            exact ⟨Label.observe x, _, Bind.step.rightObserve a rs rs' x hs⟩
        | halt =>
            exact ⟨Label.halt, _, Bind.step.rightHalt a rs rs' hs⟩
        | tau =>
            exact ⟨Label.tau, _, Bind.step.rightTau a rs rs' hs⟩

/-- `fallback p q` is live whenever `p` is live in `e` and `q` is live
    in `e`. A domain-failure sub-step is caught (fires the `catchFailure`
    rule at `tau`); every other label has a matching forwarding rule. -/
theorem Live_fallback {Env A : Type}
    (p q : Behavior Env A) (e : Env)
    (hp : Live (p e))
    (hq : Live (q e)) :
    Live (Fallback.lts p q e) := by
  intro s
  cases s with
  | inFirst ls =>
      rcases hp ls with hFin | ⟨ℓ, ls', hs⟩
      · apply Or.inl
        intro ℓ' s' h
        cases h with
        | firstTau _ _ hs' => exact hFin Label.tau _ hs'
        | firstHalt _ _ hs' => exact hFin Label.halt _ hs'
        | firstObserve _ _ x hs' => exact hFin (Label.observe x) _ hs'
        | firstComplete _ _ a hs' => exact hFin (Label.complete a) _ hs'
        | catchFailure _ _ c hs' => exact hFin (Label.fail c) _ hs'
      · apply Or.inr
        cases ℓ with
        | complete a =>
            exact ⟨Label.complete a, _, Fallback.step.firstComplete ls ls' a hs⟩
        | fail c =>
            exact ⟨Label.tau, _, Fallback.step.catchFailure ls ls' c hs⟩
        | observe x =>
            exact ⟨Label.observe x, _, Fallback.step.firstObserve ls ls' x hs⟩
        | halt =>
            exact ⟨Label.halt, _, Fallback.step.firstHalt ls ls' hs⟩
        | tau =>
            exact ⟨Label.tau, _, Fallback.step.firstTau ls ls' hs⟩
  | inSecond rs =>
      rcases hq rs with hFin | ⟨ℓ, rs', hs⟩
      · apply Or.inl
        intro ℓ' s' h
        cases h with
        | secondTau _ _ hs' => exact hFin Label.tau _ hs'
        | secondHalt _ _ hs' => exact hFin Label.halt _ hs'
        | secondObserve _ _ x hs' => exact hFin (Label.observe x) _ hs'
        | secondComplete _ _ a hs' => exact hFin (Label.complete a) _ hs'
        | secondFail _ _ c hs' => exact hFin (Label.fail c) _ hs'
      · apply Or.inr
        cases ℓ with
        | complete a =>
            exact ⟨Label.complete a, _, Fallback.step.secondComplete rs rs' a hs⟩
        | fail c =>
            exact ⟨Label.fail c, _, Fallback.step.secondFail rs rs' c hs⟩
        | observe x =>
            exact ⟨Label.observe x, _, Fallback.step.secondObserve rs rs' x hs⟩
        | halt =>
            exact ⟨Label.halt, _, Fallback.step.secondHalt rs rs' hs⟩
        | tau =>
            exact ⟨Label.tau, _, Fallback.step.secondTau rs rs' hs⟩

/-- `timeout bhvr` is live whenever `bhvr` is live in `e`. The non-
    deterministic `timeoutFire` rule guarantees a successor from
    `inTask ts` whenever the inner task is non-final; if `ts` is final,
    no outer rule applies (all `taskXxx` rules need an inner step; the
    `timeoutFire` rule's guard fails). `timedOut` has no outgoing rules. -/
theorem Live_timeout {Env A : Type}
    (bhvr : Behavior Env A) (e : Env)
    (hb : Live (bhvr e)) :
    Live (Timeout.lts bhvr e) := by
  intro s
  cases s with
  | inTask ts =>
      rcases hb ts with hFin | ⟨_, _, hs⟩
      · apply Or.inl
        intro ℓ' s' h
        cases h with
        | taskTau _ _ hs' => exact hFin Label.tau _ hs'
        | taskComplete _ _ a hs' => exact hFin (Label.complete a) _ hs'
        | taskFail _ _ c hs' => exact hFin (Label.fail c) _ hs'
        | taskHalt _ _ hs' => exact hFin Label.halt _ hs'
        | taskObserve _ _ x hs' => exact hFin (Label.observe x) _ hs'
        | timeoutFire _ hGuard => exact hGuard hFin
      · apply Or.inr
        exact ⟨Label.complete Option.none, Timeout.State.timedOut,
               Timeout.step.timeoutFire ts (fun hFin => hFin _ _ hs)⟩
  | timedOut =>
      apply Or.inl
      intro ℓ s' h
      cases h

/-- `onCancel bhvr cleanup` is live whenever `bhvr` is live in `e` and
    `cleanup` is live in `e`. The `taskHalt` rule fires whenever the
    inner task is non-final, giving a successor from `inTask ts`; the
    cleanup phase forwards every inner label kind. -/
theorem Live_onCancel {Env A : Type}
    (bhvr : Behavior Env A) (cleanup : Behavior Env Unit) (e : Env)
    (hb : Live (bhvr e))
    (hc : Live (cleanup e)) :
    Live (OnCancel.lts bhvr cleanup e) := by
  intro s
  cases s with
  | inTask ts =>
      rcases hb ts with hFin | ⟨_, _, hs⟩
      · apply Or.inl
        intro ℓ' s' h
        cases h with
        | taskTau _ _ hs' => exact hFin Label.tau _ hs'
        | taskComplete _ _ a hs' => exact hFin (Label.complete a) _ hs'
        | taskFail _ _ c hs' => exact hFin (Label.fail c) _ hs'
        | taskObserve _ _ x hs' => exact hFin (Label.observe x) _ hs'
        | taskHalt _ hGuard => exact hGuard hFin
      · apply Or.inr
        exact ⟨Label.tau, OnCancel.State.inCleanup (cleanup e).init,
               OnCancel.step.taskHalt ts (fun hFin => hFin _ _ hs)⟩
  | inCleanup cs =>
      rcases hc cs with hFin | ⟨ℓ, cs', hs⟩
      · apply Or.inl
        intro ℓ' s' h
        cases h with
        | cleanupTau _ _ hs' => exact hFin Label.tau _ hs'
        | cleanupDone _ _ hs' => exact hFin (Label.complete ()) _ hs'
        | cleanupFail _ _ c hs' => exact hFin (Label.fail c) _ hs'
        | cleanupHalt _ _ hs' => exact hFin Label.halt _ hs'
        | cleanupObserve _ _ x hs' => exact hFin (Label.observe x) _ hs'
      · apply Or.inr
        cases ℓ with
        | complete u =>
            exact ⟨Label.halt, _, OnCancel.step.cleanupDone cs cs'
                   (by cases u; exact hs)⟩
        | fail c =>
            exact ⟨Label.halt, _, OnCancel.step.cleanupFail cs cs' c hs⟩
        | observe x =>
            exact ⟨Label.tau, _, OnCancel.step.cleanupObserve cs cs' x hs⟩
        | halt =>
            exact ⟨Label.halt, _, OnCancel.step.cleanupHalt cs cs' hs⟩
        | tau =>
            exact ⟨Label.tau, _, OnCancel.step.cleanupTau cs cs' hs⟩

/-- `bracket acquire release use` is live whenever `acquire`, each
    `use r`, and each `release r` are live in `e`. Every bracket phase
    has a forwarding rule for every inner label kind; the release
    phases additionally suppress release-side failure/halt and fire
    the stored exit cause (Bracket_UsePhaseInvariant′ Choice A). Release-phase observations
    are absorbed to `tau` by the rules `releaseNormalObserve`,
    `releaseFailObserve`, `releaseHaltObserve`. -/
theorem Live_bracket {Env R A : Type}
    (acquire : Behavior Env R) (release : R → Behavior Env Unit)
    (use : R → Behavior Env A) (e : Env)
    (hAcq : Live (acquire e))
    (hUse : ∀ r : R, Live ((use r) e))
    (hRel : ∀ r : R, Live ((release r) e)) :
    Live (Bracket.lts acquire use release e) := by
  intro s
  cases s with
  | inAcquire as =>
      rcases hAcq as with hFin | ⟨ℓ, as', hs⟩
      · apply Or.inl
        intro ℓ' s' h
        cases h with
        | acquireTau _ _ hs' => exact hFin Label.tau _ hs'
        | acquireHalt _ _ hs' => exact hFin Label.halt _ hs'
        | acquireFail _ _ c hs' => exact hFin (Label.fail c) _ hs'
        | acquireInnerObserve _ _ x hs' => exact hFin (Label.observe x) _ hs'
        | acquireDone _ _ r hs' => exact hFin (Label.complete r) _ hs'
      · apply Or.inr
        cases ℓ with
        | complete r =>
            exact ⟨Label.tau, _, Bracket.step.acquireDone as as' r hs⟩
        | fail c =>
            exact ⟨Label.fail c, _, Bracket.step.acquireFail as as' c hs⟩
        | observe x =>
            exact ⟨Label.observe x, _,
                   Bracket.step.acquireInnerObserve as as' x hs⟩
        | halt =>
            exact ⟨Label.halt, _, Bracket.step.acquireHalt as as' hs⟩
        | tau =>
            exact ⟨Label.tau, _, Bracket.step.acquireTau as as' hs⟩
  | inUse r us =>
      rcases hUse r us with hFin | ⟨ℓ, us', hs⟩
      · apply Or.inl
        intro ℓ' s' h
        cases h with
        | useTau _ _ _ hs' => exact hFin Label.tau _ hs'
        | useInnerObserve _ _ _ x hs' => exact hFin (Label.observe x) _ hs'
        | useComplete _ _ _ a hs' => exact hFin (Label.complete a) _ hs'
        | useFail _ _ _ c hs' => exact hFin (Label.fail c) _ hs'
        | useHalt _ _ _ hs' => exact hFin Label.halt _ hs'
      · apply Or.inr
        cases ℓ with
        | complete a =>
            exact ⟨Label.tau, _, Bracket.step.useComplete r us us' a hs⟩
        | fail c =>
            exact ⟨Label.tau, _, Bracket.step.useFail r us us' c hs⟩
        | observe x =>
            exact ⟨Label.observe x, _,
                   Bracket.step.useInnerObserve r us us' x hs⟩
        | halt =>
            exact ⟨Label.tau, _, Bracket.step.useHalt r us us' hs⟩
        | tau =>
            exact ⟨Label.tau, _, Bracket.step.useTau r us us' hs⟩
  | inReleaseNormal r a rs =>
      rcases hRel r rs with hFin | ⟨ℓ, rs', hs⟩
      · apply Or.inl
        intro ℓ' s' h
        cases h with
        | releaseNormalTau _ _ _ _ hs' => exact hFin Label.tau _ hs'
        | releaseNormalObserve _ _ _ _ x hs' => exact hFin (Label.observe x) _ hs'
        | releaseNormalDone _ _ _ _ hs' => exact hFin (Label.complete ()) _ hs'
        | releaseNormalFail _ _ _ _ c' hs' => exact hFin (Label.fail c') _ hs'
        | releaseNormalHalt _ _ _ _ hs' => exact hFin Label.halt _ hs'
      · apply Or.inr
        cases ℓ with
        | complete u =>
            exact ⟨Label.complete a, _, Bracket.step.releaseNormalDone r a rs rs'
                   (by cases u; exact hs)⟩
        | fail c' =>
            exact ⟨Label.complete a, _,
                   Bracket.step.releaseNormalFail r a rs rs' c' hs⟩
        | observe x =>
            exact ⟨Label.tau, _,
                   Bracket.step.releaseNormalObserve r a rs rs' x hs⟩
        | halt =>
            exact ⟨Label.complete a, _,
                   Bracket.step.releaseNormalHalt r a rs rs' hs⟩
        | tau =>
            exact ⟨Label.tau, _, Bracket.step.releaseNormalTau r a rs rs' hs⟩
  | inReleaseFail r c rs =>
      rcases hRel r rs with hFin | ⟨ℓ, rs', hs⟩
      · apply Or.inl
        intro ℓ' s' h
        cases h with
        | releaseFailTau _ _ _ _ hs' => exact hFin Label.tau _ hs'
        | releaseFailObserve _ _ _ _ x hs' => exact hFin (Label.observe x) _ hs'
        | releaseFailDone _ _ _ _ hs' => exact hFin (Label.complete ()) _ hs'
        | releaseFailFail _ _ _ _ c' hs' => exact hFin (Label.fail c') _ hs'
        | releaseFailHalt _ _ _ _ hs' => exact hFin Label.halt _ hs'
      · apply Or.inr
        cases ℓ with
        | complete u =>
            exact ⟨Label.fail c, _, Bracket.step.releaseFailDone r c rs rs'
                   (by cases u; exact hs)⟩
        | fail c' =>
            exact ⟨Label.fail c, _,
                   Bracket.step.releaseFailFail r c rs rs' c' hs⟩
        | observe x =>
            exact ⟨Label.tau, _,
                   Bracket.step.releaseFailObserve r c rs rs' x hs⟩
        | halt =>
            exact ⟨Label.fail c, _,
                   Bracket.step.releaseFailHalt r c rs rs' hs⟩
        | tau =>
            exact ⟨Label.tau, _, Bracket.step.releaseFailTau r c rs rs' hs⟩
  | inReleaseHalt r rs =>
      rcases hRel r rs with hFin | ⟨ℓ, rs', hs⟩
      · apply Or.inl
        intro ℓ' s' h
        cases h with
        | releaseHaltTau _ _ _ hs' => exact hFin Label.tau _ hs'
        | releaseHaltObserve _ _ _ x hs' => exact hFin (Label.observe x) _ hs'
        | releaseHaltDone _ _ _ hs' => exact hFin (Label.complete ()) _ hs'
        | releaseHaltFail _ _ _ c' hs' => exact hFin (Label.fail c') _ hs'
        | releaseHaltHalt _ _ _ hs' => exact hFin Label.halt _ hs'
      · apply Or.inr
        cases ℓ with
        | complete u =>
            exact ⟨Label.halt, _, Bracket.step.releaseHaltDone r rs rs'
                   (by cases u; exact hs)⟩
        | fail c' =>
            exact ⟨Label.halt, _,
                   Bracket.step.releaseHaltFail r rs rs' c' hs⟩
        | observe x =>
            exact ⟨Label.tau, _,
                   Bracket.step.releaseHaltObserve r rs rs' x hs⟩
        | halt =>
            exact ⟨Label.halt, _,
                   Bracket.step.releaseHaltHalt r rs rs' hs⟩
        | tau =>
            exact ⟨Label.tau, _, Bracket.step.releaseHaltTau r rs rs' hs⟩

/-- `monitor test recovery task` is live whenever `task` is live in `e` and
    `recovery` is live in `e`. `test` is an oracle (monitor's step relation
    does not destructure it), so it imposes no hypothesis. From `sTask ts`:
    if `ts` is task-final, every outer rule needs either an inner step or
    the `¬ isFinal` guard, so the state is monitor-final; if `ts` has a
    successor, `observeFalse` fires. From `sHandoff ts`: either
    `handoffInner` (inner step) or `handoffDone` (task-final) always fires,
    so handoff states are never outer-final. From `sRecovery rs`: each
    inner label kind maps to a matching outer rule; recovery-complete uses
    `recoveryDone` with `cases u` for the `Unit` result. -/
theorem Live_monitor {Env A : Type}
    (test : Behavior Env Bool) (recovery : Behavior Env Unit)
    (task : Behavior Env A) (e : Env)
    (hTask : Live (task e))
    (hRec  : Live (recovery e)) :
    Live (Monitor.lts test recovery task e) := by
  intro s
  cases s with
  | sTask ts =>
      rcases hTask ts with hFin | ⟨_, _, hs⟩
      · apply Or.inl
        intro ℓ' s' h
        cases h with
        | taskTau _ _ hs' => exact hFin Label.tau _ hs'
        | taskFail _ _ c hs' => exact hFin (Label.fail c) _ hs'
        | taskInnerObserve _ _ x hs' => exact hFin (Label.observe x) _ hs'
        | taskHalt _ _ hs' => exact hFin Label.halt _ hs'
        | taskComplete _ _ a hs' => exact hFin (Label.complete a) _ hs'
        | observeFalse _ hGuard => exact hGuard hFin
        | observeTrue _ hGuard => exact hGuard hFin
      · apply Or.inr
        exact ⟨Label.observe false, _,
               Monitor.step.observeFalse ts (fun hFin => hFin _ _ hs)⟩
  | sHandoff ts =>
      apply Or.inr
      rcases hTask ts with hFin | ⟨ℓ, ts', hs⟩
      · exact ⟨Label.tau, _, Monitor.step.handoffDone ts hFin⟩
      · exact ⟨Label.tau, _, Monitor.step.handoffInner ts ts' ℓ hs⟩
  | sRecovery rs =>
      rcases hRec rs with hFin | ⟨ℓ, rs', hs⟩
      · apply Or.inl
        intro ℓ' s' h
        cases h with
        | recoveryTau _ _ hs' => exact hFin Label.tau _ hs'
        | recoveryFail _ _ c hs' => exact hFin (Label.fail c) _ hs'
        | recoveryInnerObserve _ _ x hs' => exact hFin (Label.observe x) _ hs'
        | recoveryHalt _ _ hs' => exact hFin Label.halt _ hs'
        | recoveryDone _ _ hs' => exact hFin (Label.complete ()) _ hs'
      · apply Or.inr
        cases ℓ with
        | complete u =>
            exact ⟨Label.tau, _, Monitor.step.recoveryDone rs rs'
                   (by cases u; exact hs)⟩
        | fail c =>
            exact ⟨Label.fail c, _, Monitor.step.recoveryFail rs rs' c hs⟩
        | observe x =>
            exact ⟨Label.tau, _, Monitor.step.recoveryInnerObserve rs rs' x hs⟩
        | halt =>
            exact ⟨Label.halt, _, Monitor.step.recoveryHalt rs rs' hs⟩
        | tau =>
            exact ⟨Label.tau, _, Monitor.step.recoveryTau rs rs' hs⟩

/-- `monitor_iterate test recovery step` is live whenever each `step s` is
    live in `e` and `recovery` is live in `e`. `test` is an oracle. The
    proof mirrors `Live_monitor`, parametric in the checkpoint `s : S`. -/
theorem Live_monitorIterate {Env A S : Type}
    (test : Behavior Env Bool) (recovery : Behavior Env Unit)
    (stp : S → Behavior Env (A ⊕ S)) (e : Env) (initial : S)
    (hStep : ∀ s : S, Live ((stp s) e))
    (hRec  : Live (recovery e)) :
    Live (MonitorIterate.lts test recovery stp e initial) := by
  intro s
  cases s with
  | sStep s ts =>
      rcases hStep s ts with hFin | ⟨_, _, hs⟩
      · apply Or.inl
        intro ℓ' s' h
        cases h with
        | stepTau _ _ _ hs' => exact hFin Label.tau _ hs'
        | stepFail _ _ _ c hs' => exact hFin (Label.fail c) _ hs'
        | stepInnerObserve _ _ _ x hs' => exact hFin (Label.observe x) _ hs'
        | stepHalt _ _ _ hs' => exact hFin Label.halt _ hs'
        | stepDone _ _ _ a hs' =>
            exact hFin (Label.complete (Sum.inl a)) _ hs'
        | stepContinue _ _ _ s'' hs' =>
            exact hFin (Label.complete (Sum.inr s'')) _ hs'
        | observeFalse _ _ hGuard => exact hGuard hFin
        | observeTrue _ _ hGuard => exact hGuard hFin
      · apply Or.inr
        exact ⟨Label.observe false, _,
               MonitorIterate.step_rel.observeFalse s ts
                 (fun hFin => hFin _ _ hs)⟩
  | sHandoff s ts =>
      apply Or.inr
      rcases hStep s ts with hFin | ⟨ℓ, ts', hs⟩
      · exact ⟨Label.tau, _,
               MonitorIterate.step_rel.handoffDone s ts hFin⟩
      · exact ⟨Label.tau, _,
               MonitorIterate.step_rel.handoffInner s ts ts' ℓ hs⟩
  | sRecovery s rs =>
      rcases hRec rs with hFin | ⟨ℓ, rs', hs⟩
      · apply Or.inl
        intro ℓ' s' h
        cases h with
        | recoveryTau _ _ _ hs' => exact hFin Label.tau _ hs'
        | recoveryFail _ _ _ c hs' => exact hFin (Label.fail c) _ hs'
        | recoveryInnerObserve _ _ _ x hs' => exact hFin (Label.observe x) _ hs'
        | recoveryHalt _ _ _ hs' => exact hFin Label.halt _ hs'
        | recoveryDone _ _ _ hs' => exact hFin (Label.complete ()) _ hs'
      · apply Or.inr
        cases ℓ with
        | complete u =>
            exact ⟨Label.tau, _, MonitorIterate.step_rel.recoveryDone s rs rs'
                   (by cases u; exact hs)⟩
        | fail c =>
            exact ⟨Label.fail c, _,
                   MonitorIterate.step_rel.recoveryFail s rs rs' c hs⟩
        | observe x =>
            exact ⟨Label.tau, _,
                   MonitorIterate.step_rel.recoveryInnerObserve s rs rs' x hs⟩
        | halt =>
            exact ⟨Label.halt, _,
                   MonitorIterate.step_rel.recoveryHalt s rs rs' hs⟩
        | tau =>
            exact ⟨Label.tau, _,
                   MonitorIterate.step_rel.recoveryTau s rs rs' hs⟩

/-- `rSelect test left right` is live whenever `left` and `right` are live
    in `e`. `test` is an oracle. From active phases (`inLeft` / `inRight`):
    if the inner branch is final, all outer rules fail (inner-step or
    non-final guard); if non-final, `observeTrueLeft` / `observeFalseRight`
    fires. Handoff phases (`inHandoffLeft` / `inHandoffRight`) always have
    a successor: `handoff*Inner` on inner step or `handoff*Done` on
    inner-final. -/
theorem Live_rSelect {Env A : Type}
    (test : Behavior Env Bool) (left right : Behavior Env A) (e : Env)
    (hLeft  : Live (left e))
    (hRight : Live (right e)) :
    Live (RSelect.lts test left right e) := by
  intro s
  cases s with
  | inLeft ls =>
      rcases hLeft ls with hFin | ⟨_, _, hs⟩
      · apply Or.inl
        intro ℓ' s' h
        cases h with
        | leftTau _ _ hs' => exact hFin Label.tau _ hs'
        | leftComplete _ _ a hs' => exact hFin (Label.complete a) _ hs'
        | leftFail _ _ c hs' => exact hFin (Label.fail c) _ hs'
        | leftHalt _ _ hs' => exact hFin Label.halt _ hs'
        | leftInnerObserve _ _ x hs' => exact hFin (Label.observe x) _ hs'
        | observeTrueLeft _ hGuard => exact hGuard hFin
        | observeFalseLeft _ hGuard => exact hGuard hFin
      · apply Or.inr
        exact ⟨Label.observe true, _,
               RSelect.step.observeTrueLeft ls (fun hFin => hFin _ _ hs)⟩
  | inHandoffLeft ls =>
      apply Or.inr
      rcases hLeft ls with hFin | ⟨ℓ, ls', hs⟩
      · exact ⟨Label.tau, _, RSelect.step.handoffLeftDone ls hFin⟩
      · exact ⟨Label.tau, _, RSelect.step.handoffLeftInner ls ls' ℓ hs⟩
  | inRight rs =>
      rcases hRight rs with hFin | ⟨_, _, hs⟩
      · apply Or.inl
        intro ℓ' s' h
        cases h with
        | rightTau _ _ hs' => exact hFin Label.tau _ hs'
        | rightComplete _ _ a hs' => exact hFin (Label.complete a) _ hs'
        | rightFail _ _ c hs' => exact hFin (Label.fail c) _ hs'
        | rightHalt _ _ hs' => exact hFin Label.halt _ hs'
        | rightInnerObserve _ _ x hs' => exact hFin (Label.observe x) _ hs'
        | observeTrueRight _ hGuard => exact hGuard hFin
        | observeFalseRight _ hGuard => exact hGuard hFin
      · apply Or.inr
        exact ⟨Label.observe false, _,
               RSelect.step.observeFalseRight rs (fun hFin => hFin _ _ hs)⟩
  | inHandoffRight rs =>
      apply Or.inr
      rcases hRight rs with hFin | ⟨ℓ, rs', hs⟩
      · exact ⟨Label.tau, _, RSelect.step.handoffRightDone rs hFin⟩
      · exact ⟨Label.tau, _, RSelect.step.handoffRightInner rs rs' ℓ hs⟩

/-- `parallel b1 b2` is live whenever both `b1` and `b2` are live in `e`.
    `racing` always has a successor via the unconditional `haltEnter` rule.
    The six drain phases (`leftWonOk`, `leftWonFail`, `rightWonOk`,
    `rightWonFail`, `haltingLeft`, `haltingRight`) each admit both an
    `Inner` rule (fires on sub-step) and a `Done` rule (fires on
    sub-final), so they are never outer-final given sub-liveness. The
    sole outer-final state is `halted`, which has no outgoing rules. -/
theorem Live_parallel {Env A B : Type}
    (b1 : Behavior Env A) (b2 : Behavior Env B) (e : Env)
    (h1 : Live (b1 e))
    (h2 : Live (b2 e)) :
    Live (Parallel.lts b1 b2 e) := by
  intro s
  cases s with
  | racing ls rs =>
      apply Or.inr
      exact ⟨Label.tau, _, Parallel.step.haltEnter ls rs⟩
  | leftWonOk rs =>
      apply Or.inr
      rcases h2 rs with hFin | ⟨ℓ, rs', hs⟩
      · exact ⟨Label.complete (), _, Parallel.step.drainRightOkDone rs hFin⟩
      · exact ⟨Label.tau, _, Parallel.step.drainRightOkInner rs rs' ℓ hs⟩
  | leftWonFail c rs =>
      apply Or.inr
      rcases h2 rs with hFin | ⟨ℓ, rs', hs⟩
      · exact ⟨Label.fail c, _, Parallel.step.drainRightFailDone c rs hFin⟩
      · exact ⟨Label.tau, _, Parallel.step.drainRightFailInner c rs rs' ℓ hs⟩
  | rightWonOk ls =>
      apply Or.inr
      rcases h1 ls with hFin | ⟨ℓ, ls', hs⟩
      · exact ⟨Label.complete (), _, Parallel.step.drainLeftOkDone ls hFin⟩
      · exact ⟨Label.tau, _, Parallel.step.drainLeftOkInner ls ls' ℓ hs⟩
  | rightWonFail c ls =>
      apply Or.inr
      rcases h1 ls with hFin | ⟨ℓ, ls', hs⟩
      · exact ⟨Label.fail c, _, Parallel.step.drainLeftFailDone c ls hFin⟩
      · exact ⟨Label.tau, _, Parallel.step.drainLeftFailInner c ls ls' ℓ hs⟩
  | haltingLeft ls rs =>
      apply Or.inr
      rcases h1 ls with hFin | ⟨ℓ, ls', hs⟩
      · exact ⟨Label.tau, _, Parallel.step.haltLeftDone ls rs hFin⟩
      · exact ⟨Label.tau, _, Parallel.step.haltLeftInner ls ls' rs ℓ hs⟩
  | haltingRight rs =>
      apply Or.inr
      rcases h2 rs with hFin | ⟨ℓ, rs', hs⟩
      · exact ⟨Label.halt, _, Parallel.step.haltRightDone rs hFin⟩
      · exact ⟨Label.tau, _, Parallel.step.haltRightInner rs rs' ℓ hs⟩
  | halted =>
      apply Or.inl
      intro ℓ s' h
      cases h

/-- `both b1 b2` is live whenever both `b1` and `b2` are live in `e`.
    `running` always has a successor via the unconditional `haltEnter`
    rule. The two wait-states (`leftDoneOk`, `rightDoneOk`) have no
    `Done` rule — they are outer-final exactly when the still-running
    branch is inner-final, and outer-non-final via a label-appropriate
    forwarding rule otherwise. The four drain phases admit Inner+Done
    rules. `halted` is outer-final (no rules). -/
theorem Live_both {Env A B : Type}
    (b1 : Behavior Env A) (b2 : Behavior Env B) (e : Env)
    (h1 : Live (b1 e))
    (h2 : Live (b2 e)) :
    Live (Both.lts b1 b2 e) := by
  intro s
  cases s with
  | running ls rs =>
      apply Or.inr
      exact ⟨Label.tau, _, Both.step.haltEnter ls rs⟩
  | leftDoneOk rs =>
      -- haltEnterFromLeftDoneOk fires unconditionally from leftDoneOk.
      apply Or.inr
      exact ⟨Label.tau, _, Both.step.haltEnterFromLeftDoneOk rs⟩
  | rightDoneOk ls =>
      apply Or.inr
      exact ⟨Label.tau, _, Both.step.haltEnterFromRightDoneOk ls⟩
  | leftFailed c rs =>
      apply Or.inr
      rcases h2 rs with hFin | ⟨ℓ, rs', hs⟩
      · exact ⟨Label.fail c, _, Both.step.drainRightFailDone c rs hFin⟩
      · exact ⟨Label.tau, _,
               Both.step.drainRightFailInner c rs rs' ℓ hs⟩
  | rightFailed c ls =>
      apply Or.inr
      rcases h1 ls with hFin | ⟨ℓ, ls', hs⟩
      · exact ⟨Label.fail c, _, Both.step.drainLeftFailDone c ls hFin⟩
      · exact ⟨Label.tau, _,
               Both.step.drainLeftFailInner c ls ls' ℓ hs⟩
  | bothCompleted =>
      apply Or.inr
      exact ⟨Label.complete (), _, Both.step.bothCompletedFire⟩
  | haltAfterRightDone ls =>
      apply Or.inr
      rcases h1 ls with hFin | ⟨ℓ, ls', hs⟩
      · exact ⟨Label.halt, _, Both.step.haltAfterRightDoneDone ls hFin⟩
      · exact ⟨Label.tau, _,
               Both.step.haltAfterRightDoneInner ls ls' ℓ hs⟩
  | leftBothFailed c =>
      apply Or.inr
      exact ⟨Label.fail c, _, Both.step.leftBothFailedFire c⟩
  | rightBothFailed c =>
      apply Or.inr
      exact ⟨Label.fail c, _, Both.step.rightBothFailedFire c⟩
  | haltingLeft ls rs =>
      apply Or.inr
      rcases h1 ls with hFin | ⟨ℓ, ls', hs⟩
      · exact ⟨Label.tau, _, Both.step.haltLeftDone ls rs hFin⟩
      · exact ⟨Label.tau, _, Both.step.haltLeftInner ls ls' rs ℓ hs⟩
  | haltingRight rs =>
      apply Or.inr
      rcases h2 rs with hFin | ⟨ℓ, rs', hs⟩
      · exact ⟨Label.halt, _, Both.step.haltRightDone rs hFin⟩
      · exact ⟨Label.tau, _, Both.step.haltRightInner rs rs' ℓ hs⟩
  | halted =>
      apply Or.inl
      intro ℓ s' h
      cases h

/-- `quorum M K bs` is live whenever every sub-behaviour in `bs` is
    live in `e`. The active phase always admits the unconditional
    `haltEnter` rule; each drain phase admits either a `Done` rule
    (when `allDone` holds) or an `Inner` / `ChildFinal` rule (extracted
    from a running child via `Quorum.allDone_or_running` and the
    sub-liveness hypothesis); the halt phase advances via `haltAdvance`
    or fires `haltDone` when `i ≥ bs.length`. -/
theorem Live_quorum {Env A : Type}
    (M K : Nat) (bs : List (Behavior Env A)) (e : Env)
    (hChildren : ∀ b ∈ bs, Live (b e)) :
    Live (Quorum.lts M K bs e) := by
  intro s
  cases s with
  | active cv =>
      apply Or.inr
      exact ⟨Label.tau, _, Quorum.step.haltEnter cv⟩
  | drainSucc cv =>
      apply Or.inr
      rcases Quorum.allDone_or_running bs e cv with hAll | ⟨i, sInner, hs⟩
      · exact ⟨Label.complete (), _, Quorum.step.drainSuccDone cv hAll⟩
      · have hChi : Live ((bs.get i) e) :=
          hChildren _ (List.get_mem bs i)
        rcases hChi sInner with hFin | ⟨ℓ, sInner', hs'⟩
        · exact ⟨Label.tau, _,
                 Quorum.step.drainSuccChildFinal cv i sInner hs hFin⟩
        · exact ⟨Label.tau, _,
                 Quorum.step.drainSuccInner cv i sInner sInner' ℓ hs hs'⟩
  | drainFail c cv =>
      apply Or.inr
      rcases Quorum.allDone_or_running bs e cv with hAll | ⟨i, sInner, hs⟩
      · exact ⟨Label.fail c, _, Quorum.step.drainFailDone c cv hAll⟩
      · have hChi : Live ((bs.get i) e) :=
          hChildren _ (List.get_mem bs i)
        rcases hChi sInner with hFin | ⟨ℓ, sInner', hs'⟩
        · exact ⟨Label.tau, _,
                 Quorum.step.drainFailChildFinal c cv i sInner hs hFin⟩
        · exact ⟨Label.tau, _,
                 Quorum.step.drainFailInner c cv i sInner sInner' ℓ hs hs'⟩
  | haltingAll i cv =>
      apply Or.inr
      rcases Quorum.haltingAll_step_witness bs e cv i with
        hPast | ⟨hi, sInner, hs⟩ | ⟨hi, hRest⟩
      · exact ⟨Label.halt, _, Quorum.step.haltDone i cv hPast⟩
      · -- child i is running with sInner; sub-liveness gives a step or final
        have hChi : Live ((bs.get ⟨i, hi⟩) e) :=
          hChildren _ (List.get_mem bs ⟨i, hi⟩)
        rcases hChi sInner with hFin | ⟨ℓ, sInner', hs'⟩
        · -- sInner final, child at rest; advance
          refine ⟨Label.tau, _, Quorum.step.haltAdvance i cv hi ?_⟩
          simp [Quorum.childAtRest, hs]; exact hFin
        · exact ⟨Label.tau, _,
                 Quorum.step.haltInner i cv hi sInner sInner' ℓ hs hs'⟩
      · exact ⟨Label.tau, _, Quorum.step.haltAdvance i cv hi hRest⟩
  | halted =>
      apply Or.inl
      intro ℓ s' h
      cases h

end AutonomyProgramming
