/-
`bracket` — resource acquisition with guaranteed cleanup.

Python runtime reference: `autonomy_programming.extensions.bracket(acquire,
release, use)`. Operationally, CLAIMS.md §1 Bracket_UsePhaseInvariant prescribes three exit paths
through a `Use r` phase into a `Release r` phase, and the bracket emits
its outer label only after release reaches a final state.

Phase decomposition:

* **inAcquire.** Running `acquire`. Inner steps propagate. If acquire
  completes with `r : R`, bracket enters `inUse r` with a fresh execution
  of `use r`. If acquire fails or halts before producing `r`, no `r` exists
  and release does not run (CLAIMS.md §1 Bracket_UsePhaseInvariant *NOT*-claim: "the
  acquire-failure or halt-during-acquire cases ... are covered by H alone
  (halt) or by acquire's own domain-failure path").
* **inUse r.** Running `use r`. Inner steps propagate. Three exit
  transitions enter a release phase:
    - `useComplete r a`  → `inReleaseNormal r a`
    - `useFail r c`      → `inReleaseFail r c`
    - `useHalt r`        → `inReleaseHalt r`
* **inReleaseNormal / inReleaseFail / inReleaseHalt.** Running
  `release r` with the stored exit cause as bookkeeping. On a clean
  completion of release, bracket fires the outer label corresponding to
  the stored cause and lands in a final state of its own LTS.

Bracket_UsePhaseInvariant′ (release itself fails or is halted) is committed in CLAIMS.md §3 R12 to
the Haskell `bracket` choice (Choice A): the body's exit cause propagates
and the release failure is suppressed. Six Bracket_UsePhaseInvariant′ rules (`releaseNormalFail`,
`releaseNormalHalt`, `releaseFailFail`, `releaseFailHalt`, `releaseHaltFail`,
`releaseHaltHalt`) encode this: on release failure or halt, bracket fires
the stored original label immediately.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior

namespace AutonomyProgramming
namespace Bracket

/-- States of `bracket acquire release use` in environment `e`. -/
inductive State {Env R A : Type}
    (acquire : Behavior Env R) (use : R → Behavior Env A)
    (release : R → Behavior Env Unit) (e : Env) : Type where
  | inAcquire (as : (acquire e).State) : State acquire use release e
  | inUse (r : R) (us : ((use r) e).State) : State acquire use release e
  | inReleaseNormal (r : R) (a : A) (rs : ((release r) e).State) :
      State acquire use release e
  | inReleaseFail (r : R) (c : FailCode) (rs : ((release r) e).State) :
      State acquire use release e
  | inReleaseHalt (r : R) (rs : ((release r) e).State) :
      State acquire use release e

/-- Step relation for `bracket acquire release use`. -/
inductive step {Env R A : Type}
    (acquire : Behavior Env R) (use : R → Behavior Env A)
    (release : R → Behavior Env Unit) (e : Env) :
    State acquire use release e → Label A → State acquire use release e → Prop where

  -- ===== inAcquire =================================================

  | acquireTau (as as' : (acquire e).State) :
      (acquire e).step as Label.tau as' →
      step acquire use release e (State.inAcquire as) Label.tau (State.inAcquire as')

  | acquireHalt (as as' : (acquire e).State) :
      (acquire e).step as Label.halt as' →
      step acquire use release e (State.inAcquire as) Label.halt (State.inAcquire as')

  | acquireFail (as as' : (acquire e).State) (c : FailCode) :
      (acquire e).step as (Label.fail c) as' →
      step acquire use release e (State.inAcquire as) (Label.fail c) (State.inAcquire as')

  | acquireInnerObserve (as as' : (acquire e).State) (x : Bool) :
      (acquire e).step as (Label.observe x) as' →
      step acquire use release e (State.inAcquire as) (Label.observe x) (State.inAcquire as')

  /-- **Acquire completed.** Bracket enters `inUse r` with a fresh execution
      of `use r`. Silent `tau` at the bracket level (the `r` is not
      observable at the outer boundary; only `complete a` for the final
      result is). -/
  | acquireDone (as as' : (acquire e).State) (r : R) :
      (acquire e).step as (Label.complete r) as' →
      step acquire use release e (State.inAcquire as) Label.tau
        (State.inUse r ((use r) e).init)

  -- ===== inUse r ====================================================

  | useTau (r : R) (us us' : ((use r) e).State) :
      ((use r) e).step us Label.tau us' →
      step acquire use release e (State.inUse r us) Label.tau (State.inUse r us')

  | useInnerObserve (r : R) (us us' : ((use r) e).State) (x : Bool) :
      ((use r) e).step us (Label.observe x) us' →
      step acquire use release e (State.inUse r us) (Label.observe x) (State.inUse r us')

  /-- **Use completes normally with result `a`.** Enter release phase
      under `Normal a` bookkeeping. Bracket_UsePhaseInvariant *case 1*. -/
  | useComplete (r : R) (us us' : ((use r) e).State) (a : A) :
      ((use r) e).step us (Label.complete a) us' →
      step acquire use release e (State.inUse r us) Label.tau
        (State.inReleaseNormal r a ((release r) e).init)

  /-- **Use fires a domain-level failure.** Enter release phase under
      `Fail c` bookkeeping. Bracket_UsePhaseInvariant *case 2*. -/
  | useFail (r : R) (us us' : ((use r) e).State) (c : FailCode) :
      ((use r) e).step us (Label.fail c) us' →
      step acquire use release e (State.inUse r us) Label.tau
        (State.inReleaseFail r c ((release r) e).init)

  /-- **Use accepts an inbound external halt.** Enter release phase under
      `Halt` bookkeeping. Bracket_UsePhaseInvariant *case 3*. -/
  | useHalt (r : R) (us us' : ((use r) e).State) :
      ((use r) e).step us Label.halt us' →
      step acquire use release e (State.inUse r us) Label.tau
        (State.inReleaseHalt r ((release r) e).init)

  -- ===== inReleaseNormal r a ========================================

  | releaseNormalTau (r : R) (a : A) (rs rs' : ((release r) e).State) :
      ((release r) e).step rs Label.tau rs' →
      step acquire use release e (State.inReleaseNormal r a rs) Label.tau
        (State.inReleaseNormal r a rs')

  /-- Release's internal observation (if release embeds a reactive combinator)
      is collapsed to `tau` at the bracket level. Matches the observation-
      absorption pattern used by `onCancel` and `monitor` — bracket is not
      reactive, so observations are never surfaced at its outer boundary. -/
  | releaseNormalObserve (r : R) (a : A) (rs rs' : ((release r) e).State) (x : Bool) :
      ((release r) e).step rs (Label.observe x) rs' →
      step acquire use release e (State.inReleaseNormal r a rs) Label.tau
        (State.inReleaseNormal r a rs')

  /-- **Release completes cleanly** (the Bracket_UsePhaseInvariant minimal-form assumption: the
      release sub-trace reaches a final state via ordinary completion).
      Bracket fires its own `Label.complete a`. -/
  | releaseNormalDone (r : R) (a : A) (rs rs' : ((release r) e).State) :
      ((release r) e).step rs (Label.complete ()) rs' →
      step acquire use release e (State.inReleaseNormal r a rs) (Label.complete a)
        (State.inReleaseNormal r a rs')

  /-- **Bracket_UsePhaseInvariant′ (Choice A): release fires a domain-level failure** during a
      normal-exit release phase. Bracket fires the stored `Label.complete a`
      (the original exit cause from use) and suppresses the release failure.
      CLAIMS.md §3 R12: "the body's exit cause propagates." -/
  | releaseNormalFail (r : R) (a : A) (rs rs' : ((release r) e).State) (c' : FailCode) :
      ((release r) e).step rs (Label.fail c') rs' →
      step acquire use release e (State.inReleaseNormal r a rs) (Label.complete a)
        (State.inReleaseNormal r a rs')

  /-- **Bracket_UsePhaseInvariant′: release receives an external halt** during a normal-exit
      release phase. Bracket fires the stored `Label.complete a`. -/
  | releaseNormalHalt (r : R) (a : A) (rs rs' : ((release r) e).State) :
      ((release r) e).step rs Label.halt rs' →
      step acquire use release e (State.inReleaseNormal r a rs) (Label.complete a)
        (State.inReleaseNormal r a rs')

  -- ===== inReleaseFail r c ==========================================

  | releaseFailTau (r : R) (c : FailCode) (rs rs' : ((release r) e).State) :
      ((release r) e).step rs Label.tau rs' →
      step acquire use release e (State.inReleaseFail r c rs) Label.tau
        (State.inReleaseFail r c rs')

  /-- Release's internal observation in a fail-exit release phase is
      collapsed to `tau` at the bracket level (see `releaseNormalObserve`). -/
  | releaseFailObserve (r : R) (c : FailCode) (rs rs' : ((release r) e).State) (x : Bool) :
      ((release r) e).step rs (Label.observe x) rs' →
      step acquire use release e (State.inReleaseFail r c rs) Label.tau
        (State.inReleaseFail r c rs')

  /-- Release completes cleanly after a domain-level failure in use.
      Bracket fires the stored `Label.fail c`. -/
  | releaseFailDone (r : R) (c : FailCode) (rs rs' : ((release r) e).State) :
      ((release r) e).step rs (Label.complete ()) rs' →
      step acquire use release e (State.inReleaseFail r c rs) (Label.fail c)
        (State.inReleaseFail r c rs')

  /-- Bracket_UsePhaseInvariant′: release fires a domain-level failure during a fail-exit release
      phase. Bracket fires the stored `Label.fail c`. -/
  | releaseFailFail (r : R) (c : FailCode) (rs rs' : ((release r) e).State) (c' : FailCode) :
      ((release r) e).step rs (Label.fail c') rs' →
      step acquire use release e (State.inReleaseFail r c rs) (Label.fail c)
        (State.inReleaseFail r c rs')

  /-- Bracket_UsePhaseInvariant′: release receives an external halt during a fail-exit release
      phase. Bracket fires the stored `Label.fail c`. -/
  | releaseFailHalt (r : R) (c : FailCode) (rs rs' : ((release r) e).State) :
      ((release r) e).step rs Label.halt rs' →
      step acquire use release e (State.inReleaseFail r c rs) (Label.fail c)
        (State.inReleaseFail r c rs')

  -- ===== inReleaseHalt r ============================================

  | releaseHaltTau (r : R) (rs rs' : ((release r) e).State) :
      ((release r) e).step rs Label.tau rs' →
      step acquire use release e (State.inReleaseHalt r rs) Label.tau
        (State.inReleaseHalt r rs')

  /-- Release's internal observation in a halt-exit release phase is
      collapsed to `tau` at the bracket level (see `releaseNormalObserve`). -/
  | releaseHaltObserve (r : R) (rs rs' : ((release r) e).State) (x : Bool) :
      ((release r) e).step rs (Label.observe x) rs' →
      step acquire use release e (State.inReleaseHalt r rs) Label.tau
        (State.inReleaseHalt r rs')

  /-- Release completes cleanly after a halt in use. Bracket fires the
      outbound `Label.halt`. -/
  | releaseHaltDone (r : R) (rs rs' : ((release r) e).State) :
      ((release r) e).step rs (Label.complete ()) rs' →
      step acquire use release e (State.inReleaseHalt r rs) Label.halt
        (State.inReleaseHalt r rs')

  /-- Bracket_UsePhaseInvariant′: release fires a domain-level failure during a halt-exit release
      phase. Bracket fires the stored `Label.halt`. -/
  | releaseHaltFail (r : R) (rs rs' : ((release r) e).State) (c' : FailCode) :
      ((release r) e).step rs (Label.fail c') rs' →
      step acquire use release e (State.inReleaseHalt r rs) Label.halt
        (State.inReleaseHalt r rs')

  /-- Bracket_UsePhaseInvariant′: release receives an external halt during a halt-exit release
      phase. Bracket fires the stored `Label.halt`. -/
  | releaseHaltHalt (r : R) (rs rs' : ((release r) e).State) :
      ((release r) e).step rs Label.halt rs' →
      step acquire use release e (State.inReleaseHalt r rs) Label.halt
        (State.inReleaseHalt r rs')

/-- The pointed LTS of `bracket acquire release use` in environment `e`. -/
def lts {Env R A : Type}
    (acquire : Behavior Env R) (use : R → Behavior Env A)
    (release : R → Behavior Env Unit) (e : Env) : PointedLTS A :=
  { State := State acquire use release e
    step  := step acquire use release e
    init  := State.inAcquire (acquire e).init }

end Bracket

/-- `bracket acquire release use`: resource acquisition with guaranteed
    cleanup over Bracket_UsePhaseInvariant's three exit paths. -/
def bracket {Env R A : Type}
    (acquire : Behavior Env R) (release : R → Behavior Env Unit)
    (use : R → Behavior Env A) : Behavior Env A :=
  fun e => Bracket.lts acquire use release e

end AutonomyProgramming
