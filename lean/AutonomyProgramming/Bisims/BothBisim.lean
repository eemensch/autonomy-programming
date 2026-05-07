/-
**Lemma 2 of `lean/CLAIMS.md` §1.**  At the homogeneous restriction
`b₁ b₂ : Behavior Env A`, the dedicated `Both` LTS
(`Combinators/Both.lean`, post-2026-04-30 restructure) is weakly
bisimilar to the LTS induced by the definitional equation
`both = quorum 2 1 [b₁, b₂]`.

The bisim is **weak**: the special-case LTS takes one extra `tau`
step at each fail-drain phase's `running → completed` flip, before
the outer `fail c` fires (mirrors Lemma 1's success-drain asymmetry).
The success path is now matched 1-1 by structural alignment of
Both's `bothCompleted` self-loop with Quorum's `drainSuccDone`
self-loop at `(completed, completed, ())`; the failure paths
propagate via `drainFail c` with the same drain pattern.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior
import AutonomyProgramming.Bisimulation
import AutonomyProgramming.Combinators.Both
import AutonomyProgramming.Combinators.Quorum
import AutonomyProgramming.Combinators.Aliases

namespace AutonomyProgramming
namespace BothBisim

open Quorum (ChildStatus ChildVec vget vset succCount failCount allDone
             childAtRest)

variable {Env A : Type}
  (b₁ b₂ : Behavior Env A) (e : Env)

/-- Two-element list of behaviours used as `bs` in the `quorum 2 1`
    instance. -/
@[reducible] def bs : List (Behavior Env A) := [b₁, b₂]

/-- Index 0 of `[b₁, b₂]`. -/
@[reducible] private def fin0 : Fin (bs b₁ b₂).length := ⟨0, by simp [bs]⟩

/-- Index 1 of `[b₁, b₂]`. -/
@[reducible] private def fin1 : Fin (bs b₁ b₂).length := ⟨1, by simp [bs]⟩

/-! ### Bespoke reduction lemmas (mirrors `ParallelBisim`) -/

private theorem zero_lt_bs : (0 : Nat) < (bs b₁ b₂).length := by simp [bs]
private theorem one_lt_bs : (1 : Nat) < (bs b₁ b₂).length := by simp [bs]
private theorem not_two_lt_bs (n : Nat) : ¬ (n + 2 < (bs b₁ b₂).length) := by
  intro h; simp [bs] at h; omega

private theorem vget_zero
    (s1 : ChildStatus b₁ e) (s2 : ChildStatus b₂ e)
    (hi : (0 : Nat) < (bs b₁ b₂).length) :
    vget (bs b₁ b₂) e (s1, s2, ()) ⟨0, hi⟩ = s1 := rfl

private theorem vget_one
    (s1 : ChildStatus b₁ e) (s2 : ChildStatus b₂ e)
    (hi : (1 : Nat) < (bs b₁ b₂).length) :
    vget (bs b₁ b₂) e (s1, s2, ()) ⟨1, hi⟩ = s2 := rfl

private theorem vset_zero
    (s1 : ChildStatus b₁ e) (s2 : ChildStatus b₂ e)
    (x : ChildStatus b₁ e)
    (hi : (0 : Nat) < (bs b₁ b₂).length) :
    vset (bs b₁ b₂) e (s1, s2, ()) ⟨0, hi⟩ x = (x, s2, ()) := rfl

private theorem vset_one
    (s1 : ChildStatus b₁ e) (s2 : ChildStatus b₂ e)
    (x : ChildStatus b₂ e)
    (hi : (1 : Nat) < (bs b₁ b₂).length) :
    vset (bs b₁ b₂) e (s1, s2, ()) ⟨1, hi⟩ x = (s1, x, ()) := rfl

/-! ### Threshold arithmetic helpers (M = 2, K = 1) -/

/-- After flipping the right child to `completed` from
    `(completed, running rs, ())`, the success count is exactly 2
    (= M). -/
private theorem succCount_both_completed_eq_two :
    succCount (bs b₁ b₂) e
      (ChildStatus.completed, ChildStatus.completed, ()) ≥ 2 := by
  simp [succCount]

/-- Before the second completion, success count is at most 1. -/
private theorem succCount_one_completed_lt_two_at_zero
    (rs_status : ChildStatus b₂ e) :
    succCount (bs b₁ b₂) e (ChildStatus.completed, rs_status, ()) < 2
    ∨ rs_status = ChildStatus.completed := by
  cases rs_status with
  | running _   => left; simp [succCount]
  | completed   => right; rfl
  | failed _    => left; simp [succCount]

private theorem succCount_one_completed_lt_two_at_one
    (ls_status : ChildStatus b₁ e) :
    succCount (bs b₁ b₂) e (ls_status, ChildStatus.completed, ()) < 2
    ∨ ls_status = ChildStatus.completed := by
  cases ls_status with
  | running _   => left; simp [succCount]
  | completed   => right; rfl
  | failed _    => left; simp [succCount]

/-- Failure quorum K = 1 is reached as soon as one child has
    `failed c`. -/
private theorem failCount_failed_at_zero_geq_one
    (c : FailCode) (rs_status : ChildStatus b₂ e) :
    failCount (bs b₁ b₂) e (ChildStatus.failed c, rs_status, ()) ≥ 1 := by
  cases rs_status <;> simp [failCount]

private theorem failCount_failed_at_one_geq_one
    (c : FailCode) (ls_status : ChildStatus b₁ e) :
    failCount (bs b₁ b₂) e (ls_status, ChildStatus.failed c, ()) ≥ 1 := by
  cases ls_status <;> simp [failCount]

/-- The state-level relation `R_both`. -/
inductive R :
    Both.State b₁ b₂ e →
    Quorum.State 2 1 (bs b₁ b₂) e → Prop where
  | running (ls : (b₁ e).State) (rs : (b₂ e).State) :
      R (.running ls rs)
        (.active (.running ls, .running rs, ()))
  | leftDoneOk (rs : (b₂ e).State) :
      R (.leftDoneOk rs)
        (.active (.completed, .running rs, ()))
  | rightDoneOk (ls : (b₁ e).State) :
      R (.rightDoneOk ls)
        (.active (.running ls, .completed, ()))
  | leftFailed_run (c : FailCode) (rs : (b₂ e).State) :
      R (.leftFailed c rs)
        (.drainFail c (.failed c, .running rs, ()))
  | leftFailed_done (c : FailCode) (rs : (b₂ e).State)
      (h : (b₂ e).isFinal rs) :
      R (.leftFailed c rs)
        (.drainFail c (.failed c, .completed, ()))
  | rightFailed_run (c : FailCode) (ls : (b₁ e).State) :
      R (.rightFailed c ls)
        (.drainFail c (.running ls, .failed c, ()))
  | rightFailed_done (c : FailCode) (ls : (b₁ e).State)
      (h : (b₁ e).isFinal ls) :
      R (.rightFailed c ls)
        (.drainFail c (.completed, .failed c, ()))
  | bothCompleted :
      R Both.State.bothCompleted
        (.drainSucc (.completed, .completed, ()))
  | leftBothFailed (c : FailCode) :
      R (Both.State.leftBothFailed c)
        (.drainFail c (.failed c, .completed, ()))
  | rightBothFailed (c : FailCode) :
      R (Both.State.rightBothFailed c)
        (.drainFail c (.completed, .failed c, ()))
  | haltingLeft (ls : (b₁ e).State) (rs : (b₂ e).State) :
      R (.haltingLeft ls rs)
        (.haltingAll 0 (.running ls, .running rs, ()))
  | haltingRight (rs : (b₂ e).State) (ls0 : (b₁ e).State)
      (hLs : (b₁ e).isFinal ls0) :
      R (.haltingRight rs)
        (.haltingAll 1 (.running ls0, .running rs, ()))
  | haltingRight_done (rs : (b₂ e).State) (ls0 : (b₁ e).State)
      (hLs : (b₁ e).isFinal ls0) (hRs : (b₂ e).isFinal rs) :
      R (.haltingRight rs)
        (.haltingAll 2 (.running ls0, .running rs, ()))
  /-- haltEnter-from-leftDoneOk path: `cv[0] = completed`.
      Quorum's index progresses 0 → 1 → 2 via two haltAdvance steps;
      Both sits at `haltingRight rs` throughout. -/
  | haltingRight_postLD_at0 (rs : (b₂ e).State) :
      R (.haltingRight rs)
        (.haltingAll 0 (.completed, .running rs, ()))
  | haltingRight_postLD_at1 (rs : (b₂ e).State) :
      R (.haltingRight rs)
        (.haltingAll 1 (.completed, .running rs, ()))
  | haltingRight_postLD_at2 (rs : (b₂ e).State)
      (hRs : (b₂ e).isFinal rs) :
      R (.haltingRight rs)
        (.haltingAll 2 (.completed, .running rs, ()))
  /-- haltEnter-from-rightDoneOk path: `cv[1] = completed`.
      Both is at `haltAfterRightDone ls`. -/
  | haltAfterRightDone_at0 (ls : (b₁ e).State) :
      R (.haltAfterRightDone ls)
        (.haltingAll 0 (.running ls, .completed, ()))
  | haltAfterRightDone_at1 (ls : (b₁ e).State)
      (hLs : (b₁ e).isFinal ls) :
      R (.haltAfterRightDone ls)
        (.haltingAll 1 (.running ls, .completed, ()))
  | haltAfterRightDone_at2 (ls : (b₁ e).State)
      (hLs : (b₁ e).isFinal ls) :
      R (.haltAfterRightDone ls)
        (.haltingAll 2 (.running ls, .completed, ()))
  | halted : R .halted .halted

/-- Forward simulation for Lemma 2.  Each `Both`-step is matched by a
    `WeakStep` on the LTS of `quorum 2 1 [b₁, b₂]`. -/
private theorem forward
    {s : Both.State b₁ b₂ e}
    {t : Quorum.State 2 1 (bs b₁ b₂) e}
    {s' : Both.State b₁ b₂ e} {ℓ : Label Unit}
    (hR : R b₁ b₂ e s t)
    (hStep : Both.step b₁ b₂ e s ℓ s') :
    ∃ t' : Quorum.State 2 1 (bs b₁ b₂) e,
      R b₁ b₂ e s' t' ∧
      PointedLTS.WeakStep (Quorum.lts 2 1 (bs b₁ b₂) e) t ℓ t' := by
  cases hR with
  | running ls rs =>
      cases hStep with
      | leftTau _ ls' _ h =>
          refine ⟨_, R.running ls' rs, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childTau Env A 2 1 (bs b₁ b₂) e
            (.running ls, .running rs, ())
            (fin0 b₁ b₂) ls ls' rfl h
      | leftObserve _ ls' _ x h =>
          refine ⟨_, R.running ls' rs, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childObserve Env A 2 1 (bs b₁ b₂) e
            (.running ls, .running rs, ())
            (fin0 b₁ b₂) ls ls' x rfl h
      | leftComplete _ ls' _ a h =>
          refine ⟨_, R.leftDoneOk rs, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childCompleteContinue Env A 2 1 (bs b₁ b₂) e
            (.running ls, .running rs, ())
            (fin0 b₁ b₂) ls ls' a rfl h
            (by rw [vset_zero]; simp [succCount])
      | leftFail _ ls' _ c h =>
          refine ⟨_, R.leftFailed_run c rs, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childFailQuorum Env A 2 1 (bs b₁ b₂) e
            (.running ls, .running rs, ())
            (fin0 b₁ b₂) ls ls' c rfl h
            (failCount_failed_at_zero_geq_one b₁ b₂ e c _)
      | rightTau _ _ rs' h =>
          refine ⟨_, R.running ls rs', ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childTau Env A 2 1 (bs b₁ b₂) e
            (.running ls, .running rs, ())
            (fin1 b₁ b₂) rs rs' rfl h
      | rightObserve _ _ rs' x h =>
          refine ⟨_, R.running ls rs', ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childObserve Env A 2 1 (bs b₁ b₂) e
            (.running ls, .running rs, ())
            (fin1 b₁ b₂) rs rs' x rfl h
      | rightComplete _ _ rs' b h =>
          refine ⟨_, R.rightDoneOk ls, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childCompleteContinue Env A 2 1 (bs b₁ b₂) e
            (.running ls, .running rs, ())
            (fin1 b₁ b₂) rs rs' b rfl h
            (by rw [vset_one]; simp [succCount])
      | rightFail _ _ rs' c h =>
          refine ⟨_, R.rightFailed_run c ls, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childFailQuorum Env A 2 1 (bs b₁ b₂) e
            (.running ls, .running rs, ())
            (fin1 b₁ b₂) rs rs' c rfl h
            (failCount_failed_at_one_geq_one b₁ b₂ e c _)
      | leftHaltInner _ ls' _ h =>
          refine ⟨_, R.running ls' rs, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childHalt Env A 2 1 (bs b₁ b₂) e
            (.running ls, .running rs, ())
            (fin0 b₁ b₂) ls ls' rfl h
      | rightHaltInner _ _ rs' h =>
          refine ⟨_, R.running ls rs', ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childHalt Env A 2 1 (bs b₁ b₂) e
            (.running ls, .running rs, ())
            (fin1 b₁ b₂) rs rs' rfl h
      | haltEnter _ _ =>
          refine ⟨_, R.haltingLeft ls rs, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.haltEnter Env A 2 1 (bs b₁ b₂) e
            (.running ls, .running rs, ())
  | leftDoneOk rs =>
      cases hStep with
      | waitRightTau _ rs' h =>
          refine ⟨_, R.leftDoneOk rs', ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childTau Env A 2 1 (bs b₁ b₂) e
            (.completed, .running rs, ())
            (fin1 b₁ b₂) rs rs' rfl h
      | waitRightObserve _ rs' x h =>
          refine ⟨_, R.leftDoneOk rs', ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childObserve Env A 2 1 (bs b₁ b₂) e
            (.completed, .running rs, ())
            (fin1 b₁ b₂) rs rs' x rfl h
      | waitRightHalt _ rs' h =>
          refine ⟨_, R.leftDoneOk rs', ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childHalt Env A 2 1 (bs b₁ b₂) e
            (.completed, .running rs, ())
            (fin1 b₁ b₂) rs rs' rfl h
      | waitRightCompleteEnter _ rs' b h =>
          refine ⟨_, R.bothCompleted, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          refine @Quorum.step.childCompleteQuorum Env A 2 1 (bs b₁ b₂) e
            (.completed, .running rs, ())
            (fin1 b₁ b₂) rs rs' b rfl h ?_
          rw [vset_one]
          exact succCount_both_completed_eq_two b₁ b₂ e
      | waitRightFailEnter _ rs' c h =>
          refine ⟨_, R.rightBothFailed c, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childFailQuorum Env A 2 1 (bs b₁ b₂) e
            (.completed, .running rs, ())
            (fin1 b₁ b₂) rs rs' c rfl h
            (failCount_failed_at_one_geq_one b₁ b₂ e c _)
      | haltEnterFromLeftDoneOk _ =>
          refine ⟨_, R.haltingRight_postLD_at0 rs, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.haltEnter Env A 2 1 (bs b₁ b₂) e
            (.completed, .running rs, ())
  | rightDoneOk ls =>
      cases hStep with
      | waitLeftTau _ ls' h =>
          refine ⟨_, R.rightDoneOk ls', ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childTau Env A 2 1 (bs b₁ b₂) e
            (.running ls, .completed, ())
            (fin0 b₁ b₂) ls ls' rfl h
      | waitLeftObserve _ ls' x h =>
          refine ⟨_, R.rightDoneOk ls', ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childObserve Env A 2 1 (bs b₁ b₂) e
            (.running ls, .completed, ())
            (fin0 b₁ b₂) ls ls' x rfl h
      | waitLeftHalt _ ls' h =>
          refine ⟨_, R.rightDoneOk ls', ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childHalt Env A 2 1 (bs b₁ b₂) e
            (.running ls, .completed, ())
            (fin0 b₁ b₂) ls ls' rfl h
      | waitLeftCompleteEnter _ ls' a h =>
          refine ⟨_, R.bothCompleted, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          refine @Quorum.step.childCompleteQuorum Env A 2 1 (bs b₁ b₂) e
            (.running ls, .completed, ())
            (fin0 b₁ b₂) ls ls' a rfl h ?_
          rw [vset_zero]
          exact succCount_both_completed_eq_two b₁ b₂ e
      | waitLeftFailEnter _ ls' c h =>
          refine ⟨_, R.leftBothFailed c, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childFailQuorum Env A 2 1 (bs b₁ b₂) e
            (.running ls, .completed, ())
            (fin0 b₁ b₂) ls ls' c rfl h
            (failCount_failed_at_zero_geq_one b₁ b₂ e c _)
      | haltEnterFromRightDoneOk _ =>
          refine ⟨_, R.haltAfterRightDone_at0 ls, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.haltEnter Env A 2 1 (bs b₁ b₂) e
            (.running ls, .completed, ())
  | leftFailed_run c rs =>
      cases hStep with
      | drainRightFailInner _ _ rs' ℓ' h =>
          refine ⟨_, R.leftFailed_run c rs', ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.drainFailInner Env A 2 1 (bs b₁ b₂) e c
            (.failed c, .running rs, ())
            (fin1 b₁ b₂) rs rs' ℓ' rfl h
      | drainRightFailDone _ _ hFin =>
          refine ⟨_, R.leftFailed_done c rs hFin, ?_⟩
          refine ⟨Quorum.State.drainFail c (.failed c, .completed, ()),
                  Quorum.State.drainFail c (.failed c, .completed, ()),
                  ?_, ?_, PointedLTS.TauStar.refl _⟩
          · exact PointedLTS.TauStar.step
              (@Quorum.step.drainFailChildFinal Env A 2 1 (bs b₁ b₂) e c
                (.failed c, .running rs, ())
                (fin1 b₁ b₂) rs rfl hFin)
              (PointedLTS.TauStar.refl _)
          · exact @Quorum.step.drainFailDone Env A 2 1 (bs b₁ b₂) e c
              (.failed c, .completed, ()) (by simp [allDone])
  | leftFailed_done c rs hFinRs =>
      cases hStep with
      | drainRightFailInner _ _ rs' ℓ' h =>
          exact (hFinRs ℓ' rs' h).elim
      | drainRightFailDone _ _ _ =>
          refine ⟨_, R.leftFailed_done c rs hFinRs, ?_⟩
          apply PointedLTS.WeakStep.of_obs_step
            (by intro hh; cases hh)
          exact @Quorum.step.drainFailDone Env A 2 1 (bs b₁ b₂) e c
            (.failed c, .completed, ()) (by simp [allDone])
  | rightFailed_run c ls =>
      cases hStep with
      | drainLeftFailInner _ _ ls' ℓ' h =>
          refine ⟨_, R.rightFailed_run c ls', ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.drainFailInner Env A 2 1 (bs b₁ b₂) e c
            (.running ls, .failed c, ())
            (fin0 b₁ b₂) ls ls' ℓ' rfl h
      | drainLeftFailDone _ _ hFin =>
          refine ⟨_, R.rightFailed_done c ls hFin, ?_⟩
          refine ⟨Quorum.State.drainFail c (.completed, .failed c, ()),
                  Quorum.State.drainFail c (.completed, .failed c, ()),
                  ?_, ?_, PointedLTS.TauStar.refl _⟩
          · exact PointedLTS.TauStar.step
              (@Quorum.step.drainFailChildFinal Env A 2 1 (bs b₁ b₂) e c
                (.running ls, .failed c, ())
                (fin0 b₁ b₂) ls rfl hFin)
              (PointedLTS.TauStar.refl _)
          · exact @Quorum.step.drainFailDone Env A 2 1 (bs b₁ b₂) e c
              (.completed, .failed c, ()) (by simp [allDone])
  | rightFailed_done c ls hFinLs =>
      cases hStep with
      | drainLeftFailInner _ _ ls' ℓ' h =>
          exact (hFinLs ℓ' ls' h).elim
      | drainLeftFailDone _ _ _ =>
          refine ⟨_, R.rightFailed_done c ls hFinLs, ?_⟩
          apply PointedLTS.WeakStep.of_obs_step
            (by intro hh; cases hh)
          exact @Quorum.step.drainFailDone Env A 2 1 (bs b₁ b₂) e c
            (.completed, .failed c, ()) (by simp [allDone])
  | bothCompleted =>
      cases hStep with
      | bothCompletedFire =>
          refine ⟨_, R.bothCompleted, ?_⟩
          apply PointedLTS.WeakStep.of_obs_step
            (by intro hh; cases hh)
          exact @Quorum.step.drainSuccDone Env A 2 1 (bs b₁ b₂) e
            (.completed, .completed, ()) (by simp [allDone])
  | leftBothFailed c =>
      cases hStep with
      | leftBothFailedFire _ =>
          refine ⟨_, R.leftBothFailed c, ?_⟩
          apply PointedLTS.WeakStep.of_obs_step
            (by intro hh; cases hh)
          exact @Quorum.step.drainFailDone Env A 2 1 (bs b₁ b₂) e c
            (.failed c, .completed, ()) (by simp [allDone])
  | rightBothFailed c =>
      cases hStep with
      | rightBothFailedFire _ =>
          refine ⟨_, R.rightBothFailed c, ?_⟩
          apply PointedLTS.WeakStep.of_obs_step
            (by intro hh; cases hh)
          exact @Quorum.step.drainFailDone Env A 2 1 (bs b₁ b₂) e c
            (.completed, .failed c, ()) (by simp [allDone])
  | haltingLeft ls rs =>
      cases hStep with
      | haltLeftInner _ ls' _ ℓ' h =>
          refine ⟨_, R.haltingLeft ls' rs, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.haltInner Env A 2 1 (bs b₁ b₂) e
            0 (.running ls, .running rs, ()) (by simp [bs])
            ls ls' ℓ' rfl h
      | haltLeftDone _ _ hFin =>
          refine ⟨_, R.haltingRight rs ls hFin, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.haltAdvance Env A 2 1 (bs b₁ b₂) e
            0 (.running ls, .running rs, ()) (by simp [bs])
            (by simp [childAtRest, vget, hFin])
  | haltingRight rs ls0 hLs =>
      cases hStep with
      | haltRightInner _ rs' ℓ' h =>
          refine ⟨_, R.haltingRight rs' ls0 hLs, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.haltInner Env A 2 1 (bs b₁ b₂) e
            1 (.running ls0, .running rs, ()) (by simp [bs])
            rs rs' ℓ' rfl h
      | haltRightDone _ hFinRs =>
          refine ⟨_, R.halted, ?_⟩
          refine ⟨Quorum.State.haltingAll 2 (.running ls0, .running rs, ()),
                  Quorum.State.halted,
                  ?_, ?_, PointedLTS.TauStar.refl _⟩
          · exact PointedLTS.TauStar.step
              (@Quorum.step.haltAdvance Env A 2 1 (bs b₁ b₂) e
                1 (.running ls0, .running rs, ()) (by simp [bs])
                (by simp [childAtRest, vget, hFinRs]))
              (PointedLTS.TauStar.refl _)
          · exact @Quorum.step.haltDone Env A 2 1 (bs b₁ b₂) e
              2 (.running ls0, .running rs, ()) (by simp [bs])
  | haltingRight_done rs ls0 hLs hRs =>
      cases hStep with
      | haltRightInner _ rs' ℓ' h =>
          exact (hRs ℓ' rs' h).elim
      | haltRightDone _ _ =>
          refine ⟨_, R.halted, ?_⟩
          apply PointedLTS.WeakStep.of_obs_step
            (by intro hh; cases hh)
          exact @Quorum.step.haltDone Env A 2 1 (bs b₁ b₂) e
            2 (.running ls0, .running rs, ()) (by simp [bs])
  | haltingRight_postLD_at0 rs =>
      cases hStep with
      | haltRightInner _ rs' ℓ' h =>
          refine ⟨_, R.haltingRight_postLD_at1 rs', ?_⟩
          -- WeakStep at tau = TauStar.  Two-step path:
          -- haltingAll 0 → haltingAll 1 (haltAdvance) → haltingAll 1' (haltInner).
          show PointedLTS.TauStar (Quorum.lts 2 1 (bs b₁ b₂) e) _ _
          apply PointedLTS.TauStar.step
            (@Quorum.step.haltAdvance Env A 2 1 (bs b₁ b₂) e
              0 (.completed, .running rs, ()) (by simp [bs])
              (by unfold childAtRest; rw [vget_zero]; trivial))
          apply PointedLTS.TauStar.step
            (@Quorum.step.haltInner Env A 2 1 (bs b₁ b₂) e
              1 (.completed, .running rs, ()) (by simp [bs])
              rs rs' ℓ' rfl h)
          exact PointedLTS.TauStar.refl _
      | haltRightDone _ hFin =>
          refine ⟨_, R.halted, ?_⟩
          refine ⟨Quorum.State.haltingAll 2 (.completed, .running rs, ()),
                  Quorum.State.halted,
                  ?_, ?_, PointedLTS.TauStar.refl _⟩
          · apply PointedLTS.TauStar.step
              (@Quorum.step.haltAdvance Env A 2 1 (bs b₁ b₂) e
                0 (.completed, .running rs, ()) (by simp [bs])
                (by unfold childAtRest; rw [vget_zero]; trivial))
            apply PointedLTS.TauStar.step
              (@Quorum.step.haltAdvance Env A 2 1 (bs b₁ b₂) e
                1 (.completed, .running rs, ()) (by simp [bs])
                (by unfold childAtRest; rw [vget_one]; exact hFin))
            exact PointedLTS.TauStar.refl _
          · exact @Quorum.step.haltDone Env A 2 1 (bs b₁ b₂) e
              2 (.completed, .running rs, ()) (by simp [bs])
  | haltingRight_postLD_at1 rs =>
      cases hStep with
      | haltRightInner _ rs' ℓ' h =>
          refine ⟨_, R.haltingRight_postLD_at1 rs', ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.haltInner Env A 2 1 (bs b₁ b₂) e
            1 (.completed, .running rs, ()) (by simp [bs])
            rs rs' ℓ' rfl h
      | haltRightDone _ hFin =>
          refine ⟨_, R.halted, ?_⟩
          refine ⟨Quorum.State.haltingAll 2 (.completed, .running rs, ()),
                  Quorum.State.halted,
                  ?_, ?_, PointedLTS.TauStar.refl _⟩
          · exact PointedLTS.TauStar.step
              (@Quorum.step.haltAdvance Env A 2 1 (bs b₁ b₂) e
                1 (.completed, .running rs, ()) (by simp [bs])
                (by unfold childAtRest; rw [vget_one]; exact hFin))
              (PointedLTS.TauStar.refl _)
          · exact @Quorum.step.haltDone Env A 2 1 (bs b₁ b₂) e
              2 (.completed, .running rs, ()) (by simp [bs])
  | haltingRight_postLD_at2 rs hRs =>
      cases hStep with
      | haltRightInner _ rs' ℓ' h =>
          exact (hRs ℓ' rs' h).elim
      | haltRightDone _ _ =>
          refine ⟨_, R.halted, ?_⟩
          apply PointedLTS.WeakStep.of_obs_step
            (by intro hh; cases hh)
          exact @Quorum.step.haltDone Env A 2 1 (bs b₁ b₂) e
            2 (.completed, .running rs, ()) (by simp [bs])
  | haltAfterRightDone_at0 ls =>
      cases hStep with
      | haltAfterRightDoneInner _ ls' ℓ' h =>
          refine ⟨_, R.haltAfterRightDone_at0 ls', ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.haltInner Env A 2 1 (bs b₁ b₂) e
            0 (.running ls, .completed, ()) (by simp [bs])
            ls ls' ℓ' rfl h
      | haltAfterRightDoneDone _ hFin =>
          refine ⟨_, R.halted, ?_⟩
          refine ⟨Quorum.State.haltingAll 2 (.running ls, .completed, ()),
                  Quorum.State.halted,
                  ?_, ?_, PointedLTS.TauStar.refl _⟩
          · exact PointedLTS.TauStar.step
              (@Quorum.step.haltAdvance Env A 2 1 (bs b₁ b₂) e
                0 (.running ls, .completed, ()) (by simp [bs])
                (by unfold childAtRest; rw [vget_zero]; exact hFin))
              (PointedLTS.TauStar.step
                (@Quorum.step.haltAdvance Env A 2 1 (bs b₁ b₂) e
                  1 (.running ls, .completed, ()) (by simp [bs])
                  (by unfold childAtRest; rw [vget_one]; trivial))
                (PointedLTS.TauStar.refl _))
          · exact @Quorum.step.haltDone Env A 2 1 (bs b₁ b₂) e
              2 (.running ls, .completed, ()) (by simp [bs])
  | haltAfterRightDone_at1 ls hLs =>
      cases hStep with
      | haltAfterRightDoneInner _ ls' ℓ' h =>
          exact (hLs ℓ' ls' h).elim
      | haltAfterRightDoneDone _ _ =>
          refine ⟨_, R.halted, ?_⟩
          refine ⟨Quorum.State.haltingAll 2 (.running ls, .completed, ()),
                  Quorum.State.halted,
                  ?_, ?_, PointedLTS.TauStar.refl _⟩
          · exact PointedLTS.TauStar.step
              (@Quorum.step.haltAdvance Env A 2 1 (bs b₁ b₂) e
                1 (.running ls, .completed, ()) (by simp [bs])
                (by unfold childAtRest; rw [vget_one]; trivial))
              (PointedLTS.TauStar.refl _)
          · exact @Quorum.step.haltDone Env A 2 1 (bs b₁ b₂) e
              2 (.running ls, .completed, ()) (by simp [bs])
  | haltAfterRightDone_at2 ls hLs =>
      cases hStep with
      | haltAfterRightDoneInner _ ls' ℓ' h =>
          exact (hLs ℓ' ls' h).elim
      | haltAfterRightDoneDone _ _ =>
          refine ⟨_, R.halted, ?_⟩
          apply PointedLTS.WeakStep.of_obs_step
            (by intro hh; cases hh)
          exact @Quorum.step.haltDone Env A 2 1 (bs b₁ b₂) e
            2 (.running ls, .completed, ()) (by simp [bs])
  | halted =>
      cases hStep


/-- Backward simulation for Lemma 2. -/
private theorem backward
    {s : Both.State b₁ b₂ e}
    {t : Quorum.State 2 1 (bs b₁ b₂) e}
    {t' : Quorum.State 2 1 (bs b₁ b₂) e} {ℓ : Label Unit}
    (hR : R b₁ b₂ e s t)
    (hStep : Quorum.step 2 1 (bs b₁ b₂) e t ℓ t') :
    ∃ s' : Both.State b₁ b₂ e,
      R b₁ b₂ e s' t' ∧
      PointedLTS.WeakStep (Both.lts b₁ b₂ e) s ℓ s' := by
  cases hR with
  | running ls rs =>
      cases hStep with
      | childTau _ i s_w s' h_vget h_step =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
              refine ⟨_, R.running s' rs, ?_⟩
              apply PointedLTS.WeakStep.of_tauStep
              exact Both.step.leftTau ls s' rs h_step
          | succ val' =>
            cases val' with
            | zero =>
                cases h_vget
                refine ⟨_, R.running ls s', ?_⟩
                apply PointedLTS.WeakStep.of_tauStep
                exact Both.step.rightTau ls rs s' h_step
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | childObserve _ i s_w s' x h_vget h_step =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
              refine ⟨_, R.running s' rs, ?_⟩
              apply PointedLTS.WeakStep.of_tauStep
              exact Both.step.leftObserve ls s' rs x h_step
          | succ val' =>
            cases val' with
            | zero =>
                cases h_vget
                refine ⟨_, R.running ls s', ?_⟩
                apply PointedLTS.WeakStep.of_tauStep
                exact Both.step.rightObserve ls rs s' x h_step
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | childHalt _ i s_w s' h_vget h_step =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
              refine ⟨_, R.running s' rs, ?_⟩
              apply PointedLTS.WeakStep.of_tauStep
              exact Both.step.leftHaltInner ls s' rs h_step
          | succ val' =>
            cases val' with
            | zero =>
                cases h_vget
                refine ⟨_, R.running ls s', ?_⟩
                apply PointedLTS.WeakStep.of_tauStep
                exact Both.step.rightHaltInner ls rs s' h_step
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | childCompleteContinue _ i s_w s' a h_vget h_step _ =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
              refine ⟨_, R.leftDoneOk rs, ?_⟩
              apply PointedLTS.WeakStep.of_tauStep
              exact Both.step.leftComplete ls s' rs a h_step
          | succ val' =>
            cases val' with
            | zero =>
                cases h_vget
                refine ⟨_, R.rightDoneOk ls, ?_⟩
                apply PointedLTS.WeakStep.of_tauStep
                exact Both.step.rightComplete ls rs s' a h_step
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | childCompleteQuorum _ i s_w s' a h_vget _ h_thresh =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
              rw [vset_zero] at h_thresh
              simp [succCount] at h_thresh
          | succ val' =>
            cases val' with
            | zero =>
                cases h_vget
                rw [vset_one] at h_thresh
                simp [succCount] at h_thresh
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | childFailContinue _ i s_w s' c h_vget _ h_thresh =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
              rw [vset_zero] at h_thresh
              simp [failCount] at h_thresh
          | succ val' =>
            cases val' with
            | zero =>
                cases h_vget
                rw [vset_one] at h_thresh
                simp [failCount] at h_thresh
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | childFailQuorum _ i s_w s' c h_vget h_step _ =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
              refine ⟨_, R.leftFailed_run c rs, ?_⟩
              apply PointedLTS.WeakStep.of_tauStep
              exact Both.step.leftFail ls s' rs c h_step
          | succ val' =>
            cases val' with
            | zero =>
                cases h_vget
                refine ⟨_, R.rightFailed_run c ls, ?_⟩
                apply PointedLTS.WeakStep.of_tauStep
                exact Both.step.rightFail ls rs s' c h_step
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | haltEnter _ =>
          refine ⟨_, R.haltingLeft ls rs, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact Both.step.haltEnter ls rs
  | leftDoneOk rs =>
      cases hStep with
      | childTau _ i s_w s' h_vget h_step =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero => cases h_vget
          | succ val' =>
            cases val' with
            | zero =>
                cases h_vget
                refine ⟨_, R.leftDoneOk s', ?_⟩
                apply PointedLTS.WeakStep.of_tauStep
                exact Both.step.waitRightTau rs s' h_step
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | childObserve _ i s_w s' x h_vget h_step =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero => cases h_vget
          | succ val' =>
            cases val' with
            | zero =>
                cases h_vget
                refine ⟨_, R.leftDoneOk s', ?_⟩
                apply PointedLTS.WeakStep.of_tauStep
                exact Both.step.waitRightObserve rs s' x h_step
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | childHalt _ i s_w s' h_vget h_step =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero => cases h_vget
          | succ val' =>
            cases val' with
            | zero =>
                cases h_vget
                refine ⟨_, R.leftDoneOk s', ?_⟩
                apply PointedLTS.WeakStep.of_tauStep
                exact Both.step.waitRightHalt rs s' h_step
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | childCompleteContinue _ i s_w s' a h_vget _ h_thresh =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero => cases h_vget
          | succ val' =>
            cases val' with
            | zero =>
                cases h_vget
                rw [vset_one] at h_thresh
                simp [succCount] at h_thresh
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | childCompleteQuorum _ i s_w s' a h_vget h_step _ =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero => cases h_vget
          | succ val' =>
            cases val' with
            | zero =>
                cases h_vget
                refine ⟨_, R.bothCompleted, ?_⟩
                apply PointedLTS.WeakStep.of_tauStep
                exact Both.step.waitRightCompleteEnter rs s' a h_step
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | childFailContinue _ i s_w s' c h_vget _ h_thresh =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero => cases h_vget
          | succ val' =>
            cases val' with
            | zero =>
                cases h_vget
                rw [vset_one] at h_thresh
                simp [failCount] at h_thresh
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | childFailQuorum _ i s_w s' c h_vget h_step _ =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero => cases h_vget
          | succ val' =>
            cases val' with
            | zero =>
                cases h_vget
                refine ⟨_, R.rightBothFailed c, ?_⟩
                apply PointedLTS.WeakStep.of_tauStep
                exact Both.step.waitRightFailEnter rs s' c h_step
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | haltEnter _ =>
          refine ⟨_, R.haltingRight_postLD_at0 rs, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact Both.step.haltEnterFromLeftDoneOk rs
  | rightDoneOk ls =>
      cases hStep with
      | childTau _ i s_w s' h_vget h_step =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
              refine ⟨_, R.rightDoneOk s', ?_⟩
              apply PointedLTS.WeakStep.of_tauStep
              exact Both.step.waitLeftTau ls s' h_step
          | succ val' =>
            cases val' with
            | zero => cases h_vget
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | childObserve _ i s_w s' x h_vget h_step =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
              refine ⟨_, R.rightDoneOk s', ?_⟩
              apply PointedLTS.WeakStep.of_tauStep
              exact Both.step.waitLeftObserve ls s' x h_step
          | succ val' =>
            cases val' with
            | zero => cases h_vget
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | childHalt _ i s_w s' h_vget h_step =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
              refine ⟨_, R.rightDoneOk s', ?_⟩
              apply PointedLTS.WeakStep.of_tauStep
              exact Both.step.waitLeftHalt ls s' h_step
          | succ val' =>
            cases val' with
            | zero => cases h_vget
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | childCompleteContinue _ i s_w s' a h_vget _ h_thresh =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
              rw [vset_zero] at h_thresh
              simp [succCount] at h_thresh
          | succ val' =>
            cases val' with
            | zero => cases h_vget
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | childCompleteQuorum _ i s_w s' a h_vget h_step _ =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
              refine ⟨_, R.bothCompleted, ?_⟩
              apply PointedLTS.WeakStep.of_tauStep
              exact Both.step.waitLeftCompleteEnter ls s' a h_step
          | succ val' =>
            cases val' with
            | zero => cases h_vget
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | childFailContinue _ i s_w s' c h_vget _ h_thresh =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
              rw [vset_zero] at h_thresh
              simp [failCount] at h_thresh
          | succ val' =>
            cases val' with
            | zero => cases h_vget
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | childFailQuorum _ i s_w s' c h_vget h_step _ =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
              refine ⟨_, R.leftBothFailed c, ?_⟩
              apply PointedLTS.WeakStep.of_tauStep
              exact Both.step.waitLeftFailEnter ls s' c h_step
          | succ val' =>
            cases val' with
            | zero => cases h_vget
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | haltEnter _ =>
          refine ⟨_, R.haltAfterRightDone_at0 ls, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact Both.step.haltEnterFromRightDoneOk ls
  | leftFailed_run c rs =>
      cases hStep with
      | drainFailInner _ _ i s_w s' ℓ' h_vget h_step =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero => cases h_vget
          | succ val' =>
            cases val' with
            | zero =>
                cases h_vget
                refine ⟨_, R.leftFailed_run c s', ?_⟩
                apply PointedLTS.WeakStep.of_tauStep
                exact Both.step.drainRightFailInner c rs s' ℓ' h_step
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | drainFailChildFinal _ _ i s_w h_vget h_final =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero => cases h_vget
          | succ val' =>
            cases val' with
            | zero =>
                cases h_vget
                refine ⟨_, R.leftFailed_done c rs h_final, ?_⟩
                exact PointedLTS.TauStar.refl _
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | drainFailDone _ _ h_allDone =>
          simp [allDone] at h_allDone
  | leftFailed_done c rs hFinRs =>
      cases hStep with
      | drainFailInner _ _ i s_w s' ℓ' h_vget _ =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero => cases h_vget
          | succ val' =>
            cases val' with
            | zero => cases h_vget
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | drainFailChildFinal _ _ i s_w h_vget _ =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero => cases h_vget
          | succ val' =>
            cases val' with
            | zero => cases h_vget
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | drainFailDone _ _ _ =>
          refine ⟨_, R.leftFailed_done c rs hFinRs, ?_⟩
          apply PointedLTS.WeakStep.of_obs_step
            (by intro hh; cases hh)
          exact Both.step.drainRightFailDone c rs hFinRs
  | rightFailed_run c ls =>
      cases hStep with
      | drainFailInner _ _ i s_w s' ℓ' h_vget h_step =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
              refine ⟨_, R.rightFailed_run c s', ?_⟩
              apply PointedLTS.WeakStep.of_tauStep
              exact Both.step.drainLeftFailInner c ls s' ℓ' h_step
          | succ val' =>
            cases val' with
            | zero => cases h_vget
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | drainFailChildFinal _ _ i s_w h_vget h_final =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
              refine ⟨_, R.rightFailed_done c ls h_final, ?_⟩
              exact PointedLTS.TauStar.refl _
          | succ val' =>
            cases val' with
            | zero => cases h_vget
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | drainFailDone _ _ h_allDone =>
          simp [allDone] at h_allDone
  | rightFailed_done c ls hFinLs =>
      cases hStep with
      | drainFailInner _ _ i s_w s' ℓ' h_vget _ =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero => cases h_vget
          | succ val' =>
            cases val' with
            | zero => cases h_vget
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | drainFailChildFinal _ _ i s_w h_vget _ =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero => cases h_vget
          | succ val' =>
            cases val' with
            | zero => cases h_vget
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | drainFailDone _ _ _ =>
          refine ⟨_, R.rightFailed_done c ls hFinLs, ?_⟩
          apply PointedLTS.WeakStep.of_obs_step
            (by intro hh; cases hh)
          exact Both.step.drainLeftFailDone c ls hFinLs
  | bothCompleted =>
      cases hStep with
      | drainSuccInner _ i s_w s' ℓ' h_vget _ =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero => cases h_vget
          | succ val' =>
            cases val' with
            | zero => cases h_vget
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | drainSuccChildFinal _ i s_w h_vget _ =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero => cases h_vget
          | succ val' =>
            cases val' with
            | zero => cases h_vget
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | drainSuccDone _ _ =>
          refine ⟨_, R.bothCompleted, ?_⟩
          apply PointedLTS.WeakStep.of_obs_step
            (by intro hh; cases hh)
          exact Both.step.bothCompletedFire
  | leftBothFailed c =>
      cases hStep with
      | drainFailInner _ _ i s_w s' ℓ' h_vget _ =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero => cases h_vget
          | succ val' =>
            cases val' with
            | zero => cases h_vget
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | drainFailChildFinal _ _ i s_w h_vget _ =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero => cases h_vget
          | succ val' =>
            cases val' with
            | zero => cases h_vget
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | drainFailDone _ _ _ =>
          refine ⟨_, R.leftBothFailed c, ?_⟩
          apply PointedLTS.WeakStep.of_obs_step
            (by intro hh; cases hh)
          exact Both.step.leftBothFailedFire c
  | rightBothFailed c =>
      cases hStep with
      | drainFailInner _ _ i s_w s' ℓ' h_vget _ =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero => cases h_vget
          | succ val' =>
            cases val' with
            | zero => cases h_vget
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | drainFailChildFinal _ _ i s_w h_vget _ =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero => cases h_vget
          | succ val' =>
            cases val' with
            | zero => cases h_vget
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | drainFailDone _ _ _ =>
          refine ⟨_, R.rightBothFailed c, ?_⟩
          apply PointedLTS.WeakStep.of_obs_step
            (by intro hh; cases hh)
          exact Both.step.rightBothFailedFire c
  | haltingLeft ls rs =>
      cases hStep with
      | haltInner _ _ hi s_w s' ℓ' h_vget h_step =>
          cases h_vget
          refine ⟨_, R.haltingLeft s' rs, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact Both.step.haltLeftInner ls s' rs ℓ' h_step
      | haltAdvance _ _ hi h_atRest =>
          unfold childAtRest at h_atRest; rw [vget_zero] at h_atRest
          refine ⟨_, R.haltingRight rs ls h_atRest, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact Both.step.haltLeftDone ls rs h_atRest
      | haltDone _ _ h_geq =>
          simp [bs] at h_geq
  | haltingRight rs ls0 hLs =>
      cases hStep with
      | haltInner _ _ hi s_w s' ℓ' h_vget h_step =>
          cases h_vget
          refine ⟨_, R.haltingRight s' ls0 hLs, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact Both.step.haltRightInner rs s' ℓ' h_step
      | haltAdvance _ _ hi h_atRest =>
          unfold childAtRest at h_atRest; rw [vget_one] at h_atRest
          refine ⟨_, R.haltingRight_done rs ls0 hLs h_atRest, ?_⟩
          exact PointedLTS.TauStar.refl _
      | haltDone _ _ h_geq =>
          simp [bs] at h_geq
  | haltingRight_done rs ls0 hLs hRs =>
      cases hStep with
      | haltInner _ _ hi s_w s' ℓ' h_vget _ =>
          exact absurd hi (by simp [bs])
      | haltAdvance _ _ hi _ =>
          exact absurd hi (by simp [bs])
      | haltDone _ _ _ =>
          refine ⟨_, R.halted, ?_⟩
          apply PointedLTS.WeakStep.of_obs_step
            (by intro hh; cases hh)
          exact Both.step.haltRightDone rs hRs
  | haltingRight_postLD_at0 rs =>
      cases hStep with
      | haltInner _ _ hi s_w s' ℓ' h_vget _ =>
          -- i = 0, vget at 0 = completed, h_vget : completed = running s_w → False
          cases h_vget
      | haltAdvance _ _ hi _ =>
          -- i = 0, advance to haltingAll 1.  Both stays put.
          refine ⟨_, R.haltingRight_postLD_at1 rs, ?_⟩
          exact PointedLTS.TauStar.refl _
      | haltDone _ _ h_geq =>
          simp [bs] at h_geq
  | haltingRight_postLD_at1 rs =>
      cases hStep with
      | haltInner _ _ hi s_w s' ℓ' h_vget h_step =>
          -- i = 1, vget at 1 = running rs, OK.
          cases h_vget
          refine ⟨_, R.haltingRight_postLD_at1 s', ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact Both.step.haltRightInner rs s' ℓ' h_step
      | haltAdvance _ _ hi h_atRest =>
          -- i = 1, advance to haltingAll 2.  childAtRest at 1 = isFinal rs.
          unfold childAtRest at h_atRest; rw [vget_one] at h_atRest
          refine ⟨_, R.haltingRight_postLD_at2 rs h_atRest, ?_⟩
          exact PointedLTS.TauStar.refl _
      | haltDone _ _ h_geq =>
          simp [bs] at h_geq
  | haltingRight_postLD_at2 rs hRs =>
      cases hStep with
      | haltInner _ _ hi s_w s' ℓ' h_vget _ =>
          exact absurd hi (by simp [bs])
      | haltAdvance _ _ hi _ =>
          exact absurd hi (by simp [bs])
      | haltDone _ _ _ =>
          refine ⟨_, R.halted, ?_⟩
          apply PointedLTS.WeakStep.of_obs_step
            (by intro hh; cases hh)
          exact Both.step.haltRightDone rs hRs
  | haltAfterRightDone_at0 ls =>
      cases hStep with
      | haltInner _ _ hi s_w s' ℓ' h_vget h_step =>
          -- i = 0, vget at 0 = running ls.
          cases h_vget
          refine ⟨_, R.haltAfterRightDone_at0 s', ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact Both.step.haltAfterRightDoneInner ls s' ℓ' h_step
      | haltAdvance _ _ hi h_atRest =>
          unfold childAtRest at h_atRest; rw [vget_zero] at h_atRest
          refine ⟨_, R.haltAfterRightDone_at1 ls h_atRest, ?_⟩
          exact PointedLTS.TauStar.refl _
      | haltDone _ _ h_geq =>
          simp [bs] at h_geq
  | haltAfterRightDone_at1 ls hLs =>
      cases hStep with
      | haltInner _ _ hi s_w s' ℓ' h_vget _ =>
          -- i = 1, vget at 1 = completed → False.
          cases h_vget
      | haltAdvance _ _ hi _ =>
          -- i = 1, advance to haltingAll 2.
          refine ⟨_, R.haltAfterRightDone_at2 ls hLs, ?_⟩
          exact PointedLTS.TauStar.refl _
      | haltDone _ _ h_geq =>
          simp [bs] at h_geq
  | haltAfterRightDone_at2 ls hLs =>
      cases hStep with
      | haltInner _ _ hi s_w s' ℓ' h_vget _ =>
          exact absurd hi (by simp [bs])
      | haltAdvance _ _ hi _ =>
          exact absurd hi (by simp [bs])
      | haltDone _ _ _ =>
          refine ⟨_, R.halted, ?_⟩
          apply PointedLTS.WeakStep.of_obs_step
            (by intro hh; cases hh)
          exact Both.step.haltAfterRightDoneDone ls hLs
  | halted =>
      cases hStep

/-- **Lemma 2.**  At the homogeneous restriction `b₁ b₂ : Behavior Env A`,
    the dedicated `Both` LTS is weakly bisimilar to the LTS induced by
    the definitional equation `both = quorum 2 1 [b₁, b₂]`. -/
theorem both_weakBisim :
    WeakBisim (Both.lts b₁ b₂ e)
              (Quorum.lts 2 1 (bs b₁ b₂) e)
              (R b₁ b₂ e) := by
  refine ⟨?_, ?_, ?_⟩
  · exact R.running (b₁ e).init (b₂ e).init
  · intros s t s' ℓ hR hStep
    exact forward b₁ b₂ e hR hStep
  · intros s t t' ℓ hR hStep
    exact backward b₁ b₂ e hR hStep

/-- The special-case LTS induced by `both_via_quorum` equals the
    explicit `Quorum.lts 2 1 (bs b₁ b₂) e` form. -/
theorem definitionalLTS_eq :
    (both_via_quorum b₁ b₂) e = Quorum.lts 2 1 (bs b₁ b₂) e := rfl

end BothBisim
end AutonomyProgramming
