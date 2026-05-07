/-
**Lemma 1 of `lean/CLAIMS.md` §1.**  At the homogeneous restriction
`b₁ b₂ : Behavior Env A`, the dedicated `Parallel` LTS
(`Combinators/Parallel.lean`) is weakly bisimilar to the LTS induced
by the definitional equation `parallel = quorum 1 1 [b₁, b₂]`.

The bisim is **weak**, not strong: at the moment a child reaches a
final state during the success/fail drain phase, the special-case
LTS takes one extra `tau` step (`drainSuccChildFinal` /
`drainFailChildFinal`, which flips the child's status from
`running` to `completed`) before the outer terminal label fires
(`drainSuccDone` / `drainFailDone`, which gates on `allDone`).  The
dedicated `Parallel` LTS fires its terminal label directly when the
inner state becomes final.

The relation `R_par` therefore has two `drainSucc`-side constructors
per Parallel `*WonOk` phase, one for the pre-flip state and one for
the post-flip state; analogously for `*WonFail` and the halt phase.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior
import AutonomyProgramming.Bisimulation
import AutonomyProgramming.Combinators.Parallel
import AutonomyProgramming.Combinators.Quorum
import AutonomyProgramming.Combinators.Aliases

namespace AutonomyProgramming
namespace ParallelBisim

open Quorum (ChildStatus ChildVec vget vset succCount failCount allDone
             childAtRest)

variable {Env A : Type}
  (b₁ b₂ : Behavior Env A) (e : Env)

/-- Two-element list of behaviours used as `bs` in the `quorum 1 1`
    instance.  Pulled out so downstream constructions need not
    re-spell it. -/
@[reducible] def bs : List (Behavior Env A) := [b₁, b₂]

/-- The state-level relation `R_par`.  Constructors include both
    the "pre-flip" and "post-flip" cases for the drain and halt
    phases, capturing the asymmetry where the special-case LTS takes
    one extra `tau` step the dedicated does not. -/
inductive R :
    Parallel.State b₁ b₂ e →
    Quorum.State 1 1 (bs b₁ b₂) e → Prop where
  /-- Both branches active. -/
  | racing (ls : (b₁ e).State) (rs : (b₂ e).State) :
      R (.racing ls rs)
        (.active (.running ls, .running rs, ()))
  /-- Left completed, right still running. -/
  | leftWonOk_run (rs : (b₂ e).State) :
      R (.leftWonOk rs)
        (.drainSucc (.completed, .running rs, ()))
  /-- Left completed, right has reached an inner-final state and
      had its status flipped to `completed` by `drainSuccChildFinal`. -/
  | leftWonOk_done (rs : (b₂ e).State) (h : (b₂ e).isFinal rs) :
      R (.leftWonOk rs)
        (.drainSucc (.completed, .completed, ()))
  /-- Right completed, left still running. -/
  | rightWonOk_run (ls : (b₁ e).State) :
      R (.rightWonOk ls)
        (.drainSucc (.running ls, .completed, ()))
  /-- Right completed, left has reached inner-final and been flipped. -/
  | rightWonOk_done (ls : (b₁ e).State) (h : (b₁ e).isFinal ls) :
      R (.rightWonOk ls)
        (.drainSucc (.completed, .completed, ()))
  /-- Left failed, right still running. -/
  | leftWonFail_run (c : FailCode) (rs : (b₂ e).State) :
      R (.leftWonFail c rs)
        (.drainFail c (.failed c, .running rs, ()))
  /-- Left failed, right has reached inner-final and been flipped. -/
  | leftWonFail_done (c : FailCode) (rs : (b₂ e).State)
      (h : (b₂ e).isFinal rs) :
      R (.leftWonFail c rs)
        (.drainFail c (.failed c, .completed, ()))
  /-- Right failed, left still running. -/
  | rightWonFail_run (c : FailCode) (ls : (b₁ e).State) :
      R (.rightWonFail c ls)
        (.drainFail c (.running ls, .failed c, ()))
  /-- Right failed, left has reached inner-final and been flipped. -/
  | rightWonFail_done (c : FailCode) (ls : (b₁ e).State)
      (h : (b₁ e).isFinal ls) :
      R (.rightWonFail c ls)
        (.drainFail c (.completed, .failed c, ()))
  /-- External halt; left being drained. -/
  | haltingLeft (ls : (b₁ e).State) (rs : (b₂ e).State) :
      R (.haltingLeft ls rs)
        (.haltingAll 0 (.running ls, .running rs, ()))
  /-- External halt; left's drain has reached inner-final, advanced
      to draining right.  The dedicated LTS forgets the left state at
      this point; the special-case LTS retains it (running with a
      final inner state) in the child vector. -/
  | haltingRight (rs : (b₂ e).State) (ls0 : (b₁ e).State)
      (hLs : (b₁ e).isFinal ls0) :
      R (.haltingRight rs)
        (.haltingAll 1 (.running ls0, .running rs, ()))
  /-- External halt; both children at inner-final; special-case LTS
      has advanced past index 1 but not yet fired outer halt. -/
  | haltingRight_done (rs : (b₂ e).State) (ls0 : (b₁ e).State)
      (hLs : (b₁ e).isFinal ls0) (hRs : (b₂ e).isFinal rs) :
      R (.haltingRight rs)
        (.haltingAll 2 (.running ls0, .running rs, ()))
  /-- Both LTSs in their final-under-halt state. -/
  | halted : R .halted .halted

/-- Helper: at `bs = [b₁, b₂]`, succCount of any cv with `completed`
    at one position is at least 1 (≥ M = 1).  Used to discharge the
    threshold premise of `childCompleteQuorum`. -/
private theorem succCount_completed_at_zero_geq_one (rs_status : ChildStatus b₂ e) :
    succCount (bs b₁ b₂) e (.completed, rs_status, ()) ≥ 1 := by
  unfold succCount
  cases rs_status <;> simp [succCount, Nat.one_le_iff_ne_zero]

private theorem succCount_completed_at_one_geq_one (ls_status : ChildStatus b₁ e) :
    succCount (bs b₁ b₂) e (ls_status, .completed, ()) ≥ 1 := by
  unfold succCount
  cases ls_status <;> simp [succCount, Nat.one_le_iff_ne_zero]

private theorem failCount_failed_at_zero_geq_one (c : FailCode) (rs_status : ChildStatus b₂ e) :
    failCount (bs b₁ b₂) e (.failed c, rs_status, ()) ≥ 1 := by
  unfold failCount
  cases rs_status <;> simp [failCount, Nat.one_le_iff_ne_zero]

private theorem failCount_failed_at_one_geq_one (c : FailCode) (ls_status : ChildStatus b₁ e) :
    failCount (bs b₁ b₂) e (ls_status, .failed c, ()) ≥ 1 := by
  unfold failCount
  cases ls_status <;> simp [failCount, Nat.one_le_iff_ne_zero]

/-- Index 0 of `[b₁, b₂]`. -/
@[reducible] private def fin0 : Fin (bs b₁ b₂).length := ⟨0, by simp [bs]⟩

/-- Index 1 of `[b₁, b₂]`. -/
@[reducible] private def fin1 : Fin (bs b₁ b₂).length := ⟨1, by simp [bs]⟩

/-- Forward simulation: every dedicated `Parallel`-step is matched
    by a single `Quorum`-step (or two, in the drain phase) on the
    `quorum 1 1 [b₁, b₂]` side. -/
private theorem forward
    {s : Parallel.State b₁ b₂ e}
    {t : Quorum.State 1 1 (bs b₁ b₂) e}
    {s' : Parallel.State b₁ b₂ e} {ℓ : Label Unit}
    (hR : R b₁ b₂ e s t)
    (hStep : Parallel.step b₁ b₂ e s ℓ s') :
    ∃ t' : Quorum.State 1 1 (bs b₁ b₂) e,
      R b₁ b₂ e s' t' ∧
      PointedLTS.WeakStep (Quorum.lts 1 1 (bs b₁ b₂) e) t ℓ t' := by
  cases hR with
  | racing ls rs =>
      cases hStep with
      | leftTau _ ls' _ h =>
          refine ⟨_, R.racing ls' rs, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childTau Env A 1 1 (bs b₁ b₂) e
            (ChildStatus.running ls, ChildStatus.running rs, ())
            (fin0 b₁ b₂) ls ls' rfl h
      | leftObserve _ ls' _ x h =>
          refine ⟨_, R.racing ls' rs, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childObserve Env A 1 1 (bs b₁ b₂) e
            (ChildStatus.running ls, ChildStatus.running rs, ())
            (fin0 b₁ b₂) ls ls' x rfl h
      | leftComplete _ ls' _ a h =>
          refine ⟨_, R.leftWonOk_run rs, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childCompleteQuorum Env A 1 1 (bs b₁ b₂) e
            (ChildStatus.running ls, ChildStatus.running rs, ())
            (fin0 b₁ b₂) ls ls' a rfl h
            (succCount_completed_at_zero_geq_one b₁ b₂ e _)
      | leftFail _ ls' _ c h =>
          refine ⟨_, R.leftWonFail_run c rs, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childFailQuorum Env A 1 1 (bs b₁ b₂) e
            (ChildStatus.running ls, ChildStatus.running rs, ())
            (fin0 b₁ b₂) ls ls' c rfl h
            (failCount_failed_at_zero_geq_one b₁ b₂ e c _)
      | rightTau _ _ rs' h =>
          refine ⟨_, R.racing ls rs', ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childTau Env A 1 1 (bs b₁ b₂) e
            (ChildStatus.running ls, ChildStatus.running rs, ())
            (fin1 b₁ b₂) rs rs' rfl h
      | rightObserve _ _ rs' x h =>
          refine ⟨_, R.racing ls rs', ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childObserve Env A 1 1 (bs b₁ b₂) e
            (ChildStatus.running ls, ChildStatus.running rs, ())
            (fin1 b₁ b₂) rs rs' x rfl h
      | rightComplete _ _ rs' b h =>
          refine ⟨_, R.rightWonOk_run ls, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childCompleteQuorum Env A 1 1 (bs b₁ b₂) e
            (ChildStatus.running ls, ChildStatus.running rs, ())
            (fin1 b₁ b₂) rs rs' b rfl h
            (succCount_completed_at_one_geq_one b₁ b₂ e _)
      | rightFail _ _ rs' c h =>
          refine ⟨_, R.rightWonFail_run c ls, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childFailQuorum Env A 1 1 (bs b₁ b₂) e
            (ChildStatus.running ls, ChildStatus.running rs, ())
            (fin1 b₁ b₂) rs rs' c rfl h
            (failCount_failed_at_one_geq_one b₁ b₂ e c _)
      | leftHaltInner _ ls' _ h =>
          refine ⟨_, R.racing ls' rs, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childHalt Env A 1 1 (bs b₁ b₂) e
            (ChildStatus.running ls, ChildStatus.running rs, ())
            (fin0 b₁ b₂) ls ls' rfl h
      | rightHaltInner _ _ rs' h =>
          refine ⟨_, R.racing ls rs', ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.childHalt Env A 1 1 (bs b₁ b₂) e
            (ChildStatus.running ls, ChildStatus.running rs, ())
            (fin1 b₁ b₂) rs rs' rfl h
      | haltEnter _ _ =>
          refine ⟨_, R.haltingLeft ls rs, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.haltEnter Env A 1 1 (bs b₁ b₂) e
            (ChildStatus.running ls, ChildStatus.running rs, ())
  | leftWonOk_run rs =>
      cases hStep with
      | drainRightOkInner _ rs' ℓ' h =>
          refine ⟨_, R.leftWonOk_run rs', ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.drainSuccInner Env A 1 1 (bs b₁ b₂) e
            (.completed, .running rs, ())
            (fin1 b₁ b₂) rs rs' ℓ' rfl h
      | drainRightOkDone _ hFin =>
          refine ⟨_, R.leftWonOk_done rs hFin, ?_⟩
          refine ⟨Quorum.State.drainSucc (.completed, .completed, ()),
                  Quorum.State.drainSucc (.completed, .completed, ()),
                  ?_, ?_, PointedLTS.TauStar.refl _⟩
          · exact PointedLTS.TauStar.step
              (@Quorum.step.drainSuccChildFinal Env A 1 1 (bs b₁ b₂) e
                (.completed, .running rs, ())
                (fin1 b₁ b₂) rs rfl hFin)
              (PointedLTS.TauStar.refl _)
          · exact @Quorum.step.drainSuccDone Env A 1 1 (bs b₁ b₂) e
              (.completed, .completed, ()) (by simp [allDone])
  | leftWonOk_done rs hFinRs =>
      cases hStep with
      | drainRightOkInner _ rs' ℓ' h =>
          exact (hFinRs ℓ' rs' h).elim
      | drainRightOkDone _ _ =>
          refine ⟨_, R.leftWonOk_done rs hFinRs, ?_⟩
          apply PointedLTS.WeakStep.of_obs_step
            (by intro hh; cases hh)
          exact @Quorum.step.drainSuccDone Env A 1 1 (bs b₁ b₂) e
            (.completed, .completed, ()) (by simp [allDone])
  | rightWonOk_run ls =>
      cases hStep with
      | drainLeftOkInner _ ls' ℓ' h =>
          refine ⟨_, R.rightWonOk_run ls', ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.drainSuccInner Env A 1 1 (bs b₁ b₂) e
            (.running ls, .completed, ())
            (fin0 b₁ b₂) ls ls' ℓ' rfl h
      | drainLeftOkDone _ hFin =>
          refine ⟨_, R.rightWonOk_done ls hFin, ?_⟩
          refine ⟨Quorum.State.drainSucc (.completed, .completed, ()),
                  Quorum.State.drainSucc (.completed, .completed, ()),
                  ?_, ?_, PointedLTS.TauStar.refl _⟩
          · exact PointedLTS.TauStar.step
              (@Quorum.step.drainSuccChildFinal Env A 1 1 (bs b₁ b₂) e
                (.running ls, .completed, ())
                (fin0 b₁ b₂) ls rfl hFin)
              (PointedLTS.TauStar.refl _)
          · exact @Quorum.step.drainSuccDone Env A 1 1 (bs b₁ b₂) e
              (.completed, .completed, ()) (by simp [allDone])
  | rightWonOk_done ls hFinLs =>
      cases hStep with
      | drainLeftOkInner _ ls' ℓ' h =>
          exact (hFinLs ℓ' ls' h).elim
      | drainLeftOkDone _ _ =>
          refine ⟨_, R.rightWonOk_done ls hFinLs, ?_⟩
          apply PointedLTS.WeakStep.of_obs_step
            (by intro hh; cases hh)
          exact @Quorum.step.drainSuccDone Env A 1 1 (bs b₁ b₂) e
            (.completed, .completed, ()) (by simp [allDone])
  | leftWonFail_run c rs =>
      cases hStep with
      | drainRightFailInner _ _ rs' ℓ' h =>
          refine ⟨_, R.leftWonFail_run c rs', ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.drainFailInner Env A 1 1 (bs b₁ b₂) e c
            (.failed c, .running rs, ())
            (fin1 b₁ b₂) rs rs' ℓ' rfl h
      | drainRightFailDone _ _ hFin =>
          refine ⟨_, R.leftWonFail_done c rs hFin, ?_⟩
          refine ⟨Quorum.State.drainFail c (.failed c, .completed, ()),
                  Quorum.State.drainFail c (.failed c, .completed, ()),
                  ?_, ?_, PointedLTS.TauStar.refl _⟩
          · exact PointedLTS.TauStar.step
              (@Quorum.step.drainFailChildFinal Env A 1 1 (bs b₁ b₂) e c
                (.failed c, .running rs, ())
                (fin1 b₁ b₂) rs rfl hFin)
              (PointedLTS.TauStar.refl _)
          · exact @Quorum.step.drainFailDone Env A 1 1 (bs b₁ b₂) e c
              (.failed c, .completed, ()) (by simp [allDone])
  | leftWonFail_done c rs hFinRs =>
      cases hStep with
      | drainRightFailInner _ _ rs' ℓ' h =>
          exact (hFinRs ℓ' rs' h).elim
      | drainRightFailDone _ _ _ =>
          refine ⟨_, R.leftWonFail_done c rs hFinRs, ?_⟩
          apply PointedLTS.WeakStep.of_obs_step
            (by intro hh; cases hh)
          exact @Quorum.step.drainFailDone Env A 1 1 (bs b₁ b₂) e c
            (.failed c, .completed, ()) (by simp [allDone])
  | rightWonFail_run c ls =>
      cases hStep with
      | drainLeftFailInner _ _ ls' ℓ' h =>
          refine ⟨_, R.rightWonFail_run c ls', ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.drainFailInner Env A 1 1 (bs b₁ b₂) e c
            (.running ls, .failed c, ())
            (fin0 b₁ b₂) ls ls' ℓ' rfl h
      | drainLeftFailDone _ _ hFin =>
          refine ⟨_, R.rightWonFail_done c ls hFin, ?_⟩
          refine ⟨Quorum.State.drainFail c (.completed, .failed c, ()),
                  Quorum.State.drainFail c (.completed, .failed c, ()),
                  ?_, ?_, PointedLTS.TauStar.refl _⟩
          · exact PointedLTS.TauStar.step
              (@Quorum.step.drainFailChildFinal Env A 1 1 (bs b₁ b₂) e c
                (.running ls, .failed c, ())
                (fin0 b₁ b₂) ls rfl hFin)
              (PointedLTS.TauStar.refl _)
          · exact @Quorum.step.drainFailDone Env A 1 1 (bs b₁ b₂) e c
              (.completed, .failed c, ()) (by simp [allDone])
  | rightWonFail_done c ls hFinLs =>
      cases hStep with
      | drainLeftFailInner _ _ ls' ℓ' h =>
          exact (hFinLs ℓ' ls' h).elim
      | drainLeftFailDone _ _ _ =>
          refine ⟨_, R.rightWonFail_done c ls hFinLs, ?_⟩
          apply PointedLTS.WeakStep.of_obs_step
            (by intro hh; cases hh)
          exact @Quorum.step.drainFailDone Env A 1 1 (bs b₁ b₂) e c
            (.completed, .failed c, ()) (by simp [allDone])
  | haltingLeft ls rs =>
      cases hStep with
      | haltLeftInner _ ls' _ ℓ' h =>
          refine ⟨_, R.haltingLeft ls' rs, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.haltInner Env A 1 1 (bs b₁ b₂) e
            0 (.running ls, .running rs, ()) (by simp [bs])
            ls ls' ℓ' rfl h
      | haltLeftDone _ _ hFin =>
          refine ⟨_, R.haltingRight rs ls hFin, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.haltAdvance Env A 1 1 (bs b₁ b₂) e
            0 (.running ls, .running rs, ()) (by simp [bs])
            (by simp [childAtRest, vget, hFin])
  | haltingRight rs ls0 hLs =>
      cases hStep with
      | haltRightInner _ rs' ℓ' h =>
          refine ⟨_, R.haltingRight rs' ls0 hLs, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact @Quorum.step.haltInner Env A 1 1 (bs b₁ b₂) e
            1 (.running ls0, .running rs, ()) (by simp [bs])
            rs rs' ℓ' rfl h
      | haltRightDone _ hFinRs =>
          refine ⟨_, R.halted, ?_⟩
          refine ⟨Quorum.State.haltingAll 2 (.running ls0, .running rs, ()),
                  Quorum.State.halted,
                  ?_, ?_, PointedLTS.TauStar.refl _⟩
          · exact PointedLTS.TauStar.step
              (@Quorum.step.haltAdvance Env A 1 1 (bs b₁ b₂) e
                1 (.running ls0, .running rs, ()) (by simp [bs])
                (by simp [childAtRest, vget, hFinRs]))
              (PointedLTS.TauStar.refl _)
          · exact @Quorum.step.haltDone Env A 1 1 (bs b₁ b₂) e
              2 (.running ls0, .running rs, ()) (by simp [bs])
  | haltingRight_done rs ls0 hLs hRs =>
      cases hStep with
      | haltRightInner _ rs' ℓ' h =>
          exact (hRs ℓ' rs' h).elim
      | haltRightDone _ _ =>
          refine ⟨_, R.halted, ?_⟩
          apply PointedLTS.WeakStep.of_obs_step
            (by intro hh; cases hh)
          exact @Quorum.step.haltDone Env A 1 1 (bs b₁ b₂) e
            2 (.running ls0, .running rs, ()) (by simp [bs])
  | halted =>
      cases hStep

/-! ### Bespoke reduction lemmas for `bs = [b₁, b₂]` -/

/-- Index 0 of `[b₁, b₂]` is in range. -/
private theorem zero_lt_bs : (0 : Nat) < (bs b₁ b₂).length := by simp [bs]

/-- Index 1 of `[b₁, b₂]` is in range. -/
private theorem one_lt_bs : (1 : Nat) < (bs b₁ b₂).length := by simp [bs]

/-- An `Fin (bs b₁ b₂).length` value of 2 or more is impossible. -/
private theorem not_two_lt_bs (n : Nat) : ¬ (n + 2 < (bs b₁ b₂).length) := by
  intro h
  simp [bs] at h
  omega

/-- Helper: vget at concrete index 0 is the first component. -/
private theorem vget_zero
    (s1 : ChildStatus b₁ e) (s2 : ChildStatus b₂ e)
    (hi : (0 : Nat) < (bs b₁ b₂).length) :
    vget (bs b₁ b₂) e (s1, s2, ()) ⟨0, hi⟩ = s1 := rfl

/-- Helper: vget at concrete index 1 is the second component. -/
private theorem vget_one
    (s1 : ChildStatus b₁ e) (s2 : ChildStatus b₂ e)
    (hi : (1 : Nat) < (bs b₁ b₂).length) :
    vget (bs b₁ b₂) e (s1, s2, ()) ⟨1, hi⟩ = s2 := rfl

/-- Helper: vset at index 0 replaces the first component. -/
private theorem vset_zero
    (s1 : ChildStatus b₁ e) (s2 : ChildStatus b₂ e)
    (x : ChildStatus b₁ e)
    (hi : (0 : Nat) < (bs b₁ b₂).length) :
    vset (bs b₁ b₂) e (s1, s2, ()) ⟨0, hi⟩ x = (x, s2, ()) := rfl

/-- Helper: vset at index 1 replaces the second component. -/
private theorem vset_one
    (s1 : ChildStatus b₁ e) (s2 : ChildStatus b₂ e)
    (x : ChildStatus b₂ e)
    (hi : (1 : Nat) < (bs b₁ b₂).length) :
    vset (bs b₁ b₂) e (s1, s2, ()) ⟨1, hi⟩ x = (s1, x, ()) := rfl

/-- `(bs b₁ b₂).get ⟨0, _⟩ = b₁`. -/
private theorem bs_get_zero (hi : (0 : Nat) < (bs b₁ b₂).length) :
    (bs b₁ b₂).get ⟨0, hi⟩ = b₁ := rfl

/-- `(bs b₁ b₂).get ⟨1, _⟩ = b₂`. -/
private theorem bs_get_one (hi : (1 : Nat) < (bs b₁ b₂).length) :
    (bs b₁ b₂).get ⟨1, hi⟩ = b₂ := rfl

/-- Backward simulation: every `Quorum`-step on the `quorum 1 1`
    side is matched by a `WeakStep` on the dedicated `Parallel` side. -/
private theorem backward
    {s : Parallel.State b₁ b₂ e}
    {t : Quorum.State 1 1 (bs b₁ b₂) e}
    {t' : Quorum.State 1 1 (bs b₁ b₂) e} {ℓ : Label Unit}
    (hR : R b₁ b₂ e s t)
    (hStep : Quorum.step 1 1 (bs b₁ b₂) e t ℓ t') :
    ∃ s' : Parallel.State b₁ b₂ e,
      R b₁ b₂ e s' t' ∧
      PointedLTS.WeakStep (Parallel.lts b₁ b₂ e) s ℓ s' := by
  cases hR with
  | racing ls rs =>
      cases hStep with
      | childTau _ i s_w s' h_vget h_step =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
              refine ⟨_, R.racing s' rs, ?_⟩
              apply PointedLTS.WeakStep.of_tauStep
              exact Parallel.step.leftTau ls s' rs h_step
          | succ val' =>
            cases val' with
            | zero =>
                cases h_vget
                refine ⟨_, R.racing ls s', ?_⟩
                apply PointedLTS.WeakStep.of_tauStep
                exact Parallel.step.rightTau ls rs s' h_step
            | succ _ =>
                exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | childObserve _ i s_w s' x h_vget h_step =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
              refine ⟨_, R.racing s' rs, ?_⟩
              apply PointedLTS.WeakStep.of_tauStep
              exact Parallel.step.leftObserve ls s' rs x h_step
          | succ val' =>
            cases val' with
            | zero =>
                cases h_vget
                refine ⟨_, R.racing ls s', ?_⟩
                apply PointedLTS.WeakStep.of_tauStep
                exact Parallel.step.rightObserve ls rs s' x h_step
            | succ _ =>
                exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | childCompleteContinue _ i s_w s' a h_vget _ h_thresh =>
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
            | succ _ =>
                exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | childCompleteQuorum _ i s_w s' a h_vget h_step _ =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
              refine ⟨_, R.leftWonOk_run rs, ?_⟩
              apply PointedLTS.WeakStep.of_tauStep
              exact Parallel.step.leftComplete ls s' rs a h_step
          | succ val' =>
            cases val' with
            | zero =>
                cases h_vget
                refine ⟨_, R.rightWonOk_run ls, ?_⟩
                apply PointedLTS.WeakStep.of_tauStep
                exact Parallel.step.rightComplete ls rs s' a h_step
            | succ _ =>
                exact absurd isLt (not_two_lt_bs b₁ b₂ _)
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
            | succ _ =>
                exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | childFailQuorum _ i s_w s' c h_vget h_step _ =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
              refine ⟨_, R.leftWonFail_run c rs, ?_⟩
              apply PointedLTS.WeakStep.of_tauStep
              exact Parallel.step.leftFail ls s' rs c h_step
          | succ val' =>
            cases val' with
            | zero =>
                cases h_vget
                refine ⟨_, R.rightWonFail_run c ls, ?_⟩
                apply PointedLTS.WeakStep.of_tauStep
                exact Parallel.step.rightFail ls rs s' c h_step
            | succ _ =>
                exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | childHalt _ i s_w s' h_vget h_step =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
              refine ⟨_, R.racing s' rs, ?_⟩
              apply PointedLTS.WeakStep.of_tauStep
              exact Parallel.step.leftHaltInner ls s' rs h_step
          | succ val' =>
            cases val' with
            | zero =>
                cases h_vget
                refine ⟨_, R.racing ls s', ?_⟩
                apply PointedLTS.WeakStep.of_tauStep
                exact Parallel.step.rightHaltInner ls rs s' h_step
            | succ _ =>
                exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | haltEnter _ =>
          refine ⟨_, R.haltingLeft ls rs, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact Parallel.step.haltEnter ls rs
  | leftWonOk_run rs =>
      cases hStep with
      | drainSuccInner _ i s_w s' ℓ' h_vget h_step =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
          | succ val' =>
            cases val' with
            | zero =>
                cases h_vget
                refine ⟨_, R.leftWonOk_run s', ?_⟩
                apply PointedLTS.WeakStep.of_tauStep
                exact Parallel.step.drainRightOkInner rs s' ℓ' h_step
            | succ _ =>
                exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | drainSuccChildFinal _ i s_w h_vget h_final =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
          | succ val' =>
            cases val' with
            | zero =>
                cases h_vget
                refine ⟨_, R.leftWonOk_done rs h_final, ?_⟩
                exact PointedLTS.TauStar.refl _
            | succ _ =>
                exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | drainSuccDone _ h_allDone =>
          simp [allDone] at h_allDone
  | leftWonOk_done rs hFinRs =>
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
          refine ⟨_, R.leftWonOk_done rs hFinRs, ?_⟩
          apply PointedLTS.WeakStep.of_obs_step
            (by intro hh; cases hh)
          exact Parallel.step.drainRightOkDone rs hFinRs
  | rightWonOk_run ls =>
      cases hStep with
      | drainSuccInner _ i s_w s' ℓ' h_vget h_step =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
              refine ⟨_, R.rightWonOk_run s', ?_⟩
              apply PointedLTS.WeakStep.of_tauStep
              exact Parallel.step.drainLeftOkInner ls s' ℓ' h_step
          | succ val' =>
            cases val' with
            | zero => cases h_vget
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | drainSuccChildFinal _ i s_w h_vget h_final =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
              refine ⟨_, R.rightWonOk_done ls h_final, ?_⟩
              exact PointedLTS.TauStar.refl _
          | succ val' =>
            cases val' with
            | zero => cases h_vget
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | drainSuccDone _ h_allDone =>
          simp [allDone] at h_allDone
  | rightWonOk_done ls hFinLs =>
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
          refine ⟨_, R.rightWonOk_done ls hFinLs, ?_⟩
          apply PointedLTS.WeakStep.of_obs_step
            (by intro hh; cases hh)
          exact Parallel.step.drainLeftOkDone ls hFinLs
  | leftWonFail_run c rs =>
      cases hStep with
      | drainFailInner _ _ i s_w s' ℓ' h_vget h_step =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero => cases h_vget
          | succ val' =>
            cases val' with
            | zero =>
                cases h_vget
                refine ⟨_, R.leftWonFail_run c s', ?_⟩
                apply PointedLTS.WeakStep.of_tauStep
                exact Parallel.step.drainRightFailInner c rs s' ℓ' h_step
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | drainFailChildFinal _ _ i s_w h_vget h_final =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero => cases h_vget
          | succ val' =>
            cases val' with
            | zero =>
                cases h_vget
                refine ⟨_, R.leftWonFail_done c rs h_final, ?_⟩
                exact PointedLTS.TauStar.refl _
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | drainFailDone _ _ h_allDone =>
          simp [allDone] at h_allDone
  | leftWonFail_done c rs hFinRs =>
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
          refine ⟨_, R.leftWonFail_done c rs hFinRs, ?_⟩
          apply PointedLTS.WeakStep.of_obs_step
            (by intro hh; cases hh)
          exact Parallel.step.drainRightFailDone c rs hFinRs
  | rightWonFail_run c ls =>
      cases hStep with
      | drainFailInner _ _ i s_w s' ℓ' h_vget h_step =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
              refine ⟨_, R.rightWonFail_run c s', ?_⟩
              apply PointedLTS.WeakStep.of_tauStep
              exact Parallel.step.drainLeftFailInner c ls s' ℓ' h_step
          | succ val' =>
            cases val' with
            | zero => cases h_vget
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | drainFailChildFinal _ _ i s_w h_vget h_final =>
          obtain ⟨val, isLt⟩ := i
          cases val with
          | zero =>
              cases h_vget
              refine ⟨_, R.rightWonFail_done c ls h_final, ?_⟩
              exact PointedLTS.TauStar.refl _
          | succ val' =>
            cases val' with
            | zero => cases h_vget
            | succ _ => exact absurd isLt (not_two_lt_bs b₁ b₂ _)
      | drainFailDone _ _ h_allDone =>
          simp [allDone] at h_allDone
  | rightWonFail_done c ls hFinLs =>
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
          refine ⟨_, R.rightWonFail_done c ls hFinLs, ?_⟩
          apply PointedLTS.WeakStep.of_obs_step
            (by intro hh; cases hh)
          exact Parallel.step.drainLeftFailDone c ls hFinLs
  | haltingLeft ls rs =>
      cases hStep with
      | haltInner _ _ hi s_w s' ℓ' h_vget h_step =>
          -- The constructor's `i` matches the source pattern `haltingAll 0`,
          -- so i = 0 is forced. Sub-case: vget at 0 = running ls.
          cases h_vget
          refine ⟨_, R.haltingLeft s' rs, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact Parallel.step.haltLeftInner ls s' rs ℓ' h_step
      | haltAdvance _ _ hi h_atRest =>
          -- i = 0 forced. childAtRest at 0 = isFinal of vget at 0 = isFinal ls.
          simp [childAtRest] at h_atRest
          refine ⟨_, R.haltingRight rs ls h_atRest, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact Parallel.step.haltLeftDone ls rs h_atRest
      | haltDone _ _ h_geq =>
          simp [bs] at h_geq
  | haltingRight rs ls0 hLs =>
      cases hStep with
      | haltInner _ _ hi s_w s' ℓ' h_vget h_step =>
          -- i = 1 forced from source pattern haltingAll 1.
          cases h_vget
          refine ⟨_, R.haltingRight s' ls0 hLs, ?_⟩
          apply PointedLTS.WeakStep.of_tauStep
          exact Parallel.step.haltRightInner rs s' ℓ' h_step
      | haltAdvance _ _ hi h_atRest =>
          -- i = 1, childAtRest 1 = isFinal of vget at 1 = isFinal rs.
          simp [childAtRest] at h_atRest
          refine ⟨_, R.haltingRight_done rs ls0 hLs h_atRest, ?_⟩
          exact PointedLTS.TauStar.refl _
      | haltDone _ _ h_geq =>
          simp [bs] at h_geq
  | haltingRight_done rs ls0 hLs hRs =>
      cases hStep with
      | haltInner _ _ hi s_w s' ℓ' h_vget _ =>
          -- i = 2 forced. But hi : 2 < bs.length, contradiction.
          exact absurd hi (by simp [bs])
      | haltAdvance _ _ hi _ =>
          exact absurd hi (by simp [bs])
      | haltDone _ _ _ =>
          refine ⟨_, R.halted, ?_⟩
          apply PointedLTS.WeakStep.of_obs_step
            (by intro hh; cases hh)
          exact Parallel.step.haltRightDone rs hRs
  | halted =>
      cases hStep

/-- **Lemma 1.**  At the homogeneous restriction `b₁ b₂ : Behavior Env A`,
    the dedicated `Parallel` LTS is weakly bisimilar to the LTS
    induced by the definitional equation
    `parallel = quorum 1 1 [b₁, b₂]`. -/
theorem parallel_weakBisim :
    WeakBisim (Parallel.lts b₁ b₂ e)
              (Quorum.lts 1 1 (bs b₁ b₂) e)
              (R b₁ b₂ e) := by
  refine ⟨?_, ?_, ?_⟩
  · exact R.racing (b₁ e).init (b₂ e).init
  · intros s t s' ℓ hR hStep
    exact forward b₁ b₂ e hR hStep
  · intros s t t' ℓ hR hStep
    exact backward b₁ b₂ e hR hStep

/-- The special-case LTS induced by `parallel_via_quorum` equals the
    explicit `Quorum.lts 1 1 (bs b₁ b₂) e` form by `rfl`. -/
theorem definitionalLTS_eq :
    (parallel_via_quorum b₁ b₂) e = Quorum.lts 1 1 (bs b₁ b₂) e := rfl

end ParallelBisim
end AutonomyProgramming
