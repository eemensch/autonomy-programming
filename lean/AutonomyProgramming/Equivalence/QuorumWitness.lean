/-
Witness exhibition for `Indep_quorum` (Layer 4 of W7).

Builds the witness `W_quorum : Comb Env Unit` and proves
`P_quorum ((denot W_quorum) e)` for every `e`.

The witness is `quorumC 1 1 [child, child]` where
`child = bindC (atom run_succ) (fun _ => atom run_succ)` and
`run_succ` is the always-succeed atomic outcome.  At the active
phase, each child can independently take a τ-step (via `bind`'s
`handoff` rule lifted to the quorum's `childTau` rule), and the two
single-step τ-orderings reconverge after one more τ — the diamond
required by `P_quorum`.
-/

import AutonomyProgramming.Combinators.Action
import AutonomyProgramming.Combinators.Bind
import AutonomyProgramming.Combinators.Quorum
import AutonomyProgramming.Bisimulation
import AutonomyProgramming.Equivalence.Syntax
import AutonomyProgramming.Equivalence.Invariants

namespace AutonomyProgramming
namespace Equivalence

/-- The always-succeed atomic outcome. -/
def runSucc {Env : Type} : Env → Action.Outcome Unit :=
  fun _ => Action.Outcome.success ()

/-- A single child of the quorum witness: a `bindC` chain whose
    outer behaviour fires a τ-step at the bind handoff (when the
    inner action emits `complete ()`).  This τ-step is what makes
    the quorum's `childTau` rule available, producing the
    distinct-τ-successor pair required for `P_quorum`. -/
def childW (Env : Type) : Comb Env Unit :=
  Comb.bindC (Comb.atom (runSucc (Env := Env)))
             (fun _ => Comb.atom (runSucc (Env := Env)))

/-- Witness combinator for `Indep_quorum`: M = K = 1, two
    `bindC`-shaped children. -/
def W_quorum (Env : Type) : Comb Env Unit :=
  Comb.quorumC 1 1
    (CombList.cons (childW Env) (CombList.cons (childW Env) CombList.nil))

/-- The denoted child behaviour. -/
private def cw (Env : Type) : Behavior Env Unit :=
  bind (action (runSucc (Env := Env))) (fun _ => action (runSucc (Env := Env)))

/-- The two-element list of children that `denot W_quorum` reduces to. -/
private def bsW (Env : Type) : List (Behavior Env Unit) := [cw Env, cw Env]

/-- Bind state of a single child at the bind-left, action-running point. -/
@[reducible] private def bL {Env : Type} (e : Env) : (cw Env e).State :=
  Bind.State.inLeft Action.State.running

/-- Bind state of a single child after the handoff τ-step:
    bind-right with action-running. -/
@[reducible] private def bR {Env : Type} (e : Env) : (cw Env e).State :=
  Bind.State.inRight () Action.State.running

/-- The bind-handoff τ-step on a single child: the inner action emits
    `complete ()` and bind absorbs it to outer τ. -/
private theorem child_tau_step {Env : Type} (e : Env) :
    (cw Env e).step (bL e) Label.tau (bR e) := by
  refine @Bind.step.handoff Env Unit Unit
    (action (runSucc (Env := Env)))
    (fun _ => action (runSucc (Env := Env)))
    e Action.State.running Action.State.done () ?_
  exact Action.step.complete ()

/-- Index 0 of `bsW`. -/
@[reducible] private def i0 (Env : Type) : Fin (bsW Env).length :=
  ⟨0, by simp [bsW]⟩

/-- Index 1 of `bsW`. -/
@[reducible] private def i1 (Env : Type) : Fin (bsW Env).length :=
  ⟨1, by simp [bsW]⟩

@[reducible] private def cv0 {Env : Type} (e : Env) :
    Quorum.ChildVec (bsW Env) e :=
  (Quorum.ChildStatus.running (bL e),
   Quorum.ChildStatus.running (bL e), ())

@[reducible] private def cv_after0 {Env : Type} (e : Env) :
    Quorum.ChildVec (bsW Env) e :=
  (Quorum.ChildStatus.running (bR e),
   Quorum.ChildStatus.running (bL e), ())

@[reducible] private def cv_after1 {Env : Type} (e : Env) :
    Quorum.ChildVec (bsW Env) e :=
  (Quorum.ChildStatus.running (bL e),
   Quorum.ChildStatus.running (bR e), ())

@[reducible] private def cv_after_both {Env : Type} (e : Env) :
    Quorum.ChildVec (bsW Env) e :=
  (Quorum.ChildStatus.running (bR e),
   Quorum.ChildStatus.running (bR e), ())

/-- The denoted LTS of the witness equals `Quorum.lts 1 1 (bsW Env) e`. -/
private theorem denot_W_quorum_eq {Env : Type} (e : Env) :
    (denot (W_quorum Env)) e = Quorum.lts 1 1 (bsW Env) e := rfl

/-- **The witness satisfies `P_quorum`.**  At the active phase, the
    two children's bind-handoff τ-steps form a τ-diamond. -/
theorem W_quorum_satisfies_P_quorum {Env : Type} (e : Env) :
    P_quorum ((denot (W_quorum Env)) e) := by
  refine ⟨Quorum.State.active (cv0 e),
          PointedLTS.TauStar.refl _,
          Quorum.State.active (cv_after0 e),
          Quorum.State.active (cv_after1 e),
          Quorum.State.active (cv_after_both e),
          ?_, ?_, ?_, ?_, ?_⟩
  · -- s τ→ s₁: childTau on index 0
    exact @Quorum.step.childTau Env Unit 1 1 (bsW Env) e
      (cv0 e) (i0 Env) (bL e) (bR e) rfl
      (child_tau_step e)
  · -- s τ→ s₂: childTau on index 1
    exact @Quorum.step.childTau Env Unit 1 1 (bsW Env) e
      (cv0 e) (i1 Env) (bL e) (bR e) rfl
      (child_tau_step e)
  · -- s₁ ≠ s₂: their first child statuses differ.  We use a Boolean
    -- discriminator that returns `true` exactly when the first
    -- child's bind-state is `inRight`.  cv_after0 has it `inRight`;
    -- cv_after1 has it `inLeft`.
    intro h
    let discr : Quorum.State 1 1 (bsW Env) e → Bool := fun s =>
      match s with
      | Quorum.State.active
          (Quorum.ChildStatus.running (Bind.State.inRight _ _), _, _) =>
            true
      | _ => false
    -- discr reduces to `true` on `active cv_after0` and to `false` on
    -- `active cv_after1` definitionally because `cv_after0`,
    -- `cv_after1`, `bL`, `bR` are reducible.  congrArg then forces
    -- `true = false`, which is False.
    have hcong : discr (Quorum.State.active (cv_after0 e)) =
                 discr (Quorum.State.active (cv_after1 e)) :=
      congrArg discr h
    exact Bool.noConfusion (by exact hcong : (true : Bool) = false)
  · -- s₁ τ→ s': childTau on index 1 from s₁
    exact @Quorum.step.childTau Env Unit 1 1 (bsW Env) e
      (cv_after0 e) (i1 Env) (bL e) (bR e) rfl
      (child_tau_step e)
  · -- s₂ τ→ s': childTau on index 0 from s₂
    exact @Quorum.step.childTau Env Unit 1 1 (bsW Env) e
      (cv_after1 e) (i0 Env) (bL e) (bR e) rfl
      (child_tau_step e)

end Equivalence
end AutonomyProgramming
