/-
Congruence of `Bisim` under `bind`.

If `b₁ ~ b₂` and for every `a`, `f₁ a ~ f₂ a`, then
`bind b₁ f₁ ~ bind b₂ f₂`.

This is Milestone B of `FutureWork.md` §6.5: the first per-
combinator congruence lemma. It establishes that `bind` respects
the equivalence-relation structure on `Behavior`, which is the
prerequisite for stating any algebraic law over `bind`.

The proof packages the underlying `WeakBisim` witnesses inside the
bind-level relation `BindBisim`. Each case of `BindBisim` carries
a relation `R_b` or `R_f a` plus a proof that it is a
`WeakBisim` between the appropriate sub-LTSs. This avoids the need
to extract uniform-in-`a` bisim relations from the existential
`∀ a, ∃ R_f, ...` form of `Bisim`, which would require
`Classical.choice`.

All proofs are intended to be axiom-free; verified via
`#print axioms` after `lake build`.
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior
import AutonomyProgramming.Bisimulation
import AutonomyProgramming.Combinators.Bind
import AutonomyProgramming.Equivalence.BehaviorBisim

namespace AutonomyProgramming

open PointedLTS

/-- The bisim relation on `(bind b₁ f₁) e`-states and
    `(bind b₂ f₂) e`-states used to prove `bind` is a congruence.
    Each case carries the underlying sub-bisim relation as a
    witness. -/
inductive BindBisim {Env A B : Type}
    (b₁ b₂ : Behavior Env A) (f₁ f₂ : A → Behavior Env B) (e : Env) :
    Bind.State b₁ f₁ e → Bind.State b₂ f₂ e → Prop where
  /-- Both states are in the left phase, related by some weak bisim
      between the two left-side LTSs. -/
  | left
      (ls₁ : (b₁ e).State) (ls₂ : (b₂ e).State)
      (R_b : (b₁ e).State → (b₂ e).State → Prop)
      (hR_b : WeakBisim (b₁ e) (b₂ e) R_b)
      (h : R_b ls₁ ls₂) :
      BindBisim b₁ b₂ f₁ f₂ e (Bind.State.inLeft ls₁) (Bind.State.inLeft ls₂)
  /-- Both states are in the right phase with the same `a`-witness,
      and their right-side states are related by some weak bisim
      between `(f₁ a) e` and `(f₂ a) e`. -/
  | right
      (a : A) (rs₁ : ((f₁ a) e).State) (rs₂ : ((f₂ a) e).State)
      (R_f : ((f₁ a) e).State → ((f₂ a) e).State → Prop)
      (hR_f : WeakBisim ((f₁ a) e) ((f₂ a) e) R_f)
      (h : R_f rs₁ rs₂) :
      BindBisim b₁ b₂ f₁ f₂ e (Bind.State.inRight a rs₁) (Bind.State.inRight a rs₂)

namespace BindBisim

/-- Lift a `TauStar` of the left sub-LTS to a `TauStar` of the
    bind LTS with both ends still in the left phase. -/
private theorem leftTau_lift {Env A B : Type}
    (b : Behavior Env A) (f : A → Behavior Env B) (e : Env)
    {ls ls' : (b e).State}
    (hT : PointedLTS.TauStar (b e) ls ls') :
    PointedLTS.TauStar (Bind.lts b f e)
      (Bind.State.inLeft ls) (Bind.State.inLeft ls') := by
  induction hT with
  | refl _ => exact PointedLTS.TauStar.refl _
  | step h _ ih =>
      exact PointedLTS.TauStar.step (Bind.step.leftTau _ _ h) ih

/-- Lift a `TauStar` of the right sub-LTS at value `a` to a
    `TauStar` of the bind LTS with both ends in the right phase. -/
private theorem rightTau_lift {Env A B : Type}
    (b : Behavior Env A) (f : A → Behavior Env B) (e : Env)
    (a : A) {rs rs' : ((f a) e).State}
    (hT : PointedLTS.TauStar ((f a) e) rs rs') :
    PointedLTS.TauStar (Bind.lts b f e)
      (Bind.State.inRight a rs) (Bind.State.inRight a rs') := by
  induction hT with
  | refl _ => exact PointedLTS.TauStar.refl _
  | step h _ ih =>
      exact PointedLTS.TauStar.step (Bind.step.rightTau _ _ _ h) ih

/-- Forward simulation in the left phase. Each kind of bind-level
    step from `inLeft ls₁` is matched by a weak step from
    `inLeft ls₂`. The `handoff` rule additionally produces a
    `right`-phase post-state, which uses the `f₁ a ~ f₂ a` bisim
    witness from `hf`. -/
private theorem forward_left {Env A B : Type}
    (b₁ b₂ : Behavior Env A) (f₁ f₂ : A → Behavior Env B) (e : Env)
    (hf : ∀ a, Bisim (f₁ a) (f₂ a))
    {ls₁ : (b₁ e).State} {ls₂ : (b₂ e).State}
    (R_b : (b₁ e).State → (b₂ e).State → Prop)
    (hR_b : WeakBisim (b₁ e) (b₂ e) R_b) (h : R_b ls₁ ls₂)
    {ℓ : Label B} {s' : Bind.State b₁ f₁ e}
    (hStep : (Bind.lts b₁ f₁ e).step (Bind.State.inLeft ls₁) ℓ s') :
    ∃ s'', BindBisim b₁ b₂ f₁ f₂ e s' s''
        ∧ PointedLTS.WeakStep (Bind.lts b₂ f₂ e) (Bind.State.inLeft ls₂) ℓ s'' := by
  cases hStep with
  | leftTau _ ls₁' hInner =>
      obtain ⟨ls₂', h', hWS⟩ := hR_b.forward h hInner
      have hT : PointedLTS.TauStar (b₂ e) ls₂ ls₂' := hWS
      refine ⟨Bind.State.inLeft ls₂', BindBisim.left _ _ R_b hR_b h', ?_⟩
      exact leftTau_lift b₂ f₂ e hT
  | leftHalt _ ls₁' hInner =>
      obtain ⟨ls₂', h', hWS⟩ := hR_b.forward h hInner
      obtain ⟨ls₂a, ls₂b, hPre, hLab, hPost⟩ := hWS
      refine ⟨Bind.State.inLeft ls₂', BindBisim.left _ _ R_b hR_b h', ?_⟩
      refine ⟨Bind.State.inLeft ls₂a, Bind.State.inLeft ls₂b, ?_, ?_, ?_⟩
      · exact leftTau_lift b₂ f₂ e hPre
      · exact Bind.step.leftHalt _ _ hLab
      · exact leftTau_lift b₂ f₂ e hPost
  | leftFail _ ls₁' c hInner =>
      obtain ⟨ls₂', h', hWS⟩ := hR_b.forward h hInner
      obtain ⟨ls₂a, ls₂b, hPre, hLab, hPost⟩ := hWS
      refine ⟨Bind.State.inLeft ls₂', BindBisim.left _ _ R_b hR_b h', ?_⟩
      refine ⟨Bind.State.inLeft ls₂a, Bind.State.inLeft ls₂b, ?_, ?_, ?_⟩
      · exact leftTau_lift b₂ f₂ e hPre
      · exact Bind.step.leftFail _ _ c hLab
      · exact leftTau_lift b₂ f₂ e hPost
  | leftObserve _ ls₁' x hInner =>
      obtain ⟨ls₂', h', hWS⟩ := hR_b.forward h hInner
      obtain ⟨ls₂a, ls₂b, hPre, hLab, hPost⟩ := hWS
      refine ⟨Bind.State.inLeft ls₂', BindBisim.left _ _ R_b hR_b h', ?_⟩
      refine ⟨Bind.State.inLeft ls₂a, Bind.State.inLeft ls₂b, ?_, ?_, ?_⟩
      · exact leftTau_lift b₂ f₂ e hPre
      · exact Bind.step.leftObserve _ _ x hLab
      · exact leftTau_lift b₂ f₂ e hPost
  | handoff _ ls₁' a hInner =>
      -- The inner step is `(b₁ e).step ls₁ (Label.complete a) ls₁'`.
      -- The bind-level step is `inLeft ls₁ →τ→ inRight a ((f₁ a) e).init`.
      -- We need to simulate the outer τ on the right side. Use bisim
      -- to find a weak `complete a` step in `(b₂ e)`; the pre-τ path
      -- becomes bind-level taus, then bind's `handoff` fires its own
      -- τ and lands in `inRight a ((f₂ a) e).init`. The right-side
      -- post-τ path of the bisim is discarded (not needed).
      obtain ⟨ls₂', _h', hWS⟩ := hR_b.forward h hInner
      obtain ⟨ls₂a, ls₂b, hPre, hLab, _hPost⟩ := hWS
      -- Get the f-side bisim witness for this specific `a`.
      obtain ⟨R_f, hR_f⟩ := hf a e
      refine ⟨Bind.State.inRight a ((f₂ a) e).init,
              BindBisim.right a _ _ R_f hR_f hR_f.init, ?_⟩
      -- Build the τ⋆ chain: pre-τs in left phase, then handoff
      -- (which itself is τ at the bind level).
      have hPreLifted : PointedLTS.TauStar (Bind.lts b₂ f₂ e)
          (Bind.State.inLeft ls₂) (Bind.State.inLeft ls₂a) :=
        leftTau_lift b₂ f₂ e hPre
      have hHandoff : (Bind.lts b₂ f₂ e).step
          (Bind.State.inLeft ls₂a) Label.tau
          (Bind.State.inRight a ((f₂ a) e).init) :=
        Bind.step.handoff _ _ a hLab
      exact PointedLTS.TauStar.trans hPreLifted
        (PointedLTS.TauStar.step hHandoff (PointedLTS.TauStar.refl _))

/-- Forward simulation in the right phase. Each kind of bind-level
    step from `inRight a rs₁` is matched by a weak step from
    `inRight a rs₂`. -/
private theorem forward_right {Env A B : Type}
    (b₁ b₂ : Behavior Env A) (f₁ f₂ : A → Behavior Env B) (e : Env)
    {a : A} {rs₁ : ((f₁ a) e).State} {rs₂ : ((f₂ a) e).State}
    (R_f : ((f₁ a) e).State → ((f₂ a) e).State → Prop)
    (hR_f : WeakBisim ((f₁ a) e) ((f₂ a) e) R_f) (h : R_f rs₁ rs₂)
    {ℓ : Label B} {s' : Bind.State b₁ f₁ e}
    (hStep : (Bind.lts b₁ f₁ e).step (Bind.State.inRight a rs₁) ℓ s') :
    ∃ s'', BindBisim b₁ b₂ f₁ f₂ e s' s''
        ∧ PointedLTS.WeakStep (Bind.lts b₂ f₂ e) (Bind.State.inRight a rs₂) ℓ s'' := by
  cases hStep with
  | rightTau _ _ rs₁' hInner =>
      obtain ⟨rs₂', h', hWS⟩ := hR_f.forward h hInner
      have hT : PointedLTS.TauStar ((f₂ a) e) rs₂ rs₂' := hWS
      refine ⟨Bind.State.inRight a rs₂', BindBisim.right a _ _ R_f hR_f h', ?_⟩
      exact rightTau_lift b₂ f₂ e a hT
  | rightHalt _ _ rs₁' hInner =>
      obtain ⟨rs₂', h', hWS⟩ := hR_f.forward h hInner
      obtain ⟨rs₂a, rs₂b, hPre, hLab, hPost⟩ := hWS
      refine ⟨Bind.State.inRight a rs₂', BindBisim.right a _ _ R_f hR_f h', ?_⟩
      refine ⟨Bind.State.inRight a rs₂a, Bind.State.inRight a rs₂b, ?_, ?_, ?_⟩
      · exact rightTau_lift b₂ f₂ e a hPre
      · exact Bind.step.rightHalt _ _ _ hLab
      · exact rightTau_lift b₂ f₂ e a hPost
  | rightFail _ _ rs₁' c hInner =>
      obtain ⟨rs₂', h', hWS⟩ := hR_f.forward h hInner
      obtain ⟨rs₂a, rs₂b, hPre, hLab, hPost⟩ := hWS
      refine ⟨Bind.State.inRight a rs₂', BindBisim.right a _ _ R_f hR_f h', ?_⟩
      refine ⟨Bind.State.inRight a rs₂a, Bind.State.inRight a rs₂b, ?_, ?_, ?_⟩
      · exact rightTau_lift b₂ f₂ e a hPre
      · exact Bind.step.rightFail _ _ _ c hLab
      · exact rightTau_lift b₂ f₂ e a hPost
  | rightObserve _ _ rs₁' x hInner =>
      obtain ⟨rs₂', h', hWS⟩ := hR_f.forward h hInner
      obtain ⟨rs₂a, rs₂b, hPre, hLab, hPost⟩ := hWS
      refine ⟨Bind.State.inRight a rs₂', BindBisim.right a _ _ R_f hR_f h', ?_⟩
      refine ⟨Bind.State.inRight a rs₂a, Bind.State.inRight a rs₂b, ?_, ?_, ?_⟩
      · exact rightTau_lift b₂ f₂ e a hPre
      · exact Bind.step.rightObserve _ _ _ x hLab
      · exact rightTau_lift b₂ f₂ e a hPost
  | complete _ _ rs₁' bResult hInner =>
      obtain ⟨rs₂', h', hWS⟩ := hR_f.forward h hInner
      obtain ⟨rs₂a, rs₂b, hPre, hLab, hPost⟩ := hWS
      refine ⟨Bind.State.inRight a rs₂', BindBisim.right a _ _ R_f hR_f h', ?_⟩
      refine ⟨Bind.State.inRight a rs₂a, Bind.State.inRight a rs₂b, ?_, ?_, ?_⟩
      · exact rightTau_lift b₂ f₂ e a hPre
      · exact Bind.step.complete _ _ _ bResult hLab
      · exact rightTau_lift b₂ f₂ e a hPost

end BindBisim

/-- **`bind` congruence.** `Bisim` is preserved by `bind`. -/
theorem Bisim.bind_congr {Env A B : Type}
    {b₁ b₂ : Behavior Env A} {f₁ f₂ : A → Behavior Env B}
    (hb : Bisim b₁ b₂) (hf : ∀ a, Bisim (f₁ a) (f₂ a)) :
    Bisim (bind b₁ f₁) (bind b₂ f₂) := by
  intro e
  obtain ⟨R_b, hR_b⟩ := hb e
  refine ⟨BindBisim b₁ b₂ f₁ f₂ e, ?_, ?_, ?_⟩
  · -- init
    exact BindBisim.left _ _ R_b hR_b hR_b.init
  · -- forward
    intro s₁ s₂ s₁' ℓ hRel hStep
    cases hRel with
    | left ls₁ ls₂ R_b' hR_b' h =>
        exact BindBisim.forward_left b₁ b₂ f₁ f₂ e hf R_b' hR_b' h hStep
    | right a rs₁ rs₂ R_f hR_f h =>
        exact BindBisim.forward_right b₁ b₂ f₁ f₂ e R_f hR_f h hStep
  · -- backward
    intro s₁ s₂ s₂' ℓ hRel hStep
    cases hRel with
    | left ls₁ ls₂ R_b' hR_b' h =>
        -- Use symmetry: weak bisim from b₂ to b₁ via R_b'.symm.
        have hSym := hR_b'.symm
        -- Apply forward_left with (b₂, b₁, f₂, f₁) and the symmetric hf.
        have hSymHf : ∀ a, Bisim (f₂ a) (f₁ a) := fun a => Bisim.symm (hf a)
        obtain ⟨s₁'', hRel', hWS⟩ :=
          BindBisim.forward_left b₂ b₁ f₂ f₁ e hSymHf
            (fun t s => R_b' s t) hSym h hStep
        -- hRel' is BindBisim b₂ b₁ f₂ f₁ e s₂' s₁''. We need
        -- BindBisim b₁ b₂ f₁ f₂ e s₁'' s₂'. Convert by swapping.
        refine ⟨s₁'', ?_, hWS⟩
        cases hRel' with
        | left ls₂' ls₁' R_b'' hR_b'' h'' =>
            exact BindBisim.left _ _ (fun s t => R_b'' t s) hR_b''.symm h''
        | right a rs₂' rs₁' R_f hR_f h'' =>
            exact BindBisim.right a _ _ (fun s t => R_f t s) hR_f.symm h''
    | right a rs₁ rs₂ R_f hR_f h =>
        have hSym := hR_f.symm
        have hSymHf : ∀ a, Bisim (f₂ a) (f₁ a) := fun a => Bisim.symm (hf a)
        obtain ⟨s₁'', hRel', hWS⟩ :=
          BindBisim.forward_right b₂ b₁ f₂ f₁ e
            (fun t s => R_f s t) hSym h hStep
        refine ⟨s₁'', ?_, hWS⟩
        cases hRel' with
        | left ls₂' ls₁' R_b'' hR_b'' h'' =>
            exact BindBisim.left _ _ (fun s t => R_b'' t s) hR_b''.symm h''
        | right a' rs₂' rs₁' R_f' hR_f' h'' =>
            exact BindBisim.right a' _ _ (fun s t => R_f' t s) hR_f'.symm h''

end AutonomyProgramming
