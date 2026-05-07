/-
Combinator-syntax type for the eight primitives of the framework's
primitive set.

This file is Layer 1 of Workstream 7 (independence of the primitive
set; see `lean/CLAIMS.md` §0 and §1, paper Theorem
`thm:independence`).  The goal of W7 is to prove that each of the
eight primitives is irreducible to the other seven, up to weak
bisimulation.

`Comb Env A` is an inductive type whose constructors mirror the
eight primitives (`bindC`, `fallbackC`, `quorumC`, `rSelectC`,
`monitorIterateC`, `timeoutC`, `bracketC`, `onCancelC`) plus a
single leaf constructor `atom (b : Behavior Env A)`.  The three
named defined combinators (`parallel`, `both`, `monitor`) do *not*
get dedicated constructors: by their definitional equations
(`Combinators/Aliases.lean`) they are syntactic sugar for primitive
instances at fixed parameters.

Higher-order arguments are represented in HOAS form: `bindC` carries
a meta-level function `A → Comb Env B` rather than an explicit
context binder.  Structural induction over `Comb` traverses the
function-valued sub-terms as black boxes; this is sufficient for the
closure direction of the independence proofs (Layer 5) because each
distinguishing invariant `P_c` is a state-shape property of the
denoted LTS, not a syntactic property of the term.

Universe: `Comb Env : Type → Type 1` because `atom` carries a
`Behavior Env A` (which is `Env → PointedLTS A` and `PointedLTS A`
itself lives in `Type 1`).
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior
import AutonomyProgramming.Combinators.Action
import AutonomyProgramming.Combinators.Bind
import AutonomyProgramming.Combinators.Fallback
import AutonomyProgramming.Combinators.Quorum
import AutonomyProgramming.Combinators.RSelect
import AutonomyProgramming.Combinators.MonitorIterate
import AutonomyProgramming.Combinators.Timeout
import AutonomyProgramming.Combinators.Bracket
import AutonomyProgramming.Combinators.OnCancel

namespace AutonomyProgramming
namespace Equivalence

mutual

/-- Syntax of combinator expressions over the eight primitives plus
    an `atom` leaf for `action`-shape atomic behaviours.  The atom
    constructor is restricted to `Env → Action.Outcome A` (rather
    than arbitrary `Behavior Env A`) so the closure direction of
    the independence proofs can rule out spurious diamonds /
    branching / etc. at the leaf level.  Type-changing constructors
    carry their target-type information explicitly so the family
    `Comb Env : Type → Type 1` is well-formed.

    `quorumC` carries a `CombList Env A` rather than a `List
    (Comb Env A)`: the kernel's nested-inductive restriction
    forbids `List (Comb Env A)` because `Env` is a local variable.
    `CombList` is the equivalent finite-list type declared
    mutually with `Comb`. -/
inductive Comb (Env : Type) : Type → Type 1 where
  | atom {A : Type}
      (run : Env → Action.Outcome A) : Comb Env A
  | bindC {A B : Type}
      (b : Comb Env A) (f : A → Comb Env B) : Comb Env B
  | fallbackC {A : Type}
      (p q : Comb Env A) : Comb Env A
  | quorumC {A : Type}
      (M K : Nat) (bs : CombList Env A) : Comb Env Unit
  | rSelectC {A : Type}
      (test : Comb Env Bool) (left right : Comb Env A) : Comb Env A
  | monitorIterateC {A S : Type}
      (test : Comb Env Bool) (recovery : Comb Env Unit)
      (initial : S) (step : S → Comb Env (A ⊕ S)) : Comb Env A
  | timeoutC {A : Type}
      (bhvr : Comb Env A) : Comb Env (Option A)
  | bracketC {R A : Type}
      (acquire : Comb Env R) (release : R → Comb Env Unit)
      (use : R → Comb Env A) : Comb Env A
  | onCancelC {A : Type}
      (bhvr : Comb Env A) (cleanup : Comb Env Unit) : Comb Env A

/-- Finite list of `Comb Env A`, used as the variadic argument of
    `quorumC`.  Indexed by the element type `A` so the kernel
    accepts the mutual block (Lean requires both inductives in a
    `mutual` to share their parameter list — only `Env` is a
    parameter; `A` is an index). -/
inductive CombList (Env : Type) : Type → Type 1 where
  | nil  {A : Type} : CombList Env A
  | cons {A : Type} : Comb Env A → CombList Env A → CombList Env A

end

mutual

/-- Denotation of a combinator-syntax term as a behaviour, by
    dispatching each constructor to its primitive in
    `AutonomyProgramming.Combinators.*`.  Mutually recursive with
    `denotList`. -/
def denot {Env : Type} : {A : Type} → Comb Env A → Behavior Env A
  | _, .atom run => action run
  | _, .bindC b f => bind (denot b) (fun a => denot (f a))
  | _, .fallbackC p q => fallback (denot p) (denot q)
  | _, .quorumC M K bs => quorum M K (denotList bs)
  | _, .rSelectC test left right =>
      rSelect (denot test) (denot left) (denot right)
  | _, .monitorIterateC test recovery initial step =>
      monitor_iterate (denot test) (denot recovery) initial
        (fun s => denot (step s))
  | _, .timeoutC bhvr => timeout (denot bhvr)
  | _, .bracketC acquire release use =>
      bracket (denot acquire) (fun r => denot (release r))
        (fun r => denot (use r))
  | _, .onCancelC bhvr cleanup => onCancel (denot bhvr) (denot cleanup)

def denotList {Env : Type} :
    {A : Type} → CombList Env A → List (Behavior Env A)
  | _, .nil => []
  | _, .cons c rest => denot c :: denotList rest

end

end Equivalence
end AutonomyProgramming
