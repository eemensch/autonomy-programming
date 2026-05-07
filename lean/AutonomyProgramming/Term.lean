/-
Syntactic term type for the closed primitive set.

`BehTerm Env A` is a syntax tree over the eleven combinators in the
development. It is **closed**: the only leaf constructor is `tAction`,
which wraps an environment-dependent outcome function. There is no
opaque "inject any `Behavior`" constructor — adding a new primitive
leaf is an intentional extension requiring a new constructor and a
matching `Live_*` lemma.

`denot : BehTerm Env A → Behavior Env A` is the denotation: each
syntactic constructor maps to the corresponding semantic combinator in
`AutonomyProgramming.Combinators.*`.

The structural-induction liveness theorem (`Theorems/LiveTerm.lean`)
uses `BehTerm`'s generated recursor to discharge
`conj:uncond-liveness` of the paper: every denoted behaviour is live in
every environment.

Universe: `BehTerm Env : Type → Type 1`, matching `Behavior Env A`
(which is `Type 1` because `PointedLTS` carries a `State : Type` field).

Completion-type shape of each constructor mirrors the Lean combinator
signatures (`timeout` returns `Option A`, `parallel` and `both` return
`Unit`, etc.). `test` arguments in `tMonitor` / `tMonitorIterate` /
`tRSelect` are `BehTerm Env Bool`; their step-level behaviour is
oracular, but the denotation still needs a `Behavior Env Bool` to hand
to the combinator function.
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

namespace AutonomyProgramming

/-- Syntactic behaviour terms over `Env` with completion type `A`. The
    closed primitive set: one leaf (`tAction`) and ten combinators.
    Higher-order constructors (`tBind`, `tBracket`, `tMonitorIterate`)
    carry function-valued fields whose universally-quantified induction
    hypotheses are generated automatically by Lean's recursor. -/
inductive BehTerm (Env : Type) : Type → Type 1 where
  | tAction          {A : Type} (run : Env → Action.Outcome A)
      : BehTerm Env A
  | tBind            {A B : Type} (t : BehTerm Env A) (f : A → BehTerm Env B)
      : BehTerm Env B
  | tFallback        {A : Type} (t₁ t₂ : BehTerm Env A)
      : BehTerm Env A
  | tOnCancel        {A : Type} (task : BehTerm Env A) (cleanup : BehTerm Env Unit)
      : BehTerm Env A
  | tTimeout         {A : Type} (task : BehTerm Env A)
      : BehTerm Env (Option A)
  | tBracket         {R A : Type} (acquire : BehTerm Env R)
                      (release : R → BehTerm Env Unit)
                      (use : R → BehTerm Env A)
      : BehTerm Env A
  | tMonitor         {A : Type} (test : BehTerm Env Bool)
                      (recovery : BehTerm Env Unit)
                      (task : BehTerm Env A)
      : BehTerm Env A
  | tMonitorIterate  {A S : Type} (test : BehTerm Env Bool)
                      (recovery : BehTerm Env Unit) (initial : S)
                      (step : S → BehTerm Env (A ⊕ S))
      : BehTerm Env A
  | tRSelect         {A : Type} (test : BehTerm Env Bool)
                      (left right : BehTerm Env A)
      : BehTerm Env A
  | tParallel        {A B : Type} (b₁ : BehTerm Env A) (b₂ : BehTerm Env B)
      : BehTerm Env Unit
  | tBoth            {A B : Type} (b₁ : BehTerm Env A) (b₂ : BehTerm Env B)
      : BehTerm Env Unit

/-- Denotation of a syntactic term as a semantic `Behavior`. Each
    constructor maps to the matching combinator in
    `AutonomyProgramming.Combinators.*`. Structural recursion: the recursive
    calls on constructor fields (direct and higher-order) are accepted
    by Lean's termination checker. -/
def denot {Env A : Type} : BehTerm Env A → Behavior Env A
  | .tAction run            => action run
  | .tBind t f              => bind (denot t) (fun a => denot (f a))
  | .tFallback t₁ t₂        => fallback (denot t₁) (denot t₂)
  | .tOnCancel task cleanup => onCancel (denot task) (denot cleanup)
  | .tTimeout task          => timeout (denot task)
  | .tBracket acq rel use   =>
      bracket (denot acq) (fun r => denot (rel r)) (fun r => denot (use r))
  | .tMonitor test rec task => monitor (denot test) (denot rec) (denot task)
  | .tMonitorIterate test rec s₀ step =>
      monitor_iterate (denot test) (denot rec) s₀ (fun s => denot (step s))
  | .tRSelect test l r      => rSelect (denot test) (denot l) (denot r)
  | .tParallel b₁ b₂        => parallel (denot b₁) (denot b₂)
  | .tBoth b₁ b₂            => both (denot b₁) (denot b₂)

end AutonomyProgramming
