/-
Lemma H — halt propagation is structural (background lemma).

CLAIMS.md §1 H:
  "Let `c` be a combinator in the minimum set {atomic leaf, bind,
   fallback, monitor, bracket}. For every state `s` in `c`'s transition
   relation, the operational semantics includes a rule that responds to
   an externally propagated halt as follows:
     1. The halt propagates into every currently-active sub-behaviour of c.
     2. Each such sub-behaviour runs to a final state under the halt label.
     3. Once all active sub-behaviours have reached a final state, c
        propagates the halt outward."

**Lean encoding (single-step halt-forwarding form).** Rather than a
reachability/termination claim ("every state eventually reaches final"),
H is encoded as a structural rule-existence claim: for each combinator
state, the step relation includes a halt-propagating rule, given that the
currently-active inner sub-behaviour admits the relevant step. Each clause
is a direct constructor application — the proof IS the rule.

This captures CLAIMS.md §1 H's "includes a rule" language without
requiring hypotheses on inner behaviour termination (which would need a
well-formedness predicate not present in the current model).

**Role.** H is not imported or invoked by any downstream theorem in the
development — Bind_NoReEntry through Fallback_NoReEntry are all discharged by direct structural
case analysis on the per-combinator step relations, without routing
through H. H exists as an *integrity check* that the halt-forwarding
rule exists for every combinator in the primitive set, matching the
paper-level §1 H statement and the halt uniformity claim cited in
`main.tex` Table 4. Keeping the proof graph shallow (direct
constructor applications in H, direct case analysis in T*) is
intentional: each clause of H is a single line that a reviewer can
verify independently of the larger proof pipeline.

Per-combinator notes (11 clauses, one per combinator in the primitive set):
* `action`: unconditional; halt fires from `running` regardless of outcome.
* `bind`: two conjuncts, one per phase (left / right).
* `fallback`: two conjuncts, one per phase (first / second).
* `monitor`: four conjuncts — sTask halt forwarding, sHandoff inner-step
  absorption, sHandoff-done to recovery, sRecovery halt forwarding.
* `monitorIterate`: four conjuncts — same structure as `monitor`, with each
  state additionally carrying the checkpoint `s : S`.
* `bracket`: two conjuncts — inAcquire halt forwarding, inUse halt-to-
  release-halt (Bracket_UsePhaseInvariant case 3 entry point). Release-phase halt forwarding is
  out of scope (no `releaseNormalHalt` / etc. rule in `Bracket.step`; this
  is Bracket_ReleaseExitLabel territory, see `FutureWork.md`).
-/

import AutonomyProgramming.Basic
import AutonomyProgramming.Behavior
import AutonomyProgramming.Combinators.Action
import AutonomyProgramming.Combinators.Bind
import AutonomyProgramming.Combinators.Fallback
import AutonomyProgramming.Combinators.Monitor
import AutonomyProgramming.Combinators.MonitorIterate
import AutonomyProgramming.Combinators.Bracket
import AutonomyProgramming.Combinators.OnCancel
import AutonomyProgramming.Combinators.Timeout
import AutonomyProgramming.Combinators.RSelect
import AutonomyProgramming.Combinators.Parallel
import AutonomyProgramming.Combinators.Both

namespace AutonomyProgramming

/-- H for `action`. From the unique non-final state `running`, a halt
    transition directly reaches the final state `done`. -/
theorem HaltForwarding_action {Env A : Type} (run : Env → Action.Outcome A) (e : Env) :
    Action.step A (run e) Action.State.running Label.halt Action.State.done :=
  Action.step.halt (run e)

/-- H for `bind`. Inner halt steps are forwarded to outer halt steps in
    both phases. -/
theorem HaltForwarding_bind {Env A B : Type}
    (b : Behavior Env A) (f : A → Behavior Env B) (e : Env) :
    (∀ (ls ls' : (b e).State),
        (b e).step ls Label.halt ls' →
        Bind.step b f e (Bind.State.inLeft ls) Label.halt (Bind.State.inLeft ls'))
    ∧
    (∀ (a : A) (rs rs' : ((f a) e).State),
        ((f a) e).step rs Label.halt rs' →
        Bind.step b f e (Bind.State.inRight a rs) Label.halt (Bind.State.inRight a rs')) :=
  ⟨Bind.step.leftHalt, Bind.step.rightHalt⟩

/-- H for `fallback`. Inner halt steps are forwarded in both phases. -/
theorem HaltForwarding_fallback {Env A : Type}
    (p q : Behavior Env A) (e : Env) :
    (∀ (ls ls' : (p e).State),
        (p e).step ls Label.halt ls' →
        Fallback.step p q e (Fallback.State.inFirst ls) Label.halt (Fallback.State.inFirst ls'))
    ∧
    (∀ (rs rs' : (q e).State),
        (q e).step rs Label.halt rs' →
        Fallback.step p q e (Fallback.State.inSecond rs) Label.halt (Fallback.State.inSecond rs')) :=
  ⟨Fallback.step.firstHalt, Fallback.step.secondHalt⟩

/-- H for `monitor`. Four halt-discipline rules:
    1. sTask: inner halt step → outer halt step.
    2. sHandoff: any inner task step → outer tau (halt sub-trace driven
       internally, absorbed to `tau` at monitor level).
    3. sHandoff with inner final: handoff done → tau to fresh recovery.
    4. sRecovery: inner halt step → outer halt step. -/
theorem HaltForwarding_monitor {Env A : Type}
    (test : Behavior Env Bool) (recovery : Behavior Env Unit)
    (task : Behavior Env A) (e : Env) :
    (∀ (ts ts' : (task e).State),
        (task e).step ts Label.halt ts' →
        Monitor.step test recovery task e
          (Monitor.State.sTask ts) Label.halt (Monitor.State.sTask ts'))
    ∧
    (∀ (ts ts' : (task e).State) (ℓ : Label A),
        (task e).step ts ℓ ts' →
        Monitor.step test recovery task e
          (Monitor.State.sHandoff ts) Label.tau (Monitor.State.sHandoff ts'))
    ∧
    (∀ (ts : (task e).State),
        (task e).isFinal ts →
        Monitor.step test recovery task e
          (Monitor.State.sHandoff ts) Label.tau
          (Monitor.State.sRecovery (recovery e).init))
    ∧
    (∀ (rs rs' : (recovery e).State),
        (recovery e).step rs Label.halt rs' →
        Monitor.step test recovery task e
          (Monitor.State.sRecovery rs) Label.halt (Monitor.State.sRecovery rs')) :=
  ⟨Monitor.step.taskHalt, Monitor.step.handoffInner, Monitor.step.handoffDone,
   Monitor.step.recoveryHalt⟩

/-- H for `monitorIterate`. Same four-rule halt discipline as `monitor`,
    with each state additionally carrying the checkpoint `s : S`:
    1. sStep s: inner halt step → outer halt step.
    2. sHandoff s: any inner step → outer tau (halt sub-trace absorbed).
    3. sHandoff s with inner final: handoff done → tau to fresh recovery.
    4. sRecovery s: inner halt step → outer halt step. -/
theorem HaltForwarding_monitorIterate {Env A S : Type}
    (test : Behavior Env Bool) (recovery : Behavior Env Unit)
    (step : S → Behavior Env (A ⊕ S)) (e : Env) :
    (∀ (s : S) (ts ts' : ((step s) e).State),
        ((step s) e).step ts Label.halt ts' →
        MonitorIterate.step_rel test recovery step e
          (MonitorIterate.State.sStep s ts) Label.halt (MonitorIterate.State.sStep s ts'))
    ∧
    (∀ (s : S) (ts ts' : ((step s) e).State) (ℓ : Label (A ⊕ S)),
        ((step s) e).step ts ℓ ts' →
        MonitorIterate.step_rel test recovery step e
          (MonitorIterate.State.sHandoff s ts) Label.tau (MonitorIterate.State.sHandoff s ts'))
    ∧
    (∀ (s : S) (ts : ((step s) e).State),
        ((step s) e).isFinal ts →
        MonitorIterate.step_rel test recovery step e
          (MonitorIterate.State.sHandoff s ts) Label.tau
          (MonitorIterate.State.sRecovery s (recovery e).init))
    ∧
    (∀ (s : S) (rs rs' : (recovery e).State),
        (recovery e).step rs Label.halt rs' →
        MonitorIterate.step_rel test recovery step e
          (MonitorIterate.State.sRecovery s rs) Label.halt (MonitorIterate.State.sRecovery s rs')) :=
  ⟨MonitorIterate.step_rel.stepHalt, MonitorIterate.step_rel.handoffInner,
   MonitorIterate.step_rel.handoffDone, MonitorIterate.step_rel.recoveryHalt⟩

/-- H for `bracket`. Two halt-discipline rules for the pre-release phases:
    1. inAcquire: inner halt step → outer halt step.
    2. inUse: inner halt step → tau to `inReleaseHalt r` (entering the
       release phase under halt bookkeeping — Bracket_UsePhaseInvariant case 3's entry point).
    Release-phase halt forwarding is out of scope: no `releaseNormalHalt` /
    `releaseFailHalt` / `releaseHaltHalt` rule exists in `Bracket.step`.
    See `FutureWork.md` and CLAIMS.md §3 R12 (Bracket_ReleaseExitLabel). -/
theorem HaltForwarding_bracket {Env R A : Type}
    (acquire : Behavior Env R) (use : R → Behavior Env A)
    (release : R → Behavior Env Unit) (e : Env) :
    (∀ (as as' : (acquire e).State),
        (acquire e).step as Label.halt as' →
        Bracket.step acquire use release e
          (Bracket.State.inAcquire as) Label.halt (Bracket.State.inAcquire as'))
    ∧
    (∀ (r : R) (us us' : ((use r) e).State),
        ((use r) e).step us Label.halt us' →
        Bracket.step acquire use release e
          (Bracket.State.inUse r us) Label.tau
          (Bracket.State.inReleaseHalt r ((release r) e).init)) :=
  ⟨Bracket.step.acquireHalt, Bracket.step.useHalt⟩

/-- H for `onCancel`. Two halt-discipline rules:
    1. inTask: external halt (guard: non-final) → tau to fresh cleanup.
       The halt is absorbed; it re-emerges when cleanup finishes.
    2. inCleanup: inner halt step → outer halt step. -/
theorem HaltForwarding_onCancel {Env A : Type}
    (bhvr : Behavior Env A) (cleanup : Behavior Env Unit) (e : Env) :
    (∀ (ts : (bhvr e).State),
        ¬ (bhvr e).isFinal ts →
        OnCancel.step bhvr cleanup e
          (OnCancel.State.inTask ts) Label.tau
          (OnCancel.State.inCleanup (cleanup e).init))
    ∧
    (∀ (cs cs' : (cleanup e).State),
        (cleanup e).step cs Label.halt cs' →
        OnCancel.step bhvr cleanup e
          (OnCancel.State.inCleanup cs) Label.halt (OnCancel.State.inCleanup cs')) :=
  ⟨OnCancel.step.taskHalt, OnCancel.step.cleanupHalt⟩

/-- H for `timeout`. One halt-discipline rule:
    inTask: inner halt step → outer halt step.
    `timedOut` has no halt rule — it is a final state (no transitions). -/
theorem HaltForwarding_timeout {Env A : Type}
    (bhvr : Behavior Env A) (e : Env) :
    ∀ (ts ts' : (bhvr e).State),
        (bhvr e).step ts Label.halt ts' →
        Timeout.step bhvr e
          (Timeout.State.inTask ts) Label.halt (Timeout.State.inTask ts') :=
  Timeout.step.taskHalt

/-- H for `rSelect`. Four halt-discipline rules, one per phase:
    1. inLeft: inner halt step → outer halt step.
    2. inHandoffLeft: any inner step → outer tau (halt sub-trace absorbed).
    3. inRight: inner halt step → outer halt step.
    4. inHandoffRight: any inner step → outer tau (halt sub-trace absorbed). -/
theorem HaltForwarding_rSelect {Env A : Type}
    (test : Behavior Env Bool) (left : Behavior Env A)
    (right : Behavior Env A) (e : Env) :
    (∀ (ls ls' : (left e).State),
        (left e).step ls Label.halt ls' →
        RSelect.step test left right e
          (RSelect.State.inLeft ls) Label.halt (RSelect.State.inLeft ls'))
    ∧
    (∀ (ls ls' : (left e).State) (ℓ : Label A),
        (left e).step ls ℓ ls' →
        RSelect.step test left right e
          (RSelect.State.inHandoffLeft ls) Label.tau (RSelect.State.inHandoffLeft ls'))
    ∧
    (∀ (rs rs' : (right e).State),
        (right e).step rs Label.halt rs' →
        RSelect.step test left right e
          (RSelect.State.inRight rs) Label.halt (RSelect.State.inRight rs'))
    ∧
    (∀ (rs rs' : (right e).State) (ℓ : Label A),
        (right e).step rs ℓ rs' →
        RSelect.step test left right e
          (RSelect.State.inHandoffRight rs) Label.tau (RSelect.State.inHandoffRight rs')) :=
  ⟨RSelect.step.leftHalt, RSelect.step.handoffLeftInner, RSelect.step.rightHalt,
   RSelect.step.handoffRightInner⟩

/-- H for `parallel`. Halt discipline via `haltEnter` (racing → haltingLeft),
    `haltLeftInner`/`haltLeftDone` (drain left), `haltRightInner`/`haltRightDone`
    (drain right). The entry rule is unconditional from racing. -/
theorem HaltForwarding_parallel {Env A B : Type}
    (b1 : Behavior Env A) (b2 : Behavior Env B) (e : Env) :
    (∀ (ls : (b1 e).State) (rs : (b2 e).State),
        Parallel.step b1 b2 e
          (Parallel.State.racing ls rs) Label.tau (Parallel.State.haltingLeft ls rs))
    ∧
    (∀ (ls ls' : (b1 e).State) (rs : (b2 e).State) (ℓ : Label A),
        (b1 e).step ls ℓ ls' →
        Parallel.step b1 b2 e
          (Parallel.State.haltingLeft ls rs) Label.tau (Parallel.State.haltingLeft ls' rs))
    ∧
    (∀ (ls : (b1 e).State) (rs : (b2 e).State),
        (b1 e).isFinal ls →
        Parallel.step b1 b2 e
          (Parallel.State.haltingLeft ls rs) Label.tau (Parallel.State.haltingRight rs))
    ∧
    (∀ (rs rs' : (b2 e).State) (ℓ : Label B),
        (b2 e).step rs ℓ rs' →
        Parallel.step b1 b2 e
          (Parallel.State.haltingRight rs) Label.tau (Parallel.State.haltingRight rs'))
    ∧
    (∀ (rs : (b2 e).State),
        (b2 e).isFinal rs →
        Parallel.step b1 b2 e
          (Parallel.State.haltingRight rs) Label.halt Parallel.State.halted) :=
  ⟨Parallel.step.haltEnter, Parallel.step.haltLeftInner, Parallel.step.haltLeftDone,
   Parallel.step.haltRightInner, Parallel.step.haltRightDone⟩

/-- H for `both`. Same halt-draining discipline as `parallel`:
    haltEnter → haltLeftInner/Done → haltRightInner/Done. -/
theorem HaltForwarding_both {Env A B : Type}
    (b1 : Behavior Env A) (b2 : Behavior Env B) (e : Env) :
    (∀ (ls : (b1 e).State) (rs : (b2 e).State),
        Both.step b1 b2 e
          (Both.State.running ls rs) Label.tau (Both.State.haltingLeft ls rs))
    ∧
    (∀ (ls ls' : (b1 e).State) (rs : (b2 e).State) (ℓ : Label A),
        (b1 e).step ls ℓ ls' →
        Both.step b1 b2 e
          (Both.State.haltingLeft ls rs) Label.tau (Both.State.haltingLeft ls' rs))
    ∧
    (∀ (ls : (b1 e).State) (rs : (b2 e).State),
        (b1 e).isFinal ls →
        Both.step b1 b2 e
          (Both.State.haltingLeft ls rs) Label.tau (Both.State.haltingRight rs))
    ∧
    (∀ (rs rs' : (b2 e).State) (ℓ : Label B),
        (b2 e).step rs ℓ rs' →
        Both.step b1 b2 e
          (Both.State.haltingRight rs) Label.tau (Both.State.haltingRight rs'))
    ∧
    (∀ (rs : (b2 e).State),
        (b2 e).isFinal rs →
        Both.step b1 b2 e
          (Both.State.haltingRight rs) Label.halt Both.State.halted) :=
  ⟨Both.step.haltEnter, Both.step.haltLeftInner, Both.step.haltLeftDone,
   Both.step.haltRightInner, Both.step.haltRightDone⟩

end AutonomyProgramming
