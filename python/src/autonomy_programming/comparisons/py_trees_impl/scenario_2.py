"""py_trees implementation of Scenario 2 — idiomatic defensive.

The second paper scenario exercises three composition primitives
our framework provides natively:

  * `bracket acquire release use` — resource lifecycle
  * `monitor cond recovery task`  — one-sided reactive interrupt
  * `sequence` over a waypoint list — progress

py_trees provides *none of these* as built-ins. A competent
py_trees user who wants to implement Scenario 2 must synthesise
`bracket` and `monitor` out of raw composites, and the
synthesis carries semantic baggage that the framework-side
primitives do not. This module implements both synthesisers as
custom control nodes and uses them to build the scenario tree.

What the synthesisers do *not* get you:

* `BracketComposite` cannot guarantee its release runs if the
  *parent* halts it while the body is RUNNING. Its `terminate()`
  is synchronous (per the py_trees Behaviour contract) and
  cannot drive a multi-tick release action to completion. The
  scenario tests do not hit this path because `BracketComposite`
  is the tree root — nothing halts it from above — but the
  limitation is real and is flagged here rather than hidden.

* `MonitorComposite` latches the condition on its own by tracking
  a `_recovering` flag. py_trees has no notion of one-sidedness,
  so without this latch a reactive fallback would re-evaluate
  the condition during the recovery branch and bounce us in and
  out. The latch is a workaround, not a structural property of
  py_trees composites.

* The `restart-from-top` limitation documented in the
  framework-side Scenario 2 (RECONCILIATION R19) carries over:
  when `MonitorComposite` restarts the task, it halts the old
  child and re-ticks a fresh instance from the first waypoint.
  Any progress inside the patrol at the moment of interrupt is
  lost, exactly as in the framework-side baseline.
"""

from __future__ import annotations

from typing import Any, Callable, List, Optional

import py_trees

from autonomy_programming.comparisons.py_trees_impl.async_bridge import (
    AsyncActionGoal,
)
from autonomy_programming.ros2.protocol import NodeProtocol


BLACKBOARD_SAFETY = "safety_clear"


# ---------------------------------------------------------------------------
# Bracket synthesis
# ---------------------------------------------------------------------------


class BracketComposite(py_trees.composites.Composite):
    """Runs acquire, then body, then release — regardless of body's outcome.

    Lifecycle (state machine in one process tick):

        ACQUIRE  -> tick the acquire child until it resolves
        BODY     -> tick the body child until it resolves
        RELEASE  -> tick the release child until it resolves
        DONE     -> surface the body's terminal status

    If ACQUIRE fails, we skip BODY and go directly to DONE with
    FAILURE (nothing to release — acquire did not succeed).
    If BODY succeeds *or* fails, we always run RELEASE. The
    terminal status surfaced to the parent is the body's status;
    the release's status is swallowed.

    Known limitation
    ----------------
    If the parent halts this composite while BODY is RUNNING,
    py_trees calls our synchronous `terminate(INVALID)`. There is
    no way inside that synchronous callback to drive a multi-tick
    RELEASE action to completion. We halt the body's current
    child and best-effort tick the release once, which does not
    guarantee the release action's goal is actually accepted and
    completed server-side. Use this composite only at the tree
    root, or ensure it is never halted from above.
    """

    _STATE_ACQUIRE = "acquire"
    _STATE_BODY = "body"
    _STATE_RELEASE = "release"
    _STATE_DONE = "done"

    def __init__(
        self,
        name: str,
        acquire: py_trees.behaviour.Behaviour,
        body: py_trees.behaviour.Behaviour,
        release: py_trees.behaviour.Behaviour,
    ) -> None:
        super().__init__(name=name, children=[acquire, body, release])
        self._acquire = acquire
        self._body = body
        self._release = release
        self._state = self._STATE_ACQUIRE
        self._body_status: Optional[py_trees.common.Status] = None

    def tick(self):
        # py_trees tick() is a generator; it must yield self at the end.
        if self.status != py_trees.common.Status.RUNNING:
            # First entry since construction or since a previous run.
            self._state = self._STATE_ACQUIRE
            self._body_status = None

        if self._state == self._STATE_ACQUIRE:
            for node in self._acquire.tick():
                yield node
            if self._acquire.status == py_trees.common.Status.RUNNING:
                self.status = py_trees.common.Status.RUNNING
                yield self
                return
            if self._acquire.status == py_trees.common.Status.FAILURE:
                self._state = self._STATE_DONE
                self._body_status = py_trees.common.Status.FAILURE
                self.status = py_trees.common.Status.FAILURE
                yield self
                return
            # SUCCESS -> fall through to BODY
            self._state = self._STATE_BODY

        if self._state == self._STATE_BODY:
            for node in self._body.tick():
                yield node
            if self._body.status == py_trees.common.Status.RUNNING:
                self.status = py_trees.common.Status.RUNNING
                yield self
                return
            # SUCCESS or FAILURE -> run RELEASE, remember the body status
            self._body_status = self._body.status
            self._state = self._STATE_RELEASE

        if self._state == self._STATE_RELEASE:
            for node in self._release.tick():
                yield node
            if self._release.status == py_trees.common.Status.RUNNING:
                self.status = py_trees.common.Status.RUNNING
                yield self
                return
            # Release resolved; surface the body's status.
            self._state = self._STATE_DONE
            self.status = self._body_status or py_trees.common.Status.FAILURE
            yield self
            return

        # _STATE_DONE
        self.status = self._body_status or py_trees.common.Status.FAILURE
        yield self


# ---------------------------------------------------------------------------
# Monitor synthesis (one-sided reactive interrupt)
# ---------------------------------------------------------------------------


class MonitorComposite(py_trees.composites.Composite):
    """One-sided reactive interrupt: `(condition, recovery, task)`.

    While `task` is running:
      * poll `condition` each tick,
      * if `condition` returns SUCCESS (i.e., "tripped"), halt
        `task` and switch to RECOVERY mode,
      * in RECOVERY mode, tick `recovery` without re-polling
        `condition` — this is the "one-sidedness" that `monitor`
        in the framework provides structurally and which has to
        be synthesised here as a `_recovering` flag,
      * when `recovery` resolves, rebuild `task` from scratch
        (restart-from-top semantics, matching RECONCILIATION R19).

    Terminal status: whatever the task returns on a non-interrupted
    pass.

    The task must be a factory — a zero-arg callable that returns a
    fresh py_trees.behaviour.Behaviour — because py_trees composites
    do not have a clean in-library way to "reset" a running subtree.
    Rebuilding it is the honest approach.
    """

    def __init__(
        self,
        name: str,
        condition: py_trees.behaviour.Behaviour,
        recovery: py_trees.behaviour.Behaviour,
        task_factory: Callable[[], py_trees.behaviour.Behaviour],
    ) -> None:
        self._condition = condition
        self._recovery = recovery
        self._task_factory = task_factory
        self._task: py_trees.behaviour.Behaviour = task_factory()
        self._recovering = False
        super().__init__(
            name=name,
            children=[condition, recovery, self._task],
        )

    def tick(self):
        if self.status != py_trees.common.Status.RUNNING:
            # Fresh entry: rebuild the task and clear the latch.
            self._recovering = False
            self._task = self._task_factory()
            # Replace the task child in the children list so
            # py_trees' internal tracking is consistent.
            self.children[2] = self._task

        if not self._recovering:
            # Poll the condition.
            for node in self._condition.tick():
                yield node
            if self._condition.status == py_trees.common.Status.SUCCESS:
                # Trip detected. Halt the task, switch to recovery.
                self._task.stop(py_trees.common.Status.INVALID)
                self._recovering = True
                # Fall through to RECOVERY.
            else:
                # Condition clear — tick the task.
                for node in self._task.tick():
                    yield node
                if self._task.status == py_trees.common.Status.RUNNING:
                    self.status = py_trees.common.Status.RUNNING
                    yield self
                    return
                # Task resolved (SUCCESS or FAILURE). Bubble up.
                self.status = self._task.status
                yield self
                return

        if self._recovering:
            for node in self._recovery.tick():
                yield node
            if self._recovery.status == py_trees.common.Status.RUNNING:
                self.status = py_trees.common.Status.RUNNING
                yield self
                return
            # Recovery finished. Rebuild a fresh task and clear the latch.
            self._recovery.stop(py_trees.common.Status.INVALID)
            self._task = self._task_factory()
            self.children[2] = self._task
            self._recovering = False
            self.status = py_trees.common.Status.RUNNING
            yield self
            return


# ---------------------------------------------------------------------------
# Leaves
# ---------------------------------------------------------------------------


class GotoWaypoint(AsyncActionGoal):
    """Drive to one named waypoint via the `goto_waypoint` action."""

    def __init__(self, node: NodeProtocol, waypoint: str) -> None:
        super().__init__(
            name=f"goto({waypoint})",
            node=node,
            action_name="goto_waypoint",
            goal_fn=lambda wp=waypoint: {"waypoint": wp},
        )


class AcquireCamera(AsyncActionGoal):
    def __init__(self, node: NodeProtocol) -> None:
        super().__init__(
            name="acquire_camera",
            node=node,
            action_name="acquire_camera",
            goal_fn=lambda: {},
        )


class ReleaseCamera(AsyncActionGoal):
    def __init__(self, node: NodeProtocol) -> None:
        super().__init__(
            name="release_camera",
            node=node,
            action_name="release_camera",
            goal_fn=lambda: {},
        )


class SafetyTrippedCondition(py_trees.behaviour.Behaviour):
    """Condition: SUCCESS iff the most recent `/safety_clear` says not-clear.

    FAILURE if no message has arrived yet, or the most recent
    message reports `clear=True`. Mirrors the framework-side
    `safety_tripped` predicate with `default_if_no_message=False`.
    """

    def __init__(self, name: str, node: NodeProtocol) -> None:
        super().__init__(name)
        self._sub = node.subscription(None, "/safety_clear")

    def update(self) -> py_trees.common.Status:
        if not self._sub.has_received:
            return py_trees.common.Status.FAILURE
        msg = self._sub.latest
        if not isinstance(msg, dict):
            return py_trees.common.Status.FAILURE
        clear = bool(msg.get("clear", True))
        return (
            py_trees.common.Status.FAILURE
            if clear
            else py_trees.common.Status.SUCCESS
        )


class WaitUntilClear(py_trees.behaviour.Behaviour):
    """Passive wait: RUNNING until `/safety_clear` reports clear=True.

    Returns SUCCESS once the subscription's latest message has
    `clear == True`. Does nothing else — no actions, no side
    effects. This is the recovery behaviour.
    """

    def __init__(self, name: str, node: NodeProtocol) -> None:
        super().__init__(name)
        self._sub = node.subscription(None, "/safety_clear")

    def update(self) -> py_trees.common.Status:
        if not self._sub.has_received:
            return py_trees.common.Status.RUNNING
        msg = self._sub.latest
        if not isinstance(msg, dict):
            return py_trees.common.Status.RUNNING
        clear = bool(msg.get("clear", False))
        return (
            py_trees.common.Status.SUCCESS
            if clear
            else py_trees.common.Status.RUNNING
        )


# ---------------------------------------------------------------------------
# Tree builder
# ---------------------------------------------------------------------------


def _build_patrol(
    node: NodeProtocol, waypoints: List[str]
) -> py_trees.behaviour.Behaviour:
    """Sequence(memory=True) over the waypoints.

    memory=True is the disciplined form, as established in
    Scenario 1 — it prevents re-ticking already-succeeded
    waypoints within a single run.
    """
    children = [GotoWaypoint(node, w) for w in waypoints]
    return py_trees.composites.Sequence(
        name="patrol_pass", memory=True, children=children
    )


def build_tree(
    node: NodeProtocol, waypoints: List[str]
) -> py_trees.behaviour.Behaviour:
    """Build the idiomatic defensive Scenario 2 tree.

    Structure:

        BracketComposite
          acquire  = AcquireCamera
          body     = MonitorComposite
                       condition = SafetyTrippedCondition
                       recovery  = WaitUntilClear
                       task      = Sequence(memory=True, patrol...)
          release  = ReleaseCamera

    The two custom composites carry the semantic content. Without
    them the tree cannot express bracket or monitor — see the
    module docstring for the rejected alternatives and their
    failure modes.
    """
    acquire = AcquireCamera(node)
    release = ReleaseCamera(node)
    condition = SafetyTrippedCondition("safety_tripped", node)
    recovery = WaitUntilClear("wait_until_clear", node)

    def _task_factory() -> py_trees.behaviour.Behaviour:
        return _build_patrol(node, waypoints)

    monitor = MonitorComposite(
        name="monitor",
        condition=condition,
        recovery=recovery,
        task_factory=_task_factory,
    )
    return BracketComposite(
        name="scenario_2_root",
        acquire=acquire,
        body=monitor,
        release=release,
    )
