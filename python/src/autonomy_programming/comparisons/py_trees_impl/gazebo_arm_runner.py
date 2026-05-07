"""Run the idiomatic py_trees arm tree against GazeboArmNode with cancel.

Used by ``gazebo_demo/record_demo_pytrees_arm.sh`` to produce the
counterexample recording: the same scenario as the framework
version, executed by a py_trees ``Sequence(close, transport, open)``
tree, halted mid-transport. The framework-version video shows the
gripper reopening; this one shows it staying closed.

To make the output consumable by the existing
``generate_overlay.py`` (which reads the framework's trace JSON
format), the runner emits the *same* event kinds the framework's
combinators would emit, at tick transitions in the py_trees tree:

* BIND_STEP        — each Sequence child transition
* TIMEOUT_START    — decorator wrapping the grasp move starts
* TIMEOUT_COMPLETED/TIMEOUT_FIRED — decorator finishes
* BRACKET_ACQUIRE  — ``close_gripper`` leaf succeeds
* BRACKET_RELEASE  — ``open_gripper`` leaf succeeds *(emitted only
                     if the tree reaches it — which under the
                     mid-transport cancel it will not)*

The **absence** of BRACKET_RELEASE in the output trace is the
paper-relevant finding. The overlay will render the bracket lane
as "acquired" from the close_gripper event through the end of the
recording with no release — a visually unmistakable
counterexample to bracket totality.
"""

from __future__ import annotations

import argparse
import asyncio
import time

import py_trees

from autonomy_programming.comparisons.py_trees_impl.arm_scenario import (
    build_tree,
    halt_tree,
)
from autonomy_programming.ros2.gazebo_arm_node import GazeboArmNode
from autonomy_programming.tracing import EventKind, TraceRecorder, emit


# ---------------------------------------------------------------------------
# Event-emitting wrapper
# ---------------------------------------------------------------------------


class _TickObserver:
    """Observes py_trees child-status transitions and emits framework events.

    Attaches to the root Sequence and its Timeout decorator. Each
    call to ``poll()`` looks at which leaf is currently RUNNING and
    which leaves have just resolved, and emits the corresponding
    ``EventKind`` via ``autonomy_programming.tracing.emit``. The recorder
    registered by ``TraceRecorder.start()`` collects them.
    """

    def __init__(self, root: py_trees.composites.Sequence) -> None:
        self._root = root
        # Snapshot the children so we can observe transitions.
        self._children = list(root.children)
        self._last_status: dict[int, py_trees.common.Status] = {
            id(c): py_trees.common.Status.INVALID for c in self._children
        }
        # The Timeout decorator wraps the grasp leaf; keep it
        # separate so we can report TIMEOUT_START/TIMEOUT_COMPLETED.
        self._timeout_started = False
        self._timeout_finished = False
        self._bracket_acquired = False

    def poll(self) -> None:
        for child in self._children:
            prev = self._last_status[id(child)]
            cur = child.status
            if prev == cur:
                continue
            self._last_status[id(child)] = cur
            self._on_child_transition(child, prev, cur)

    def _on_child_transition(
        self,
        child: py_trees.behaviour.Behaviour,
        prev: py_trees.common.Status,
        cur: py_trees.common.Status,
    ) -> None:
        name = child.name
        # Successful completion of a sequence child => a "bind step"
        # in framework terms — data/control moves to the next leaf.
        if cur == py_trees.common.Status.SUCCESS:
            emit(EventKind.BIND_STEP, "sequence", name)
            if name == "close_gripper":
                emit(EventKind.BRACKET_ACQUIRE, "bracket", "close_gripper",
                     detail="py_trees-sequence")
                self._bracket_acquired = True
            elif name == "open_gripper":
                emit(EventKind.BRACKET_RELEASE, "bracket", "open_gripper",
                     detail="py_trees-sequence")
            elif name == "grasp_timeout":
                # Timeout decorator returned SUCCESS — grasp finished
                # before its deadline.
                if not self._timeout_finished:
                    emit(EventKind.TIMEOUT_COMPLETED, "timeout",
                         "move_to_pose(grasp)")
                    self._timeout_finished = True
        elif cur == py_trees.common.Status.FAILURE:
            if name == "grasp_timeout" and not self._timeout_finished:
                emit(EventKind.TIMEOUT_FIRED, "timeout",
                     "move_to_pose(grasp)")
                self._timeout_finished = True
        # Transition into RUNNING: emit a TIMEOUT_START once the
        # timeout-wrapped grasp begins.
        if cur == py_trees.common.Status.RUNNING:
            if name == "grasp_timeout" and not self._timeout_started:
                emit(EventKind.TIMEOUT_START, "timeout",
                     "move_to_pose(grasp)", detail="duration=10.0")
                self._timeout_started = True


# ---------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------


async def run_with_cancel(
    node: GazeboArmNode,
    *,
    cancel_at: float,
    tick_period: float = 0.1,
    deadline: float = 120.0,
    hold_after_halt: float = 0.3,
) -> py_trees.common.Status:
    """Tick the py_trees tree; halt it ``cancel_at`` seconds after
    ``transport`` starts.

    ``hold_after_halt`` is the sleep inserted between the synchronous
    ``halt_tree`` call and returning. It gives (a) the background
    cancel task a chance to run and (b) the video recorder time to
    capture the post-halt halted state of the arm. Use a generous
    value (≥5s) when the caller is recording video — the paper
    figure needs the cube-still-held state visible on screen.

    Returns the terminal status of the root, or raises if the tree
    does not resolve within ``deadline``.
    """
    root = build_tree(node, grasp_timeout=30.0)
    observer = _TickObserver(root)

    transport_start_t: float | None = None
    halt_scheduled = False

    t0 = time.monotonic()
    while True:
        root.tick_once()
        observer.poll()

        # Detect the transport-phase start from the observed sequence
        # of move_to_pose completions. After close_gripper succeeds,
        # the next-started leaf is ``move_to_pose(place)``.
        if transport_start_t is None and observer._bracket_acquired:
            # bracket_acquired flips to True on close_gripper SUCCESS;
            # the following tick begins transport.
            transport_start_t = time.monotonic()

        if (
            transport_start_t is not None
            and not halt_scheduled
            and time.monotonic() - transport_start_t >= cancel_at
        ):
            halt_scheduled = True
            print(
                f"[pytrees] halting tree {cancel_at:.1f}s after transport start"
            )
            halt_tree(root)
            # Cancelling the Python task does not cancel the
            # JointTrajectory already sent to Gazebo — the controller
            # would keep tracking it to place_pose. Publish a
            # hold-at-current-position trajectory so the arm
            # physically stops where halt caught it; otherwise the
            # recording shows transport completing smoothly and the
            # "halted" state is invisible.
            fraction = cancel_at / float(getattr(node, "_motion_time", 8.0))
            node.freeze_mid_trajectory("grasp_pose", "place_pose", fraction)
            # Give the AsyncActionGoal background cancel a chance to
            # run (py_trees terminate schedules cancel as a task),
            # and hold long enough for the video recorder to capture
            # the halted state before the node shuts down.
            await asyncio.sleep(hold_after_halt)
            return root.status

        status = root.status
        if status in (
            py_trees.common.Status.SUCCESS,
            py_trees.common.Status.FAILURE,
        ):
            return status

        if time.monotonic() - t0 > deadline:
            halt_tree(root)
            raise asyncio.TimeoutError(
                f"py_trees tree did not resolve within {deadline}s"
            )

        await asyncio.sleep(tick_period)


# ---------------------------------------------------------------------------
# Entry point
# ---------------------------------------------------------------------------


async def _main(trace_path: str, cancel_at: float, hold: float) -> None:
    recorder = TraceRecorder()
    recorder.start()

    node = GazeboArmNode()
    await node.start()
    try:
        status = await run_with_cancel(
            node, cancel_at=cancel_at, hold_after_halt=hold
        )
    finally:
        # The recording is evidence that an idiomatic Sequence leaves
        # the gripper closed after mid-transport halt — re-opening it
        # here would overwrite exactly the fact the video needs to
        # show. The detachable joint is left attached for the same
        # reason (the cube must remain in the gripper, visibly).
        # ``reset_pose=False`` preserves the halted arm pose so the
        # video shows the arm frozen mid-transport, not swinging
        # back to home.
        await node.stop(reset_gripper=False, reset_pose=False)

    recorder.stop()
    recorder.save(trace_path)

    snap = node.snapshot()
    print(f"py_trees status: {status.name}")
    print(
        f"gripper: close_count={snap.close_gripper_count}"
        f" open_count={snap.open_gripper_count}"
        f" closed={snap.gripper_closed}"
    )
    print(f"move_starts: {snap.move_starts}")
    print(f"move_completions: {snap.move_completions}")
    print(f"trace: {len(recorder.events)} events -> {trace_path}")


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Run py_trees arm scenario with mid-transport cancel"
    )
    parser.add_argument(
        "--trace", required=True, help="Output trace JSON path"
    )
    parser.add_argument(
        "--cancel-at",
        type=float,
        default=2.0,
        help="Seconds after transport start to inject halt",
    )
    parser.add_argument(
        "--hold",
        type=float,
        default=8.0,
        help=(
            "Seconds to hold after halt before shutting the node "
            "down. The video recorder keeps running during this "
            "window, so the halted state is visible on screen."
        ),
    )
    args = parser.parse_args()
    asyncio.run(_main(args.trace, args.cancel_at, args.hold))


if __name__ == "__main__":
    main()
