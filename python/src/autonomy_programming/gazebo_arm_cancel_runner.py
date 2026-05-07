"""Run the framework arm scenario against GazeboArmNode with cancel.

This is the *positive* counterpart to
``comparisons.py_trees_impl.gazebo_arm_runner``: same physical
scenario (detect → compute_grasp → approach → grasp → close →
transport → open), same mid-transport cancellation, but executed by
``autonomy_programming.scenarios.scenario_arm`` — the framework version
whose ``bracket`` wraps close/open around transport.

Under the identical halt timing the py_trees tree leaves the
gripper closed (no ``open_gripper`` sibling is ever ticked); the
framework's bracket catches the cancel in ``use``, emits
``BRACKET_RELEASE_ON_ERROR``, and runs ``open_gripper`` before
propagating the cancellation. The paired recordings demonstrate the
paper's bracket-totality claim empirically, not only in traces but
on video: one gripper opens on cancel, the other does not.

Cancellation is driven by observing the trace stream for the
``BRACKET_ACQUIRE`` event — that is the canonical signal that
transport has started — then scheduling ``task.cancel()``
``cancel_at`` seconds later. The arm is frozen at the interpolated
halt position (so the Gazebo controller does not finish the
trajectory in the background after the Python task is cancelled),
and a post-halt hold window is left for the video recorder.
"""

from __future__ import annotations

import argparse
import asyncio
from typing import Optional

from autonomy_programming.ros2.gazebo_arm_node import GazeboArmNode
from autonomy_programming.scenarios.scenario_arm import scenario_arm
from autonomy_programming.tracing import EventKind, TraceEvent, TraceRecorder, set_listener


async def _main(trace_path: str, cancel_at: float, hold: float) -> None:
    recorder = TraceRecorder()
    recorder.start()

    # Chain: every event goes to the recorder *and* flips the
    # acquired-future so we know transport has begun.
    recorder_on_event = recorder._on_event

    node = GazeboArmNode()
    await node.start()

    exit_exc: Optional[BaseException] = None
    try:
        loop = asyncio.get_running_loop()
        acquired: asyncio.Future = loop.create_future()

        def _composite(ev: TraceEvent) -> None:
            recorder_on_event(ev)
            if ev.kind == EventKind.BRACKET_ACQUIRE and not acquired.done():
                acquired.set_result(ev.timestamp)

        set_listener(_composite)

        behavior = scenario_arm(node, grasp_timeout=30.0)
        scenario_task = asyncio.create_task(behavior.run())

        try:
            await asyncio.wait_for(acquired, timeout=120.0)
        except asyncio.TimeoutError:
            scenario_task.cancel()
            raise

        await asyncio.sleep(cancel_at)

        # Without this the pre-halt transport trajectory keeps
        # executing in Gazebo after the Python task is cancelled,
        # hiding the halted state on video.
        motion_time = float(getattr(node, "_motion_time", 8.0))
        fraction = cancel_at / motion_time
        node.freeze_mid_trajectory("grasp_pose", "place_pose", fraction)

        print(
            f"[framework] cancelling scenario {cancel_at:.1f}s after bracket acquire"
        )
        scenario_task.cancel()
        try:
            await scenario_task
        except BaseException as e:
            exit_exc = e

        # Let the gripper-open motion and release visuals play out
        # fully on camera before shutdown.
        await asyncio.sleep(hold)
    finally:
        # The release (``open_gripper``) already ran inside the
        # bracket during cancellation — ``reset_gripper=False``
        # preserves that final state rather than overwriting it with
        # a redundant open. ``reset_pose=False`` keeps the arm where
        # it was halted so the drop is visible.
        await node.stop(reset_gripper=False, reset_pose=False)

    recorder.stop()
    recorder.save(trace_path)

    snap = node.snapshot()
    print(
        f"scenario exit: "
        f"{type(exit_exc).__name__ if exit_exc else 'completed'}"
    )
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
        description=(
            "Run framework arm scenario with mid-transport cancel "
            "(paired counterpart to the py_trees counterexample)."
        )
    )
    parser.add_argument(
        "--trace", required=True, help="Output trace JSON path"
    )
    parser.add_argument(
        "--cancel-at",
        type=float,
        default=2.0,
        help="Seconds after BRACKET_ACQUIRE to cancel the scenario",
    )
    parser.add_argument(
        "--hold",
        type=float,
        default=8.0,
        help="Seconds of post-halt hold so the recorder captures the state",
    )
    args = parser.parse_args()
    asyncio.run(_main(args.trace, args.cancel_at, args.hold))


if __name__ == "__main__":
    main()
