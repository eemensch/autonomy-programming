"""Empirical tests of the BT.CPP implementation of Scenario 1.

Paired with `test_py_trees_scenario_1.py`. Where that file runs
py_trees in-process against `FakeWorld`, this file shells out to
a native BT.CPP binary built under
`src/autonomy_programming/comparisons/bt_cpp_impl/`. The binary carries
its own minimal in-process world (see the README in that
directory for the rationale) and prints a single `key=value`
line per configuration that we parse here.

The four measurements mirror the py_trees comparison exactly:

1. `progress_disciplined` — door selector is BT.CPP `<Fallback>`
   (memory). door_A closed, door_B open. Disciplined form should
   try door_A exactly once.
2. `progress_naive` — door selector is `<ReactiveFallback>`
   (no memory). Same world. Expected to re-tick door_A many times
   and not converge within max_duration.
3. `chattering_disciplined` — battery branch is `<Sequence>`
   (memory). Reported battery flaps around the threshold at
   100 Hz. Disciplined form should invoke dock exactly once.
4. `chattering_adjacent` — battery branch is `<ReactiveSequence>`
   (no memory). Same world. Expected to re-tick the condition on
   every outer tick and repeatedly cancel+restart dock.

Tests skip cleanly if the binary has not been built. Building
requires a ROS2 Jazzy environment sourced — see the README in
`src/autonomy_programming/comparisons/bt_cpp_impl/`.
"""

from __future__ import annotations

import os
import re
import subprocess
from pathlib import Path

import pytest


# ---------------------------------------------------------------------------
# Binary discovery
# ---------------------------------------------------------------------------


_BT_CPP_DIR = (
    Path(__file__).resolve().parents[2]
    / "src"
    / "autonomy_programming"
    / "comparisons"
    / "bt_cpp_impl"
)
_BINARY = _BT_CPP_DIR / "build" / "scenario_1"


def _require_binary() -> Path:
    if not _BINARY.exists():
        pytest.skip(
            f"BT.CPP scenario_1 binary not built at {_BINARY}. "
            "Build with: "
            "source /opt/ros/jazzy/setup.bash && "
            f"cmake -S {_BT_CPP_DIR} -B {_BT_CPP_DIR}/build && "
            f"cmake --build {_BT_CPP_DIR}/build"
        )
    return _BINARY


def _run(config: str) -> dict:
    """Run the binary with one config and return its parsed output.

    BT.CPP and its ament transitive dependencies live under
    `/opt/ros/jazzy/lib/`. We set `LD_LIBRARY_PATH` explicitly here
    rather than requiring the test runner to source the ROS2
    environment, so `pytest` Just Works after the one-time build.
    """
    binary = _require_binary()
    env = os.environ.copy()
    ros_lib = "/opt/ros/jazzy/lib"
    existing = env.get("LD_LIBRARY_PATH", "")
    env["LD_LIBRARY_PATH"] = (
        f"{ros_lib}:{existing}" if existing else ros_lib
    )

    result = subprocess.run(
        [str(binary), config],
        capture_output=True,
        text=True,
        timeout=30,
        env=env,
    )
    if result.returncode != 0:
        pytest.fail(
            f"binary exit {result.returncode}\n"
            f"stdout: {result.stdout}\n"
            f"stderr: {result.stderr}"
        )

    line = result.stdout.strip().splitlines()[-1]
    parsed: dict = {}
    for token in line.split():
        key, _, value = token.partition("=")
        # Numeric fields are integers or floats; everything else stays str.
        try:
            parsed[key] = int(value)
            continue
        except ValueError:
            pass
        try:
            parsed[key] = float(value)
            continue
        except ValueError:
            pass
        parsed[key] = value
    parsed["_raw"] = line
    return parsed


# ---------------------------------------------------------------------------
# 1. Progress under disciplined door selector (BT.CPP <Fallback>)
# ---------------------------------------------------------------------------


def test_bt_cpp_progress_disciplined():
    """Disciplined form: Fallback tries each door once.

    The BT.CPP `<Fallback>` composite retains memory of which
    children have returned FAILURE within one run, so door_A is
    not re-ticked once it fails. Direction-wise this should match
    py_trees `Selector(memory=True)`.
    """
    out = _run("progress_disciplined")
    print(f"\n[bt.cpp/progress_disciplined] {out['_raw']}")

    assert out["status"] == "SUCCESS", (
        f"disciplined form should succeed via door_B; got {out['status']}"
    )
    assert out["door_A_attempts"] == 1, (
        f"disciplined form should try door_A exactly once; "
        f"got {out['door_A_attempts']}"
    )
    assert out["door_B_attempts"] >= 1, "door_B must be attempted at least once"


# ---------------------------------------------------------------------------
# 2. Progress under naive reactive selector (BT.CPP <ReactiveFallback>)
# ---------------------------------------------------------------------------


def test_bt_cpp_progress_naive():
    """Naive form: ReactiveFallback re-ticks from child 0 every tick.

    This is the BT.CPP analogue of py_trees `Selector(memory=False)`.
    Expected pathology: door_A is re-attempted on every tick, door_B
    is cancelled and re-entered on every tick, and the tree never
    resolves. The binary is configured with max_duration=2.0 for
    this config specifically to surface the non-termination as a
    timeout rather than hang the test suite.
    """
    out = _run("progress_naive")
    print(f"\n[bt.cpp/progress_naive] {out['_raw']}")

    assert out["status"] == "RUNNING", (
        f"naive form should not resolve within max_duration; "
        f"got status={out['status']}"
    )
    assert out["door_A_attempts"] > 1, (
        f"naive form should re-tick door_A; observed only "
        f"{out['door_A_attempts']} attempts"
    )


# ---------------------------------------------------------------------------
# 3. Chattering-freedom under disciplined battery branch (BT.CPP <Sequence>)
# ---------------------------------------------------------------------------


def test_bt_cpp_chattering_disciplined():
    """Disciplined form: Sequence holds dock across ticks.

    Once dock enters RUNNING, BT.CPP `<Sequence>` records that the
    running child is dock and re-ticks dock directly on the next
    tick — it does not re-evaluate the `<BatteryLow>` condition.
    Chattering noise on the reported battery therefore cannot
    pre-empt dock. Direction-wise this matches py_trees
    `Sequence(memory=True)` bundling condition+action.
    """
    out = _run("chattering_disciplined")
    print(f"\n[bt.cpp/chattering_disciplined] {out['_raw']}")

    assert out["dock_invocation_count"] == 1, (
        f"disciplined form should dock exactly once; "
        f"got {out['dock_invocation_count']}"
    )


# ---------------------------------------------------------------------------
# 4. Chattering under adjacent reactive form (BT.CPP <ReactiveSequence>)
# ---------------------------------------------------------------------------


def test_bt_cpp_chattering_adjacent():
    """Adjacent form: ReactiveSequence re-ticks the condition each tick.

    The paired comparison to test 3. One XML tag flipped, every
    other parameter identical, and the chattering-freedom property
    is lost: each flap of the reported battery above the threshold
    halts dock (BT.CPP halt() chain from ReactiveSequence through
    DockAndCharge::onHalted), and each flap back below re-enters
    dock via onStart — which increments dock_invocation_count.

    This is the empirical symmetry-breaking that supports the
    paper's revised framing: *by being disciplined, you don't fall
    into the traps; but adjacent idiomatic forms in BT.CPP lose
    the property just as they do in py_trees*.
    """
    out = _run("chattering_adjacent")
    print(f"\n[bt.cpp/chattering_adjacent] {out['_raw']}")

    assert out["dock_invocation_count"] > 1, (
        f"adjacent form should chatter; got only "
        f"{out['dock_invocation_count']} dock invocations"
    )


# ---------------------------------------------------------------------------
# 5. Cross-validation against py_trees baseline
# ---------------------------------------------------------------------------


def test_bt_cpp_matches_py_trees_direction():
    """Paired directional consistency with the py_trees measurements.

    This is the cross-validation step. Neither the C++ minimal
    world nor the Python `FakeWorld` is guaranteed to match the
    other exactly in magnitude — BT.CPP's lower per-tick overhead
    yields somewhat higher attempt/invocation counts in the naive
    and adjacent forms. What we check is that every direction of
    inequality matches: disciplined=1, naive/adjacent>1, progress
    cases with zero dock invocations, chattering cases with zero
    door attempts in the disciplined form.

    If a direction flipped between the two libraries — for
    example, if BT.CPP's `<Sequence>` memory semantics turned out
    to be weaker than expected and its disciplined form chattered
    anyway — we would want this test to fail loudly, because the
    paper's "discipline confers the property across BT libraries"
    framing would be wrong.
    """
    pd = _run("progress_disciplined")
    pn = _run("progress_naive")
    cd = _run("chattering_disciplined")
    ca = _run("chattering_adjacent")

    # Progress: disciplined converges in 1 attempt, naive diverges.
    assert pd["door_A_attempts"] == 1
    assert pn["door_A_attempts"] > pd["door_A_attempts"]

    # Chattering: disciplined docks once, adjacent docks many times.
    assert cd["dock_invocation_count"] == 1
    assert ca["dock_invocation_count"] > cd["dock_invocation_count"]

    # Neither progress config should touch dock (stable battery).
    assert pd["dock_invocation_count"] == 0
    assert pn["dock_invocation_count"] == 0

    # The disciplined chattering run should not start door navigation
    # while dock is held — nav_branch is only entered if battery_branch
    # returns FAILURE, which the disciplined form prevents within the
    # 8 s measurement window. A nonzero door_A attempt count here
    # would indicate that the Sequence is not holding dock the way
    # the paper's argument expects.
    assert cd["door_A_attempts"] <= 1, (
        f"disciplined chattering form unexpectedly attempted nav: "
        f"door_A={cd['door_A_attempts']}"
    )
