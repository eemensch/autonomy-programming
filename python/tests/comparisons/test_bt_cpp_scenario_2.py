"""Empirical tests of the BT.CPP implementation of Scenario 2.

Paired with `test_py_trees_scenario_2.py`. Where that file runs
py_trees in-process against `FakeWorld2`, this file shells out
to a native BT.CPP binary built alongside `scenario_1` under
`src/autonomy_programming/comparisons/bt_cpp_impl/`. The binary carries
its own minimal in-process world with a scripted safety schedule
(a list of `(time, clear)` events applied by the world's
`advance` loop) so that the test harness does not need to race
with the C++ tick loop to inject interrupts.

The four configurations mirror the py_trees scenario 2 tests
exactly:

1. `happy` — clean patrol, no safety trip, no aborts.
2. `failure` — waypoint B aborts. The bracket's release must
   still run despite the body propagating FAILURE.
3. `interrupt` — one scripted safety trip mid-patrol. The
   monitor halts the patrol, runs `WaitUntilClear`, then
   restarts the patrol from waypoint A (restart-from-top).
4. `two_trips` — two scripted safety trips in succession.
   The bracket's acquire/release counts must still be 1/1 even
   with multiple internal restarts.

All four directions match the py_trees measurements. The
point of the comparison is not that BT.CPP "fails" at this
scenario — it can clearly be made to work — but that making
it work requires ~170 lines of custom `BracketNode` and
`MonitorNode` control-node subclasses synthesising semantics
the framework provides structurally.
"""

from __future__ import annotations

import os
import subprocess
from pathlib import Path

import pytest


_BT_CPP_DIR = (
    Path(__file__).resolve().parents[2]
    / "src"
    / "autonomy_programming"
    / "comparisons"
    / "bt_cpp_impl"
)
_BINARY = _BT_CPP_DIR / "build" / "scenario_2"


def _require_binary() -> Path:
    if not _BINARY.exists():
        pytest.skip(
            f"BT.CPP scenario_2 binary not built at {_BINARY}. "
            "Build with: "
            "source /opt/ros/jazzy/setup.bash && "
            f"cmake -S {_BT_CPP_DIR} -B {_BT_CPP_DIR}/build && "
            f"cmake --build {_BT_CPP_DIR}/build"
        )
    return _BINARY


def _run(config: str) -> dict:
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
    # Post-process: parse starts as a list.
    raw_starts = parsed.get("starts", "-")
    if raw_starts == "-":
        parsed["starts_list"] = []
    else:
        parsed["starts_list"] = str(raw_starts).split(",")
    return parsed


# ---------------------------------------------------------------------------
# 1. Happy path
# ---------------------------------------------------------------------------


def test_bt_cpp_s2_happy():
    out = _run("happy")
    print(f"\n[bt.cpp/s2/happy] {out['_raw']}")

    assert out["status"] == "SUCCESS"
    assert out["starts_list"] == ["A", "B", "C", "D"]
    assert out["acquire"] == 1
    assert out["release"] == 1
    assert out["camera_state"] == "off"


# ---------------------------------------------------------------------------
# 2. Bracket releases on patrol failure
# ---------------------------------------------------------------------------


def test_bt_cpp_s2_bracket_releases_on_patrol_failure():
    """The key measurement for BracketNode: the body's FAILURE
    must not bypass the release child.
    """
    out = _run("failure")
    print(f"\n[bt.cpp/s2/failure] {out['_raw']}")

    # Patrol ran A, then aborted at B.
    assert out["starts_list"][:2] == ["A", "B"]
    assert "C" not in out["starts_list"]
    assert "D" not in out["starts_list"]

    # Release must have run exactly once despite the body failing.
    assert out["acquire"] == 1
    assert out["release"] == 1, (
        f"BracketNode must run release on body FAILURE; "
        f"got release={out['release']}"
    )
    assert out["camera_state"] == "off"


# ---------------------------------------------------------------------------
# 3. Safety trip interrupts and wait_until_clear resumes
# ---------------------------------------------------------------------------


def test_bt_cpp_s2_safety_trip_interrupts_and_resumes():
    out = _run("interrupt")
    print(f"\n[bt.cpp/s2/interrupt] {out['_raw']}")

    assert out["status"] == "SUCCESS"
    # Restart-from-top: the final four starts are a clean pass.
    assert out["starts_list"][-4:] == ["A", "B", "C", "D"]
    # The interrupt happened mid-first-waypoint, so A appears
    # at least once before the restart and the starts list
    # contains strictly more than four entries.
    assert len(out["starts_list"]) > 4
    assert out["acquire"] == 1
    assert out["release"] == 1


# ---------------------------------------------------------------------------
# 4. Bracket holds across monitor restarts
# ---------------------------------------------------------------------------


def test_bt_cpp_s2_bracket_holds_across_monitor_restarts():
    out = _run("two_trips")
    print(f"\n[bt.cpp/s2/two_trips] {out['_raw']}")

    assert out["status"] == "SUCCESS"
    assert out["starts_list"][-4:] == ["A", "B", "C", "D"]
    # Two restarts, yet the bracket counters are still exactly one each.
    assert out["acquire"] == 1, (
        f"acquire should run exactly once; got {out['acquire']}"
    )
    assert out["release"] == 1, (
        f"release should run exactly once; got {out['release']}"
    )


# ---------------------------------------------------------------------------
# 5. Cross-validation against the py_trees scenario 2 baseline
# ---------------------------------------------------------------------------


def test_bt_cpp_s2_matches_py_trees_direction():
    """Directional consistency check between the BT.CPP and
    py_trees implementations of scenario 2.

    The magnitudes differ — BT.CPP has tighter tick cadence
    and its scripted safety schedule is deterministic, whereas
    the py_trees test drives trips from Python with
    ``asyncio.sleep`` — but the *directions* of the four
    measurements should match exactly:

      * happy    : starts == [A,B,C,D], acquire == release == 1
      * failure  : starts[:2] == [A,B], release == 1
      * interrupt: last four starts == [A,B,C,D], len > 4,
                   acquire == release == 1
      * two_trips: last four starts == [A,B,C,D], acquire == release == 1

    If a direction flipped — for example if BracketNode turned
    out not to run release on body failure, or if MonitorNode
    failed to reset the memory-sequence on restart — this test
    would catch it.
    """
    happy = _run("happy")
    failure = _run("failure")
    interrupt = _run("interrupt")
    two_trips = _run("two_trips")

    # Every config: acquire and release must be exactly 1.
    for tag, out in [
        ("happy", happy),
        ("failure", failure),
        ("interrupt", interrupt),
        ("two_trips", two_trips),
    ]:
        assert out["acquire"] == 1, f"{tag}: acquire != 1"
        assert out["release"] == 1, f"{tag}: release != 1"
        assert out["camera_state"] == "off", f"{tag}: camera not off"

    # Happy and interrupt/two_trips end on a clean four-waypoint tail.
    assert happy["starts_list"] == ["A", "B", "C", "D"]
    assert interrupt["starts_list"][-4:] == ["A", "B", "C", "D"]
    assert two_trips["starts_list"][-4:] == ["A", "B", "C", "D"]

    # Failure aborts at B and does not reach C or D.
    assert failure["starts_list"][:2] == ["A", "B"]
    assert "C" not in failure["starts_list"]
    assert "D" not in failure["starts_list"]

    # The interrupted and two-trips runs record strictly more
    # starts than a clean pass (because of restart-from-top).
    assert len(interrupt["starts_list"]) > 4
    assert len(two_trips["starts_list"]) > len(interrupt["starts_list"]) or (
        len(two_trips["starts_list"]) >= 5
    )
