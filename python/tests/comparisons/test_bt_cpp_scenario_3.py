"""Empirical tests of the BT.CPP implementation of Scenario 3.

Paired with `test_py_trees_scenario_3.py`. The four
measurements mirror the py_trees scenario 3 tests:

1. `happy`            — single graspable object, happy path
2. `select_nearest`   — picks nearest graspable, skipping
                        closer ungraspable
3. `empty`            — empty perception fails cleanly
4. `all_ungraspable`  — all ungraspable fails cleanly

These tests are conformance checks for the BT.CPP scenario 3
binary. Their paper-relevance is that they demonstrate the
BT.CPP port system can carry Scenario 3 to a passing state —
which is necessary before the Henry-Kafura / blackboard-access
comparison can be said to compare three *working*
implementations rather than a working one against two broken
ones.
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
_BINARY = _BT_CPP_DIR / "build" / "scenario_3"


def _require_binary() -> Path:
    if not _BINARY.exists():
        pytest.skip(
            f"BT.CPP scenario_3 binary not built at {_BINARY}. "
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
    return parsed


# ---------------------------------------------------------------------------
# 1. Happy path
# ---------------------------------------------------------------------------


def test_bt_cpp_s3_happy():
    out = _run("happy")
    print(f"\n[bt.cpp/s3/happy] {out['_raw']}")

    assert out["status"] == "SUCCESS"
    assert out["grasped"] == "widget_1"
    assert out["placed"] == "widget_1:bin_A"
    assert out["reports"] == "widget_1:1"
    assert out["navigated_count"] == 1


# ---------------------------------------------------------------------------
# 2. Nearest graspable
# ---------------------------------------------------------------------------


def test_bt_cpp_s3_select_nearest_graspable():
    out = _run("select_nearest")
    print(f"\n[bt.cpp/s3/select] {out['_raw']}")

    assert out["status"] == "SUCCESS"
    assert out["grasped"] == "mug"
    assert out["placed"] == "mug:bin_A"
    assert out["reports"] == "mug:1"
    assert out["navigated_count"] == 1


# ---------------------------------------------------------------------------
# 3. Empty perception
# ---------------------------------------------------------------------------


def test_bt_cpp_s3_empty_perception_fails():
    out = _run("empty")
    print(f"\n[bt.cpp/s3/empty] {out['_raw']}")

    assert out["status"] == "FAILURE"
    assert out["grasped"] == "-"
    assert out["placed"] == "-"
    assert out["reports"] == "-"
    assert out["navigated_count"] == 0


# ---------------------------------------------------------------------------
# 4. All ungraspable
# ---------------------------------------------------------------------------


def test_bt_cpp_s3_all_ungraspable_fails():
    out = _run("all_ungraspable")
    print(f"\n[bt.cpp/s3/ungraspable] {out['_raw']}")

    assert out["status"] == "FAILURE"
    assert out["grasped"] == "-"
    assert out["placed"] == "-"
    assert out["reports"] == "-"
    assert out["navigated_count"] == 0
