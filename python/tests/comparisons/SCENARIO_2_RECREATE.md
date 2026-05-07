# Recreating Scenario 2 (bracket and one-sided monitor)

Short guide for regenerating the four observational measurements
reported for Scenario 2 of `main.tex` (section label
`sec: scenario 2`, no numeric table). The claim under test: our
framework's `bracket`, `monitor`, and `sequence` compose natively
into a camera-guarded patrol loop with a safety interrupt, and
both py\_trees and BT.CPP can be made to match the framework's
*observable* behaviour only by synthesising custom composites
for the two primitives neither library provides. All three
implementations pass the same four checks; the cost asymmetry
lives in the synthesis (paper text quotes $\sim 180$ lines for
py\_trees `BracketComposite`+`MonitorComposite`, $\sim 130$
lines for the BT.CPP analogues, $\sim 40$ lines of
scenario-specific framework code).

## What the scenario measures

Four observable behaviours exercised against the same scripted
`FakeWorld2` (py\_trees) and its C++ analogue (BT.CPP):

| Config | Setup | Expected |
|---|---|---|
| `happy` | clean patrol over waypoints A,B,C,D | SUCCESS, `starts = [A,B,C,D]`, `acquire=release=1` |
| `failure` | waypoint B aborts | FAILURE, `starts[:2] = [A,B]`, `acquire=release=1` |
| `interrupt` | one safety trip mid-patrol | SUCCESS, `starts[-4:] = [A,B,C,D]`, `acquire=release=1` |
| `two_trips` | two successive safety trips | SUCCESS, `starts[-4:] = [A,B,C,D]`, `acquire=release=1` |

The structural point is the pair `(acquire=1, release=1)` in
*every* configuration. The `failure` cell exercises
bracket-on-body-failure; the `interrupt` and `two_trips` cells
exercise monitor-restart holding the bracket open across
recovery cycles.

## Test-to-config mapping

| Config | py\_trees test | BT.CPP test |
|---|---|---|
| `happy` | `test_py_trees_scenario_2.py::test_py_trees_s2_happy_path` | `test_bt_cpp_scenario_2.py::test_bt_cpp_s2_happy` |
| `failure` | `test_py_trees_scenario_2.py::test_py_trees_s2_bracket_releases_on_patrol_failure` | `test_bt_cpp_scenario_2.py::test_bt_cpp_s2_bracket_releases_on_patrol_failure` |
| `interrupt` | `test_py_trees_scenario_2.py::test_py_trees_s2_safety_trip_interrupts_and_resumes` | `test_bt_cpp_scenario_2.py::test_bt_cpp_s2_safety_trip_interrupts_and_resumes` |
| `two_trips` | `test_py_trees_scenario_2.py::test_py_trees_s2_bracket_holds_across_monitor_restarts` | `test_bt_cpp_scenario_2.py::test_bt_cpp_s2_bracket_holds_across_monitor_restarts` |

The BT.CPP file additionally carries
`test_bt_cpp_s2_matches_py_trees_direction`, a one-shot
cross-validation that re-runs all four configs and asserts the
full observable-direction pattern holds jointly.

Framework-side evidence lives separately at
`tests/scenarios/test_scenario_2.py` and
`tests/scenarios/test_scenario_2b.py`. The paper reads the
framework implementation as structurally correct by
construction; these are pass/fail conformance checks.

## How to run

From `python/`, with the project's `.venv` active:

```
# py_trees side
python -m pytest tests/comparisons/test_py_trees_scenario_2.py -v -s

# BT.CPP side (requires the scenario_2 binary; see below)
python -m pytest tests/comparisons/test_bt_cpp_scenario_2.py -v -s
```

Each test prints one summary line with the observable counters.
Check that the assertions match the paper's claim:
`acquire == 1` and `release == 1` in every cell; waypoint-start
tail matches the expected pattern per config.

## BT.CPP binary

`test_bt_cpp_scenario_2.py` shells out to
`src/autonomy_programming/comparisons/bt_cpp_impl/build/scenario_2`. The
test `pytest.skip`s cleanly when it is missing. Build it
alongside the Scenario 1 binary:

```
source /opt/ros/jazzy/setup.bash
cmake -S src/autonomy_programming/comparisons/bt_cpp_impl \
      -B src/autonomy_programming/comparisons/bt_cpp_impl/build
cmake --build src/autonomy_programming/comparisons/bt_cpp_impl/build
```

A single `cmake --build` step produces `scenario_1`, `scenario_2`,
and `scenario_3` binaries in the same `build/` directory. The
test harness exports `LD_LIBRARY_PATH=/opt/ros/jazzy/lib`
automatically at run time.

## Expected measurements

Representative output from a recent run:

```
[s2/happy]     starts=[A,B,C,D]            acquire=1 release=1
[s2/failure]   starts=[A,B]                acquire=1 release=1
[s2/interrupt] starts=[A,A,B,C,D]          acquire=1 release=1
[s2/two_trips] starts=[A,A,A,B,C,D]        acquire=1 release=1

[bt.cpp/s2/happy]     starts=A,B,C,D              acquire=1 release=1
[bt.cpp/s2/failure]   starts=A,B                  acquire=1 release=1
[bt.cpp/s2/interrupt] starts=A,A,B,C,D            acquire=1 release=1
[bt.cpp/s2/two_trips] starts=A,A,B,C,A,B,C,D      acquire=1 release=1
```

The `acquire=release=1` invariant is structural and must hold in
every cell. The exact shape of the `starts` prefix before the
final four-waypoint tail depends on tick cadence and the
precise moment the safety trip fires (py\_trees drives trips
from Python with `asyncio.sleep`; the BT.CPP binary uses a
scripted schedule). What must match across both libraries:

- `happy` and `failure` starts-lists are identical in both.
- `interrupt` and `two_trips` end with a clean `[A,B,C,D]` tail
  and have strictly more than four entries (restart-from-top).
- `failure` never reaches C or D.

If `acquire != 1` or `release != 1` in any cell, the paper's
observable-equivalence claim for that cell is not supported.
Investigate which side failed: for py\_trees the likely culprits
are the `BracketComposite` state machine or the
`MonitorComposite._recovering` latch; for BT.CPP the analogous
`BracketNode::halted()` or `MonitorNode::onHalted()` paths.

## Synthesis-cost claim

The paper quotes approximate line counts for the custom
composites (py\_trees $\sim 180$, BT.CPP $\sim 130$,
framework $\sim 40$). These are not test-reported numbers;
they are direct reads of:

- `src/autonomy_programming/comparisons/py_trees_impl/scenario_2.py`
  (plus the local `BracketComposite` and `MonitorComposite`
  classes it defines)
- `src/autonomy_programming/comparisons/bt_cpp_impl/scenario_2.cpp` (plus
  the `BracketNode` and `MonitorNode` control-node subclasses)
- `src/autonomy_programming/scenarios/scenario_2.py` (framework version,
  straight composition of `bracket`, `monitor`, `sequence`)

Use `wc -l` on those files to refresh the quoted numbers if the
implementations change.
