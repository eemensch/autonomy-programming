# Recreating Table~1 (Scenario 1)

Short guide for regenerating the paired counters in Table~1 of
`main.tex` (caption: *Scenario 1: paired counters for progress and
chattering-freedom*, label `tab:scenario1`). The claim under test:
a single-parameter flip between two equally-idiomatic BT
compositions changes whether the resulting program satisfies
progress and chattering-freedom. Our framework delivers both
properties by construction; py\_trees and BT.CPP deliver them only
under a specific compositional choice.

## What the table measures

Two properties $\times$ two forms $\times$ two libraries = 8 cells:

| Property | Form | Parameter (py\_trees) | Parameter (BT.CPP) |
|---|---|---|---|
| progress | disciplined | `Selector(memory=True)` | `<Fallback>` |
| progress | adjacent | `Selector(memory=False)` | `<ReactiveFallback>` |
| chattering | disciplined | `Sequence(memory=True)` | `<Sequence>` |
| chattering | adjacent | `Sequence(memory=False)` | `<ReactiveSequence>` |

Counter for *progress*: `door_A_attempts` with door\_A closed and
door\_B open. Counter for *chattering*: `dock_invocation_count`
under a battery that flaps $\pm 10\%$ across the threshold at
$100$~Hz. Ticks run at $20$~Hz in both libraries. Framework-side
guarantees are 1 in every case; BT-side counts differ per cell.

## Test-to-cell mapping

| Table cell | Test |
|---|---|
| py\_trees progress disciplined | `test_py_trees_scenario_1.py::test_py_trees_memory_selector_progress` |
| py\_trees progress adjacent | `test_py_trees_scenario_1.py::test_py_trees_naive_selector_progress` |
| py\_trees chattering disciplined | `test_py_trees_scenario_1.py::test_py_trees_battery_oscillation_chattering` |
| py\_trees chattering adjacent | `test_py_trees_scenario_1.py::test_py_trees_battery_oscillation_chattering_adjacent_form` |
| BT.CPP progress disciplined | `test_bt_cpp_scenario_1.py::test_bt_cpp_progress_disciplined` |
| BT.CPP progress adjacent | `test_bt_cpp_scenario_1.py::test_bt_cpp_progress_naive` |
| BT.CPP chattering disciplined | `test_bt_cpp_scenario_1.py::test_bt_cpp_chattering_disciplined` |
| BT.CPP chattering adjacent | `test_bt_cpp_scenario_1.py::test_bt_cpp_chattering_adjacent` |

Each test asserts the *direction* of the paper's claim
(disciplined $= 1$, adjacent $> 1$) and prints the integer
counter to stdout via `-s`. The directional assertions are the
paper-relevant content; the exact integers depend on per-tick
overhead in each runtime.

## How to run

From `python/`, with the project's `.venv` active:

```
# py_trees side (pure Python, always runs)
python -m pytest tests/comparisons/test_py_trees_scenario_1.py -v -s

# BT.CPP side (requires a prebuilt native binary; see below)
python -m pytest tests/comparisons/test_bt_cpp_scenario_1.py -v -s
```

Parse the eight printed lines to fill the table. The relevant
fields are `door_A_attempts` for the progress rows and
`dock_invocation_count` for the chattering rows.

## BT.CPP binary

`test_bt_cpp_scenario_1.py` shells out to a native binary at
`src/autonomy_programming/comparisons/bt_cpp_impl/build/scenario_1`. The
test `pytest.skip`s cleanly when it is missing. To build it:

```
source /opt/ros/jazzy/setup.bash
cmake -S src/autonomy_programming/comparisons/bt_cpp_impl \
      -B src/autonomy_programming/comparisons/bt_cpp_impl/build
cmake --build src/autonomy_programming/comparisons/bt_cpp_impl/build
```

The test harness exports `LD_LIBRARY_PATH=/opt/ros/jazzy/lib`
automatically, so sourcing the ROS2 environment is needed only
at build time, not at test time.

## Expected magnitudes

The direction is stable; the integer is not. On the original run
recorded in Table~1 the eight cells were
$(1, 14, 1, 39)$ for py\_trees and $(1, 21, 1, 25)$ for BT.CPP.
Re-runs on different machines, different BT.CPP versions, or
different compiler optimisation levels will shift the *adjacent*
magnitudes because those counts accumulate across the 2-second
(progress) or 8-second (chattering) measurement window and are
dominated by per-tick overhead. The three fixed values in each
column (both disciplined counts, and the "adjacent > 1"
constraint) are structural and should reproduce exactly.

If an adjacent measurement comes back equal to the disciplined
one, the paper's claim for that cell is *not* supported by the
current build — investigate the runtime's semantics before
revising the table. If the direction holds but the magnitude has
shifted, the paper's quantitative numbers should be updated
alongside a note in the caption about the build used.

## Cross-validation

`test_bt_cpp_scenario_1.py::test_bt_cpp_matches_py_trees_direction`
re-runs all four BT.CPP configurations in one test and asserts
the full directional pattern (disciplined=1 for both counters,
adjacent>disciplined in both counters, disciplined progress runs
touch zero dock invocations, disciplined chattering runs touch
at most one door attempt). A failure here is a stronger signal
than any single-cell regression because it implies two
libraries' semantics have drifted apart.
