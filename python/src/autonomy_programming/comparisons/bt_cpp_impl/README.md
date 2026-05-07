# BT.CPP comparative implementation of Scenario 1

This directory contains the BT.CPP (v4) idiomatic defensive
implementation of Scenario 1, the counterpart to the py_trees
comparison in `../py_trees_impl/`. It exists to produce
empirically-measured paired counts for the same claims the
py_trees suite checks:

1. **Progress.** Under the paired tree configurations
   `door_selector = Fallback` (disciplined) and
   `door_selector = ReactiveFallback` (naive), how many times
   is `door_A` attempted when `door_A` is closed and `door_B` is
   open? The disciplined form should give exactly one; the naive
   form should re-tick and fail to converge.
2. **Chattering.** Under the paired tree configurations
   `battery_branch = Sequence` (disciplined) and
   `battery_branch = ReactiveSequence` (adjacent idiom), how
   many times is `dock_and_charge` invoked when the reported
   battery flaps around the threshold? The disciplined form
   should give exactly one; the adjacent form should chatter.

## Why a native C++ binary

BT.CPP has no maintained PyPI binding, so unlike `py_trees` we
cannot import it into the Python test harness directly. The
alternatives to building a native binary were surveyed in the
session transcript and rejected:

- **IPC bridge over real ROS2.** Rejected because DDS timing
  variability on the 10 ms noise / 50 ms tick scale would
  swamp the measurements we care about.
- **Full C++ port of `FakeWorld`.** Rejected because the C++
  mock could drift silently from the Python reference, and a
  BT.CPP "finding" would be indistinguishable from a mock bug.

The middle path taken here is a **minimal in-process C++ world**
scoped only to what the scenario-1 tree touches: a true-battery
ramp driven by a `dock_running` flag, deterministic square-wave
noise, and two stateful action stubs (`NavDoor`, `DockAndCharge`).
It is roughly 200 lines. It is cross-validated against the
Python `FakeWorld` by running both ends with `dock` held on
from `t=0` and comparing the published reported-battery timeline
— see `test_bt_cpp_scenario_1.py::test_cpp_world_matches_python_baseline`.

## Files

- `main.cpp` — world, BT.CPP leaves (`BatteryLow`, `NavDoor`,
  `DockAndCharge`), tree builder, driver loop, counter printer.
- `CMakeLists.txt` — finds BehaviorTree.CPP via the CMake config
  shipped with `ros-jazzy-behaviortree-cpp`, links one executable.
- `build.sh` — convenience wrapper: `cmake -S . -B build && cmake --build build`.

## Invocation

The binary takes one argument naming the configuration:

```
./build/scenario_1 progress_disciplined
./build/scenario_1 progress_naive
./build/scenario_1 chattering_disciplined
./build/scenario_1 chattering_adjacent
```

Output is a single line of `key=value` pairs, e.g.:

```
config=chattering_disciplined dock_invocation_count=1 door_A_attempts=0 door_B_attempts=0 ticks=160 status=RUNNING elapsed_ms=8005
```

The pytest integration parses this line.
