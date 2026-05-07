# Recreating Table~2 (Scenario 3)

Short guide for regenerating Table~2 of `main.tex` (caption:
*Scenario~3: structural counts and projected Henry--Kafura sums
for the inspect-and-grasp pipeline*, label `tab:scenario3`) and
the four observational conformance checks that sit under it.
The claim under test: the framework's `bind`-threaded pipeline
realises input-output (data) coupling, so its projection onto
the common-coupling subgraph is empty; both py\_trees and BT.CPP
realise common-environment coupling via string-keyed
blackboards and report identical $(M_1, M_2, M_3, M_4)$ on that
subgraph.

## What Table~2 measures

Four quantities under the common-coupling projection of
Definition~`def:cc-projection`:

| Symbol | Meaning |
|---|---|
| $M_1 = |K|$ | distinct shared cells |
| $M_2 = \max_k|\mathrm{consumers}(k)|$ | max consumers of any single cell |
| $M_3 = \sum_k(|R(k)|+|W(k)|)$ | total flow-account size |
| $M_4 = \mathrm{HK}_{\mathrm{cc}}$ | projected Henry-Kafura sum |

The table prints one row per implementation:

```
              M1  M2  M3  M4
framework      0   0   0   0
py_trees       3   4   9   2
BT.CPP         3   4   9   2
```

The qualitative point is that the framework's common-coupling
subgraph is *empty* (there are no shared mutable cells because
every inter-leaf value flows through a closure-captured
`bind` continuation), while both BT libraries route three
values (`objects`, `target`, `grasp_result`) through shared
keys and the `target` key is read by four downstream leaves —
the pinch-point the paper's Scenario 3 prose calls out.

## Test-to-cell mapping

### IFC measurements (Table~2 numbers)

One test file, four assertions:

| Claim | Test |
|---|---|
| py\_trees hand-encoded flow account matches live blackboard introspection | `test_ifc_scenario_3.py::test_py_trees_flow_account_matches_introspection` |
| Framework row = $(0,0,0,0)$ | `test_ifc_scenario_3.py::test_framework_common_coupling_subgraph_is_empty` |
| py\_trees and BT.CPP rows agree on $|K|$, fan-in, fan-out, $M_4$ | `test_ifc_scenario_3.py::test_py_trees_and_bt_cpp_agree_on_flow_topology` |
| `target` key has fan-out 4 in both libraries (the pinch-point) | `test_ifc_scenario_3.py::test_target_key_is_fan_out_four_pinch_point` |
| Prints the full three-row comparison table | `test_ifc_scenario_3.py::test_prints_comparison_table` |

The py\_trees row is *verified* rather than hand-entered: the
first test above reads the `read`/`write` key sets off every
live blackboard client attached to the py\_trees Scenario 3
tree and checks them against the hand-encoded account in
`autonomy_programming.comparisons.ifc`. A py\_trees implementation
edit that forgets to update the account fails this test.

The BT.CPP row is hand-encoded from
`src/autonomy_programming/comparisons/bt_cpp_impl/scenario_3.cpp` by
inspection of each node's `providedPorts` block. There are six
leaves and each declares its ports explicitly, so the encoding
is straightforward to re-verify visually.

### Observational conformance (prose claim: "All three implementations pass the same four observational tests")

Four tests per library, one per observation:

| Observation | py\_trees test | BT.CPP test |
|---|---|---|
| `happy` | `test_py_trees_scenario_3.py::test_py_trees_s3_happy_path` | `test_bt_cpp_scenario_3.py::test_bt_cpp_s3_happy` |
| `select_nearest` | `test_py_trees_scenario_3.py::test_py_trees_s3_selects_nearest_graspable` | `test_bt_cpp_scenario_3.py::test_bt_cpp_s3_select_nearest_graspable` |
| `empty` | `test_py_trees_scenario_3.py::test_py_trees_s3_empty_perception_fails` | `test_bt_cpp_scenario_3.py::test_bt_cpp_s3_empty_perception_fails` |
| `all_ungraspable` | `test_py_trees_scenario_3.py::test_py_trees_s3_all_ungraspable_fails` | `test_bt_cpp_scenario_3.py::test_bt_cpp_s3_all_ungraspable_fails` |

Framework-side conformance lives at
`tests/scenarios/test_scenario_3.py`.

## How to run

From `python/`, with the project's `.venv` active:

```
# Table 2 numbers
python -m pytest tests/comparisons/test_ifc_scenario_3.py -v -s

# Conformance (the "all three implementations pass the four tests" claim)
python -m pytest tests/comparisons/test_py_trees_scenario_3.py -v -s
python -m pytest tests/comparisons/test_bt_cpp_scenario_3.py  -v -s
```

The IFC suite completes in under a second and requires no
external build. The `-s` flag is useful on the last IFC test
(`test_prints_comparison_table`) because it emits the full
three-row table in the exact layout used to populate Table~2.

## BT.CPP binary

`test_bt_cpp_scenario_3.py` shells out to
`src/autonomy_programming/comparisons/bt_cpp_impl/build/scenario_3`. The
test `pytest.skip`s cleanly when it is missing. Build it
alongside Scenarios 1 and 2:

```
source /opt/ros/jazzy/setup.bash
cmake -S src/autonomy_programming/comparisons/bt_cpp_impl \
      -B src/autonomy_programming/comparisons/bt_cpp_impl/build
cmake --build src/autonomy_programming/comparisons/bt_cpp_impl/build
```

The `test_ifc_scenario_3.py` tests do *not* require the binary.
The BT.CPP row of Table~2 is computed from the hand-encoded
flow account and does not execute native code. The binary is
needed only for the conformance tests in
`test_bt_cpp_scenario_3.py`.

## Expected measurements

The last test prints the paste-ready table under `pytest -s`:

```
impl          #keys  max_fanout   reads+wr   HK (proj)
------------------------------------------------------
framework         0           0          0           0
py_trees          3           4          9           2
bt_cpp            3           4          9           2
```

The three shared keys in both libraries are `objects`, `target`,
and `grasp_result`. `target` is the sole fan-out-4 cell,
consumed by `navigate_to_pose`, `grasp_target`, `place_at`, and
`report`; it dominates $M_4$. The two non-zero
per-node Henry-Kafura entries are
`select_nearest_graspable` (fan\_in=1, fan\_out=1) and
`grasp_target` (fan\_in=1, fan\_out=1).

Directional invariants that must hold (checked directly by the
tests above):

- framework row is all zeros;
- py\_trees row equals BT.CPP row component-wise;
- `target` fan-out is 4 and is the max;
- py\_trees hand-encoded account matches live introspection.

If any directional invariant fails, the paper's Scenario 3
numbers must be updated alongside the implementation change
that caused the drift. A mismatch between the hand-encoded
account and live introspection is the most likely failure mode
and usually signals that a leaf was renamed or its
blackboard-key access pattern changed; the fix is to update
`autonomy_programming.comparisons.ifc.py_trees_scenario_3`.

If the framework row becomes non-zero, that is a paper-relevant
finding: it would mean a leaf has started reading or writing a
shared cell through some channel other than the closure-captured
value flow, and the "framework uses data coupling only" claim
would need to be revised.

## Methodological note

`HK (proj)` is canonical Henry-Kafura~\cite{henrykafura1981}
applied to the **common-coupling subgraph** of the inter-leaf
flow, not to the full fine-grained graph. The paper does not
claim the framework's full-granularity canonical HK is zero;
only that its projection onto common coupling is. See
`src/autonomy_programming/comparisons/ifc.py` (module docstring) for
the projection methodology and the Yourdon-Constantine
literature backing the coupling ranking.
