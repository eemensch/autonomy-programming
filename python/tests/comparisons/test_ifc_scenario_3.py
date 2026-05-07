"""Information-flow measurements for Scenario 3.

This test module does three jobs:

1. **Verifies** the hand-encoded py_trees flow account in
   ``autonomy_programming.comparisons.ifc`` against live introspection
   of the py_trees blackboard clients attached to the Scenario 3
   tree. If anyone edits the py_trees implementation and forgets
   to update the flow account, this test flags it.

2. **Asserts structural expectations** that the paper's N4
   passage leans on:
     * the framework's common-coupling subgraph is empty
     * py_trees and BT.CPP agree on the flow topology under
       the projection (same number of keys, same max fan-out,
       same projected HK total)
     * the ``target`` key has fan-out 4 — the qualitative
       pinch-point N4 reports.

3. **Prints** the formatted comparison table so ``pytest -s``
   produces a paste-ready block for PAPER_NOTES. The print is
   belt-and-braces; the numeric asserts are what guard the
   claim.

We do not introspect BT.CPP — its flow account is encoded from
the scenario_3.cpp source by inspection. The transparency cost
of that is low (six leaves, each with an explicit
``providedPorts`` block) and the alternative (parsing C++ or
running the binary with an instrumentation hook) buys little
because the BT.CPP XML tree is static.

Methodological note: the HK numbers reported here are
canonical Henry-Kafura applied to the **common-coupling
subgraph** of the inter-leaf information-flow graph, not
canonical HK applied to the full graph. See the module
docstring of ``autonomy_programming.comparisons.ifc`` for the
projection methodology and the Yourdon-Constantine
literature backing.
"""

from __future__ import annotations

import py_trees

from autonomy_programming.comparisons.ifc import (
    bt_cpp_scenario_3,
    format_account,
    format_comparison,
    framework_scenario_3,
    py_trees_scenario_3,
    scenario_3_accounts,
)
from autonomy_programming.comparisons.py_trees_impl.scenario_3 import build_tree
from autonomy_programming.ros2.fakes import FakeNode


def _strip_namespace(keys):
    """Drop py_trees' leading '/' namespace from client key sets."""
    return {k.lstrip("/") for k in keys}


def test_py_trees_flow_account_matches_introspection():
    node = FakeNode()
    tree = build_tree(node)

    hand_encoded = {n.name: n for n in py_trees_scenario_3().nodes}
    leaves = list(tree.children)
    assert len(leaves) == len(hand_encoded), (
        "py_trees tree leaf count drifted from hand-encoded account"
    )

    for leaf in leaves:
        assert isinstance(leaf, py_trees.behaviour.Behaviour)
        clients = getattr(leaf, "blackboards", [])
        observed_reads: set = set()
        observed_writes: set = set()
        for client in clients:
            observed_reads |= _strip_namespace(client.read)
            observed_writes |= _strip_namespace(client.write)

        # The hand-encoded account uses short, stable leaf names;
        # the py_trees leaf name for PlaceAtDestination encodes the
        # destination, so compare by prefix for that one and by
        # exact match for all others.
        if leaf.name.startswith("place_at"):
            encoded = hand_encoded["place_at"]
        else:
            assert leaf.name in hand_encoded, (
                f"leaf {leaf.name!r} not in hand-encoded account"
            )
            encoded = hand_encoded[leaf.name]

        assert set(encoded.reads) == observed_reads, (
            f"{leaf.name}: reads {set(encoded.reads)} != "
            f"observed {observed_reads}"
        )
        assert set(encoded.writes) == observed_writes, (
            f"{leaf.name}: writes {set(encoded.writes)} != "
            f"observed {observed_writes}"
        )


def test_framework_common_coupling_subgraph_is_empty():
    """Headline: framework's inter-leaf flow is data coupling
    only, so the common-coupling subgraph has no edges and HK
    on the projection is zero. We do *not* claim the framework's
    full-granularity canonical HK is zero — see the module
    docstring of autonomy_programming.comparisons.ifc.
    """
    account = framework_scenario_3()
    assert account.total_henry_kafura() == 0
    assert len(account.keys()) == 0
    assert account.max_fan_out() == 0
    assert account.total_reads_and_writes() == 0


def test_py_trees_and_bt_cpp_agree_on_flow_topology():
    """Scenario 3 is the same pipeline in both libraries — the
    flow topology must match even though the storage
    mechanism (stringly-typed blackboard vs typed port system)
    differs. If these diverge, either one implementation drifted
    from the scenario or the type-system change actually altered
    the information flow, which would be a surprise and a
    paper-relevant finding.
    """
    py = py_trees_scenario_3()
    cpp = bt_cpp_scenario_3()

    assert py.keys() == cpp.keys()
    assert py.fan_in_by_key() == cpp.fan_in_by_key()
    assert py.fan_out_by_key() == cpp.fan_out_by_key()
    assert py.max_fan_out() == cpp.max_fan_out()
    assert py.total_henry_kafura() == cpp.total_henry_kafura()


def test_target_key_is_fan_out_four_pinch_point():
    """N1 prediction: the ``target`` key is read by four leaves,
    which dominates the Henry-Kafura sum. If this assertion fails
    the paper's pinch-point argument does not hold and N4 needs
    to be re-drafted around whatever topology we actually have.
    """
    for account in (py_trees_scenario_3(), bt_cpp_scenario_3()):
        fan_out = account.fan_out_by_key()
        assert fan_out["target"] == 4, (
            f"{account.impl}: expected target fan-out 4, got {fan_out}"
        )
        assert account.max_fan_out() == 4


def test_prints_comparison_table():
    """Emit the paste-ready table under ``pytest -s``."""
    accounts = scenario_3_accounts()
    print()
    for acc in accounts:
        print(format_account(acc))
        print()
    print(format_comparison(accounts))
