"""Information flow accounts and Henry-Kafura projection helper.

This module encodes the inter-leaf information flow accounts
for each Scenario 3 implementation (framework, py_trees,
BT.CPP) and computes the Henry-Kafura IFC number on the
*common-coupling subgraph* of each implementation, plus a few
simpler structural counts.

Methodology
-----------

The Henry-Kafura formula at the procedure level is
(Henry & Kafura 1981, p.513)::

    C_HK(p) = length(p) * (fan_in(p) * fan_out(p)) ** 2

where Henry & Kafura's Definitions 5 and 6 (p.513) give
fan_in and fan_out as **two-component sums**::

    fan_in(p)  = (# local flows into p)
               + (# data structures from which p reads)
    fan_out(p) = (# local flows out of p)
               + (# data structures p updates)

A *local flow* (Definitions 1-4, p.512) is an ordered
procedure-to-procedure pair realised through one of three
parameter-passing mechanisms: p calls q, q calls p with a
return value p uses, or a third party calls both and passes
q's output to p. Both summands count distinct objects
(distinct procedures for the local-flow component, distinct
data structures for the second), not access events.

We do **not** redefine fan_in or fan_out. We apply HK to a
sub-edge restriction of the full information-flow graph
realised by zeroing out the *local-flow* summand and keeping
the *data-structure* summand. This is the precise operation
defined below.

Granularity choice
~~~~~~~~~~~~~~~~~~

We treat each *behavior tree leaf* as a procedure for HK
purposes. At this granularity, no leaf in any of the three
implementations directly calls another leaf — the Sequence
composite calls each child in turn. There is therefore no
*direct* parameter flow between leaves in any implementation.
Inter-leaf information flow happens only through one of two
channels:

  (a) **Shared mutable cells** keyed by a string identifier
      (py_trees blackboard keys, BT.CPP typed port remap
      strings). One leaf writes the cell; another, called later
      by the Sequence parent, reads it. This is *common-
      environment coupling* in the sense of Yourdon &
      Constantine 1978, §6.2 (also called "common coupling" in
      later structured-design literature, e.g. Stevens, Myers
      & Constantine 1974).

  (b) **Closure-captured continuations**. The framework's
      ``bind`` combinator constructs the next leaf's invocation
      inside a lambda whose parameter is the previous leaf's
      return value. The leaf does not "call" its successor;
      the bind combinator does. Values flow through closure
      capture into typed function arguments at construction
      time. This is *input-output (data) coupling* in the sense
      of Yourdon & Constantine 1978, §6.1.3.

Both channels carry the same logical information. They are
not equivalent under the structured-design literature.
Yourdon & Constantine 1978 §6.2 places common-environment
coupling "in terms of strength, between input-output
coupling and control-coupling" — i.e., strictly stronger
(worse) than the data coupling realised by the framework's
bind. The reason the book gives is that "a small number of
elements shared among a few modules can enormously complicate
the structure of a system... [t]he functioning (or non-
functioning, in the case of bugs!) of any module potentially
affects the functioning of every other module sharing the
common environment in as many distinct ways as there are
elements in that environment" (p.89). The structural
quantification — for a common environment of E elements
shared among M modules the number of pairwise relationships
is R = E × M × (M − 1) — originates in Stevens, Myers &
Constantine 1974 (p.234) and is restated by Yourdon &
Constantine 1978 (p.88). Stevens 1974 p.234 also says
plainly that "a module interfacing with a common environment
... is, on the average, more difficult to use in varying
contexts ... than is a module with communication restricted
to parameters in calling sequences", and quotes Belady &
Lehman to the same effect. The 1978 book is
careful to note (p.89) that "the point is not that common-
environment coupling is bad, or that it should be avoided
at all cost. To the contrary, there are circumstances in
which this may be the method of choice"; we read the BT
blackboard idiom as a case where it is *not* the method of
choice, because the framework's bind combinator demonstrates
a constructive alternative on the same scenario.

Common-coupling projection
~~~~~~~~~~~~~~~~~~~~~~~~~~

We compute HK on the subgraph of the inter-leaf
information-flow graph consisting only of common-coupling
edges. Concretely, the *common-coupling projection* of HK
sets the local-flow summand of Definitions 5 and 6 to zero
and keeps the data-structure summand intact::

    fan_in_cc(p)  := # data structures p reads = |R(p)|
    fan_out_cc(p) := # data structures p writes = |W(p)|

This is a sub-edge restriction of the canonical HK graph,
**not** a redefinition of fan_in or fan_out: the term we
zero out is one of the two summands [Henry & Kafura 1981]
write down explicitly. The data-structure summand carries
through unchanged, including HK's "count distinct data
structures, not access events" convention. A leaf's fan_in
under the projection therefore counts the distinct shared
cells it reads, and its fan_out the distinct shared cells
it writes.

For the framework, the common-coupling subgraph is empty
because no inter-leaf flow uses shared cells, and HK on the
empty subgraph is zero. For py_trees and BT.CPP, the
common-coupling subgraph is the full inter-leaf flow graph.
The gap between the two is exactly the cost the
Yourdon-Constantine hierarchy predicts.

We acknowledge openly that *under canonical HK applied at the
full granularity that includes the bind combinator*, the
framework's bind body would itself have nonzero fan-in and
fan-out from typed function application; the framework's HK
under that finer granularity is not zero. The common-coupling
projection is what isolates the structural cost the paper
cares about, and we report it as such — not as "the framework's
HK", but as "HK restricted to the common-coupling subgraph".

Length
~~~~~~

We use ``length = 1`` per leaf. The Henry-Kafura length term
was originally LOC of the procedure body; for a cross-library
comparison of BT leaves, LOC is dominated by host-language
boilerplate. Fixing length to 1 makes the number interpretable
as a sum of squared fan-in × fan-out over leaves and lets the
reader multiply back if they want a LOC-weighted variant.

Acknowledged limitation
~~~~~~~~~~~~~~~~~~~~~~~

HK's product fan_in × fan_out is zero for any leaf that is
read-only or write-only. In Scenario 3 this zeros out four of
six leaves on the common-coupling subgraph in both BT
libraries, leaving an HK total of 2, which understates the
pinch-point a reader sees on the ``target`` key. This is a
well-known weakness of HK; Shepperd & Ince 1993 §3.4 (p.48)
state it directly: "the equation for the metric is poorly
formulated in that a single zero term is propagated through
to result in an overall measure of zero. This is possible
even if the module has, say, a large fan-out and comprises
many LOC." The same source (p.49) also notes that canonical
HK, as written, "fail[s] to incorporate" global information
flows into the fan-in / fan-out definitions despite naming
them — i.e., the conflation of parameter-flow and global-
flow channels in raw HK is itself a known anomaly, which
makes the common-coupling-subgraph projection a corrective
move on a primary-source critique rather than an arbitrary
restriction. We do *not*
patch it with an invented variant. Instead we report the
simpler, defensible structural counts alongside HK: number of
distinct shared keys, max fan-out per key, and total reads +
writes. The paper's pinch-point argument is made qualitatively
on max fan-out, with HK as one supporting number, not as the
headline.

Flow accounts are hand-encoded from the source of each
implementation. They are small (6 leaves, 3 keys per scenario)
and transparency matters more than automation. The paired
test module introspects py_trees' blackboard clients to verify
the hand-encoded counts match the actually-registered
READ/WRITE keys.

References
~~~~~~~~~~

* S. M. Henry and D. G. Kafura, "Software Structure Metrics
  Based on Information Flow," IEEE Transactions on Software
  Engineering, vol. SE-7, no. 5, pp. 510-518, September 1981.
  doi: 10.1109/TSE.1981.231113. The fan-in / fan-out
  definitions used here are Definitions 5 and 6 (p.513);
  the local-flow definitions are Definitions 1-4 (p.512);
  the complexity formula is on p.513.
* W. P. Stevens, G. J. Myers, and L. L. Constantine,
  "Structured Design," IBM Systems Journal 13(2), 1974.
  (Reprinted in IBM Systems Journal 38(2&3), 1999,
  pp.231–256.) The R = N × M × (M − 1) formula and the
  parameter-passing endorsement are on p.234.
* E. Yourdon and L. L. Constantine, "Structured Design:
  Fundamentals of a Discipline of Computer Program and
  Systems Design," Second Edition, Yourdon Press, New York,
  1978. (Chapter 6, "Coupling": §6.1.3 input-output / data
  coupling; §6.2 common-environment coupling.)
* M. Shepperd and D. Ince, *Derivation and Validation of
  Software Metrics*, International Series of Monographs on
  Computer Science 9, Clarendon Press / Oxford University
  Press, 1993, ISBN 0-19-853842-1. §3.4 ("Henry and Kafura's
  information flow measure"), pp.41–50. The zero-out quote
  used in the limitation paragraph is on p.48; the
  parameterized-vs-global anomaly is on p.49.
* M. Shepperd and D. Ince, "A Critique of Three Metrics,"
  *Journal of Systems and Software*, 26(3), pp.197–210,
  1994. doi: 10.1016/0164-1212(94)90011-6 §4 ("Henry and
  Kafura's Information Flow Measure"), pp.202–205. Companion
  to the 1993 book; restates the parameterized-vs-global
  anomaly in slightly compressed form on p.204. Does not
  contain the verbatim zero-out quote — that quote is from
  the book only.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, List, Tuple


@dataclass(frozen=True)
class NodeFlow:
    """Shared-state flow profile of a single leaf node.

    Attributes
    ----------
    name:
        Human-readable leaf name, as it appears in the tree.
    reads:
        Set of shared-state keys the leaf reads.
    writes:
        Set of shared-state keys the leaf writes.
    loc:
        Length term for the Henry-Kafura product. We fix
        ``loc = 1`` everywhere for cross-library comparability;
        see module docstring.
    """

    name: str
    reads: Tuple[str, ...]
    writes: Tuple[str, ...]
    loc: int = 1

    @property
    def fan_in(self) -> int:
        return len(self.reads)

    @property
    def fan_out(self) -> int:
        return len(self.writes)

    @property
    def henry_kafura(self) -> int:
        return self.loc * (self.fan_in * self.fan_out) ** 2


@dataclass(frozen=True)
class FlowAccount:
    """Flow account for one scenario implementation.

    A flow account is the hand-encoded list of per-leaf
    shared-state reads and writes, plus metadata. It is the
    input to ``henry_kafura_total`` and ``fan_out_by_key``.
    """

    impl: str
    scenario: str
    nodes: Tuple[NodeFlow, ...]

    # ------------------------------------------------------------------
    # Derived numbers
    # ------------------------------------------------------------------

    def keys(self) -> List[str]:
        keys = set()
        for node in self.nodes:
            keys.update(node.reads)
            keys.update(node.writes)
        return sorted(keys)

    def fan_in_by_key(self) -> Dict[str, int]:
        """For each key, how many leaves *write* it.

        Following Henry-Kafura terminology, fan-in of a data
        channel is the number of sources (producers).
        """
        counts: Dict[str, int] = {k: 0 for k in self.keys()}
        for node in self.nodes:
            for k in node.writes:
                counts[k] += 1
        return counts

    def fan_out_by_key(self) -> Dict[str, int]:
        """For each key, how many leaves *read* it.

        Fan-out of a data channel is the number of sinks
        (consumers). This is the number the pinch-point argument
        in the paper is built on: a key with fan-out 4 is a
        four-way action-at-a-distance channel.
        """
        counts: Dict[str, int] = {k: 0 for k in self.keys()}
        for node in self.nodes:
            for k in node.reads:
                counts[k] += 1
        return counts

    def max_fan_out(self) -> int:
        fan_outs = self.fan_out_by_key()
        return max(fan_outs.values(), default=0)

    def total_reads_and_writes(self) -> int:
        """Total shared-cell reads + writes across all leaves.

        A simpler structural count reported alongside HK to
        compensate for HK's known zero-out behaviour on
        read-only and write-only leaves.
        """
        return sum(node.fan_in + node.fan_out for node in self.nodes)

    def total_henry_kafura(self) -> int:
        """Henry-Kafura sum on the common-coupling subgraph.

        This is canonical Henry-Kafura applied to a sub-edge
        restriction of the inter-leaf information-flow graph;
        see module docstring for the projection methodology.
        """
        return sum(node.henry_kafura for node in self.nodes)


# ---------------------------------------------------------------------------
# Scenario 3 flow accounts
# ---------------------------------------------------------------------------


def framework_scenario_3() -> FlowAccount:
    """Framework implementation: empty common-coupling subgraph.

    Every inter-leaf value in ``scenario_3`` flows through a
    closure-captured lambda parameter on the ``bind``
    combinator. ``detect_objects`` returns a list and the
    enclosing ``bind`` hands it to ``_after_detect(objects)``;
    ``select_nearest_graspable`` returns a ``DetectedObject``
    and ``bind`` hands it to ``_after_target(target)``; and so
    on. The four consumers of ``target`` (NavigateToTargetPose,
    GraspTarget, PlaceAtDestination, ReportOutcome) receive it
    from the enclosing lambda's lexical scope. This is *data
    coupling* in the Yourdon-Constantine sense — no shared
    mutable cell, no string-keyed name space, no action at a
    distance.

    The common-coupling subgraph is therefore empty, every
    leaf has fan_in = fan_out = 0 *under the projection*, and
    the projected Henry-Kafura total is zero. We do not claim
    the framework's full HK is zero — see module docstring for
    the granularity discussion.
    """
    leaves = [
        "detect_objects",
        "select_nearest_graspable",
        "navigate_to_pose",
        "grasp_object",
        "place_at",
        "report",
    ]
    return FlowAccount(
        impl="framework",
        scenario="scenario_3",
        nodes=tuple(
            NodeFlow(name=name, reads=(), writes=()) for name in leaves
        ),
    )


def py_trees_scenario_3() -> FlowAccount:
    """py_trees implementation: three blackboard keys.

    Encoded from ``src/autonomy_programming/comparisons/py_trees_impl/
    scenario_3.py``. The ``target`` key is read by four leaves
    — the qualitative pinch-point we report alongside the HK
    sum. Verified against blackboard-client introspection in
    ``tests/comparisons/test_ifc_scenario_3.py``.
    """
    return FlowAccount(
        impl="py_trees",
        scenario="scenario_3",
        nodes=(
            NodeFlow(
                name="detect_objects",
                reads=(),
                writes=("objects",),
            ),
            NodeFlow(
                name="select_nearest_graspable",
                reads=("objects",),
                writes=("target",),
            ),
            NodeFlow(
                name="navigate_to_pose",
                reads=("target",),
                writes=(),
            ),
            NodeFlow(
                name="grasp_target",
                reads=("target",),
                writes=("grasp_result",),
            ),
            NodeFlow(
                name="place_at",
                reads=("target",),
                writes=(),
            ),
            NodeFlow(
                name="report",
                reads=("target", "grasp_result"),
                writes=(),
            ),
        ),
    )


def bt_cpp_scenario_3() -> FlowAccount:
    """BT.CPP implementation: three typed ports on the blackboard.

    Encoded from ``src/autonomy_programming/comparisons/bt_cpp_impl/
    scenario_3.cpp``. Structurally identical to the py_trees
    account — same three keys, same fan-out 4 on ``target`` —
    because the port remap strings in the XML
    (``target="{target}"`` etc.) are common-coupling edges in
    the Yourdon-Constantine sense: a string-identified shared
    cell, read by multiple consumers at later tick times. The
    BT.CPP type system catches the subset of errors in which a
    producer writes the wrong C++ type into the cell, but the
    coupling category (common, not data) is unchanged.
    """
    return FlowAccount(
        impl="bt_cpp",
        scenario="scenario_3",
        nodes=(
            NodeFlow(
                name="DetectObjects",
                reads=(),
                writes=("objects",),
            ),
            NodeFlow(
                name="SelectNearestGraspable",
                reads=("objects",),
                writes=("target",),
            ),
            NodeFlow(
                name="NavigateToTargetPose",
                reads=("target",),
                writes=(),
            ),
            NodeFlow(
                name="GraspTarget",
                reads=("target",),
                writes=("grasp_result",),
            ),
            NodeFlow(
                name="PlaceAtDestination",
                reads=("target",),
                writes=(),
            ),
            NodeFlow(
                name="ReportOutcome",
                reads=("target", "grasp_result"),
                writes=(),
            ),
        ),
    )


# ---------------------------------------------------------------------------
# Rendering
# ---------------------------------------------------------------------------


def format_account(account: FlowAccount) -> str:
    lines = [
        f"=== {account.impl} / {account.scenario} "
        f"(common-coupling subgraph) ===",
        f"{'node':<28} {'fan_in':>6} {'fan_out':>7} {'HK':>6}",
    ]
    for node in account.nodes:
        lines.append(
            f"{node.name:<28} {node.fan_in:>6} {node.fan_out:>7} "
            f"{node.henry_kafura:>6}"
        )
    lines.append("-" * 54)
    lines.append(
        f"{'HK total (projected)':<28} {'':>6} {'':>7} "
        f"{account.total_henry_kafura():>6}"
    )
    lines.append(
        f"distinct shared keys: {len(account.keys())}  "
        f"max consumers per key: {account.max_fan_out()}  "
        f"total reads+writes: {account.total_reads_and_writes()}"
    )
    return "\n".join(lines)


def format_comparison(accounts: List[FlowAccount]) -> str:
    """Compact comparison table across implementations.

    Reports the four numbers used in PAPER_NOTES N4: number of
    distinct common-coupling keys, max consumers on any one
    key, total reads+writes, and HK on the common-coupling
    subgraph. The first three are simple structural counts;
    the fourth is canonical Henry-Kafura applied to the
    sub-edge restriction described in the module docstring.
    """
    header = (
        f"{'impl':<12} {'#keys':>6} {'max_fanout':>11} "
        f"{'reads+wr':>10} {'HK (proj)':>11}"
    )
    lines = [header, "-" * len(header)]
    for acc in accounts:
        lines.append(
            f"{acc.impl:<12} {len(acc.keys()):>6} "
            f"{acc.max_fan_out():>11} "
            f"{acc.total_reads_and_writes():>10} "
            f"{acc.total_henry_kafura():>11}"
        )
    return "\n".join(lines)


def scenario_3_accounts() -> List[FlowAccount]:
    return [
        framework_scenario_3(),
        py_trees_scenario_3(),
        bt_cpp_scenario_3(),
    ]
