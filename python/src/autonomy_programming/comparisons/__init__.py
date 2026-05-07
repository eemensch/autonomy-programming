"""Comparative implementations of the scenarios in other BT libraries.

These subpackages exist to support Phase 4.3 of the project: a
side-by-side comparison of this framework against established BT
libraries (py_trees, BT.CPP) on the same FakeWorld scenarios. The
point of the comparison is not to make the other libraries look
bad; it is to measure, honestly, which structural properties each
library enforces by construction, which it leaves to programmer
discipline, and where the gap is.

Each subpackage is written to be idiomatic for its host library.
Strawmen are explicitly out of scope: we target the "experienced
user who has hit these problems before" level of defensiveness,
because that is the baseline the paper's claims must hold against.

These are research artifacts. They are *not* dependencies of the
main library and are not imported by any production code path.
Users installing `autonomy_programming` for autonomy programming do not
need them; only people reproducing the paper's comparison results
do.
"""
