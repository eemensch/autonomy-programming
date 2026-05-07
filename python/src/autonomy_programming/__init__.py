"""autonomy_programming: A principled framework for autonomy programming.

Reference implementation in Python of the framework presented in
"Beyond Behavior Trees: A Principled Framework for Autonomy Programming"
(Biggar & Shames).

The framework provides a small set of composition rules for building
asynchronous agent behaviors that resolve the progress problem,
chattering, blackboard abuse, and bool/failure conflation that arise
in standard Behavior Tree implementations.

Public API surface:

    The eight primitive combinators (Definition 5.2 of the paper,
    Remark 5.4 minimality):

      * ``bind``            (core; monadic sequencing)
      * ``fallback``        (core; first-success alternation)
      * ``quorum``          (concurrency; M-of-N)
      * ``rSelect``         (reactive; reactive selection)
      * ``monitor_iterate`` (reactive; reactive monitoring with checkpoint)
      * ``timeout``         (extensions; bounded execution)
      * ``bracket``         (extensions; resource lifecycle)
      * ``on_cancel``       (extensions; cancellation handler)

    Three named defined combinators (Remark 5.4; each a special case
    of one of the primitives, formalised by the bisimulation
    Theorem 8.7 in the paper):

      * ``parallel``  = ``quorum(1, 1, [b1, b2])``
      * ``both``      = ``quorum(2, 1, [b1, b2])``
      * ``monitor``   = ``monitor_iterate`` at unit checkpoint
                          composed with ``mapResult task inl``

    Utility constructors and types:

      * Primitive-action helpers: ``pure``, ``fail``, ``action``
      * Sequencing sugar: ``sequence`` (a chain of ``bind``s)
      * Exception types: ``BehaviorFailed``, ``Completed``, ``TimedOut``
      * Step-loop tags: ``Continue``, ``Done``
      * Combinator wrappers: ``void``, ``label``
      * Sensor helper: ``hysteresis`` (signal-conditioning, treated as
        a sensor layer below the framework)

The Lean development under ``lean/`` mechanises the structural
guarantees of the eight primitives; the three named defined
combinators are tied to their primitive special cases by the three
bisimulation lemmas in ``lean/AutonomyProgramming/Bisims/``.
"""

# ===== The eight primitive combinators =====
from autonomy_programming.core import bind, fallback
from autonomy_programming.concurrency import quorum
from autonomy_programming.reactive import rSelect, monitor_iterate
from autonomy_programming.extensions import timeout, bracket, on_cancel

# ===== Three named defined combinators =====
# parallel = quorum(1, 1, [b1, b2])
# both     = quorum(2, 1, [b1, b2])
# monitor  = monitor_iterate at unit checkpoint
from autonomy_programming.concurrency import parallel, both
from autonomy_programming.reactive import monitor

# ===== Core types and utility constructors =====
from autonomy_programming.core import (
    Behavior,
    BehaviorFailed,
    Continue,
    Done,
    sequence,
    pure,
    fail,
    action,
)
from autonomy_programming.extensions import (
    Completed,
    TimedOut,
    void,
    label,
)
from autonomy_programming.signals import hysteresis

__all__ = [
    # Eight primitives
    "bind",
    "fallback",
    "quorum",
    "rSelect",
    "monitor_iterate",
    "timeout",
    "bracket",
    "on_cancel",
    # Three named defined combinators
    "parallel",
    "both",
    "monitor",
    # Core types
    "Behavior",
    "BehaviorFailed",
    "Completed",
    "Continue",
    "Done",
    "TimedOut",
    # Action constructors and sequencing sugar
    "pure",
    "fail",
    "action",
    "sequence",
    # Combinator wrappers
    "void",
    "label",
    # Sensor helper
    "hysteresis",
]
