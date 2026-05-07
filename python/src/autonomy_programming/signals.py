"""Signal-conditioning helpers that sit below the framework.

The framework's reactive combinators (`monitor`, `monitor_iterate`,
`rSelect`) consume `Behavior[bool]` triggers and guarantee
control-flow chattering-freedom given any such trigger. They make no
promise about what happens when the *underlying* scalar signal is
noisy: a boolean derived from a naive threshold on a noisy sensor
will legitimately oscillate, and every oscillation is a well-formed
monitor invocation.

Producing a clean boolean from a noisy scalar is a separate,
sensor-layer concern. This module provides standard techniques for
that layer. Unlike framework combinators, these helpers are stateful
across invocations --- that is their job --- and are therefore not
part of the Lean development, which models only the memoryless
structural fragment.
"""

from __future__ import annotations

from autonomy_programming.core import Behavior


def hysteresis(
    lo: float, hi: float, sensor: Behavior[float]
) -> Behavior[bool]:
    """Schmitt trigger for debouncing a noisy float sensor.

    Returns a Behavior[bool] that, each time it is run, reads the
    underlying sensor and updates an internal state. The output:

      * Becomes True when the sensor value rises above `hi`.
      * Becomes False when the sensor value drops below `lo`.
      * Stays at its previous value otherwise (the dead band [lo, hi]).

    The dead band absorbs sensor noise that would otherwise cause
    chattering at the threshold. State is local to each call of
    `hysteresis`: two separate calls produce two independent debounced
    behaviors.

    Requires `lo <= hi`.
    """
    if lo > hi:
        raise ValueError(f"hysteresis: lo ({lo}) must be <= hi ({hi})")

    state = {"on": False}

    async def _factory() -> bool:
        value = await sensor.run()
        if state["on"]:
            if value < lo:
                state["on"] = False
        else:
            if value > hi:
                state["on"] = True
        return state["on"]

    return Behavior(_factory, name=f"hysteresis({lo},{hi},{sensor.name})")
