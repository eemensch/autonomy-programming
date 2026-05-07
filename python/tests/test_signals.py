"""Tests for signal-conditioning helpers in autonomy_programming.signals.

These exercise the Schmitt trigger (hysteresis) debouncer that sits
*below* the framework. Unlike the framework combinators, signals are
stateful across invocations by design --- the test checks that the
dead-band absorbs mid-band noise and that edges fire at the configured
thresholds.
"""

from __future__ import annotations

import pytest

from autonomy_programming.core import Behavior
from autonomy_programming.signals import hysteresis


def _scalar(values):
    """Return a Behavior[float] that yields successive values from a list."""
    it = iter(values)

    async def _factory() -> float:
        return next(it)

    return Behavior(_factory, name="scalar")


async def test_hysteresis_rising_edge_at_hi():
    sensor = _scalar([5.0, 15.0, 25.0])
    trigger = hysteresis(10.0, 20.0, sensor)

    assert await trigger.run() is False   # below hi, stays low
    assert await trigger.run() is False   # in dead band, stays low
    assert await trigger.run() is True    # above hi, rises


async def test_hysteresis_falling_edge_at_lo():
    sensor = _scalar([25.0, 15.0, 5.0])
    trigger = hysteresis(10.0, 20.0, sensor)

    assert await trigger.run() is True    # above hi, rises
    assert await trigger.run() is True    # in dead band, stays high
    assert await trigger.run() is False   # below lo, falls


async def test_hysteresis_dead_band_absorbs_noise():
    # Oscillation in the dead band [10, 20] must not toggle the output.
    sensor = _scalar([25.0, 12.0, 18.0, 11.0, 19.0])
    trigger = hysteresis(10.0, 20.0, sensor)

    assert await trigger.run() is True    # above hi, rises
    assert await trigger.run() is True    # dead band
    assert await trigger.run() is True    # dead band
    assert await trigger.run() is True    # dead band
    assert await trigger.run() is True    # dead band


async def test_hysteresis_independent_state_per_call():
    # Two separate hysteresis calls produce two independent debounced
    # behaviours with disjoint state.
    sensor_a = _scalar([25.0, 5.0])
    sensor_b = _scalar([5.0, 25.0])

    trigger_a = hysteresis(10.0, 20.0, sensor_a)
    trigger_b = hysteresis(10.0, 20.0, sensor_b)

    assert await trigger_a.run() is True
    assert await trigger_b.run() is False
    assert await trigger_a.run() is False
    assert await trigger_b.run() is True


def test_hysteresis_rejects_lo_above_hi():
    sensor = _scalar([0.0])
    with pytest.raises(ValueError):
        hysteresis(20.0, 10.0, sensor)
