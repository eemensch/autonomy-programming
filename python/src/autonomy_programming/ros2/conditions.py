"""Wrap a ROS2 subscription as a condition Behavior.

Three entry points:

    latest_value(sub)               : Behavior[T] returning the last message
    latest_value_or_fail(sub)       : Behavior[T], BehaviorFailed if no msg
    predicate(sub, f)               : Behavior[bool] applying f to the last msg

`latest_value` blocks until at least one message has arrived; after
that, subsequent runs return immediately with the current latest.

Design choices — see RECONCILIATION.md (R18):

* Snapshot semantics. The behaviour reads whatever message is in the
  subscription's latest-slot at the moment `.run()` is called. It does
  not wait for a *new* message — only for the first one if none has
  arrived yet. This matches how BT condition nodes are typically used
  (poll the current sensor value) and keeps the Behavior type simple.
* `latest_value` waits on an internal poll loop (not a callback
  signal) to stay consistent with the rest of the framework's polling
  approach. `poll_interval` is exposed; default matches
  `reactive.DEFAULT_POLL_INTERVAL`.
"""

from __future__ import annotations

import asyncio
from typing import Callable, TypeVar

from autonomy_programming.core import Behavior, BehaviorFailed
from autonomy_programming.ros2.protocol import SubscriptionProtocol

T = TypeVar("T")


class NoMessageReceived(BehaviorFailed):
    """No message has ever been received on this subscription."""


DEFAULT_CONDITION_POLL = 0.02  # 50 Hz


def latest_value(
    sub: SubscriptionProtocol[T],
    *,
    wait_timeout: float | None = None,
    poll_interval: float = DEFAULT_CONDITION_POLL,
    name: str = "",
) -> Behavior[T]:
    """Return the latest message, waiting for the first if needed.

    Parameters
    ----------
    sub:
        A subscription protocol object.
    wait_timeout:
        Max seconds to wait for the first message. If the timeout
        elapses without a message, raises `NoMessageReceived`. Pass
        None to wait indefinitely.
    poll_interval:
        How often to re-check the subscription's latest slot.
    name:
        Optional behaviour name.
    """

    async def _factory() -> T:
        if sub.has_received:
            return sub.latest  # type: ignore[return-value]

        # Poll until something arrives or we time out.
        elapsed = 0.0
        while True:
            if sub.has_received:
                return sub.latest  # type: ignore[return-value]
            if wait_timeout is not None and elapsed >= wait_timeout:
                raise NoMessageReceived(
                    f"no message received after {wait_timeout}s"
                )
            await asyncio.sleep(poll_interval)
            elapsed += poll_interval

    return Behavior(_factory, name=name or "latest_value")


def predicate(
    sub: SubscriptionProtocol[T],
    test: Callable[[T], bool],
    *,
    default_if_no_message: bool = False,
    name: str = "",
) -> Behavior[bool]:
    """Apply a pure predicate to the latest message.

    If no message has arrived, returns `default_if_no_message` rather
    than blocking. Rationale: condition behaviours are typically used
    inside `monitor` or `rSelect`, which poll them on a tight loop.
    Blocking there would defeat the reactive primitive. If you want
    blocking semantics, use `latest_value` and `bind` into the test.

    The predicate must be a plain Python function, not a Behavior. If
    you need an effectful test, compose `latest_value` with `bind`.

    Example
    -------
        battery_low = predicate(battery_sub, lambda msg: msg.percentage < 20.0)
    """

    async def _factory() -> bool:
        if not sub.has_received:
            return default_if_no_message
        return test(sub.latest)  # type: ignore[arg-type]

    return Behavior(_factory, name=name or "predicate")
