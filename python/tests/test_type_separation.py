"""Bool/failure separation: a Behavior[bool] returning False is not a failure.

In standard BTs, the SUCCESS/FAILURE return value is conflated with the
boolean result of a condition node. The framework structurally separates
these: conditions return Behavior[bool], failures raise BehaviorFailed.
A False result does NOT trigger fallback.
"""

from __future__ import annotations

import pytest

from autonomy_programming import (
    BehaviorFailed,
    action,
    fallback,
    pure,
    rSelect,
)


async def test_false_bool_does_not_trigger_fallback():
    """fallback should not catch a Behavior[bool] returning False."""
    backup_ran = {"v": False}

    async def _backup() -> bool:
        backup_ran["v"] = True
        return True

    result = await fallback(pure(False), action(_backup)).run()
    # Primary returned False successfully; fallback was not invoked.
    assert result is False
    assert backup_ran["v"] is False


async def test_failure_does_trigger_fallback():
    class Boom(BehaviorFailed):
        pass

    async def _fail() -> bool:
        raise Boom()

    result = await fallback(action(_fail), pure(True)).run()
    assert result is True


async def test_rselect_uses_bool_value_not_failure():
    """rSelect's test branch is selected by True/False, not success/failure."""
    left_ran = {"v": False}
    right_ran = {"v": False}

    async def _left() -> str:
        left_ran["v"] = True
        return "L"

    async def _right() -> str:
        right_ran["v"] = True
        return "R"

    # test False -> right branch
    result = await rSelect(
        pure(False), action(_left), action(_right), poll_interval=0.01
    ).run()
    assert result == "R"
    assert left_ran["v"] is False
    assert right_ran["v"] is True


async def test_behavior_failed_must_subclass_to_be_caught():
    """fallback only catches BehaviorFailed, not arbitrary exceptions."""

    async def _bug() -> int:
        raise RuntimeError("not a behavior failure")

    with pytest.raises(RuntimeError):
        await fallback(action(_bug), pure(0)).run()


async def test_typed_data_passing_no_blackboard():
    """Data flows through return values, not shared mutable state."""
    from autonomy_programming import bind

    async def _detect() -> dict:
        return {"x": 1.5, "y": 2.5, "label": "cup"}

    def _grasp(obj: dict):
        async def _go() -> str:
            return f"grasped {obj['label']} at ({obj['x']},{obj['y']})"
        return action(_go)

    result = await bind(action(_detect), _grasp).run()
    assert result == "grasped cup at (1.5,2.5)"
