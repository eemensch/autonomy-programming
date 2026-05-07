"""Validation scenarios for the framework.

Each scenario is a (world, composition, test) triple:

* `world`  — a FakeWorld that instantiates a FakeNode and registers
  action handlers modelling some slice of robot behaviour.
* `composition` — the behaviour-language expression that solves the
  scenario, written against the NodeProtocol (so it is identical to
  what you would run against a real rclpy node).
* `test` — a property test that verifies the scenario exhibits the
  framework guarantee it is meant to demonstrate.

Scenario 1: door navigation with battery monitoring.
See `scenario_1.py`.
"""
