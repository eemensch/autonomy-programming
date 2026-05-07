"""Translations of behavior trees from open-source games and game engines.

Each module ports one external BT into the framework form and is paired with a
deterministic fake world plus a property-test file (under
``tests/games/``) that asserts the same structural properties the framework
guarantees on the existing scenarios: chattering-freedom, progress (no
re-entry of completed work), bracket totality (where applicable), and clean
cancellation.

Current ports
-------------

* :mod:`scenario_bevy_chase` -- the ``examples/chase.rs`` brain from
  ``RJ/bevy_behave`` (Rust ECS BT plugin, MIT/Apache-2.0).

Planned ports
-------------

* gdx-ai dog/squirrel BT (Java/libGDX, Apache 2.0).
* LimboAI showcase enemies (Godot 4, MIT).
* Beehave demo enemies (Godot 4, MIT).
* FyWorld villager BT (Unity, GPL-3.0).
"""
