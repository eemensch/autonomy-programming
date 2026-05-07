# autonomy-programming

A principled framework for autonomy programming, the companion code
for *Beyond Behavior Trees: A Principled Framework for Autonomy
Programming* (Biggar & Shames).

The framework provides a small set of composition combinators for
building asynchronous agent behaviors with structural guarantees:
no progress problem, no chattering, typed data flow, disciplined
cleanup, and unambiguous concurrent composition. The combinators
are formally specified by per-combinator labelled transition systems,
and the framework's structural properties are mechanised in Lean~4
without axiom dependencies.

## Repository layout

| Directory | Contents |
|---|---|
| `python/` | Python reference implementation, ROS~2 integration, scenario suite, paired comparisons against py\_trees and BehaviorTree.CPP. |
| `lean/` | Lean~4 development of the framework's structural guarantees: per-combinator LTS specifications, bisimulations, equivalence theory (HML, mu-calculus), and term-level liveness theorems. |
| `gazebo_demo/` | Three Gazebo Harmonic physics demos (drone inspection, arm pick-and-place, multi-drone swarm SAR) with FakeWorld deterministic counterparts. |

## Quick start

### Python

```bash
cd python
python -m venv .venv
source .venv/bin/activate
pip install -e ".[test]"
pytest -m "not ros2 and not gazebo"
```

### Lean

```bash
cd lean
lake build
```

A successful build is silent. The framework's structural guarantees
are mechanised and axiom-free, verifiable via `#print axioms` on each
named theorem in `lean/AutonomyProgramming/Theorems/`.

### Gazebo demos

Requires ROS~2 Jazzy with `ros_gz_bridge` / `ros_gz_sim` and Gazebo
Harmonic. See `gazebo_demo/README.md`.

## Citation

If you use this software, please cite the accompanying paper. See
`CITATION.cff` for citation metadata.

## License

Apache License 2.0; see `LICENSE`.
