# Gazebo demos (Phase 4b)

Three behaviour demos that make the framework's structural guarantees
physically visible. All three demos ship with full Gazebo Harmonic
worlds and matching deterministic FakeWorld layers; the FakeWorld
layers run in CI without Gazebo and exercise the same scenario code
as the physics-backed layers.

## Prerequisites

- ROS 2 Jazzy with `ros_gz_bridge`, `ros_gz_sim` installed
- Gazebo Harmonic (gz-sim8)
- The X3 UAV model from Gazebo Fuel (downloaded automatically on first run)

## Demo A: Drone inspection

A quadrotor flies an inspection route over four waypoints.  The entire
mission is wrapped in `bracket(takeoff, land, mission)`: if anything
fails or the scenario is externally cancelled, the drone returns to its
launch position and lands.

**Properties demonstrated:**
- `bracket`: guaranteed landing on any exit path
- `monitorIterate`: geofence recovery with checkpoint preservation
- `timeout`: bounded inspection duration
- One-sidedness: no fly_to goals during recovery

### Run

```bash
# Interactive (with GUI)
bash gazebo_demo/run_demo.sh drone

# Headless (server only, for automated tests)
bash gazebo_demo/run_demo.sh drone --headless
```

Then in a separate terminal:

```bash
cd python
source /opt/ros/jazzy/setup.bash
source .venv/bin/activate
python -c "
import asyncio
from autonomy_programming.ros2.gazebo_drone_node import GazeboDroneNode
from autonomy_programming.scenarios.scenario_drone import scenario_drone

async def main():
    node = GazeboDroneNode()
    await node.start()
    behavior = scenario_drone(node, ['W1', 'W2', 'W3', 'W4'],
                              inspect_duration=2.0, inspect_timeout=10.0)
    try:
        await behavior.run()
    finally:
        await node.stop()
    snap = node.snapshot()
    print(f'takeoff={snap.takeoff_count} land={snap.land_count}')
    print(f'waypoints visited: {snap.fly_to_starts}')

asyncio.run(main())
"
```

## Demo B: Arm pick-and-place

A 3-DOF planar arm detects an object, plans a grasp, approaches,
grasps, transports, and places.  The transport phase is wrapped in
`bracket(close_gripper, open_gripper, transport)`: if anything fails
or the scenario is cancelled while the gripper is closed, the gripper
opens.

**Properties demonstrated:**
- `bracket`: guaranteed gripper release on any exit path
- `bind`: typed data flow from perception to grasp (no blackboard)
- `timeout`: bounded grasp approach
- Sequence progress: each step executes exactly once

### Run

```bash
bash gazebo_demo/run_demo.sh arm
```

Then run the scenario in a separate terminal (same pattern as drone).

## Demo C: Multi-drone swarm SAR

Three drones search overlapping sectors of a disaster zone for a
beacon. The mission is composed as
`quorum(2, 2, search_a, search_b, search_c)` where each `search_i` is
itself `bracket(takeoff, land, fallback-chain-of-waypoints)`. Mission
**success** when at least 2 drones independently confirm a sighting;
**failure** when at least 2 exhaust their routes without finding it.
On either threshold hit, every still-flying drone is cancelled
*immediately on the same step* and lands cleanly via its bracket.

**Properties demonstrated:**
- `quorum`: M-of-N completion (paper Defn `defn:quorum-completion`)
- Immediate cancellation of losers on threshold hit (vs. tick-deferred
  cancellation in BT.CPP / LimboAI)
- `bracket` totality replicated across N independent drones --
  every drone lands on every exit path
- `fallback`-chain search: first detection wins; route exhaustion
  raises `BeaconNotFound`
- Halt-order propagation across the variadic `haltingAll` phase
  (Lean `Quorum_HaltOrder`)

### Run

```bash
ros2 launch gazebo_demo/launch/swarm_demo.launch.py
```

For headless (server-only) mode, append `headless:=true`. Then run the
scenario in a separate terminal (same pattern as drone, substituting
`autonomy_programming.ros2.gazebo_swarm_node.GazeboSwarmNode` and
`autonomy_programming.scenarios.scenario_swarm.scenario_swarm`).

The FakeWorld layer is exercised by 11 deterministic tests in
`python/tests/scenarios/test_scenario_swarm.py`; the Gazebo layer ships
as `gazebo_swarm_node.py`, the 3-drone world `worlds/swarm_search.sdf`,
launch file `launch/swarm_demo.launch.py`, and 3 `pytest.mark.gazebo`
tests in `tests/gazebo/test_swarm_gazebo.py`.

## Deterministic tests (no Gazebo required)

The FakeWorld tests run the same scenario code against deterministic
in-memory fakes. These run in CI without Gazebo:

```bash
cd python
.venv/bin/python -m pytest tests/scenarios/ -v
```

This covers all three demos' deterministic layers:

| File | Tests | Demo |
|---|---|---|
| `tests/scenarios/test_scenario_drone.py` | 6 | A (drone inspection) |
| `tests/scenarios/test_scenario_arm.py` | 5 | B (arm pick-and-place) |
| `tests/scenarios/test_scenario_swarm.py` | 11 | C (multi-drone SAR) |

To run a single demo's deterministic layer:

```bash
.venv/bin/python -m pytest tests/scenarios/test_scenario_swarm.py -v
```

## Gazebo-backed tests

With Gazebo running (via `run_demo.sh --headless`):

```bash
cd python
.venv/bin/python -m pytest tests/gazebo/ -m gazebo -v
```

The full pytest regression (all FakeWorld layers, no Gazebo, no
ROS 2):

```bash
cd python
.venv/bin/python -m pytest -m "not ros2 and not gazebo" -q
```

Expected: 184 passing, 14 deselected (the ros2/gazebo-marked tests).

## Directory structure

```
gazebo_demo/
  worlds/
    drone_inspection.sdf     X3 UAV + waypoint markers + geofence
    arm_pick_place.sdf        3-DOF arm + gripper + table + object
    swarm_search.sdf          3 kinematic drones + sector waypoints + beacon
  launch/
    drone_demo.launch.py      gz-sim + ros_gz_bridge (Twist/Odometry)
    arm_demo.launch.py        gz-sim + ros_gz_bridge (JointTrajectory)
    swarm_demo.launch.py      gz-sim + ros_gz_bridge (3 namespaced drones)
  run_demo.sh                 Convenience launcher
  README.md                   This file

python/src/autonomy_programming/
  scenarios/
    scenario_drone.py          Drone inspection composition
    scenario_arm.py            Pick-and-place composition
    scenario_swarm.py          Multi-drone SAR composition (quorum)
    fake_world_drone.py        Deterministic drone fake
    fake_world_arm.py          Deterministic arm fake
    fake_world_swarm.py        Deterministic 3-drone swarm fake
  ros2/
    gazebo_drone_node.py       GazeboDroneNode (NodeProtocol)
    gazebo_arm_node.py         GazeboArmNode (NodeProtocol)
    gazebo_swarm_node.py       GazeboSwarmNode (NodeProtocol)

python/tests/
  scenarios/
    test_scenario_drone.py     6 FakeWorld tests (CI)
    test_scenario_arm.py       5 FakeWorld tests (CI)
    test_scenario_swarm.py     11 FakeWorld tests (CI)
  gazebo/
    test_drone_gazebo.py       3 Gazebo-backed tests
    test_arm_gazebo.py         3 Gazebo-backed tests
    test_swarm_gazebo.py       3 Gazebo-backed tests
```

