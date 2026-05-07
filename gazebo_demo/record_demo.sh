#!/usr/bin/env bash
# Record a Gazebo demo with synchronized trace output.
#
# Launches Gazebo (GUI mode — camera needs rendering), runs the scenario
# with TraceRecorder active, captures video via CameraVideoRecorder, and
# saves both the MP4 and trace JSON to the output directory.
#
# Usage:
#   bash gazebo_demo/record_demo.sh drone [--output-dir ./recordings]
#   bash gazebo_demo/record_demo.sh arm   [--output-dir ./recordings]
#
# Prerequisites:
#   - ROS 2 Jazzy sourced
#   - python/.venv with autonomy_programming installed
#   - Gazebo Harmonic with ogre2 rendering

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROJECT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
PYTHON_DIR="$PROJECT_DIR/python"

demo="${1:-}"
shift || true

output_dir="$PROJECT_DIR/recordings"
while [ $# -gt 0 ]; do
    case "$1" in
        --output-dir)
            shift
            output_dir="${1:?--output-dir requires a path}"
            shift
            ;;
        --output-dir=*)
            output_dir="${1#*=}"
            shift
            ;;
        *)
            echo "Unknown flag: $1" >&2
            exit 1
            ;;
    esac
done

mkdir -p "$output_dir"

case "$demo" in
    drone|arm|swarm) ;;
    "")
        echo "Usage: $0 {drone|arm|swarm} [--output-dir DIR]" >&2
        exit 1
        ;;
    *)
        echo "Unknown demo: $demo (expected 'drone', 'arm', or 'swarm')" >&2
        exit 1
        ;;
esac

timestamp=$(date +%Y%m%d_%H%M%S)
video_file="$output_dir/${demo}_${timestamp}.mp4"
trace_file="$output_dir/${demo}_${timestamp}_trace.json"

echo "=== Recording $demo demo ==="
echo "  Video: $video_file"
echo "  Trace: $trace_file"

# 1. Launch Gazebo (GUI mode for camera rendering)
echo "Starting Gazebo..."
ros2 launch "$SCRIPT_DIR/launch/${demo}_demo.launch.py" headless:=false &
LAUNCH_PID=$!

cleanup() {
    echo "Stopping Gazebo..."
    kill "$LAUNCH_PID" 2>/dev/null || true
    wait "$LAUNCH_PID" 2>/dev/null || true
}
trap cleanup EXIT

# Wait for Gazebo to be ready (check for the record_video service)
echo "Waiting for Gazebo camera service..."
for i in $(seq 1 60); do
    if gz service -l 2>/dev/null | grep -q "overview_camera/record_video"; then
        break
    fi
    sleep 1
    if [ "$i" -eq 60 ]; then
        echo "ERROR: Camera service not available after 60s" >&2
        exit 1
    fi
done
# Determine world name from demo type
case "$demo" in
    drone) world_name="drone_inspection" ;;
    arm)   world_name="arm_pick_place" ;;
    swarm) world_name="swarm_search" ;;
esac

echo "Gazebo ready. Unpausing simulation..."
gz service \
    -s "/world/${world_name}/control" \
    --reqtype gz.msgs.WorldControl \
    --reptype gz.msgs.Boolean \
    --timeout 5000 \
    --req 'pause: false'

echo "Settling..."
sleep 5

# 2. Start video recording
echo "Starting video recording..."
gz service \
    -s /overview_camera/record_video \
    --reqtype gz.msgs.VideoRecord \
    --reptype gz.msgs.Boolean \
    --timeout 5000 \
    --req "start: true, format: \"mp4\", save_filename: \"$video_file\""

# 3. Run the scenario with TraceRecorder
echo "Running $demo scenario with tracing..."
"$PYTHON_DIR/.venv/bin/python" -c "
import asyncio
from autonomy_programming.tracing import TraceRecorder

async def main():
    recorder = TraceRecorder()
    recorder.start()

    if '$demo' == 'drone':
        from autonomy_programming.ros2.gazebo_drone_node import GazeboDroneNode
        from autonomy_programming.scenarios.scenario_drone import scenario_drone
        node = GazeboDroneNode()
        await node.start()
        try:
            behavior = scenario_drone(node, ['W1', 'W2', 'W3', 'W4'],
                                      inspect_duration=2.0, inspect_timeout=10.0)
            await behavior.run()
        finally:
            await node.stop()
        snap = node.snapshot()
        print(f'takeoff={snap.takeoff_count} land={snap.land_count}')
        print(f'waypoints visited: {snap.fly_to_starts}')
    elif '$demo' == 'arm':
        from autonomy_programming.ros2.gazebo_arm_node import GazeboArmNode
        from autonomy_programming.scenarios.scenario_arm import scenario_arm
        node = GazeboArmNode()
        await node.start()
        try:
            behavior = scenario_arm(node, grasp_timeout=30.0)
            await behavior.run()
        finally:
            await node.stop()
        snap = node.snapshot()
        print(f'gripper: close={snap.close_gripper_count} open={snap.open_gripper_count}')
        print(f'moves: {snap.move_starts}')
    else:  # swarm
        from autonomy_programming.ros2.gazebo_swarm_node import GazeboSwarmNode
        from autonomy_programming.scenarios.scenario_swarm import (
            scenario_swarm, Waypoint,
        )
        SECTOR_A = [Waypoint('A1', -9.0, 0.0), Waypoint('A2', -6.0, 0.0),
                    Waypoint('A3', -3.0, 0.0), Waypoint('A4', 0.0, 0.0)]
        SECTOR_B = [Waypoint('B1', 0.0, 0.0), Waypoint('B2', 3.0, 0.0),
                    Waypoint('B3', 6.0, 0.0), Waypoint('B4', 9.0, 0.0)]
        SECTOR_C = [Waypoint('C1', -6.0, -2.0), Waypoint('C2', -2.0, -2.0),
                    Waypoint('C3', 2.0, -2.0), Waypoint('C4', 6.0, -2.0)]
        node = GazeboSwarmNode()
        node.set_beacon_position(0.0, 0.0)  # detectable by all 3
        await node.start()
        try:
            behavior = scenario_swarm(node.nodes,
                                      [SECTOR_A, SECTOR_B, SECTOR_C],
                                      succ_threshold=2, fail_threshold=2)
            await behavior.run()
        finally:
            await node.stop()
        snap = node.snapshot()
        for name in node.drone_names:
            d = snap.drones[name]
            print(f'{name}: takeoff={d.takeoff_count} land={d.land_count} '
                  f'detections={d.scan_detections}')

    recorder.stop()
    recorder.save('$trace_file')
    print(f'Trace saved: {len(recorder.events)} events')

asyncio.run(main())
"

# 4. Stop video recording
echo "Stopping video recording..."
gz service \
    -s /overview_camera/record_video \
    --reqtype gz.msgs.VideoRecord \
    --reptype gz.msgs.Boolean \
    --timeout 5000 \
    --req "stop: true"

# Small delay for file flush
sleep 2

echo ""
echo "=== Recording complete ==="
echo "  Video: $video_file"
echo "  Trace: $trace_file"
echo ""
echo "Generate overlay with:"
echo "  python gazebo_demo/tools/generate_overlay.py $video_file $trace_file -o ${video_file%.mp4}_overlay.mp4"
