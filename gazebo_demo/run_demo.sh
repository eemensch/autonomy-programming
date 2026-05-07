#!/usr/bin/env bash
# Convenience script for launching Gazebo demos.
#
# Usage:
#   bash gazebo_demo/run_demo.sh drone            # interactive (GUI)
#   bash gazebo_demo/run_demo.sh drone --headless  # server only
# Supported demos: drone, arm, swarm.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

demo="${1:-}"
shift || true

headless="false"
for arg in "$@"; do
    case "$arg" in
        --headless) headless="true" ;;
        *) echo "Unknown flag: $arg" >&2; exit 1 ;;
    esac
done

case "$demo" in
    drone)
        ros2 launch "$SCRIPT_DIR/launch/drone_demo.launch.py" headless:="$headless"
        ;;
    arm)
        ros2 launch "$SCRIPT_DIR/launch/arm_demo.launch.py" headless:="$headless"
        ;;
    swarm)
        ros2 launch "$SCRIPT_DIR/launch/swarm_demo.launch.py" headless:="$headless"
        ;;
    "")
        echo "Usage: $0 {drone|arm|swarm} [--headless]" >&2
        exit 1
        ;;
    *)
        echo "Unknown demo: $demo (expected 'drone', 'arm', or 'swarm')" >&2
        exit 1
        ;;
esac
