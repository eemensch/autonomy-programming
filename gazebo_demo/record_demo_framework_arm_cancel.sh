#!/usr/bin/env bash
# Record the framework arm demo under the same mid-transport cancel
# as the idiomatic py_trees counterexample.
#
# This is the *positive* paired video: the scenario is
# ``autonomy_programming.scenarios.scenario_arm`` — framework version whose
# ``bracket`` wraps close_gripper / open_gripper around transport.
# Under the same halt timing as the py_trees run, the bracket's
# ``BRACKET_RELEASE_ON_ERROR`` path runs ``open_gripper`` before
# propagating the cancellation. The video shows the gripper opening
# mid-air and the cube dropping — the logical counterpart to the
# py_trees recording where the gripper stays closed.
#
# Usage:
#   bash gazebo_demo/record_demo_framework_arm_cancel.sh \
#       [--output-dir ./recordings] [--cancel-at SECONDS]
#
# --cancel-at defaults to 2.0s after BRACKET_ACQUIRE fires.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROJECT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
PYTHON_DIR="$PROJECT_DIR/python"

output_dir="$PROJECT_DIR/recordings"
cancel_at="2.0"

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
        --cancel-at)
            shift
            cancel_at="${1:?--cancel-at requires seconds}"
            shift
            ;;
        --cancel-at=*)
            cancel_at="${1#*=}"
            shift
            ;;
        *)
            echo "Unknown flag: $1" >&2
            exit 1
            ;;
    esac
done

mkdir -p "$output_dir"

timestamp=$(date +%Y%m%d_%H%M%S)
video_file="$output_dir/framework_arm_cancel_${timestamp}.mp4"
trace_file="$output_dir/framework_arm_cancel_${timestamp}_trace.json"

echo "=== Recording framework arm demo (bracket-totality positive) ==="
echo "  Video:     $video_file"
echo "  Trace:     $trace_file"
echo "  Cancel at: ${cancel_at}s after bracket acquire"

echo "Starting Gazebo..."
ros2 launch "$SCRIPT_DIR/launch/arm_demo.launch.py" headless:=false &
LAUNCH_PID=$!

cleanup() {
    echo "Stopping Gazebo..."
    kill "$LAUNCH_PID" 2>/dev/null || true
    wait "$LAUNCH_PID" 2>/dev/null || true
}
trap cleanup EXIT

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

echo "Gazebo ready. Unpausing simulation..."
gz service \
    -s "/world/arm_pick_place/control" \
    --reqtype gz.msgs.WorldControl \
    --reptype gz.msgs.Boolean \
    --timeout 5000 \
    --req 'pause: false'

echo "Settling..."
sleep 5

echo "Starting video recording..."
gz service \
    -s /overview_camera/record_video \
    --reqtype gz.msgs.VideoRecord \
    --reptype gz.msgs.Boolean \
    --timeout 5000 \
    --req "start: true, format: \"mp4\", save_filename: \"$video_file\""

echo "Running framework arm scenario with mid-transport cancel..."
"$PYTHON_DIR/.venv/bin/python" -m \
    autonomy_programming.gazebo_arm_cancel_runner \
    --cancel-at "$cancel_at" \
    --trace "$trace_file"

echo "Stopping video recording..."
gz service \
    -s /overview_camera/record_video \
    --reqtype gz.msgs.VideoRecord \
    --reptype gz.msgs.Boolean \
    --timeout 5000 \
    --req "stop: true"

sleep 2

echo ""
echo "=== Recording complete ==="
echo "  Video: $video_file"
echo "  Trace: $trace_file"
echo ""
echo "Generate overlay with:"
echo "  python gazebo_demo/tools/generate_overlay.py \\"
echo "      $video_file $trace_file \\"
echo "      -o ${video_file%.mp4}_overlay.mp4 \\"
echo "      --scenario arm"
