# How to record Gazebo demo videos

## Prerequisites

- ROS 2 Jazzy sourced (`source /opt/ros/jazzy/setup.bash`)
- Gazebo Harmonic with ogre2 rendering
- Python venv with `autonomy_programming` installed (`cd python && pip install -e .`)
- OpenCV + matplotlib for overlay/figures (`pip install opencv-python matplotlib`)
- X3 UAV model from Gazebo Fuel (downloaded automatically on first run)
- A display (Gazebo GUI is needed for camera rendering)

## Step 1: Record raw video + trace

Each command launches Gazebo with the GUI, runs the scenario with
`TraceRecorder` active, and captures video via the in-scene
`CameraVideoRecorder` plugin.

```bash
# Record drone demo
bash gazebo_demo/record_demo.sh drone --output-dir ./recordings

# Record arm demo (after drone finishes)
bash gazebo_demo/record_demo.sh arm --output-dir ./recordings
```

Output per demo:
- `recordings/<demo>_<timestamp>.mp4` — raw Gazebo camera footage
- `recordings/<demo>_<timestamp>_trace.json` — timestamped framework events

## Step 2: Composite overlay videos

Produces a 2400x1080 video: 1920x1080 Gazebo simulation on the left,
480x1080 framework event panel on the right (active combinator stack,
property status badges, scrolling event log).

```bash
python gazebo_demo/tools/generate_overlay.py \
    recordings/drone_*.mp4 recordings/drone_*_trace.json \
    -o recordings/drone_overlay.mp4

python gazebo_demo/tools/generate_overlay.py \
    recordings/arm_*.mp4 recordings/arm_*_trace.json \
    -o recordings/arm_overlay.mp4
```

Use `--offset <seconds>` if the trace and video are misaligned.

## Step 3: Generate paper timeline figures

Static PDF figures for LaTeX inclusion, showing combinator spans and
event markers on a time axis.

```bash
python gazebo_demo/tools/generate_timeline_figure.py \
    recordings/drone_*_trace.json -o figures/drone_timeline.pdf \
    --title "Drone inspection"

python gazebo_demo/tools/generate_timeline_figure.py \
    recordings/arm_*_trace.json -o figures/arm_timeline.pdf \
    --title "Arm pick-and-place"
```

## Troubleshooting

- **No camera service**: If `record_demo.sh` times out waiting for
  `overview_camera/record_video`, check that the `gz-sim-sensors-system`
  plugin with `ogre2` is present in the SDF world file.
- **Black video**: ogre2 rendering requires a real or virtual display.
  On a headless server, use `xvfb-run bash gazebo_demo/record_demo.sh ...`.
- **X3 model not found**: First run downloads the model from Gazebo Fuel.
  Requires internet access. Cached in `~/.gz/fuel/`.
- **Trace/video drift**: The `--offset` flag in `generate_overlay.py`
  shifts trace timestamps relative to video frames.
