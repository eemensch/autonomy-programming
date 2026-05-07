// Scenario 1 in BT.CPP v4.
//
// Mirrors the py_trees comparison in ../py_trees_impl/scenario_1.py
// closely enough that the four paired measurements produced by
// tests/comparisons/test_py_trees_scenario_1.py can be reproduced
// with one parameter flip each:
//
//   progress_disciplined  : door_selector = <Fallback>          (memory)
//   progress_naive        : door_selector = <ReactiveFallback>  (no memory)
//   chattering_disciplined: battery_branch = <Sequence>          (memory)
//   chattering_adjacent   : battery_branch = <ReactiveSequence>  (no memory)
//
// The world model is trimmed to the bare minimum the scenario tree
// touches: a true-battery ramp driven by a dock_running flag with
// deterministic square-wave noise, plus two stateful action stubs.
// The battery semantics mirror fake_world.py exactly:
//
//   * `noise` is a square wave, sign flipping every noise_period
//     seconds, amplitude `noise_amplitude`.
//   * while dock is running, true battery accumulates at
//     charge_rate per elapsed world-second.
//   * navigation does not affect the battery in any scenario 1
//     test (drain_rate is 0 in all four), so we do not model it.
//
// There is one World instance per process, constructed fresh per
// binary invocation, so test runs are independent.

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

#include "behaviortree_cpp/bt_factory.h"

using namespace std::chrono_literals;
using clock_t_ = std::chrono::steady_clock;

// ---------------------------------------------------------------------------
// World
// ---------------------------------------------------------------------------

struct DoorSpec
{
  std::string name;
  bool open;
  double traverse_time;  // seconds
};

struct World
{
  // Door layout. Static once set.
  std::vector<DoorSpec> doors;

  // Battery parameters, mirroring fake_world.py BatteryState.
  double true_battery_pct = 100.0;
  double charge_rate = 0.0;       // pct per world-second while docked
  double noise_amplitude = 0.0;   // pct
  double noise_period = 0.05;     // seconds between sign flips

  // Runtime state.
  bool dock_running = false;
  double world_time = 0.0;  // seconds since start

  // Telemetry.
  long dock_invocation_count = 0;
  std::vector<std::string> navigation_attempts;

  // Advance the world by `dt` seconds. Mirrors FakeWorld._tick_loop
  // for the subset scenario 1 needs.
  void advance(double dt)
  {
    world_time += dt;
    if (dock_running)
    {
      true_battery_pct = std::min(100.0, true_battery_pct + charge_rate * dt);
    }
  }

  // Reported battery, with square-wave noise applied. Matches
  // FakeWorld._publish_battery exactly: sign flips every noise_period,
  // starting positive in the first interval.
  double reported_battery() const
  {
    double reported = true_battery_pct;
    if (noise_amplitude > 0.0)
    {
      long phase = static_cast<long>(
          std::floor(world_time / std::max(noise_period, 1e-6)));
      int sign = (phase % 2 == 0) ? 1 : -1;
      reported += sign * noise_amplitude;
    }
    return reported;
  }
};

static World g_world;

// ---------------------------------------------------------------------------
// BT.CPP leaves
// ---------------------------------------------------------------------------

// Condition node: SUCCESS iff reported battery < threshold.
class BatteryLow : public BT::ConditionNode
{
public:
  BatteryLow(const std::string& name, const BT::NodeConfig& config)
    : BT::ConditionNode(name, config)
  {}

  static BT::PortsList providedPorts()
  {
    return {BT::InputPort<double>("threshold")};
  }

  BT::NodeStatus tick() override
  {
    double threshold = 20.0;
    getInput("threshold", threshold);
    return g_world.reported_battery() < threshold
               ? BT::NodeStatus::SUCCESS
               : BT::NodeStatus::FAILURE;
  }
};

// Stateful action: docks and holds RUNNING until halted or the
// world's true battery reaches 95 (matches FakeWorld dock_full_threshold).
// Increments dock_invocation_count once on every onStart().
class DockAndCharge : public BT::StatefulActionNode
{
public:
  DockAndCharge(const std::string& name, const BT::NodeConfig& config)
    : BT::StatefulActionNode(name, config)
  {}

  static BT::PortsList providedPorts()
  {
    return {};
  }

  BT::NodeStatus onStart() override
  {
    g_world.dock_running = true;
    g_world.dock_invocation_count += 1;
    return BT::NodeStatus::RUNNING;
  }

  BT::NodeStatus onRunning() override
  {
    // Match fake_world.py's dock_full_threshold of 95.
    if (g_world.true_battery_pct >= 95.0)
    {
      g_world.dock_running = false;
      return BT::NodeStatus::SUCCESS;
    }
    return BT::NodeStatus::RUNNING;
  }

  void onHalted() override
  {
    g_world.dock_running = false;
  }
};

// Stateful action: navigate through the door at the configured index.
// Mirrors FakeWorld._handle_navigate: on the first tick (onStart) we
// record the attempt, compute the "finish-at" wall-clock time, and
// then onRunning reports RUNNING until that moment passes, at which
// point we resolve to SUCCESS (if door.open) or FAILURE.
class NavDoor : public BT::StatefulActionNode
{
public:
  NavDoor(const std::string& name, const BT::NodeConfig& config)
    : BT::StatefulActionNode(name, config)
  {}

  static BT::PortsList providedPorts()
  {
    return {BT::InputPort<int>("index")};
  }

  BT::NodeStatus onStart() override
  {
    index_ = 0;
    getInput("index", index_);
    if (index_ < 0 || index_ >= static_cast<int>(g_world.doors.size()))
    {
      return BT::NodeStatus::FAILURE;
    }
    const auto& door = g_world.doors[index_];
    g_world.navigation_attempts.push_back(door.name);
    finish_at_ = clock_t_::now() +
                 std::chrono::duration_cast<clock_t_::duration>(
                     std::chrono::duration<double>(door.traverse_time));
    return BT::NodeStatus::RUNNING;
  }

  BT::NodeStatus onRunning() override
  {
    if (clock_t_::now() < finish_at_)
    {
      return BT::NodeStatus::RUNNING;
    }
    const auto& door = g_world.doors[index_];
    return door.open ? BT::NodeStatus::SUCCESS : BT::NodeStatus::FAILURE;
  }

  void onHalted() override
  {
    // Nothing to clean up: the world-side navigation_attempts list
    // already includes this attempt, which matches FakeWorld's
    // behaviour (attempts are recorded at goal-accept time).
  }

private:
  int index_ = -1;
  clock_t_::time_point finish_at_;
};

// ---------------------------------------------------------------------------
// Tree XML per configuration
// ---------------------------------------------------------------------------

struct Config
{
  std::string name;
  std::string xml;
  double max_duration_seconds;
};

static std::string make_door_children(int n)
{
  std::ostringstream oss;
  for (int i = 0; i < n; ++i)
  {
    oss << "      <NavDoor index=\"" << i << "\"/>\n";
  }
  return oss.str();
}

static Config make_config(const std::string& name)
{
  // Tree structure, mirroring py_trees (b):
  //
  //   root = ReactiveFallback
  //     battery_branch = <Sequence|ReactiveSequence>
  //       BatteryLow threshold=20
  //       DockAndCharge
  //     nav_branch = Sequence
  //       door_selector = <Fallback|ReactiveFallback>
  //         NavDoor index=0
  //         NavDoor index=1
  //         ...
  //
  // read_battery / read_doors leaves from the py_trees version are
  // omitted here because the C++ world is in-process — the condition
  // and action leaves read directly from g_world.

  const std::string battery_tag =
      (name == "chattering_adjacent") ? "ReactiveSequence" : "Sequence";
  const std::string door_tag =
      (name == "progress_naive") ? "ReactiveFallback" : "Fallback";
  const int door_count = 4;

  double max_duration = 8.0;
  if (name == "progress_naive")
  {
    max_duration = 2.0;
  }

  std::ostringstream xml;
  xml << "<root BTCPP_format=\"4\">\n"
      << "  <BehaviorTree ID=\"Scenario1\">\n"
      << "    <ReactiveFallback>\n"
      << "      <" << battery_tag << ">\n"
      << "        <BatteryLow threshold=\"20.0\"/>\n"
      << "        <DockAndCharge/>\n"
      << "      </" << battery_tag << ">\n"
      << "      <Sequence>\n"
      << "        <" << door_tag << ">\n"
      << make_door_children(door_count)
      << "        </" << door_tag << ">\n"
      << "      </Sequence>\n"
      << "    </ReactiveFallback>\n"
      << "  </BehaviorTree>\n"
      << "</root>\n";

  return Config{name, xml.str(), max_duration};
}

// ---------------------------------------------------------------------------
// World configuration per test
// ---------------------------------------------------------------------------

static void configure_world_for(const std::string& name)
{
  g_world = World{};

  if (name == "progress_disciplined" || name == "progress_naive")
  {
    g_world.doors = {
        {"door_A", /*open=*/false, /*traverse_time=*/0.05},
        {"door_B", /*open=*/true, /*traverse_time=*/0.05},
    };
    g_world.true_battery_pct = 100.0;
    g_world.charge_rate = 0.0;
    g_world.noise_amplitude = 0.0;
  }
  else if (name == "chattering_disciplined" || name == "chattering_adjacent")
  {
    g_world.doors = {
        {"door_A", /*open=*/true, /*traverse_time=*/0.05},
    };
    g_world.true_battery_pct = 10.0;
    g_world.charge_rate = 5.0;
    g_world.noise_amplitude = 10.0;
    g_world.noise_period = 0.01;
  }
  else
  {
    std::cerr << "unknown config: " << name << "\n";
    std::exit(2);
  }
}

// ---------------------------------------------------------------------------
// Driver
// ---------------------------------------------------------------------------

int main(int argc, char** argv)
{
  if (argc != 2)
  {
    std::cerr << "usage: scenario_1 <config>\n"
              << "configs: progress_disciplined progress_naive "
                 "chattering_disciplined chattering_adjacent\n";
    return 2;
  }
  const std::string config_name = argv[1];

  configure_world_for(config_name);
  Config cfg = make_config(config_name);

  BT::BehaviorTreeFactory factory;
  factory.registerNodeType<BatteryLow>("BatteryLow");
  factory.registerNodeType<DockAndCharge>("DockAndCharge");
  factory.registerNodeType<NavDoor>("NavDoor");

  BT::Tree tree;
  try
  {
    tree = factory.createTreeFromText(cfg.xml);
  }
  catch (const std::exception& e)
  {
    std::cerr << "tree build failed: " << e.what() << "\n";
    std::cerr << "xml was:\n" << cfg.xml << "\n";
    return 3;
  }

  // Tick loop. 50 ms period, matching behavior_lang.reactive
  // DEFAULT_POLL_INTERVAL and the py_trees driver tick_period.
  const auto tick_period = std::chrono::milliseconds(50);
  const auto start = clock_t_::now();
  const auto deadline = start + std::chrono::duration_cast<clock_t_::duration>(
                                    std::chrono::duration<double>(cfg.max_duration_seconds));

  BT::NodeStatus status = BT::NodeStatus::IDLE;
  long ticks = 0;
  auto last_tick_time = clock_t_::now();

  while (true)
  {
    auto now = clock_t_::now();
    double dt = std::chrono::duration<double>(now - last_tick_time).count();
    last_tick_time = now;
    g_world.advance(dt);

    status = tree.tickOnce();
    ticks += 1;

    if (status == BT::NodeStatus::SUCCESS || status == BT::NodeStatus::FAILURE)
    {
      break;
    }
    if (clock_t_::now() >= deadline)
    {
      break;
    }
    std::this_thread::sleep_for(tick_period);
  }

  // Count door attempts for reporting.
  long door_a = 0, door_b = 0;
  for (const auto& n : g_world.navigation_attempts)
  {
    if (n == "door_A")
      ++door_a;
    else if (n == "door_B")
      ++door_b;
  }

  const auto elapsed = std::chrono::duration_cast<std::chrono::milliseconds>(
                           clock_t_::now() - start)
                           .count();

  std::cout << "config=" << config_name
            << " dock_invocation_count=" << g_world.dock_invocation_count
            << " door_A_attempts=" << door_a
            << " door_B_attempts=" << door_b
            << " ticks=" << ticks
            << " status=" << BT::toStr(status)
            << " elapsed_ms=" << elapsed
            << " final_battery=" << g_world.true_battery_pct
            << "\n";

  return 0;
}
