// Scenario 2 in BT.CPP v4.
//
// Mirrors the py_trees implementation in
// ../py_trees_impl/scenario_2.py: BT.CPP has no built-in `bracket`
// or one-sided `monitor`, so we synthesise both as custom ControlNode
// subclasses. The shape of the tree is:
//
//   BracketNode root
//     acquire = AcquireCamera
//     body    = MonitorNode
//                 condition = SafetyTripped
//                 recovery  = WaitUntilClear
//                 task      = Sequence (memory)
//                               GotoWaypoint A
//                               GotoWaypoint B
//                               GotoWaypoint C
//                               GotoWaypoint D
//     release = ReleaseCamera
//
// The world is an in-process `World2` struct owning waypoint
// specs, camera counters, and a scripted safety schedule. The
// schedule is a list of (world_time, clear) events applied by
// `World2::advance` — tests drive the safety signal by choosing
// an event schedule per configuration, not by calling a method
// from the tick loop. This keeps the driver deterministic: the
// tick loop just advances time and ticks the tree.
//
// Known design trade-offs are documented where they apply.
// In short: BracketNode's `halt()` is synchronous (BT.CPP
// requires it so), so a halt from above while the body is
// running cannot drive release to completion. We accept this
// for the same reason py_trees does — BracketNode sits at the
// tree root, nothing halts it from above, and the limitation
// is a structural property of the library we are synthesising
// in, not of our synthesis.

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

#include "behaviortree_cpp/bt_factory.h"
#include "behaviortree_cpp/control_node.h"

using namespace std::chrono_literals;
using clock_t_ = std::chrono::steady_clock;

// ---------------------------------------------------------------------------
// World2
// ---------------------------------------------------------------------------

struct WaypointSpec
{
  std::string name;
  double traverse_time = 0.02;
  bool will_abort = false;
};

struct SafetyEvent
{
  double time;  // seconds since tree start
  bool clear;
};

struct World2
{
  std::map<std::string, WaypointSpec> waypoints;
  std::vector<SafetyEvent> safety_schedule;
  size_t next_safety_event = 0;

  bool safety_clear = true;
  std::vector<std::string> waypoint_starts;
  int camera_acquire_count = 0;
  int camera_release_count = 0;
  std::string camera_state = "off";

  double world_time = 0.0;

  void advance(double dt)
  {
    world_time += dt;
    while (next_safety_event < safety_schedule.size() &&
           safety_schedule[next_safety_event].time <= world_time)
    {
      safety_clear = safety_schedule[next_safety_event].clear;
      next_safety_event++;
    }
  }
};

static World2 g_world;

// ---------------------------------------------------------------------------
// Leaves
// ---------------------------------------------------------------------------

class GotoWaypoint : public BT::StatefulActionNode
{
public:
  GotoWaypoint(const std::string& name, const BT::NodeConfig& config)
    : BT::StatefulActionNode(name, config)
  {}

  static BT::PortsList providedPorts()
  {
    return {BT::InputPort<std::string>("waypoint")};
  }

  BT::NodeStatus onStart() override
  {
    if (!getInput("waypoint", wp_name_))
    {
      return BT::NodeStatus::FAILURE;
    }
    g_world.waypoint_starts.push_back(wp_name_);
    auto it = g_world.waypoints.find(wp_name_);
    if (it == g_world.waypoints.end())
    {
      return BT::NodeStatus::FAILURE;
    }
    spec_ = it->second;
    finish_at_ = clock_t_::now() +
                 std::chrono::duration_cast<clock_t_::duration>(
                     std::chrono::duration<double>(spec_.traverse_time));
    return BT::NodeStatus::RUNNING;
  }

  BT::NodeStatus onRunning() override
  {
    if (clock_t_::now() < finish_at_)
    {
      return BT::NodeStatus::RUNNING;
    }
    return spec_.will_abort ? BT::NodeStatus::FAILURE
                            : BT::NodeStatus::SUCCESS;
  }

  void onHalted() override
  {
    // Mirrors the py_trees / framework-side behaviour: an
    // interrupted waypoint is just dropped — `waypoint_starts`
    // already reflects that we tried to enter it, which is the
    // signal the tests key on.
  }

private:
  std::string wp_name_;
  WaypointSpec spec_;
  clock_t_::time_point finish_at_;
};

class AcquireCamera : public BT::SyncActionNode
{
public:
  AcquireCamera(const std::string& name, const BT::NodeConfig& config)
    : BT::SyncActionNode(name, config)
  {}

  static BT::PortsList providedPorts() { return {}; }

  BT::NodeStatus tick() override
  {
    g_world.camera_acquire_count += 1;
    g_world.camera_state = "on";
    return BT::NodeStatus::SUCCESS;
  }
};

class ReleaseCamera : public BT::SyncActionNode
{
public:
  ReleaseCamera(const std::string& name, const BT::NodeConfig& config)
    : BT::SyncActionNode(name, config)
  {}

  static BT::PortsList providedPorts() { return {}; }

  BT::NodeStatus tick() override
  {
    g_world.camera_release_count += 1;
    g_world.camera_state = "off";
    return BT::NodeStatus::SUCCESS;
  }
};

// Condition: SUCCESS iff safety is NOT clear (i.e. tripped).
// Mirrors py_trees SafetyTrippedCondition and the framework-side
// `safety_tripped` predicate.
class SafetyTripped : public BT::ConditionNode
{
public:
  SafetyTripped(const std::string& name, const BT::NodeConfig& config)
    : BT::ConditionNode(name, config)
  {}

  static BT::PortsList providedPorts() { return {}; }

  BT::NodeStatus tick() override
  {
    return g_world.safety_clear ? BT::NodeStatus::FAILURE
                                : BT::NodeStatus::SUCCESS;
  }
};

// Passive wait: RUNNING until safety is clear again, then SUCCESS.
class WaitUntilClear : public BT::StatefulActionNode
{
public:
  WaitUntilClear(const std::string& name, const BT::NodeConfig& config)
    : BT::StatefulActionNode(name, config)
  {}

  static BT::PortsList providedPorts() { return {}; }

  BT::NodeStatus onStart() override
  {
    return g_world.safety_clear ? BT::NodeStatus::SUCCESS
                                : BT::NodeStatus::RUNNING;
  }

  BT::NodeStatus onRunning() override
  {
    return g_world.safety_clear ? BT::NodeStatus::SUCCESS
                                : BT::NodeStatus::RUNNING;
  }

  void onHalted() override {}
};

// ---------------------------------------------------------------------------
// BracketNode — synthesised `bracket(acquire, body, release)`
// ---------------------------------------------------------------------------
//
// Lifecycle (state machine in one tick path):
//
//   IDLE    -> ACQUIRE on entry
//   ACQUIRE -> tick acquire child; on SUCCESS advance to BODY,
//              on FAILURE return FAILURE immediately (nothing to
//              release — acquire did not succeed),
//              on RUNNING return RUNNING.
//   BODY    -> tick body child; on SUCCESS or FAILURE remember
//              the body status and advance to RELEASE. On
//              RUNNING return RUNNING.
//   RELEASE -> tick release child; on SUCCESS or FAILURE return
//              the remembered body status (release's own status
//              is swallowed). On RUNNING return RUNNING.
//
// Release runs on *both* SUCCESS and FAILURE of the body. That
// is the property the tests key on.
//
// Known limitation: if the parent halts this node while BODY is
// running, halt() is synchronous and cannot drive a multi-tick
// release. We halt the body child and best-effort tick the
// release once. Use BracketNode only at the tree root, or
// ensure nothing halts it from above.
class BracketNode : public BT::ControlNode
{
public:
  BracketNode(const std::string& name, const BT::NodeConfig& config)
    : BT::ControlNode(name, config)
  {}

  static BT::PortsList providedPorts() { return {}; }

  BT::NodeStatus tick() override
  {
    if (children_nodes_.size() != 3)
    {
      throw BT::RuntimeError(
          "BracketNode requires exactly 3 children: acquire, body, release");
    }

    if (state_ == State::IDLE)
    {
      state_ = State::ACQUIRE;
      body_status_ = BT::NodeStatus::IDLE;
    }

    if (state_ == State::ACQUIRE)
    {
      auto st = children_nodes_[0]->executeTick();
      if (st == BT::NodeStatus::RUNNING)
      {
        return BT::NodeStatus::RUNNING;
      }
      if (st == BT::NodeStatus::FAILURE)
      {
        haltChild(0);
        state_ = State::IDLE;
        return BT::NodeStatus::FAILURE;
      }
      haltChild(0);
      state_ = State::BODY;
    }

    if (state_ == State::BODY)
    {
      auto st = children_nodes_[1]->executeTick();
      if (st == BT::NodeStatus::RUNNING)
      {
        return BT::NodeStatus::RUNNING;
      }
      body_status_ = st;
      haltChild(1);
      state_ = State::RELEASE;
    }

    if (state_ == State::RELEASE)
    {
      auto st = children_nodes_[2]->executeTick();
      if (st == BT::NodeStatus::RUNNING)
      {
        return BT::NodeStatus::RUNNING;
      }
      haltChild(2);
      state_ = State::IDLE;
      return body_status_;
    }

    return BT::NodeStatus::FAILURE;
  }

  void halt() override
  {
    // Best-effort cleanup on external halt. The release action
    // is synchronous in this scenario so a single tick here is
    // enough to run it, but this would not generalise to a
    // multi-tick release. See the header comment.
    if (state_ == State::BODY && children_nodes_.size() == 3)
    {
      haltChild(1);
      children_nodes_[2]->executeTick();
      haltChild(2);
    }
    state_ = State::IDLE;
    BT::ControlNode::halt();
  }

private:
  enum class State
  {
    IDLE,
    ACQUIRE,
    BODY,
    RELEASE,
  };
  State state_ = State::IDLE;
  BT::NodeStatus body_status_ = BT::NodeStatus::IDLE;
};

// ---------------------------------------------------------------------------
// MonitorNode — synthesised one-sided `monitor(cond, recovery, task)`
// ---------------------------------------------------------------------------
//
// Child order in XML:  condition, recovery, task.
//
// Lifecycle:
//
//   non-recovering: tick condition.
//     condition SUCCESS (tripped) -> halt task, latch recovering.
//     condition FAILURE           -> tick task; bubble task's
//                                    terminal status.
//   recovering: tick recovery.
//     recovery SUCCESS            -> haltChild(task) so the
//                                    memory-sequence resets to
//                                    child 0, unlatch recovering,
//                                    return RUNNING (task
//                                    restarts on the next tick).
//     recovery RUNNING            -> return RUNNING.
//
// The one-sidedness comes from the `recovering_` latch: while
// recovery is running, the condition is not polled. BT.CPP has
// no native notion of one-sidedness, so this latch is the
// synthesis of the property.
//
// Restart-from-top semantics (matching RECONCILIATION R19):
// after recovery completes, we haltChild on the task subtree,
// which resets BT.CPP's `Sequence` memory to child 0. On the
// next tick the patrol begins again from waypoint A.
class MonitorNode : public BT::ControlNode
{
public:
  MonitorNode(const std::string& name, const BT::NodeConfig& config)
    : BT::ControlNode(name, config)
  {}

  static BT::PortsList providedPorts() { return {}; }

  BT::NodeStatus tick() override
  {
    if (children_nodes_.size() != 3)
    {
      throw BT::RuntimeError(
          "MonitorNode requires exactly 3 children: condition, recovery, task");
    }

    if (!recovering_)
    {
      auto cond = children_nodes_[0]->executeTick();
      if (cond == BT::NodeStatus::SUCCESS)
      {
        // Tripped. Halt the task and enter recovery mode.
        haltChild(2);
        recovering_ = true;
        // Fall through into the recovery branch for this tick.
      }
      else
      {
        auto st = children_nodes_[2]->executeTick();
        if (st == BT::NodeStatus::RUNNING)
        {
          return BT::NodeStatus::RUNNING;
        }
        haltChild(2);
        return st;
      }
    }

    if (recovering_)
    {
      auto rec = children_nodes_[1]->executeTick();
      if (rec == BT::NodeStatus::RUNNING)
      {
        return BT::NodeStatus::RUNNING;
      }
      // Recovery finished. Reset latch, reset task to first
      // child, return RUNNING so the tree keeps going on the
      // next tick.
      haltChild(1);
      haltChild(2);  // reset the memory-sequence to child 0
      recovering_ = false;
      return BT::NodeStatus::RUNNING;
    }

    return BT::NodeStatus::FAILURE;
  }

  void halt() override
  {
    recovering_ = false;
    BT::ControlNode::halt();
  }

private:
  bool recovering_ = false;
};

// ---------------------------------------------------------------------------
// Configurations
// ---------------------------------------------------------------------------

struct Config
{
  std::string name;
  std::string xml;
  double max_duration_seconds;
  double tick_period_seconds;
};

static std::string make_patrol_xml(const std::vector<std::string>& waypoints)
{
  std::ostringstream oss;
  oss << "        <Sequence>\n";
  for (const auto& w : waypoints)
  {
    oss << "          <GotoWaypoint waypoint=\"" << w << "\"/>\n";
  }
  oss << "        </Sequence>\n";
  return oss.str();
}

static std::string make_xml(const std::vector<std::string>& waypoints)
{
  std::ostringstream xml;
  xml << "<root BTCPP_format=\"4\">\n"
      << "  <BehaviorTree ID=\"Scenario2\">\n"
      << "    <BracketNode>\n"
      << "      <AcquireCamera/>\n"
      << "      <MonitorNode>\n"
      << "        <SafetyTripped/>\n"
      << "        <WaitUntilClear/>\n"
      << make_patrol_xml(waypoints)
      << "      </MonitorNode>\n"
      << "      <ReleaseCamera/>\n"
      << "    </BracketNode>\n"
      << "  </BehaviorTree>\n"
      << "</root>\n";
  return xml.str();
}

static void configure_world_for(const std::string& name, Config& cfg)
{
  g_world = World2{};
  const std::vector<std::string> waypoints = {"A", "B", "C", "D"};

  auto register_wps = [&](double traverse_time, const std::string& abort_wp) {
    for (const auto& w : waypoints)
    {
      g_world.waypoints[w] = WaypointSpec{w, traverse_time, (w == abort_wp)};
    }
  };

  cfg.xml = make_xml(waypoints);

  if (name == "happy")
  {
    register_wps(0.02, "");
    cfg.max_duration_seconds = 3.0;
    cfg.tick_period_seconds = 0.01;
  }
  else if (name == "failure")
  {
    register_wps(0.02, "B");
    cfg.max_duration_seconds = 3.0;
    cfg.tick_period_seconds = 0.01;
  }
  else if (name == "interrupt")
  {
    // Slower traversal so the first trip lands mid-waypoint.
    register_wps(0.08, "");
    g_world.safety_schedule = {
        {0.05, /*clear=*/false},
        {0.25, /*clear=*/true},
    };
    cfg.max_duration_seconds = 5.0;
    cfg.tick_period_seconds = 0.01;
  }
  else if (name == "two_trips")
  {
    register_wps(0.06, "");
    g_world.safety_schedule = {
        {0.04, /*clear=*/false},
        {0.18, /*clear=*/true},
        {0.34, /*clear=*/false},
        {0.48, /*clear=*/true},
    };
    cfg.max_duration_seconds = 5.0;
    cfg.tick_period_seconds = 0.01;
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
    std::cerr << "usage: scenario_2 <config>\n"
              << "configs: happy failure interrupt two_trips\n";
    return 2;
  }
  const std::string config_name = argv[1];

  Config cfg{};
  cfg.name = config_name;
  configure_world_for(config_name, cfg);

  BT::BehaviorTreeFactory factory;
  factory.registerNodeType<GotoWaypoint>("GotoWaypoint");
  factory.registerNodeType<AcquireCamera>("AcquireCamera");
  factory.registerNodeType<ReleaseCamera>("ReleaseCamera");
  factory.registerNodeType<SafetyTripped>("SafetyTripped");
  factory.registerNodeType<WaitUntilClear>("WaitUntilClear");
  factory.registerNodeType<BracketNode>("BracketNode");
  factory.registerNodeType<MonitorNode>("MonitorNode");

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

  const auto tick_period = std::chrono::duration_cast<clock_t_::duration>(
      std::chrono::duration<double>(cfg.tick_period_seconds));
  const auto start = clock_t_::now();
  const auto deadline =
      start + std::chrono::duration_cast<clock_t_::duration>(
                  std::chrono::duration<double>(cfg.max_duration_seconds));

  BT::NodeStatus status = BT::NodeStatus::IDLE;
  long ticks = 0;
  auto last_tick_time = start;

  while (true)
  {
    auto now = clock_t_::now();
    double dt = std::chrono::duration<double>(now - last_tick_time).count();
    last_tick_time = now;
    g_world.advance(dt);

    status = tree.tickOnce();
    ticks += 1;

    if (status == BT::NodeStatus::SUCCESS ||
        status == BT::NodeStatus::FAILURE)
    {
      break;
    }
    if (clock_t_::now() >= deadline)
    {
      break;
    }
    std::this_thread::sleep_for(tick_period);
  }

  // Render the starts list as a comma-separated token, no spaces,
  // so it round-trips as a single key=value pair.
  std::ostringstream starts;
  for (size_t i = 0; i < g_world.waypoint_starts.size(); ++i)
  {
    if (i > 0) starts << ",";
    starts << g_world.waypoint_starts[i];
  }
  if (g_world.waypoint_starts.empty())
  {
    starts << "-";
  }

  const auto elapsed = std::chrono::duration_cast<std::chrono::milliseconds>(
                           clock_t_::now() - start)
                           .count();

  std::cout << "config=" << config_name
            << " status=" << BT::toStr(status)
            << " acquire=" << g_world.camera_acquire_count
            << " release=" << g_world.camera_release_count
            << " camera_state=" << g_world.camera_state
            << " starts=" << starts.str()
            << " ticks=" << ticks
            << " elapsed_ms=" << elapsed
            << "\n";

  return 0;
}
