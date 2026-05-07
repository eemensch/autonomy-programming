// Scenario 3 in BT.CPP v4.
//
// Scenario 3 exercises the framework's *data* story rather than
// its reactive control story. The scenario is a six-step linear
// pipeline:
//
//   DetectObjects           -> produces a list<DetectedObject>
//   SelectNearestGraspable  -> picks a DetectedObject
//   NavigateToTargetPose    -> consumes the pose
//   GraspTarget             -> consumes the id, produces GraspResult
//   PlaceAtDestination      -> consumes the id + a constant string
//   Report                  -> consumes the id + grasp success
//
// BT.CPP 4's port system is a typed blackboard. Each port
// declares its C++ type at `providedPorts()`; when a node's XML
// remaps a port to a key (`target="{target}"`), the port value is
// read from / written to that blackboard key, and the blackboard
// stores arbitrary types via `BT::Any`. That is closer to typed
// data passing than py_trees' stringly-typed blackboard —
// honestly so, and the N4 passage in PAPER_NOTES acknowledges it.
//
// Three shared blackboard keys are used, matching the py_trees
// implementation:
//
//   objects      : std::vector<DetectedObject>   (1 producer, 1 consumer)
//   target       : DetectedObject                (1 producer, 4 consumers)
//   grasp_result : GraspResult                   (1 producer, 1 consumer)
//
// The `target` key has fan-out 4 — read by NavigateToTargetPose,
// GraspTarget, PlaceAtDestination, and Report. That fan-out is the
// Henry-Kafura pinch-point the N1 metric is designed to surface.
// The framework version does not have this pinch; the target
// flows through a single lambda binder, reaching its four
// consumers via ordinary lexical scope.

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

#include "behaviortree_cpp/bt_factory.h"

using clock_t_ = std::chrono::steady_clock;

// ---------------------------------------------------------------------------
// Typed values
// ---------------------------------------------------------------------------

struct DetectedObject
{
  std::string id;
  double x = 0.0;
  double y = 0.0;
  bool graspable = false;
  double distance = 0.0;
};

struct GraspResult
{
  std::string object_id;
  bool success = false;
};

// ---------------------------------------------------------------------------
// World3
// ---------------------------------------------------------------------------

struct World3
{
  std::vector<DetectedObject> objects;

  // Telemetry.
  std::vector<std::string> grasped_ids;
  std::vector<std::pair<double, double>> navigated_to;
  std::vector<std::pair<std::string, std::string>> placed;
  std::vector<std::pair<std::string, bool>> reports;
};

static World3 g_world;

// ---------------------------------------------------------------------------
// Leaves
// ---------------------------------------------------------------------------

class DetectObjects : public BT::SyncActionNode
{
public:
  DetectObjects(const std::string& name, const BT::NodeConfig& config)
    : BT::SyncActionNode(name, config)
  {}

  static BT::PortsList providedPorts()
  {
    return {BT::OutputPort<std::vector<DetectedObject>>("objects")};
  }

  BT::NodeStatus tick() override
  {
    setOutput("objects", g_world.objects);
    return BT::NodeStatus::SUCCESS;
  }
};

class SelectNearestGraspable : public BT::SyncActionNode
{
public:
  SelectNearestGraspable(const std::string& name, const BT::NodeConfig& config)
    : BT::SyncActionNode(name, config)
  {}

  static BT::PortsList providedPorts()
  {
    return {
        BT::InputPort<std::vector<DetectedObject>>("objects"),
        BT::OutputPort<DetectedObject>("target"),
    };
  }

  BT::NodeStatus tick() override
  {
    std::vector<DetectedObject> objects;
    if (!getInput("objects", objects))
    {
      return BT::NodeStatus::FAILURE;
    }
    if (objects.empty())
    {
      return BT::NodeStatus::FAILURE;
    }

    const DetectedObject* best = nullptr;
    double best_distance = std::numeric_limits<double>::infinity();
    for (const auto& obj : objects)
    {
      if (!obj.graspable)
      {
        continue;
      }
      if (obj.distance < best_distance)
      {
        best = &obj;
        best_distance = obj.distance;
      }
    }

    if (best == nullptr)
    {
      return BT::NodeStatus::FAILURE;
    }

    setOutput("target", *best);
    return BT::NodeStatus::SUCCESS;
  }
};

class NavigateToTargetPose : public BT::StatefulActionNode
{
public:
  NavigateToTargetPose(const std::string& name, const BT::NodeConfig& config)
    : BT::StatefulActionNode(name, config)
  {}

  static BT::PortsList providedPorts()
  {
    return {BT::InputPort<DetectedObject>("target")};
  }

  BT::NodeStatus onStart() override
  {
    DetectedObject target;
    if (!getInput("target", target))
    {
      return BT::NodeStatus::FAILURE;
    }
    g_world.navigated_to.emplace_back(target.x, target.y);
    finish_at_ = clock_t_::now() + std::chrono::milliseconds(10);
    return BT::NodeStatus::RUNNING;
  }

  BT::NodeStatus onRunning() override
  {
    if (clock_t_::now() < finish_at_)
    {
      return BT::NodeStatus::RUNNING;
    }
    return BT::NodeStatus::SUCCESS;
  }

  void onHalted() override {}

private:
  clock_t_::time_point finish_at_;
};

class GraspTarget : public BT::SyncActionNode
{
public:
  GraspTarget(const std::string& name, const BT::NodeConfig& config)
    : BT::SyncActionNode(name, config)
  {}

  static BT::PortsList providedPorts()
  {
    return {
        BT::InputPort<DetectedObject>("target"),
        BT::OutputPort<GraspResult>("grasp_result"),
    };
  }

  BT::NodeStatus tick() override
  {
    DetectedObject target;
    if (!getInput("target", target))
    {
      return BT::NodeStatus::FAILURE;
    }
    g_world.grasped_ids.push_back(target.id);
    if (!target.graspable)
    {
      return BT::NodeStatus::FAILURE;
    }
    GraspResult result{target.id, true};
    setOutput("grasp_result", result);
    return BT::NodeStatus::SUCCESS;
  }
};

class PlaceAtDestination : public BT::SyncActionNode
{
public:
  PlaceAtDestination(const std::string& name, const BT::NodeConfig& config)
    : BT::SyncActionNode(name, config)
  {}

  static BT::PortsList providedPorts()
  {
    return {
        BT::InputPort<DetectedObject>("target"),
        BT::InputPort<std::string>("destination"),
    };
  }

  BT::NodeStatus tick() override
  {
    DetectedObject target;
    std::string destination;
    if (!getInput("target", target))
    {
      return BT::NodeStatus::FAILURE;
    }
    if (!getInput("destination", destination))
    {
      return BT::NodeStatus::FAILURE;
    }
    g_world.placed.emplace_back(target.id, destination);
    return BT::NodeStatus::SUCCESS;
  }
};

class ReportOutcome : public BT::SyncActionNode
{
public:
  ReportOutcome(const std::string& name, const BT::NodeConfig& config)
    : BT::SyncActionNode(name, config)
  {}

  static BT::PortsList providedPorts()
  {
    return {
        BT::InputPort<DetectedObject>("target"),
        BT::InputPort<GraspResult>("grasp_result"),
    };
  }

  BT::NodeStatus tick() override
  {
    DetectedObject target;
    GraspResult grasp_result;
    if (!getInput("target", target))
    {
      return BT::NodeStatus::FAILURE;
    }
    if (!getInput("grasp_result", grasp_result))
    {
      return BT::NodeStatus::FAILURE;
    }
    g_world.reports.emplace_back(target.id, grasp_result.success);
    return BT::NodeStatus::SUCCESS;
  }
};

// ---------------------------------------------------------------------------
// World configuration per config
// ---------------------------------------------------------------------------

struct Config
{
  std::string name;
  std::string destination;
  double max_duration_seconds = 3.0;
};

static void configure_world_for(const std::string& name)
{
  g_world = World3{};

  if (name == "happy")
  {
    g_world.objects = {
        DetectedObject{"widget_1", 2.0, 0.5, true, 2.1},
    };
  }
  else if (name == "select_nearest")
  {
    g_world.objects = {
        DetectedObject{"sculpture", 0.5, 0.0, false, 0.5},
        DetectedObject{"mug", 1.5, 0.2, true, 1.6},
        DetectedObject{"book", 3.0, 0.8, true, 3.1},
    };
  }
  else if (name == "empty")
  {
    // No objects.
  }
  else if (name == "all_ungraspable")
  {
    g_world.objects = {
        DetectedObject{"sculpture", 0.5, 0.0, false, 0.5},
        DetectedObject{"painting", 1.0, 0.0, false, 1.0},
    };
  }
  else
  {
    std::cerr << "unknown config: " << name << "\n";
    std::exit(2);
  }
}

static std::string tree_xml()
{
  return R"(
<root BTCPP_format="4">
  <BehaviorTree ID="Scenario3">
    <Sequence>
      <DetectObjects objects="{objects}"/>
      <SelectNearestGraspable objects="{objects}" target="{target}"/>
      <NavigateToTargetPose target="{target}"/>
      <GraspTarget target="{target}" grasp_result="{grasp_result}"/>
      <PlaceAtDestination target="{target}" destination="bin_A"/>
      <ReportOutcome target="{target}" grasp_result="{grasp_result}"/>
    </Sequence>
  </BehaviorTree>
</root>
)";
}

// ---------------------------------------------------------------------------
// Driver
// ---------------------------------------------------------------------------

int main(int argc, char** argv)
{
  if (argc != 2)
  {
    std::cerr << "usage: scenario_3 <config>\n"
              << "configs: happy select_nearest empty all_ungraspable\n";
    return 2;
  }
  const std::string config_name = argv[1];
  configure_world_for(config_name);

  BT::BehaviorTreeFactory factory;
  factory.registerNodeType<DetectObjects>("DetectObjects");
  factory.registerNodeType<SelectNearestGraspable>("SelectNearestGraspable");
  factory.registerNodeType<NavigateToTargetPose>("NavigateToTargetPose");
  factory.registerNodeType<GraspTarget>("GraspTarget");
  factory.registerNodeType<PlaceAtDestination>("PlaceAtDestination");
  factory.registerNodeType<ReportOutcome>("ReportOutcome");

  BT::Tree tree;
  try
  {
    tree = factory.createTreeFromText(tree_xml());
  }
  catch (const std::exception& e)
  {
    std::cerr << "tree build failed: " << e.what() << "\n";
    return 3;
  }

  const auto tick_period = std::chrono::milliseconds(10);
  const auto start = clock_t_::now();
  const auto deadline = start + std::chrono::milliseconds(3000);

  BT::NodeStatus status = BT::NodeStatus::IDLE;
  long ticks = 0;

  while (true)
  {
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

  // Render telemetry.
  std::ostringstream grasped;
  for (size_t i = 0; i < g_world.grasped_ids.size(); ++i)
  {
    if (i > 0) grasped << ",";
    grasped << g_world.grasped_ids[i];
  }
  if (g_world.grasped_ids.empty()) grasped << "-";

  std::ostringstream placed;
  for (size_t i = 0; i < g_world.placed.size(); ++i)
  {
    if (i > 0) placed << ",";
    placed << g_world.placed[i].first << ":" << g_world.placed[i].second;
  }
  if (g_world.placed.empty()) placed << "-";

  std::ostringstream reports;
  for (size_t i = 0; i < g_world.reports.size(); ++i)
  {
    if (i > 0) reports << ",";
    reports << g_world.reports[i].first << ":"
            << (g_world.reports[i].second ? "1" : "0");
  }
  if (g_world.reports.empty()) reports << "-";

  const auto elapsed = std::chrono::duration_cast<std::chrono::milliseconds>(
                           clock_t_::now() - start)
                           .count();

  std::cout << "config=" << config_name
            << " status=" << BT::toStr(status)
            << " grasped=" << grasped.str()
            << " placed=" << placed.str()
            << " reports=" << reports.str()
            << " navigated_count=" << g_world.navigated_to.size()
            << " ticks=" << ticks
            << " elapsed_ms=" << elapsed
            << "\n";
  return 0;
}
