cmake_minimum_required(VERSION 3.16)
project(bt_cpp_scenario_1 CXX)

set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_EXPORT_COMPILE_COMMANDS ON)

# BehaviorTree.CPP is installed via ros-jazzy-behaviortree-cpp.
# The ROS package ships a standard CMake config at
# /opt/ros/jazzy/share/behaviortree_cpp/cmake/.
if(NOT CMAKE_PREFIX_PATH)
  set(CMAKE_PREFIX_PATH "/opt/ros/jazzy")
endif()

find_package(behaviortree_cpp REQUIRED)

add_executable(scenario_1 main.cpp)
target_link_libraries(scenario_1 PRIVATE behaviortree_cpp::behaviortree_cpp)
target_compile_options(scenario_1 PRIVATE -Wall -Wextra -Wpedantic)

add_executable(scenario_2 scenario_2.cpp)
target_link_libraries(scenario_2 PRIVATE behaviortree_cpp::behaviortree_cpp)
target_compile_options(scenario_2 PRIVATE -Wall -Wextra -Wpedantic)

add_executable(scenario_3 scenario_3.cpp)
target_link_libraries(scenario_3 PRIVATE behaviortree_cpp::behaviortree_cpp)
target_compile_options(scenario_3 PRIVATE -Wall -Wextra -Wpedantic)
