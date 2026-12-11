cmake_minimum_required(VERSION 3.18...3.21)
project(kairn_consume CXX)
add_subdirectory("${KAIRN_SOURCE_DIR}" kairn)
add_executable(consume ../consume.cpp)
target_link_libraries(consume PRIVATE kairn::kairn kairn::fma)
add_executable(consume_upward ../consume_upward.cpp)
target_link_libraries(consume_upward PRIVATE kairn::upward kairn::fma)
# The experimental four-limb number (EXPERIMENTAL, NOT VERIFIED, opt-in).
add_executable(consume_expansion4 ../consume_expansion4.cpp)
target_link_libraries(consume_expansion4 PRIVATE kairn::kairn kairn::fma)
# The round-up intervals of two and four limbs: their headers refuse MSVC (and clang-cl is not
# tested with them).
if(NOT MSVC)
  add_executable(consume_upward2 ../consume_upward2.cpp)
  target_link_libraries(consume_upward2 PRIVATE kairn::upward kairn::fma)
  add_executable(consume_upward4 ../consume_upward4.cpp)
  target_link_libraries(consume_upward4 PRIVATE kairn::upward kairn::fma)
endif()
