# A throwaway measurement for docs/developer/design/upward-multi.md ("The four-limb fallback"): the
# experimental four-limb interval rounded upward with fallbacks built from operations of the kernel IR
# in place of its exact integer cold path (fallback_study.cpp). EXPERIMENTAL, NOT VERIFIED, not a
# check and not part of the library; a project of its own:
#
#   cmake -S experiments/upward4-fallback -B build-x4f -DCMAKE_BUILD_TYPE=Release
#   cmake --build build-x4f
#   build-x4f/x4-fallback 200000 8        # cases per class, threads
#
# The page's figures: 200 000 cases per class, Apple clang 21 at -O2 on an Apple M3 Max (2026-12-08).
# Requires the rounding mode upward set by kairn::upward::Scope and -frounding-math, as the checks.
cmake_minimum_required(VERSION 3.20)
project(kairn_upward4_fallback CXX)

set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)
set(_root "${CMAKE_CURRENT_SOURCE_DIR}/../..")
find_package(Threads REQUIRED)

add_executable(x4-fallback fallback_study.cpp)
target_include_directories(x4-fallback PRIVATE "${_root}/include"
                           "${_root}/experiments/upward4/include" "${_root}/experiments/upward4/tests"
                           "${CMAKE_CURRENT_SOURCE_DIR}")
target_link_libraries(x4-fallback PRIVATE Threads::Threads)
target_compile_definitions(x4-fallback PRIVATE KAIRN_EXPERIMENTAL_UNVERIFIED)
set(_flags -O2 -frounding-math -Wall -Wextra)
if(CMAKE_SYSTEM_PROCESSOR MATCHES "^(x86_64|AMD64|amd64)$")
  list(APPEND _flags -mavx2 -mfma)
endif()
target_compile_options(x4-fallback PRIVATE ${_flags})
