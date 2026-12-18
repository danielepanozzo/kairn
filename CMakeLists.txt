# Kairn is header-only: the library is the INTERFACE target kairn::kairn, which adds include/ to
# the include path and requires C++20. Building it as a client never needs Python or Rocq
# (docs/developer/architecture.md).
#
#   cmake -S . -B build && cmake --build build && ctest --test-dir build --output-on-failure
#
# A client uses it through add_subdirectory or FetchContent, or through find_package(kairn) after
# cmake --install. On x86-64 the kernels need hardware FMA, which kairn::kairn does not enable:
# a client compiles for such a CPU, or also links kairn::fma (cmake/kairn_fma.cmake). Added by
# another project, Kairn adds no install rule unless KAIRN_INSTALL is on, and its configuration
# prints its notice about FMA at the VERBOSE log level only (a warning, when kairn::fma can enable
# no FMA, is still printed, and so are the lines of its tests if the project asks for them).
#
# A project that uses Kairn needs CMake 3.18; Kairn's own tests and benchmarks need 3.21.
cmake_minimum_required(VERSION 3.18...3.21)

# 0.15.0: the development line with the opt-in round-up interval, kairn/upward.hpp, after Milestone
# 2 and the changes decided at its review, and its intervals of two, four and any number of limbs,
# kairn/upward2.hpp, kairn/upward4.hpp and kairn/upward_k.hpp (since 0.10.0), of float and double,
# with every kernel proved; the experimental interval headers of kairn/experimental/ were removed in
# 0.7.0, and the directory holds kairn/experimental/expansion4.hpp since 0.9.0, the experimental
# number of four limbs, opt-in, NOT VERIFIED at first and PARTLY VERIFIED since 0.12.0 (its sum and
# difference proved); since 0.11.0 the exact operations of the first stage of a reference interval
# library's operation list on every type, since 0.13.0 the proved division, reciprocal and square
# root of two limbs, since 0.14.0 those of the intervals and balls of one limb, and since 0.15.0
# those of the intervals and balls of two limbs and of the round-up intervals of one and two limbs
# (include/kairn/version.hpp says what each version has); not a release.
project(kairn
  VERSION 0.15.0
  DESCRIPTION "Floating-point expansions with interval and ball arithmetic"
  LANGUAGES CXX)

# PROJECT_IS_TOP_LEVEL is set by project() since CMake 3.21; before that, the same test by hand.
if(NOT DEFINED PROJECT_IS_TOP_LEVEL)
  if(CMAKE_SOURCE_DIR STREQUAL PROJECT_SOURCE_DIR)
    set(PROJECT_IS_TOP_LEVEL ON)
  else()
    set(PROJECT_IS_TOP_LEVEL OFF)
  endif()
endif()

option(KAIRN_BUILD_TESTS "Register Kairn's tests with ctest" ${PROJECT_IS_TOP_LEVEL})
option(KAIRN_INSTALL "Add Kairn's install rules (its headers and CMake package) to cmake --install"
  ${PROJECT_IS_TOP_LEVEL})
option(KAIRN_BUILD_BENCHMARKS "Build the benchmark harness of bench/ (not part of the library)" OFF)

# Built on its own, Kairn is built for testing, and its tests mean most with optimization on: the
# contraction tests check what an optimizer may do to the kernels (tests/CMakeLists.txt).
get_property(_kairn_multi_config GLOBAL PROPERTY GENERATOR_IS_MULTI_CONFIG)
if(PROJECT_IS_TOP_LEVEL AND NOT _kairn_multi_config AND NOT CMAKE_BUILD_TYPE)
  set(CMAKE_BUILD_TYPE Release CACHE STRING "Build type (Kairn's default: Release)" FORCE)
endif()

include(GNUInstallDirs)
include(CMakePackageConfigHelpers)

# include/kairn/version.hpp is committed, so that a client that only adds include/ to its include
# path has it too. It must state the version above.
set(_kairn_version_header "${PROJECT_SOURCE_DIR}/include/kairn/version.hpp")
set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS "${_kairn_version_header}")
file(READ "${_kairn_version_header}" _kairn_version_text)
foreach(_part MAJOR MINOR PATCH STRING)
  if(_part STREQUAL "STRING")
    set(_expected "\"${PROJECT_VERSION}\"")
  else()
    set(_expected "${PROJECT_VERSION_${_part}}")
  endif()
  string(REGEX MATCH "#define KAIRN_VERSION_${_part} ([^\r\n]*)" _match "${_kairn_version_text}")
  if(NOT _match OR NOT CMAKE_MATCH_1 STREQUAL _expected)
    message(FATAL_ERROR "include/kairn/version.hpp must define KAIRN_VERSION_${_part} as "
      "${_expected}, the version in CMakeLists.txt")
  endif()
endforeach()

add_library(kairn INTERFACE)
add_library(kairn::kairn ALIAS kairn)
target_include_directories(kairn INTERFACE
  "$<BUILD_INTERFACE:${PROJECT_SOURCE_DIR}/include>"
  "$<INSTALL_INTERFACE:${CMAKE_INSTALL_INCLUDEDIR}>")
target_compile_features(kairn INTERFACE cxx_std_20)

# kairn::fma: the option that gives the kernels hardware FMA, for targets that want Kairn to choose
# it (cmake/kairn_fma.cmake). kairn::kairn itself never changes the instruction set. The line that
# says which option it adds is a notice of Kairn's own build: added by another project, Kairn
# writes it at the VERBOSE log level only.
include("${PROJECT_SOURCE_DIR}/cmake/kairn_fma.cmake")
if(PROJECT_IS_TOP_LEVEL)
  kairn_define_fma_target("${PROJECT_SOURCE_DIR}/include" GLOBAL)
else()
  kairn_define_fma_target("${PROJECT_SOURCE_DIR}/include" GLOBAL VERBOSE)
endif()

# kairn::upward: kairn::kairn and the option of <kairn/upward.hpp>, the round-up interval, which
# requires the rounding mode upward set by kairn::upward::Scope and the options of
# docs/concepts/upward.md (GCC and Clang -frounding-math, MSVC /fp:strict); cmake/kairn_upward.cmake.
# kairn::kairn never gains that option.
include("${PROJECT_SOURCE_DIR}/cmake/kairn_upward.cmake")
kairn_define_upward_target(GLOBAL)

# Installation: the headers, a package configuration with a version file under share/cmake/kairn,
# where find_package(kairn) looks, and the license under share/licenses/kairn. Nothing in it
# depends on the architecture: the installed configuration chooses kairn::fma's option with the
# client's compiler. No installed file derives from the third-party proofs of proofs/third_party/
# (the headers are generated from Kairn's own kernel descriptions), so their notices stay there.
# Only with KAIRN_INSTALL, on by default when Kairn is the top-level project: a project that adds
# Kairn with add_subdirectory or FetchContent installs its own files, not Kairn's, unless it asks.
if(KAIRN_INSTALL)
  set(_kairn_cmake_dir "${CMAKE_INSTALL_DATADIR}/cmake/kairn")

  install(TARGETS kairn EXPORT kairnTargets)
  install(DIRECTORY include/ DESTINATION "${CMAKE_INSTALL_INCLUDEDIR}" PATTERN ".*" EXCLUDE)
  install(EXPORT kairnTargets NAMESPACE kairn:: DESTINATION "${_kairn_cmake_dir}")
  install(FILES LICENSE DESTINATION "${CMAKE_INSTALL_DATADIR}/licenses/kairn")

  configure_package_config_file(cmake/kairnConfig.cmake.in
    "${PROJECT_BINARY_DIR}/kairnConfig.cmake"
    INSTALL_DESTINATION "${_kairn_cmake_dir}"
    PATH_VARS CMAKE_INSTALL_INCLUDEDIR)
  # Before 1.0 a minor version may change the interface, so only the same MAJOR.MINOR is accepted.
  write_basic_package_version_file("${PROJECT_BINARY_DIR}/kairnConfigVersion.cmake"
    COMPATIBILITY SameMinorVersion
    ARCH_INDEPENDENT)
  install(FILES
    "${PROJECT_BINARY_DIR}/kairnConfig.cmake"
    "${PROJECT_BINARY_DIR}/kairnConfigVersion.cmake"
    cmake/kairn_fma.cmake
    cmake/kairn_upward.cmake
    DESTINATION "${_kairn_cmake_dir}")
endif()

if((KAIRN_BUILD_TESTS OR KAIRN_BUILD_BENCHMARKS) AND CMAKE_VERSION VERSION_LESS 3.21)
  message(FATAL_ERROR "Kairn's tests and benchmarks need CMake 3.21 or later (this is "
    "${CMAKE_VERSION}); the library itself needs 3.18. Configure with -DKAIRN_BUILD_TESTS=OFF "
    "to use the library only.")
endif()

if(KAIRN_BUILD_TESTS)
  enable_testing()
  add_subdirectory(tests)
endif()

if(KAIRN_BUILD_BENCHMARKS)
  add_subdirectory(bench)
endif()
