# The tests of the experimental four-limb number, Expansion<T, 4> of
# include/kairn/experimental/expansion4.hpp (docs/concepts/experimental.md): EXPERIMENTAL, PARTLY
# VERIFIED, opt-in. The bounds of its sum and difference are proved (add_4_4 and sub_4_4 of
# gen/claims.json, status proved), those of its product and square are not (mul_4_4 and sqr_4,
# unverified); these tests are exact checks on the cases they run, not proofs. Its kernels are also
# cross-checked by the oracle as every kernel is (../CMakeLists.txt:
# crosscheck.compiled.KERNEL.FORMAT, and in the full tier the interpreter on toy formats and the
# emulated formats), and the header's operators through the runner of the public interface
# (../api/runner.cpp, api.oracle.KERNEL.FORMAT). Label experimental, in the quick tier
# (../CMakeLists.txt, "The two tiers") and, through _kairn_experimental_full_tier below, in the
# full tier (../full/CMakeLists.txt, full.experimental.*). Registered when KAIRN_EXPERIMENTAL_TESTS
# is on (the default). Every program defines KAIRN_EXPERIMENTAL_UNVERIFIED, the opt-in, links
# kairn::kairn and kairn::fma, and is built with the warnings of Kairn's tests as errors.
#
# The quick tier:
#
# - experimental.expansion4.check: the exact checks (check.cpp, which says what it checks), with the
#   build's flags, on KAIRN_EXPERIMENTAL_QUICK_CASES cases of each class of operands, seed 1: every
#   result of the operators and functions, with float and double limbs, against the exact result
#   computed in integer arithmetic; the special values; the comparisons against the exact sign of
#   the difference, two normalized forms of one value included, with <=>, min and max; the
#   conversions; the exact operations (the integer roundings, sign, ldexp and half, to_down and
#   to_up, the classification functions), on a quarter of the cases, against the exact results;
#   the constants of std::numeric_limits.
# - experimental.headers (headers.cmake): every header of include/kairn/experimental/ starts with
#   a banner, NOT VERIFIED or PARTLY VERIFIED, and the guard of the opt-in; nothing of the library
#   includes one or defines the opt-in; every kernel such a header calls that no other header calls
#   is unverified in gen/claims.json, or proved and named in the banner of a header PARTLY
#   VERIFIED, which must also have an unverified one; its reference page says which, and that the
#   kernel is experimental.
# - experimental.opt_in.expansion4 (opt_in.cpp, through ../api/compile_fail.cmake): the header
#   refuses to compile without KAIRN_EXPERIMENTAL_UNVERIFIED, with its message, and compiles with
#   it under the tests' warnings as errors, as a strict client compiles it.
# - experimental.example: the example of docs/concepts/experimental.md
#   (docs/examples/cpp/concepts_experimental.cpp), which checks its own results; what it prints must
#   be the text the page shows (../api/example_output.cmake).
# The consumer projects (../consume/) build a program that includes the header, installed or from
# the source tree (consume_expansion4.cpp).
#
# The full tier: the same checks at -O2 and at -O3 (with MSVC, the build's flags only), as built
# and with KAIRN_CHECKS 1 (every operand checked), on KAIRN_EXPERIMENTAL_CASES cases of each class,
# seed 2.

set(KAIRN_EXPERIMENTAL_QUICK_CASES 20000 CACHE STRING
  "Cases per class of operands of the quick tier's exact checks of the experimental header")
set(KAIRN_EXPERIMENTAL_CASES 200000 CACHE STRING
  "Cases per class of operands of the full tier's exact checks of the experimental header")

# _kairn_experimental_warnings(VAR): the tests' warnings, as errors.
function(_kairn_experimental_warnings var)
  if(_msvc_style)
    set(${var} /W4 /WX PARENT_SCOPE)
  else()
    set(${var} -Wall -Wextra -Wpedantic -Werror PARENT_SCOPE)
  endif()
endfunction()
_kairn_experimental_warnings(_experimental_warnings)

# _kairn_experimental_check(TARGET VARIANT LEVEL): the program TARGET of the exact checks, in the
# variant VARIANT (native, or checked: KAIRN_CHECKS 1), at LEVEL (O2 or O3; empty: the build's flags
# alone). A function, so that the full tier (../full/CMakeLists.txt) builds its programs the same
# way.
function(_kairn_experimental_check target variant level)
  add_executable(${target} "${PROJECT_SOURCE_DIR}/tests/experimental/check.cpp")
  target_link_libraries(${target} PRIVATE kairn::kairn kairn::fma)
  _kairn_experimental_warnings(_options)
  if(level)
    list(APPEND _options -${level})
  endif()
  target_compile_options(${target} PRIVATE ${_options})
  if(variant STREQUAL "checked")
    target_compile_definitions(${target} PRIVATE KAIRN_CHECKS=1)
  endif()
endfunction()

# _kairn_experimental_full_tier(): the full tier's programs and tests, full.experimental.expansion4.
# VARIANT.LEVEL (LEVEL build with MSVC-style compilers), registered in the directory that calls it
# (../full/).
function(_kairn_experimental_full_tier)
  if(_msvc_style)
    set(_levels build)
  else()
    set(_levels O2 O3)
  endif()
  foreach(_variant native checked)
    foreach(_level IN LISTS _levels)
      set(_flag ${_level})
      if(_level STREQUAL "build")
        set(_flag "")
      endif()
      set(_target kairn-experimental-expansion4-${_variant}-${_level})
      _kairn_experimental_check(${_target} ${_variant} "${_flag}")
      set(_name full.experimental.expansion4.${_variant}.${_level})
      add_test(NAME ${_name} COMMAND ${_target} ${KAIRN_EXPERIMENTAL_CASES} 2)
      set_tests_properties(${_name} PROPERTIES TIMEOUT 1200 LABELS "full;experimental")
    endforeach()
  endforeach()
endfunction()

# --- The quick tier ------------------------------------------------------------------------------

_kairn_experimental_check(kairn-experimental-expansion4 native "")
add_test(NAME experimental.expansion4.check
  COMMAND kairn-experimental-expansion4 ${KAIRN_EXPERIMENTAL_QUICK_CASES} 1)
set_tests_properties(experimental.expansion4.check PROPERTIES TIMEOUT 600)

add_test(NAME experimental.headers
  COMMAND "${CMAKE_COMMAND}" "-DSOURCE_DIR=${PROJECT_SOURCE_DIR}" -P "${CMAKE_CURRENT_SOURCE_DIR}/headers.cmake")

# The opt-in, through ../api/compile_fail.cmake: the front end only, with the options of
# kairn::fma and the tests' warnings as errors, so that the control is compiled as a strict client
# would compile it.
get_target_property(_fma kairn::fma INTERFACE_COMPILE_OPTIONS)
if(NOT _fma)
  set(_fma "")
endif()
list(JOIN _experimental_warnings "|" _common)
foreach(_option IN LISTS _fma)
  string(APPEND _common "|${_option}")
endforeach()
if(_msvc_style)
  set(_style msvc)
else()
  set(_style gnu)
endif()
set(_opt_in_common "-DCXX=${CMAKE_CXX_COMPILER}" -DSTYLE=${_style} "-DINCLUDE=${PROJECT_SOURCE_DIR}/include"
  "-DSOURCE=${CMAKE_CURRENT_SOURCE_DIR}/opt_in.cpp" "-DCOMMON=${_common}" "-DOPTIONS=")
if(CMAKE_OSX_SYSROOT)
  list(APPEND _opt_in_common "-DSYSROOT=${CMAKE_OSX_SYSROOT}")
endif()
add_test(NAME experimental.opt_in.expansion4
  COMMAND "${CMAKE_COMMAND}" ${_opt_in_common} -DCASE=1
    "-DEXPECT=kairn/experimental/expansion4\\.hpp is EXPERIMENTAL and PARTLY VERIFIED"
    -P "${PROJECT_SOURCE_DIR}/tests/api/compile_fail.cmake")

add_executable(kairn-experimental-example "${PROJECT_SOURCE_DIR}/docs/examples/cpp/concepts_experimental.cpp")
target_link_libraries(kairn-experimental-example PRIVATE kairn::kairn kairn::fma)
target_compile_options(kairn-experimental-example PRIVATE ${_experimental_warnings})
add_test(NAME experimental.example
  COMMAND "${CMAKE_COMMAND}" "-DPROGRAM=$<TARGET_FILE:kairn-experimental-example>"
    "-DEXPECTED=${PROJECT_SOURCE_DIR}/docs/examples/cpp/concepts_experimental.txt"
    -P "${PROJECT_SOURCE_DIR}/tests/api/example_output.cmake")

get_property(_tests DIRECTORY PROPERTY TESTS)
set_property(TEST ${_tests} APPEND PROPERTY LABELS "quick;experimental")
