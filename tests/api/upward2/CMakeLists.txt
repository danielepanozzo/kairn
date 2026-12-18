# The tests of <kairn/upward2.hpp>, the round-up interval of two limbs (docs/concepts/upward.md;
# docs/developer/design/upward-multi.md), labels upward and api, in the quick tier; registered when
# KAIRN_UPWARD_TESTS is on, with GCC- and Clang-style compilers only (../CMakeLists.txt): the header
# refuses MSVC, and clang-cl, which it does not refuse, has never been tested with it. Requires the
# rounding mode upward set by kairn::upward::Scope and the options of docs/concepts/upward.md (GCC and
# Clang -frounding-math): every program here links kairn::upward, which adds them, but
# api.upward2.self_test.without_options.
#
# - api.upward2.check, .numbers, .checked, .avx2: the exact checks of the type (check.cpp, exact
#   arithmetic in exact.hpp): every operation and function on arrays, on random operands of eleven
#   classes and on every pair of special values, gives a canonical result that contains the exact
#   range, within the width bound of its statement where the operands are bounded and the range
#   within 2^1022; the sum and the difference on arrays give the operators' results; the members
#   (bounds, predicates, width, radius, the conversions to and from one limb and the default type);
#   with the build's flags, the two-number form forced, in a checked build (KAIRN_CHECKS 1, which
#   must report nothing on canonical operands), and, on x86-64 where the build's flags do not give
#   AVX2 and the compiler can, built for AVX2, so that the functions on arrays run their AVX2 form.
#   api.upward2.check.float and .float.numbers, .float.checked, .float.avx2: the same of
#   kairn::upward::Interval<float, 2> (check.cpp built with KAIRN_TEST_FLOAT: binary32's constants,
#   classes and special values).
# - api.upward2.self_test, .numbers, .checked, .avx2, .without_options: kairn::upward::self_test(),
#   which runs the checks of two limbs, for double and float, when kairn/upward2.hpp is included
#   (../upward/self_test.cpp built with UPWARD_TEST_TWO_LIMBS), passes and restores the caller's
#   state; in the same forms; and with Clang built without the options, where it still passes and
#   advises that the file's own arithmetic ignores the mode.
# - api.upward2.units: a scope in one file and the operations in another (../upward/units_a.cpp
#   with units_b.cpp here), the probes of api.upward.units on the heads of the type's results.
# - api.upward2.checks, .checks.off: the reports of a checked build (checks.cpp) and none without,
#   for double and float.
# - api.example.concepts_upward2, .contract-off, .contract-on, .contract-fast: the example of the
#   section "Two limbs" of docs/concepts/upward.md (docs/examples/cpp/concepts_upward2.cpp), with the
#   build's flags and under each contraction setting, which checks its own results; what it prints
#   must be the text the page shows (../example_output.cmake).
# - api.upward2.reject.*: what must not compile (reject.cpp, through ../compile_fail.cmake): what the
#   type does not have, the conversions and mixed operations (with one limb, with the default type,
#   and between the two formats), and, against a copy of the headers in which kernels of
#   gen/upward2.hpp are unverified (../upward/reject_fixture.cmake), an operation written without the
#   marker; api.upward2.reject.float.*, the same cases with float limbs where float has code of its
#   own to refuse with (the conversions, the mixed operations, the marker).
#
# The kernels themselves are tested by crosscheck.compiled.upward2 and objcode.upward2
# (../../CMakeLists.txt).
find_package(Threads REQUIRED)

function(_kairn_upward2_program target)
  add_executable(${target} ${ARGN})
  target_link_libraries(${target} PRIVATE kairn::upward kairn::fma)
  target_compile_options(${target} PRIVATE ${_api_warnings})
endfunction()

# The forms: the build's flags, the two-number form forced, and AVX2 as in ../upward/CMakeLists.txt.
set(_upward2_forms build numbers)
set(_upward2_form_build_options "")
set(_upward2_form_numbers_options -DKAIRN_UPWARD_FORM=KAIRN_UPWARD_FORM_NUMBERS)
if(_api_packed_avx2)
  list(APPEND _upward2_forms avx2)
  set(_upward2_form_avx2_options ${_isa_option})
endif()

# The exact checks: 20 000 cases per class (a second or two on two threads, for double and for
# float; the full tier's full.api.upward2.check and .check.float run more), each form, and a checked
# build.
foreach(_form IN LISTS _upward2_forms ITEMS checked)
  set(_suffix "")
  if(NOT _form STREQUAL "build")
    set(_suffix ".${_form}")
  endif()
  # The double program, and the float one (KAIRN_TEST_FLOAT): api.upward2.check.float${_suffix}.
  foreach(_limb IN ITEMS double float)
    if(_limb STREQUAL "double")
      set(_check_target kairn-api-upward2-check-${_form})
      set(_check_test api.upward2.check${_suffix})
    else()
      set(_check_target kairn-api-upward2-check-float-${_form})
      set(_check_test api.upward2.check.float${_suffix})
    endif()
    _kairn_upward2_program(${_check_target} check.cpp)
    target_link_libraries(${_check_target} PRIVATE Threads::Threads)
    if(_limb STREQUAL "float")
      target_compile_definitions(${_check_target} PRIVATE KAIRN_TEST_FLOAT)
    endif()
    if(_form STREQUAL "checked")
      target_compile_definitions(${_check_target} PRIVATE KAIRN_CHECKS=1)
    else()
      target_compile_options(${_check_target} PRIVATE ${_upward2_form_${_form}_options})
    endif()
    add_test(NAME ${_check_test} COMMAND ${_check_target} 20000 20261209 2)
    set_tests_properties(${_check_test} PROPERTIES PROCESSORS 2)
  endforeach()

  _kairn_upward2_program(kairn-api-upward2-self-test-${_form} ../upward/self_test.cpp)
  target_compile_definitions(kairn-api-upward2-self-test-${_form} PRIVATE UPWARD_TEST_TWO_LIMBS)
  if(_form STREQUAL "checked")
    target_compile_definitions(kairn-api-upward2-self-test-${_form} PRIVATE KAIRN_CHECKS=1)
  else()
    target_compile_options(kairn-api-upward2-self-test-${_form} PRIVATE ${_upward2_form_${_form}_options})
  endif()
  add_test(NAME api.upward2.self_test${_suffix} COMMAND kairn-api-upward2-self-test-${_form})
endforeach()
# Without the options: kairn::kairn, not kairn::upward, with Clang only (GCC refuses the header
# without them); a release build, since a checked build's scopes report the file.
if(CMAKE_CXX_COMPILER_ID MATCHES "Clang")
  add_executable(kairn-api-upward2-self-test-without-options ../upward/self_test.cpp)
  target_link_libraries(kairn-api-upward2-self-test-without-options PRIVATE kairn::kairn kairn::fma)
  target_compile_definitions(kairn-api-upward2-self-test-without-options PRIVATE KAIRN_CHECKS=0
    UPWARD_TEST_WITHOUT_OPTIONS UPWARD_TEST_TWO_LIMBS)
  target_compile_options(kairn-api-upward2-self-test-without-options PRIVATE ${_api_warnings})
  add_test(NAME api.upward2.self_test.without_options COMMAND kairn-api-upward2-self-test-without-options)
endif()

# The scope in one file, the operations in another; KAIRN_CHECKS 0, since some probes run an
# operation outside any scope on purpose.
_kairn_upward2_program(kairn-api-upward2-units ../upward/units_a.cpp units_b.cpp)
target_include_directories(kairn-api-upward2-units PRIVATE ../upward)
target_compile_definitions(kairn-api-upward2-units PRIVATE KAIRN_CHECKS=0 UPWARD_TEST_TWO_LIMBS)
add_test(NAME api.upward2.units COMMAND kairn-api-upward2-units)

_kairn_upward2_program(kairn-api-upward2-checks checks.cpp)
target_compile_definitions(kairn-api-upward2-checks PRIVATE KAIRN_CHECKS=1)
add_test(NAME api.upward2.checks COMMAND kairn-api-upward2-checks)
_kairn_upward2_program(kairn-api-upward2-checks-off checks.cpp)
target_compile_definitions(kairn-api-upward2-checks-off PRIVATE KAIRN_CHECKS=0 KAIRN_TEST_CHECKS_OFF)
add_test(NAME api.upward2.checks.off COMMAND kairn-api-upward2-checks-off)

# The example of the concept page, as api.example.concepts_upward (../CMakeLists.txt).
foreach(_variant IN ITEMS build contract-off contract-on contract-fast)
  set(_suffix "")
  set(_option "")
  if(NOT _variant STREQUAL "build")
    set(_suffix ".${_variant}")
    string(REPLACE "contract-" "-ffp-contract=" _option "${_variant}")
  endif()
  _kairn_upward2_program(kairn-example-concepts-upward2-${_variant}
    "${PROJECT_SOURCE_DIR}/docs/examples/cpp/concepts_upward2.cpp")
  target_compile_options(kairn-example-concepts-upward2-${_variant} PRIVATE ${_option})
  add_test(NAME api.example.concepts_upward2${_suffix}
    COMMAND "${CMAKE_COMMAND}" "-DPROGRAM=$<TARGET_FILE:kairn-example-concepts-upward2-${_variant}>"
      "-DEXPECTED=${PROJECT_SOURCE_DIR}/docs/examples/cpp/concepts_upward2.txt"
      -P "${CMAKE_CURRENT_SOURCE_DIR}/../example_output.cmake")
  set_tests_properties(api.example.concepts_upward2${_suffix} PROPERTIES LABELS "example;concepts")
endforeach()

get_property(_upward2_programs DIRECTORY PROPERTY TESTS)
set_tests_properties(${_upward2_programs} PROPERTIES TIMEOUT 120)

# What must not compile (reject.cpp), with the option of kairn::upward in both compilations, as a
# program builds it.
get_target_property(_upward2_option kairn::upward INTERFACE_COMPILE_OPTIONS)
list(JOIN _upward2_option "|" _upward2_option)
set(_upward2_reject_sysroot "")
if(CMAKE_OSX_SYSROOT)
  set(_upward2_reject_sysroot "-DSYSROOT=${CMAKE_OSX_SYSROOT}")
endif()
# With _upward2_float set, the float twin: KAIRN_TEST_FLOAT defined (the cases' limb type float),
# the test named api.upward2.reject.float.<name>.
function(_kairn_upward2_reject name case expect)
  set(_script "${CMAKE_CURRENT_SOURCE_DIR}/../compile_fail.cmake")
  set(_extra ${ARGN})
  if(_extra)
    set(_script "${CMAKE_CURRENT_SOURCE_DIR}/../upward/reject_fixture.cmake")
  endif()
  set(_common "${_api_fma_bars}|${_upward2_option}")
  if(_upward2_float)
    set(_common "${_common}|-DKAIRN_TEST_FLOAT")
    set(name "float.${name}")
  endif()
  add_test(NAME api.upward2.reject.${name}
    COMMAND "${CMAKE_COMMAND}" "-DCXX=${CMAKE_CXX_COMPILER}" "-DSTYLE=${_api_style}" "-DINCLUDE=${_api_include}"
      "-DSOURCE=${CMAKE_CURRENT_SOURCE_DIR}/reject.cpp" "-DCASE=${case}"
      "-DCOMMON=${_common}" "-DEXPECT=${expect}" ${_upward2_reject_sysroot} ${_extra}
      -P "${_script}")
  set_tests_properties(api.upward2.reject.${name} PROPERTIES TIMEOUT 300 LABELS reject)
endfunction()
foreach(_case_name IN ITEMS "4:no_comparison:has no comparison"
                            "5:no_relation:has no relation" "6:no_member:has no membership"
                            "7:no_hull:has no hull" "8:no_contains:has no contains"
                            "9:no_is_whole:has no is_whole" "10:no_to_interval_member:does not exist"
                            "11:no_arrays_neg:no function on arrays negates"
                            "12:no_arrays_number:no function on arrays adds a number"
                            "13:no_three_limbs:K is 1" "14:needs_upward2:declared by kairn/upward2.hpp"
                            "15:no_constructor_from_default:has no constructor from"
                            # Stage S1: the operations of stage S1 two limbs do not have.
                            "34:no_is_singleton:has no is_singleton" "35:no_precedes:has no relation"
                            "36:no_floor:has no integer rounding" "37:no_magnitude:has no magnitude")
  string(REPLACE ":" ";" _triple "${_case_name}")
  list(GET _triple 0 _case)
  list(GET _triple 1 _name)
  list(GET _triple 2 _expect)
  _kairn_upward2_reject(${_name} ${_case} "${_expect}")
endforeach()
set(_upward2_unmarked "proved|invalid operands|invalid argument type|no match")
# The cases 16 to 33 with double limbs (_upward2_float off) and with float limbs (KAIRN_TEST_FLOAT),
# and 14 and 15 with float limbs too (the missing operations and case 13 do not depend on the limbs);
# each fixture in a directory of its own, as the tests run in parallel.
foreach(_upward2_float IN ITEMS OFF ON)
  set(_fixture "${CMAKE_CURRENT_BINARY_DIR}/unverified-fixture")
  if(_upward2_float)
    set(_fixture "${_fixture}/float")
    _kairn_upward2_reject(needs_upward2 14 "declared by kairn/upward2.hpp")
    _kairn_upward2_reject(no_constructor_from_default 15 "has no constructor from")
  endif()
  _kairn_upward2_reject(implicit_from_one_limb 16 "${_api_no_conversion}")
  _kairn_upward2_reject(implicit_to_one_limb 17 "${_api_no_conversion}")
  _kairn_upward2_reject(mixed_one_limb 18 "${_api_no_operator}")
  _kairn_upward2_reject(mixed_default 19 "${_api_no_operator}")
  # Stage S3: the quotient and the root mix no interval of one limb and no default interval.
  _kairn_upward2_reject(mixed_division 1 "${_api_no_operator}")
  _kairn_upward2_reject(mixed_division_assign 2 "no viable overloaded|${_api_no_operator}")
  _kairn_upward2_reject(sqrt_of_default 3 "${_api_no_call}")
  foreach(_case_name IN ITEMS 20:operator 21:make 22:member 23:arrays 24:from_interval 25:to_interval
                              26:from_one_limb 27:to_one_limb 28:width 29:negation)
    string(REPLACE ":" ";" _pair "${_case_name}")
    list(GET _pair 0 _case)
    list(GET _pair 1 _name)
    _kairn_upward2_reject(unverified.${_name} ${_case} "${_upward2_unmarked}"
      "-DUPWARD_FIXTURE=${_fixture}/${_name}" "-DUPWARD_HEADER=upward2.hpp")
  endforeach()
  _kairn_upward2_reject(unverified_only.upward_add_num_2 30 "${_upward2_unmarked}"
    "-DUPWARD_FIXTURE=${_fixture}/only-upward_add_num_2" "-DUPWARD_ONLY=upward_add_num_2"
    "-DUPWARD_HEADER=upward2.hpp")
  _kairn_upward2_reject(mixed_formats 31 "${_api_no_operator}")
  _kairn_upward2_reject(convert_formats 32 "${_api_no_constructor}")
  _kairn_upward2_reject(arrays_formats 33 "${_api_no_function}")
  # Stage S1: abs, min, less and is_common() without the marker in the copy of 20-29.
  foreach(_case_name IN ITEMS 38:abs 39:min 40:less 41:is_common)
    string(REPLACE ":" ";" _pair "${_case_name}")
    list(GET _pair 0 _case)
    list(GET _pair 1 _name)
    _kairn_upward2_reject(unverified.${_name} ${_case} "${_upward2_unmarked}"
      "-DUPWARD_FIXTURE=${_fixture}/${_name}" "-DUPWARD_HEADER=upward2.hpp")
  endforeach()
endforeach()

get_property(_upward2_tests DIRECTORY PROPERTY TESTS)
set_property(TEST ${_upward2_tests} APPEND PROPERTY LABELS "api;upward;quick")
