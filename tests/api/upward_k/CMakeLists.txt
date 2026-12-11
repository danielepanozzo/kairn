# The tests of <kairn/upward_k.hpp>, the round-up interval of K limbs, K = 3 and K >= 5, over the
# generic kernels of kairn/gen/upward_generic.hpp (docs/concepts/upward.md, "Any number of limbs";
# docs/developer/design/upward-k.md), labels upward and api, in the quick tier; registered when
# KAIRN_UPWARD_TESTS is on, with GCC- and Clang-style compilers only (../CMakeLists.txt): the header
# refuses MSVC, as for two and four limbs. Requires the rounding mode upward set by
# kairn::upward::Scope and the options of docs/concepts/upward.md (GCC and Clang -frounding-math):
# every program here links kairn::upward, which adds them, but api.upward_k.self_test.without_options.
#
# - api.upward_k.check.K<K>, .float.K<K> for K = 3, 5, 6 and 8, and .numbers, .checked, .avx2 at K = 3
#   and 5: the exact checks of the type (check.cpp, exact arithmetic in ../upward2/exact.hpp): every
#   operation and function on arrays, on random operands of twenty-two classes and on every pair of
#   special values, gives a canonical result that contains the exact range (the generic kernels'
#   statements; no bound of the width is stated, and the excess is printed); the functions on arrays
#   give the operators' results bit for bit; the compositions give their kernels' results one at a
#   time bit for bit; the members (bounds, predicates, width, radius, the conversions to and from one,
#   two and four limbs, another K and the default type); with the build's flags, the two-number form
#   forced, in a checked build (KAIRN_CHECKS 1, which must report nothing on canonical operands), and,
#   on x86-64 where the build's flags do not give AVX2 and the compiler can, built for AVX2.
# - api.upward_k.self_test, .numbers, .checked, .avx2, .without_options: kairn::upward::self_test(),
#   which runs the checks of two, four and K limbs (K = 3 and 5), for double and float, when
#   kairn/upward_k.hpp is included (../upward/self_test.cpp built with UPWARD_TEST_K_LIMBS), passes
#   and restores the caller's state; in the same forms; and with Clang built without the options.
# - api.upward_k.units: a scope in one file and the operations in another (../upward/units_a.cpp
#   with units_b.cpp here, five limbs), the probes of api.upward.units on the heads of the results.
# - api.upward_k.checks, .checks.off: the reports of a checked build (checks.cpp) and none without,
#   at K = 3 and 5, for double and float.
# - api.example.concepts_upward_k, .contract-off, .contract-on, .contract-fast: the example of the
#   section "Any number of limbs" of docs/concepts/upward.md (docs/examples/cpp/concepts_upward_k.cpp),
#   with the build's flags and under each contraction setting; what it prints must be the text the
#   page shows (../example_output.cmake).
# - api.upward_k.reject.*: what must not compile (reject.cpp, through ../compile_fail.cmake): what the
#   type does not have, the cap on K and the precision condition, the conversions and the mixed
#   operations (with one and four limbs, another K, the default type and the other format), and,
#   against a copy of the headers in which the generic kernels are unverified
#   (../upward/reject_fixture.cmake), an operation written without the marker; and against a copy in
#   which only one of them is, every other operation written without it; api.upward_k.reject.float.*,
#   the same cases with float limbs where float has code of its own to refuse with.
#
# The generic kernels themselves are tested by crosscheck.compiled.upward_k.K<K> and
# objcode.upward_k.K<K> (../../CMakeLists.txt), and by the generator's suite (gen/tests).
find_package(Threads REQUIRED)

function(_kairn_upward_k_program target)
  add_executable(${target} ${ARGN})
  target_link_libraries(${target} PRIVATE kairn::upward kairn::fma)
  target_compile_options(${target} PRIVATE ${_api_warnings})
endfunction()

# The forms: the build's flags, the two-number form forced, and AVX2 as in ../upward/CMakeLists.txt.
set(_upward_k_forms build numbers)
set(_upward_k_form_build_options "")
set(_upward_k_form_numbers_options -DKAIRN_UPWARD_FORM=KAIRN_UPWARD_FORM_NUMBERS)
if(_api_packed_avx2)
  list(APPEND _upward_k_forms avx2)
  set(_upward_k_form_avx2_options ${_isa_option})
endif()

# The exact checks: 20 000 cases per class on two threads (docs/developer/testing.md gives the times;
# the full tier's full.api.upward_k.check.* run more), K = 3, 5, 6 and 8 with the build's flags, and
# the other forms and a checked build at K = 3 and 5.
foreach(_form IN LISTS _upward_k_forms ITEMS checked)
  set(_suffix "")
  set(_ks 3 5)
  if(_form STREQUAL "build")
    set(_ks 3 5 6 8)
  else()
    set(_suffix ".${_form}")
  endif()
  foreach(_k IN LISTS _ks)
    foreach(_limb IN ITEMS double float)
      if(_limb STREQUAL "double")
        set(_check_target kairn-api-upward-k-check-k${_k}-${_form})
        set(_check_test api.upward_k.check.K${_k}${_suffix})
      else()
        set(_check_target kairn-api-upward-k-check-float-k${_k}-${_form})
        set(_check_test api.upward_k.check.float.K${_k}${_suffix})
      endif()
      _kairn_upward_k_program(${_check_target} check.cpp)
      target_link_libraries(${_check_target} PRIVATE Threads::Threads)
      target_compile_definitions(${_check_target} PRIVATE KAIRN_TEST_K=${_k})
      if(_limb STREQUAL "float")
        target_compile_definitions(${_check_target} PRIVATE KAIRN_TEST_FLOAT)
      endif()
      if(_form STREQUAL "checked")
        target_compile_definitions(${_check_target} PRIVATE KAIRN_CHECKS=1)
      else()
        target_compile_options(${_check_target} PRIVATE ${_upward_k_form_${_form}_options})
      endif()
      add_test(NAME ${_check_test} COMMAND ${_check_target} 20000 20261210 2)
      set_tests_properties(${_check_test} PROPERTIES PROCESSORS 2)
    endforeach()
  endforeach()

  _kairn_upward_k_program(kairn-api-upward-k-self-test-${_form} ../upward/self_test.cpp)
  target_compile_definitions(kairn-api-upward-k-self-test-${_form} PRIVATE UPWARD_TEST_K_LIMBS)
  if(_form STREQUAL "checked")
    target_compile_definitions(kairn-api-upward-k-self-test-${_form} PRIVATE KAIRN_CHECKS=1)
  else()
    target_compile_options(kairn-api-upward-k-self-test-${_form} PRIVATE ${_upward_k_form_${_form}_options})
  endif()
  add_test(NAME api.upward_k.self_test${_suffix} COMMAND kairn-api-upward-k-self-test-${_form})
endforeach()
# Without the options: kairn::kairn, not kairn::upward, with Clang only (GCC refuses the header
# without them); a release build, since a checked build's scopes report the file.
if(CMAKE_CXX_COMPILER_ID MATCHES "Clang")
  add_executable(kairn-api-upward-k-self-test-without-options ../upward/self_test.cpp)
  target_link_libraries(kairn-api-upward-k-self-test-without-options PRIVATE kairn::kairn kairn::fma)
  target_compile_definitions(kairn-api-upward-k-self-test-without-options PRIVATE KAIRN_CHECKS=0
    UPWARD_TEST_WITHOUT_OPTIONS UPWARD_TEST_K_LIMBS)
  target_compile_options(kairn-api-upward-k-self-test-without-options PRIVATE ${_api_warnings})
  add_test(NAME api.upward_k.self_test.without_options COMMAND kairn-api-upward-k-self-test-without-options)
endif()

# The scope in one file, the operations in another; KAIRN_CHECKS 0, since some probes run an
# operation outside any scope on purpose.
_kairn_upward_k_program(kairn-api-upward-k-units ../upward/units_a.cpp units_b.cpp)
target_include_directories(kairn-api-upward-k-units PRIVATE ../upward)
target_compile_definitions(kairn-api-upward-k-units PRIVATE KAIRN_CHECKS=0 UPWARD_TEST_K_LIMBS)
add_test(NAME api.upward_k.units COMMAND kairn-api-upward-k-units)

_kairn_upward_k_program(kairn-api-upward-k-checks checks.cpp)
target_compile_definitions(kairn-api-upward-k-checks PRIVATE KAIRN_CHECKS=1)
add_test(NAME api.upward_k.checks COMMAND kairn-api-upward-k-checks)
_kairn_upward_k_program(kairn-api-upward-k-checks-off checks.cpp)
target_compile_definitions(kairn-api-upward-k-checks-off PRIVATE KAIRN_CHECKS=0 KAIRN_TEST_CHECKS_OFF)
add_test(NAME api.upward_k.checks.off COMMAND kairn-api-upward-k-checks-off)

# The example of the concept page, as api.example.concepts_upward4 (../upward4/CMakeLists.txt).
foreach(_variant IN ITEMS build contract-off contract-on contract-fast)
  set(_suffix "")
  set(_option "")
  if(NOT _variant STREQUAL "build")
    set(_suffix ".${_variant}")
    string(REPLACE "contract-" "-ffp-contract=" _option "${_variant}")
  endif()
  _kairn_upward_k_program(kairn-example-concepts-upward-k-${_variant}
    "${PROJECT_SOURCE_DIR}/docs/examples/cpp/concepts_upward_k.cpp")
  target_compile_options(kairn-example-concepts-upward-k-${_variant} PRIVATE ${_option})
  add_test(NAME api.example.concepts_upward_k${_suffix}
    COMMAND "${CMAKE_COMMAND}" "-DPROGRAM=$<TARGET_FILE:kairn-example-concepts-upward-k-${_variant}>"
      "-DEXPECTED=${PROJECT_SOURCE_DIR}/docs/examples/cpp/concepts_upward_k.txt"
      -P "${CMAKE_CURRENT_SOURCE_DIR}/../example_output.cmake")
  set_tests_properties(api.example.concepts_upward_k${_suffix} PROPERTIES LABELS "example;concepts")
endforeach()

get_property(_upward_k_programs DIRECTORY PROPERTY TESTS)
set_tests_properties(${_upward_k_programs} PROPERTIES TIMEOUT 120)

# What must not compile (reject.cpp), with the option of kairn::upward in both compilations, as a
# program builds it.
get_target_property(_upward_k_option kairn::upward INTERFACE_COMPILE_OPTIONS)
list(JOIN _upward_k_option "|" _upward_k_option)
set(_upward_k_reject_sysroot "")
if(CMAKE_OSX_SYSROOT)
  set(_upward_k_reject_sysroot "-DSYSROOT=${CMAKE_OSX_SYSROOT}")
endif()
# With _upward_k_float set, the float twin: KAIRN_TEST_FLOAT defined (the cases' limb type float),
# the test named api.upward_k.reject.float.<name>.
function(_kairn_upward_k_reject name case expect)
  set(_script "${CMAKE_CURRENT_SOURCE_DIR}/../compile_fail.cmake")
  set(_extra ${ARGN})
  if(_extra)
    set(_script "${CMAKE_CURRENT_SOURCE_DIR}/../upward/reject_fixture.cmake")
  endif()
  set(_common "${_api_fma_bars}|${_upward_k_option}")
  if(_upward_k_float)
    set(_common "${_common}|-DKAIRN_TEST_FLOAT")
    set(name "float.${name}")
  endif()
  add_test(NAME api.upward_k.reject.${name}
    COMMAND "${CMAKE_COMMAND}" "-DCXX=${CMAKE_CXX_COMPILER}" "-DSTYLE=${_api_style}" "-DINCLUDE=${_api_include}"
      "-DSOURCE=${CMAKE_CURRENT_SOURCE_DIR}/reject.cpp" "-DCASE=${case}"
      "-DCOMMON=${_common}" "-DEXPECT=${expect}" ${_upward_k_reject_sysroot} ${_extra}
      -P "${_script}")
  set_tests_properties(api.upward_k.reject.${name} PROPERTIES TIMEOUT 300 LABELS reject)
endfunction()
foreach(_case_name IN ITEMS "1:no_division:has no division" "2:no_division_assign:has no division"
                            "3:no_sqrt:has no square root" "4:no_comparison:has no comparison"
                            "5:no_relation:has no relation" "6:no_member:has no membership"
                            "7:no_hull:has no hull" "8:no_contains:has no contains"
                            "9:no_is_whole:has no is_whole" "10:no_to_interval_member:does not exist"
                            "11:no_arrays_neg:no function on arrays negates"
                            "12:no_arrays_number:no function on arrays adds a number"
                            "13:needs_upward_k:include kairn/upward_k.hpp"
                            "14:above_the_cap:above KAIRN_UPWARD_MAX_LIMBS"
                            "15:float_precision:too large for T")
  string(REPLACE ":" ";" _triple "${_case_name}")
  list(GET _triple 0 _case)
  list(GET _triple 1 _name)
  list(GET _triple 2 _expect)
  _kairn_upward_k_reject(${_name} ${_case} "${_expect}")
endforeach()
set(_upward_k_unmarked "proved|invalid operands|invalid argument type|no match|constraints")
# The cases 16 to 40 with double limbs (_upward_k_float off) and with float limbs (KAIRN_TEST_FLOAT),
# and 13 and 14 with float limbs too; each fixture in a directory of its own, as the tests run in
# parallel.
foreach(_upward_k_float IN ITEMS OFF ON)
  set(_fixture "${CMAKE_CURRENT_BINARY_DIR}/unverified-fixture")
  if(_upward_k_float)
    set(_fixture "${_fixture}/float")
    _kairn_upward_k_reject(needs_upward_k 13 "include kairn/upward_k.hpp")
    _kairn_upward_k_reject(above_the_cap 14 "above KAIRN_UPWARD_MAX_LIMBS")
  endif()
  _kairn_upward_k_reject(no_constructor_from_default 16 "has no constructor from")
  _kairn_upward_k_reject(implicit_from_one_limb 17 "${_api_no_conversion}")
  _kairn_upward_k_reject(implicit_to_one_limb 18 "${_api_no_conversion}")
  _kairn_upward_k_reject(implicit_from_four_limbs 19 "${_api_no_conversion}")
  _kairn_upward_k_reject(implicit_to_four_limbs 20 "${_api_no_conversion}")
  _kairn_upward_k_reject(implicit_between_k 21 "${_api_no_conversion}")
  _kairn_upward_k_reject(mixed_one_limb 22 "${_api_no_operator}")
  _kairn_upward_k_reject(mixed_four_limbs 23 "${_api_no_operator}")
  _kairn_upward_k_reject(mixed_k 24 "${_api_no_operator}")
  _kairn_upward_k_reject(mixed_default 25 "${_api_no_operator}")
  foreach(_case_name IN ITEMS 26:sum 27:difference 28:product 29:sum_number 30:product_number
                              31:number_minus 32:negation 33:square 34:width 35:radius 36:arrays)
    string(REPLACE ":" ";" _pair "${_case_name}")
    list(GET _pair 0 _case)
    list(GET _pair 1 _name)
    _kairn_upward_k_reject(unverified.${_name} ${_case} "${_upward_k_unmarked}"
      "-DUPWARD_FIXTURE=${_fixture}/${_name}" "-DUPWARD_HEADER=upward_generic.hpp")
  endforeach()
  _kairn_upward_k_reject(unverified_only.upward_add_num_k 37 "${_upward_k_unmarked}"
    "-DUPWARD_FIXTURE=${_fixture}/only-upward_add_num_k" "-DUPWARD_ONLY=upward_add_num_k"
    "-DUPWARD_HEADER=upward_generic.hpp")
  _kairn_upward_k_reject(mixed_formats 38 "${_api_no_operator}")
  _kairn_upward_k_reject(convert_formats 39 "${_api_no_constructor}")
  _kairn_upward_k_reject(arrays_formats 40 "${_api_no_function}")
endforeach()

get_property(_upward_k_tests DIRECTORY PROPERTY TESTS)
set_property(TEST ${_upward_k_tests} APPEND PROPERTY LABELS "api;upward;quick")
