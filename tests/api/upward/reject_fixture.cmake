# A negative compile test of kairn/upward.hpp against a copy of the headers in which kernels of the
# round-up interval are marked unverified (../reject.cpp, cases 137 to 146): the headers are copied
# into UPWARD_FIXTURE with every kernel of kairn/gen/upward.hpp marked unverified, or with
# -DUPWARD_ONLY=a|b only those, so that the marker kairn::unverified is tested whatever the proofs
# say, and what another, proved kernel would let compile through a conversion is tested too; then
# ../compile_fail.cmake runs on the copy. Requires the rounding mode upward set by
# kairn::upward::Scope and the options of docs/concepts/upward.md (GCC and Clang -frounding-math,
# MSVC /fp:strict), which CMakeLists.txt gives to both compilations.
#
#   cmake <the variables of ../compile_fail.cmake> -DUPWARD_FIXTURE=DIR [-DUPWARD_ONLY=a|b]
#         [-DUPWARD_HEADER=upward2.hpp|upward4.hpp] [-DUPWARD_PROVE_OTHERS=1] -P reject_fixture.cmake
#
# The kernels' statuses are the specializations of kairn::gen::upward::bounds, one line each,
# `template <> struct K<double> { static constexpr bool proved = true; };` and its float twin, each
# marked: the double cases of a reject test read the one, its float twins the other. With
# -DUPWARD_HEADER=upward2.hpp, those of kairn/gen/upward2.hpp, the round-up interval of two limbs
# (../../upward2/reject.cpp); with -DUPWARD_HEADER=upward4.hpp, those of kairn/gen/upward4.hpp, four
# limbs (../../upward4/reject.cpp), likewise, whose kernels may all be
# unverified still (stage 1 of docs/developer/design/upward-k.md): marking every kernel unverified
# then changes nothing, and the copy is the header as generated. With -DUPWARD_PROVE_OTHERS=1 (with
# UPWARD_ONLY), every kernel of the header is first marked proved, as the landing of its proofs will
# mark it, so that what the other kernels would let compile once proved is tested before they are.
# With -DUPWARD_HEADER=upward_generic.hpp, the statuses of the generic kernels of K limbs
# (../../upward_k/reject.cpp): partial specializations on K, `template <int K> struct
# upward_add_k<double, K> {` and a line `static constexpr bool proved = CONDITION;`, each condition
# replaced by false (with UPWARD_ONLY, those of the kernels named).
cmake_minimum_required(VERSION 3.21)

foreach(_var INCLUDE UPWARD_FIXTURE)
  if(NOT DEFINED ${_var})
    message(FATAL_ERROR "reject_fixture.cmake: ${_var} is not set")
  endif()
endforeach()
if(NOT UPWARD_HEADER)
  set(UPWARD_HEADER upward.hpp)
endif()
# Each kernel has two specializations, double and float, in every header.
set(_formats 2)

file(REMOVE_RECURSE "${UPWARD_FIXTURE}")
file(COPY "${INCLUDE}/kairn" DESTINATION "${UPWARD_FIXTURE}")
set(_header "${UPWARD_FIXTURE}/kairn/gen/${UPWARD_HEADER}")
file(READ "${_header}" _text)
if(UPWARD_HEADER STREQUAL "upward_generic.hpp")
  set(_names "upward_[a-z0-9_]+")
  if(UPWARD_ONLY)
    set(_names "${UPWARD_ONLY}")   # a|b, an alternation of the regular expression
  endif()
  set(_status "struct (${_names})<(double|float), K> {\n    static constexpr bool proved = [^;\n]*")
  string(REGEX MATCHALL "${_status}" _found "${_text}")
  list(LENGTH _found _n)
  if(_n EQUAL 0)
    message(FATAL_ERROR "found no status of a generic kernel (${_names}) in ${_header}")
  endif()
  string(REGEX REPLACE "${_status}" "struct \\1<\\2, K> {\n    static constexpr bool proved = false" _text "${_text}")
  message(STATUS "marked ${_n} statuses of ${_header} unverified")
  file(WRITE "${_header}" "${_text}")
  set(INCLUDE "${UPWARD_FIXTURE}")
  include("${CMAKE_CURRENT_LIST_DIR}/../compile_fail.cmake")
  return()
endif()
# The patterns stop before the semicolon, which would split a match as a CMake list.
set(_proved "{ static constexpr bool proved = true")
set(_unverified "{ static constexpr bool proved = false")
if(UPWARD_PROVE_OTHERS)
  if(NOT UPWARD_ONLY)
    message(FATAL_ERROR "reject_fixture.cmake: UPWARD_PROVE_OTHERS needs UPWARD_ONLY")
  endif()
  string(REGEX MATCHALL "template <> struct upward_[a-z0-9_]+<(double|float)> ${_unverified}" _was "${_text}")
  string(REGEX REPLACE "template <> struct (upward_[a-z0-9_]+)<(double|float)> ${_unverified}"
    "template <> struct \\1<\\2> ${_proved}" _text "${_text}")
  list(LENGTH _was _n)
  message(STATUS "marked ${_n} unverified specializations of ${_header} proved")
endif()
if(UPWARD_ONLY)
  string(REPLACE "|" ";" _only "${UPWARD_ONLY}")
  foreach(_k IN LISTS _only)
    string(REGEX MATCHALL "template <> struct ${_k}<(double|float)> ${_proved}" _found "${_text}")
    list(LENGTH _found _n)
    if(NOT _n EQUAL _formats)
      message(FATAL_ERROR "could not find the ${_formats} proved specializations of ${_k} in ${_header}")
    endif()
    string(REGEX REPLACE "template <> struct ${_k}<(double|float)> ${_proved}"
      "template <> struct ${_k}<\\1> ${_unverified}" _text "${_text}")
  endforeach()
  string(REGEX MATCHALL "template <> struct upward_[a-z0-9_]+<(double|float)> ${_proved}" _left "${_text}")
  if(NOT _left)
    message(FATAL_ERROR "marking ${UPWARD_ONLY} unverified left no kernel of the round-up interval proved")
  endif()
else()
  string(REGEX MATCHALL "template <> struct upward_[a-z0-9_]+<(double|float)> ${_proved}" _all "${_text}")
  list(LENGTH _all _n)
  if(_n EQUAL 0)
    # A four-limb header whose kernels are all unverified (as before their proofs landed): the copy
    # is then the header as generated, which must have the specializations (the pattern still
    # matches its text).
    string(REGEX MATCHALL "template <> struct upward_[a-z0-9_]+<(double|float)> ${_unverified}" _none "${_text}")
    if(NOT UPWARD_HEADER STREQUAL "upward4.hpp" OR NOT _none)
      message(FATAL_ERROR "found no proved kernel of the round-up interval in ${_header}")
    endif()
    list(LENGTH _none _m)
    message(STATUS "every kernel of ${_header} is unverified (${_m} specializations): the copy is the header")
  endif()
  string(REGEX REPLACE "template <> struct (upward_[a-z0-9_]+)<(double|float)> ${_proved}"
    "template <> struct \\1<\\2> ${_unverified}" _text "${_text}")
endif()
file(WRITE "${_header}" "${_text}")
set(INCLUDE "${UPWARD_FIXTURE}")
include("${CMAKE_CURRENT_LIST_DIR}/../compile_fail.cmake")
