# experimental.headers (tests/experimental/CMakeLists.txt): what keeps the experimental headers,
# EXPERIMENTAL and NOT VERIFIED or PARTLY VERIFIED, from being taken for proved code, read from the tree
# itself. Fails, naming every file at fault, when
#
# 1. a header of include/kairn/experimental/ does not start with one of the two banners, "//
#    EXPERIMENTAL, NOT VERIFIED: no bound stated in this file is proved." or "// EXPERIMENTAL, PARTLY
#    VERIFIED: " (a header some of whose kernels are proved), or its first preprocessor line is not
#    the guard "#if !defined(KAIRN_EXPERIMENTAL_UNVERIFIED)" followed by an #error that names it and
#    says the same ("is EXPERIMENTAL and NOT VERIFIED", "is EXPERIMENTAL and PARTLY VERIFIED");
# 2. a header of include/kairn/ outside experimental/ includes an experimental one (kairn/kairn.hpp
#    among them), or any file of the library or of its CMake package defines
#    KAIRN_EXPERIMENTAL_UNVERIFIED, which is the client's to define;
# 3. a kernel that an experimental header calls (gen::NAME( of gen/claims.json) and that no header
#    outside experimental/ calls ("its own kernels"):
#    - in a NOT VERIFIED header, is proved in gen/claims.json (its status must be unverified until the
#      type leaves the experiments with its proofs);
#    - in a PARTLY VERIFIED header, is not named in the header's banner (the comment before the
#      guard), which must say "PROVED" if one of its kernels is proved and "NOT VERIFIED" if one is
#      unverified; and the header must have an unverified kernel (else it is not partly verified,
#      and the type leaves the experiments);
#    - is unverified and its reference page (docs/reference/NAME.md) does not say that it is
#      UNVERIFIED and names neither the header nor the opt-in; or is proved and its page does not say
#      "proved" and name the header and the opt-in.
#
#   cmake -DSOURCE_DIR=<the repository> -P headers.cmake
cmake_minimum_required(VERSION 3.21)

if(NOT DEFINED SOURCE_DIR)
  message(FATAL_ERROR "headers.cmake: SOURCE_DIR is not set")
endif()
set(_faults "")

# 1. The banner and the guard.
file(GLOB _headers LIST_DIRECTORIES false "${SOURCE_DIR}/include/kairn/experimental/*")
if(NOT _headers)
  list(APPEND _faults "include/kairn/experimental/ holds no header")
endif()
set(_banner "// EXPERIMENTAL, NOT VERIFIED: no bound stated in this file is proved.")
set(_banner_partly "// EXPERIMENTAL, PARTLY VERIFIED: ")
string(LENGTH "${_banner}" _banner_length)
string(LENGTH "${_banner_partly}" _banner_partly_length)
foreach(_path IN LISTS _headers)
  get_filename_component(_name "${_path}" NAME)
  file(READ "${_path}" _text)
  string(REPLACE "\r\n" "\n" _text "${_text}")
  string(SUBSTRING "${_text}" 0 ${_banner_length} _start)
  string(SUBSTRING "${_text}" 0 ${_banner_partly_length} _start_partly)
  # The banner: the comment before the guard, for rule 3.
  string(FIND "${_text}" "\n#" _guard_at)
  string(SUBSTRING "${_text}" 0 ${_guard_at} _banner_of_${_name})
  if(_start STREQUAL _banner)
    set(_kind_${_name} "NOT VERIFIED")
  elseif(_start_partly STREQUAL _banner_partly)
    set(_kind_${_name} "PARTLY VERIFIED")
  else()
    set(_kind_${_name} "NOT VERIFIED")
    list(APPEND _faults "include/kairn/experimental/${_name} does not start with the banner '${_banner}' or "
      "'${_banner_partly}'")
  endif()
  string(REGEX MATCH "\n#[^\n]*\n#[^\n]*" _guard "${_text}")
  set(_expected "\n#if !defined(KAIRN_EXPERIMENTAL_UNVERIFIED)\n#error \"kairn/experimental/${_name} is EXPERIMENTAL and ${_kind_${_name}}")
  string(FIND "${_guard}" "${_expected}" _at)
  if(NOT _at EQUAL 0)
    list(APPEND _faults "include/kairn/experimental/${_name}: its first preprocessor lines are not the guard "
      "'#if !defined(KAIRN_EXPERIMENTAL_UNVERIFIED)' and an #error that names it and says ${_kind_${_name}}, as its banner")
  endif()
endforeach()

# 2. Nothing of the library includes an experimental header or opts in for the client. The kernels
# the other headers call are collected on the way, for 3.
file(GLOB_RECURSE _library LIST_DIRECTORIES false "${SOURCE_DIR}/include/kairn/*")
set(_called_elsewhere "")
foreach(_path IN LISTS _library)
  file(RELATIVE_PATH _rel "${SOURCE_DIR}" "${_path}")
  if(NOT _rel MATCHES "^include/kairn/experimental/")
    file(STRINGS "${_path}" _lines REGEX "#[ \t]*include[ \t]*[<\"]kairn/experimental/")
    if(_lines)
      list(APPEND _faults "${_rel} includes an experimental header: ${_lines}")
    endif()
    if(NOT _rel MATCHES "^include/kairn/gen/")
      file(READ "${_path}" _text)
      string(REGEX MATCHALL "gen::[a-z0-9_]+\\(" _calls "${_text}")
      list(APPEND _called_elsewhere ${_calls})
    endif()
  endif()
  file(STRINGS "${_path}" _lines REGEX "#[ \t]*define[ \t]+KAIRN_EXPERIMENTAL_UNVERIFIED")
  if(_lines)
    list(APPEND _faults "${_rel} defines KAIRN_EXPERIMENTAL_UNVERIFIED, which only a client may define")
  endif()
endforeach()
file(GLOB _package LIST_DIRECTORIES false "${SOURCE_DIR}/cmake/*")
foreach(_path IN LISTS _package ITEMS "${SOURCE_DIR}/CMakeLists.txt")
  file(RELATIVE_PATH _rel "${SOURCE_DIR}" "${_path}")
  file(STRINGS "${_path}" _lines REGEX "KAIRN_EXPERIMENTAL_UNVERIFIED")
  if(_lines)
    list(APPEND _faults "${_rel} names KAIRN_EXPERIMENTAL_UNVERIFIED: a target of Kairn's would opt in for its clients")
  endif()
endforeach()

# 3. The kernels of the experimental headers alone: unverified in the claims, or proved and named in
# the banner of a partly verified header; said so on their pages.
file(READ "${SOURCE_DIR}/gen/claims.json" _claims)
string(JSON _n_kernels LENGTH "${_claims}" kernels)
math(EXPR _last "${_n_kernels} - 1")
foreach(_i RANGE ${_last})
  string(JSON _kname GET "${_claims}" kernels ${_i} name)
  string(JSON _kstatus GET "${_claims}" kernels ${_i} status)
  set(_status_${_kname} "${_kstatus}")
endforeach()
set(_n_own 0)
set(_n_proved 0)
foreach(_path IN LISTS _headers)
  get_filename_component(_name "${_path}" NAME)
  file(READ "${_path}" _text)
  string(REGEX MATCHALL "gen::[a-z0-9_]+\\(" _calls "${_text}")
  list(REMOVE_DUPLICATES _calls)
  set(_own_proved 0)
  set(_own_unverified 0)
  foreach(_call IN LISTS _calls)
    if(_call IN_LIST _called_elsewhere)
      continue()
    endif()
    string(REGEX REPLACE "gen::([a-z0-9_]+)\\(" "\\1" _k "${_call}")
    if(NOT DEFINED _status_${_k})
      continue()  # a function of the generated prelude, not a kernel
    endif()
    math(EXPR _n_own "${_n_own} + 1")
    if(_status_${_k} STREQUAL "unverified")
      math(EXPR _own_unverified "${_own_unverified} + 1")
      set(_musts "**UNVERIFIED" "kairn/experimental/${_name}" "KAIRN_EXPERIMENTAL_UNVERIFIED")
    elseif(_kind_${_name} STREQUAL "PARTLY VERIFIED")
      math(EXPR _own_proved "${_own_proved} + 1")
      math(EXPR _n_proved "${_n_proved} + 1")
      string(FIND "${_banner_of_${_name}}" "${_k}" _at)
      if(_at EQUAL -1)
        list(APPEND _faults "include/kairn/experimental/${_name}: its banner does not name ${_k}, a kernel of its own "
          "that gen/claims.json says is proved")
      endif()
      set(_musts "· proved ·" "kairn/experimental/${_name}" "KAIRN_EXPERIMENTAL_UNVERIFIED")
    else()
      list(APPEND _faults "gen/claims.json: ${_k}, which only include/kairn/experimental/${_name} calls, has the "
        "status '${_status_${_k}}': a kernel of a header NOT VERIFIED stays unverified until the type leaves the "
        "experiments with its proofs, or the header says PARTLY VERIFIED and names it")
      continue()
    endif()
    set(_page "${SOURCE_DIR}/docs/reference/${_k}.md")
    if(NOT EXISTS "${_page}")
      list(APPEND _faults "docs/reference/${_k}.md does not exist (python3 docs/tools/reference.py writes it)")
      continue()
    endif()
    file(READ "${_page}" _page_text)
    foreach(_must IN LISTS _musts)
      string(FIND "${_page_text}" "${_must}" _at)
      if(_at EQUAL -1)
        list(APPEND _faults "docs/reference/${_k}.md, the page of a kernel of include/kairn/experimental/${_name}, "
          "does not say '${_must}'")
      endif()
    endforeach()
  endforeach()
  if(_kind_${_name} STREQUAL "PARTLY VERIFIED")
    if(_own_unverified EQUAL 0)
      list(APPEND _faults "include/kairn/experimental/${_name} says PARTLY VERIFIED and calls no unverified kernel of "
        "its own: the type leaves the experiments with its proofs")
    endif()
    foreach(_word IN ITEMS "PROVED" "NOT VERIFIED")
      string(FIND "${_banner_of_${_name}}" "${_word}" _at)
      if(_at EQUAL -1)
        list(APPEND _faults "include/kairn/experimental/${_name}: its banner, PARTLY VERIFIED, does not say '${_word}'")
      endif()
    endforeach()
  endif()
endforeach()
if(_n_own EQUAL 0)
  list(APPEND _faults "no kernel of gen/claims.json is called by an experimental header alone: the scan is broken")
endif()

if(_faults)
  list(JOIN _faults "\n  " _text)
  message(FATAL_ERROR "the experimental headers are not kept apart from the proved code:\n  ${_text}")
endif()
list(LENGTH _headers _n)
math(EXPR _n_unverified "${_n_own} - ${_n_proved}")
message(STATUS "the ${_n} experimental headers start with a banner and the guard; nothing of the "
  "library includes them or opts in; of their ${_n_own} kernels, ${_n_unverified} are unverified in gen/claims.json "
  "and ${_n_proved} proved and named in the banner of a partly verified header, and their reference pages say so")
