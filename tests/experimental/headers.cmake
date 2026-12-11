# experimental.headers (tests/experimental/CMakeLists.txt): what keeps the experimental headers,
# EXPERIMENTAL and NOT VERIFIED, from being taken for proved code, read from the tree itself. Fails,
# naming every file at fault, when
#
# 1. a header of include/kairn/experimental/ does not start with the banner, "// EXPERIMENTAL, NOT
#    VERIFIED: no bound stated in this file is proved.", or its first preprocessor line is not the
#    guard "#if !defined(KAIRN_EXPERIMENTAL_UNVERIFIED)" followed by an #error that names it;
# 2. a header of include/kairn/ outside experimental/ includes an experimental one (kairn/kairn.hpp
#    among them), or any file of the library or of its CMake package defines
#    KAIRN_EXPERIMENTAL_UNVERIFIED, which is the client's to define;
# 3. a kernel that an experimental header calls (gen::NAME( of gen/claims.json) and that no header
#    outside experimental/ calls is proved in gen/claims.json (its status must be unverified until
#    the type leaves the experiments with its proofs), or its reference page (docs/reference/NAME.md)
#    does not say that it is UNVERIFIED and names neither the header nor the opt-in.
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
string(LENGTH "${_banner}" _banner_length)
foreach(_path IN LISTS _headers)
  get_filename_component(_name "${_path}" NAME)
  file(READ "${_path}" _text)
  string(REPLACE "\r\n" "\n" _text "${_text}")
  string(SUBSTRING "${_text}" 0 ${_banner_length} _start)
  if(NOT _start STREQUAL _banner)
    list(APPEND _faults "include/kairn/experimental/${_name} does not start with the banner '${_banner}'")
  endif()
  string(REGEX MATCH "\n#[^\n]*\n#[^\n]*" _guard "${_text}")
  set(_expected "\n#if !defined(KAIRN_EXPERIMENTAL_UNVERIFIED)\n#error \"kairn/experimental/${_name} is EXPERIMENTAL and NOT VERIFIED")
  string(FIND "${_guard}" "${_expected}" _at)
  if(NOT _at EQUAL 0)
    list(APPEND _faults "include/kairn/experimental/${_name}: its first preprocessor lines are not the guard "
      "'#if !defined(KAIRN_EXPERIMENTAL_UNVERIFIED)' and an #error that names it")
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

# 3. The kernels of the experimental headers alone: unverified in the claims, and said so on their
# pages.
file(READ "${SOURCE_DIR}/gen/claims.json" _claims)
string(JSON _n_kernels LENGTH "${_claims}" kernels)
math(EXPR _last "${_n_kernels} - 1")
foreach(_i RANGE ${_last})
  string(JSON _kname GET "${_claims}" kernels ${_i} name)
  string(JSON _kstatus GET "${_claims}" kernels ${_i} status)
  set(_status_${_kname} "${_kstatus}")
endforeach()
set(_n_own 0)
foreach(_path IN LISTS _headers)
  get_filename_component(_name "${_path}" NAME)
  file(READ "${_path}" _text)
  string(REGEX MATCHALL "gen::[a-z0-9_]+\\(" _calls "${_text}")
  list(REMOVE_DUPLICATES _calls)
  foreach(_call IN LISTS _calls)
    if(_call IN_LIST _called_elsewhere)
      continue()
    endif()
    string(REGEX REPLACE "gen::([a-z0-9_]+)\\(" "\\1" _k "${_call}")
    if(NOT DEFINED _status_${_k})
      continue()  # a function of the generated prelude, not a kernel
    endif()
    math(EXPR _n_own "${_n_own} + 1")
    if(NOT _status_${_k} STREQUAL "unverified")
      list(APPEND _faults "gen/claims.json: ${_k}, which only include/kairn/experimental/${_name} calls, has the "
        "status '${_status_${_k}}': a kernel of an experimental header stays unverified until the type leaves the "
        "experiments with its proofs")
    endif()
    set(_page "${SOURCE_DIR}/docs/reference/${_k}.md")
    if(NOT EXISTS "${_page}")
      list(APPEND _faults "docs/reference/${_k}.md does not exist (python3 docs/tools/reference.py writes it)")
      continue()
    endif()
    file(READ "${_page}" _page_text)
    foreach(_must IN ITEMS "**UNVERIFIED" "kairn/experimental/${_name}" "KAIRN_EXPERIMENTAL_UNVERIFIED")
      string(FIND "${_page_text}" "${_must}" _at)
      if(_at EQUAL -1)
        list(APPEND _faults "docs/reference/${_k}.md, the page of a kernel of include/kairn/experimental/${_name}, "
          "does not say '${_must}'")
      endif()
    endforeach()
  endforeach()
endforeach()
if(_n_own EQUAL 0)
  list(APPEND _faults "no kernel of gen/claims.json is called by an experimental header alone: the scan is broken")
endif()

if(_faults)
  list(JOIN _faults "\n  " _text)
  message(FATAL_ERROR "the experimental headers are not kept apart from the proved code:\n  ${_text}")
endif()
list(LENGTH _headers _n)
message(STATUS "the ${_n} experimental headers start with the banner and the guard; nothing of the "
  "library includes them or opts in; their ${_n_own} kernels are unverified in gen/claims.json and their "
  "reference pages say so")
