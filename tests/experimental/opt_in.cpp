// experimental.opt_in.expansion4 (tests/experimental/CMakeLists.txt, through
// ../api/compile_fail.cmake): the experimental header, EXPERIMENTAL and PARTLY VERIFIED, must not
// compile in a file that has not defined KAIRN_EXPERIMENTAL_UNVERIFIED, and must compile in the
// control, which defines it. The header is the case: 1 expansion4.hpp.
#if defined(KAIRN_TEST_CONTROL)
#define KAIRN_EXPERIMENTAL_UNVERIFIED
#endif

#if KAIRN_TEST_CASE == 1
#include <kairn/experimental/expansion4.hpp>
#else
#error "opt_in.cpp: no such case"
#endif

int main() { return 0; }
