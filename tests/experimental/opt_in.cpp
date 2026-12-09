// experimental.opt_in.HEADER (tests/experimental/CMakeLists.txt, through ../api/compile_fail.cmake):
// an experimental header, EXPERIMENTAL and NOT VERIFIED, must not compile in a file that has not
// defined KAIRN_EXPERIMENTAL_UNVERIFIED, and must compile in the control, which defines it. The
// header is the case: 3 upward4.hpp, 4 upward4_arrays.hpp (1 and 2 were the two-limb experiment's,
// removed when the round-up interval of two limbs came to the library, kairn/upward2.hpp).
#if defined(KAIRN_TEST_CONTROL)
#define KAIRN_EXPERIMENTAL_UNVERIFIED
#endif

#if KAIRN_TEST_CASE == 3
#include <kairn/experimental/upward4.hpp>
#elif KAIRN_TEST_CASE == 4
#include <kairn/experimental/upward4_arrays.hpp>
#else
#error "opt_in.cpp: no such case"
#endif

int main() { return 0; }
