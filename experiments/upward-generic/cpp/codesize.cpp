// The kernels of upward_generic.hpp at one K (-DUG_K=3..8), the register form, each in a function of
// its own that is not inlined, for codesize.py: the size of each function and whether its loops are
// unrolled (a branch backward in a kernel's body is a loop that is not). With -DUG_SHIPPED the
// shipped kernels of four limbs too (kairn/upward4.hpp), for comparison.
//   c++ -std=c++20 -O2 -frounding-math -ffp-contract=off [-mavx2 -mfma] -Iinclude \
//       -Iexperiments/upward-generic/cpp -DUG_K=6 -c experiments/upward-generic/cpp/codesize.cpp
#include "upward_generic.hpp"
#ifdef UG_SHIPPED
#include "kairn/upward4.hpp"
#endif

#ifndef UG_K
#define UG_K 4
#endif

// -DUG_PRINTED (and -frounding-math with GCC): the functions ug_* are those of the template printed
// from the description (include/kairn/gen/upward_generic.hpp since step G5; GENERATOR.md) in place
// of the prototype's.
#ifdef UG_PRINTED
#include "kairn/upward.hpp"
#include "kairn/gen/upward_generic.hpp"
using KK = ::kairn::gen::upward_generic::Kernels<::kairn::gen::upward_generic::RegOps, UG_K>;
#else
using KK = ug::Kernels<ug::RegOps, UG_K>;
#endif
using St = KK::St;

extern "C" {
__attribute__((noinline)) void ug_add(const St* x, const St* y, St* z) { *z = KK::add(*x, *y); }
__attribute__((noinline)) void ug_sub(const St* x, const St* y, St* z) { *z = KK::sub(*x, *y); }
__attribute__((noinline)) void ug_neg(const St* x, St* z) { *z = KK::neg(*x); }
__attribute__((noinline)) void ug_add_num(const St* x, double t, St* z) { *z = KK::add_num(*x, t); }
__attribute__((noinline)) void ug_mul(const St* x, const St* y, St* z) { *z = KK::mul(*x, *y); }
__attribute__((noinline)) void ug_mul_num(const St* x, double t, St* z) { *z = KK::mul_num(*x, t); }
__attribute__((noinline)) void ug_sqr(const St* x, St* z) { *z = KK::sqr(*x); }

#ifdef UG_SHIPPED
namespace sh = kairn::gen::upward;
using S4 = std::array<sh::pair<double>, 4>;
__attribute__((noinline)) void shipped_add(const S4* x, const S4* y, S4* z) {
    const S4 &a = *x, &b = *y;
    S4& c = *z;
    sh::upward_add_4(a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3], c[0], c[1], c[2], c[3]);
}
__attribute__((noinline)) void shipped_add_num(const S4* x, double t, S4* z) {
    const S4& a = *x;
    S4& c = *z;
    sh::upward_add_num_4(a[0], a[1], a[2], a[3], t, c[0], c[1], c[2], c[3]);
}
__attribute__((noinline)) void shipped_mul(const S4* x, const S4* y, S4* z) {
    const S4 &a = *x, &b = *y;
    S4& c = *z;
    sh::upward_mul_4(a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3], c[0], c[1], c[2], c[3]);
}
__attribute__((noinline)) void shipped_mul_num(const S4* x, double t, S4* z) {
    const S4& a = *x;
    S4& c = *z;
    sh::upward_mul_num_4(a[0], a[1], a[2], a[3], t, c[0], c[1], c[2], c[3]);
}
__attribute__((noinline)) void shipped_sqr(const S4* x, S4* z) {
    const S4& a = *x;
    S4& c = *z;
    sh::upward_sqr_4(a[0], a[1], a[2], a[3], c[0], c[1], c[2], c[3]);
}
#endif
}
