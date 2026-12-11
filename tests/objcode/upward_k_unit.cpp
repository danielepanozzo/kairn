// The kernels of K limbs (include/kairn/gen/upward_generic.hpp, kairn/upward_k.hpp) at one K
// (-DUG_K=3 or more), each in a function of its own that is not inlined, in the policies of the
// build's form: the register form of double (RegOps) and of float (RegOpsF), and in every form the
// two-number form of double and of float (NumbersOps of the hardware). The unit of upward_k.py, which
// compiles it under each contraction option and compares the floating-point instructions of each
// function (the object-code rule of the round-up interval, docs/developer/design/upward-k.md). With
// -DUG_ONLY=n one policy only (1 the register form of double, 2 of float, 3 the two-number form of
// double, 4 of float): its compile time.
//   c++ -std=c++20 -O2 -frounding-math -ffp-contract=off [-mavx2 -mfma] -Iinclude -DUG_K=6 \
//       -c tests/objcode/upward_k_unit.cpp
#include "kairn/upward.hpp"
#include "kairn/gen/upward_generic.hpp"

#ifndef UG_K
#define UG_K 3
#endif
#ifndef UG_ONLY
#define UG_ONLY 0
#endif

namespace ug = ::kairn::gen::upward_generic;

#define UG_KERNELS(P, OPS)                                                                                 \
    using P##_K = ug::Kernels<OPS, UG_K>;                                                                 \
    using P##_St = P##_K::St;                                                                             \
    using P##_S = OPS::S;                                                                                 \
    __attribute__((noinline)) void P##_add(const P##_St* x, const P##_St* y, P##_St* z) { *z = P##_K::add(*x, *y); } \
    __attribute__((noinline)) void P##_sub(const P##_St* x, const P##_St* y, P##_St* z) { *z = P##_K::sub(*x, *y); } \
    __attribute__((noinline)) void P##_neg(const P##_St* x, P##_St* z) { *z = P##_K::neg(*x); }                     \
    __attribute__((noinline)) void P##_add_num(const P##_St* x, P##_S t, P##_St* z) { *z = P##_K::add_num(*x, t); } \
    __attribute__((noinline)) void P##_mul(const P##_St* x, const P##_St* y, P##_St* z) { *z = P##_K::mul(*x, *y); } \
    __attribute__((noinline)) void P##_mul_num(const P##_St* x, P##_S t, P##_St* z) { *z = P##_K::mul_num(*x, t); } \
    __attribute__((noinline)) void P##_sqr(const P##_St* x, P##_St* z) { *z = P##_K::sqr(*x); }

extern "C" {
#if KAIRN_UPWARD_FORM != KAIRN_UPWARD_FORM_NUMBERS
#if UG_ONLY == 0 || UG_ONLY == 1
UG_KERNELS(reg_d, ug::RegOps)
#endif
#if UG_ONLY == 0 || UG_ONLY == 2
UG_KERNELS(reg_f, ug::RegOpsF)
#endif
#endif
#if UG_ONLY == 0 || UG_ONLY == 3
UG_KERNELS(num_d, ug::NumbersOps<ug::HardArith<double>>)
#endif
#if UG_ONLY == 0 || UG_ONLY == 4
UG_KERNELS(num_f, ug::NumbersOps<ug::HardArith<float>>)
#endif
}
