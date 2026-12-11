// The kernels of the printed template (upward_generic_printed.hpp) at one K (-DUG_K=2..8), each in a
// function of its own that is not inlined, in four policies: the register form of double (ugp::RegOps)
// and of float (ugp::RegOpsF), the two-number form of double and of float (ugp::NumbersOps of the
// hardware). The unit of contraction.py, which compiles it under each contraction option and compares
// the floating-point instructions of each function (the object-code rule of the shipped kernels).
// With -DUG_PROTOTYPE (and -Iexperiments/upward-generic/cpp) the prototype's kernels instead
// (upward_generic.hpp: its barriers on the products of rule U8's set only), without the register
// form of float, which it does not have. With -DUG_ONLY=n one policy only (1 the register form of
// double, 2 of float, 3 the two-number form of double, 4 of float): its compile time
// (GENERATOR.md, "Compile time").
//   c++ -std=c++20 -O2 -frounding-math -ffp-contract=off [-mavx2 -mfma] -Iexperiments/upward-generic/printed \
//       -DUG_K=6 -c experiments/upward-generic/cpp/contraction.cpp
#ifdef UG_PROTOTYPE
#include "upward_generic.hpp"
#define UG_NS ug
#else
#include "upward_generic_printed.hpp"
#define UG_NS ugp
#endif

#ifndef UG_K
#define UG_K 4
#endif

#define UG_KERNELS(P, OPS)                                                                                 \
    using P##_K = UG_NS::Kernels<OPS, UG_K>;                                                                \
    using P##_St = P##_K::St;                                                                             \
    using P##_S = OPS::S;                                                                                 \
    __attribute__((noinline)) void P##_add(const P##_St* x, const P##_St* y, P##_St* z) { *z = P##_K::add(*x, *y); } \
    __attribute__((noinline)) void P##_sub(const P##_St* x, const P##_St* y, P##_St* z) { *z = P##_K::sub(*x, *y); } \
    __attribute__((noinline)) void P##_neg(const P##_St* x, P##_St* z) { *z = P##_K::neg(*x); }                     \
    __attribute__((noinline)) void P##_add_num(const P##_St* x, P##_S t, P##_St* z) { *z = P##_K::add_num(*x, t); } \
    __attribute__((noinline)) void P##_mul(const P##_St* x, const P##_St* y, P##_St* z) { *z = P##_K::mul(*x, *y); } \
    __attribute__((noinline)) void P##_mul_num(const P##_St* x, P##_S t, P##_St* z) { *z = P##_K::mul_num(*x, t); } \
    __attribute__((noinline)) void P##_sqr(const P##_St* x, P##_St* z) { *z = P##_K::sqr(*x); }

#ifndef UG_ONLY
#define UG_ONLY 0
#endif

extern "C" {
#if UG_ONLY == 0 || UG_ONLY == 1
UG_KERNELS(reg_d, UG_NS::RegOps)
#endif
#if !defined(UG_PROTOTYPE) && (UG_ONLY == 0 || UG_ONLY == 2)
UG_KERNELS(reg_f, ugp::RegOpsF)
#endif
#if UG_ONLY == 0 || UG_ONLY == 3
UG_KERNELS(num_d, UG_NS::NumbersOps<UG_NS::HardArith<double>>)
#endif
#if UG_ONLY == 0 || UG_ONLY == 4
UG_KERNELS(num_f, UG_NS::NumbersOps<UG_NS::HardArith<float>>)
#endif
}
