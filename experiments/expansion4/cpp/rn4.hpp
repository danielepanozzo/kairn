// The four-limb number rounding to nearest, a prototype (Part B of experiments/expansion4/README.md):
// the networks of nets4.hpp (Zhang and Aiken's, in Kairn's rule form) with the special values of the
// library's two-limb full kernels (add_2_2_full, mul_2_2_full): where the core's head is not finite,
// the leading operation's result times +inf (+-inf, or NaN where it is zero or NaN) and later limbs
// zero (NaN where the head is NaN). Negation is exact (each limb negated). The product is form 2 (the
// FMA chain, as mul_2_2 has it). EXPERIMENT: nothing here is proved or shipped. Rounding to nearest
// (the default mode); -ffp-contract=off.
#pragma once
#include "nets4.hpp"

#include <cmath>
#include <limits>

#if !defined(KAIRN_E4_INLINE)
#if defined(__GNUC__)
#define KAIRN_E4_INLINE inline __attribute__((always_inline))
#else
#define KAIRN_E4_INLINE inline
#endif
#endif

namespace e4rn {

template <class T>
struct HOps {
    T add(T a, T b) const { return a + b; }
    T sub(T a, T b) const { return a - b; }
    T prod(T a, T b) const { return std::fma(a, b, T(0)); }
    T fma(T a, T b, T c) const { return std::fma(a, b, c); }
    T fms(T a, T b, T c) const { return std::fma(a, b, -c); }
    T two() const { return T(2); }
};

template <class T>
KAIRN_E4_INLINE void fixup(T t, T* z) noexcept {
    const T inf = std::numeric_limits<T>::infinity();
    const bool f = std::fabs(z[0]) < inf;
    const T r0 = t * inf;
    const T r1 = r0 == r0 ? T(0) : r0;
    z[0] = f ? z[0] : r0;
    for (int i = 1; i < 4; ++i) z[i] = f ? z[i] : r1;
}

template <class T>
KAIRN_E4_INLINE void add4(const T* x, const T* y, T* z) noexcept {
    e4::add44(HOps<T>{}, x, y, z);
    fixup(x[0] + y[0], z);
}
template <class T>
KAIRN_E4_INLINE void neg4(const T* x, T* z) noexcept {
    for (int i = 0; i < 4; ++i) z[i] = -x[i];
}
template <class T>
KAIRN_E4_INLINE void sub4(const T* x, const T* y, T* z) noexcept {
    T ny[4];
    neg4(y, ny);
    add4(x, ny, z);
}
template <class T>
KAIRN_E4_INLINE void mul4(const T* x, const T* y, T* z) noexcept {
    e4::mul44<true>(HOps<T>{}, x, y, z);
    fixup(std::fma(x[0], y[0], T(0)), z);
}
template <class T>
KAIRN_E4_INLINE void sqr4(const T* x, T* z) noexcept {
    e4::sqr4(HOps<T>{}, x, z);
    fixup(std::fma(x[0], x[0], T(0)), z);
}

}  // namespace e4rn
