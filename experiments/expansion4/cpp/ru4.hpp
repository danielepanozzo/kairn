// The one-lane round-up number of four limbs, a prototype (Part B of experiments/expansion4/README.md):
// a value is an upper expansion x0 + x1 + x2 + x3 (x_i = RU(x_i + x_(i+1)), tails <= 0), its
// operations round upward: the result is an upper expansion of value >= the exact result, close to it.
// EXPERIMENT: nothing here is proved or shipped.
//
// The networks are those of the library's round-up interval, lane u (ru4_gen.hpp, generated from the
// kernels): the sum is upward_add_4's lane u; the product is mul_k on the operands the interval's case
// table gives for two points, which needs the negation of an operand of the wrong sign (neg4.hpp): x,
// y >= 0: (x, y); x < 0 <= y: (x, -neg(y)); y < 0 <= x: (neg(x), -y); x, y < 0: (neg(x), neg(y)). The
// square is mul_k on (|x|, |x|), |x| = x or neg(x). The difference is x + neg(y).
//
// Special values (IEEE semantics of a number, rounded upward): a NaN operand gives NaN; inf - inf and
// 0 * inf give NaN; a result above Omega gives +inf, below -Omega gives -max (RU); a head that is
// infinite, NaN or +-max carries zero later limbs (the interval's clamp). Every call needs the mode set
// upward (kairn::upward::Scope) and -frounding-math.
#pragma once
#include "neg4.hpp"
#include "ru4_gen.hpp"

#include <cmath>
#include <limits>

namespace e4ru {

template <class T>
struct NegOps {
    T add(T a, T b) const { return a + b; }
    T sub(T a, T b) const { return a - b; }
    T neg(T a) const { return -a; }
    bool eq(T a, T b) const { return a == b; }
    T sel(bool c, T a, T b) const { return c ? a : b; }
    T zero() const { return T(0); }
};

// the negation that rounds: an upper expansion of value >= -x
template <class T>
KAIRN_E4_INLINE void neg4(const T* x, T* z) noexcept {
    T x0 = x[0];
    KAIRN_DETAIL_UPWARD_PIN(x0);
    const T xs[4] = {x0, x[1], x[2], x[3]};
    e4::negru4(NegOps<T>{}, xs, z);
    if (!(std::fabs(x0) <= std::numeric_limits<T>::max())) [[unlikely]] {   // +-inf, NaN
        z[0] = -x0;
        z[1] = z[2] = z[3] = T(0);
    }
}

// the sum: the lane, then the specials of a number: where RU(x0 + y0) is not finite (an infinite or
// NaN operand, inf - inf, or an overflow of the heads) it is the result, later limbs 0
template <class T>
KAIRN_E4_INLINE void add4(const T* x, const T* y, T* z) noexcept {
    add4_lane(x, y, z);
    const T h = x[0] + y[0];
    if (!(std::fabs(h) <= std::numeric_limits<T>::max())) [[unlikely]] {
        z[0] = h;
        z[1] = z[2] = z[3] = T(0);
    }
}

template <class T>
KAIRN_E4_INLINE void sub4(const T* x, const T* y, T* z) noexcept {
    T ny[4];
    neg4(y, ny);
    add4(x, ny, z);
}

// the slow path of the product: the greatest of the products of the corners of [prev(x0), x0] x
// [prev(y0), y0] (x lies there: its tails are above the gap below x0), rounded upward, later limbs 0;
// NaN for a NaN operand or 0 times an infinity
template <class T>
inline void mul_slow(const T* x, const T* y, T* z) noexcept {
    const T inf = std::numeric_limits<T>::infinity();
    const T a1 = x[0], a2 = x[1] != 0 ? std::nextafter(x[0], -inf) : x[0];
    const T b1 = y[0], b2 = y[1] != 0 ? std::nextafter(y[0], -inf) : y[0];
    T m = a1 * b1;
    const T c[3] = {a1 * b2, a2 * b1, a2 * b2};
    for (T v : c) m = v > m ? v : m;
    const bool nan = x[0] != x[0] || y[0] != y[0] || (x[0] == 0 && std::fabs(y[0]) == inf) ||
                     (y[0] == 0 && std::fabs(x[0]) == inf);
    z[0] = nan ? std::numeric_limits<T>::quiet_NaN() : m;
    z[1] = z[2] = z[3] = T(0);
}

template <class T>
KAIRN_E4_INLINE void mul4(const T* x, const T* y, T* z) noexcept {
    T p[4], q[4];
    const bool xn = x[0] < 0, yn = y[0] < 0;
    if (!xn && !yn) {
        for (int i = 0; i < 4; ++i) p[i] = x[i], q[i] = y[i];
    } else if (xn && !yn) {
        for (int i = 0; i < 4; ++i) p[i] = x[i];
        neg4(y, q);
        for (int i = 0; i < 4; ++i) q[i] = -q[i];
    } else if (!xn && yn) {
        neg4(x, p);
        for (int i = 0; i < 4; ++i) q[i] = -y[i];
    } else {
        neg4(x, p);
        neg4(y, q);
    }
    bool big;
    mulk4(p, q, z, big);
    if (big) [[unlikely]]
        mul_slow(x, y, z);
}

template <class T>
KAIRN_E4_INLINE void sqr4(const T* x, T* z) noexcept {
    T p[4];
    if (x[0] < 0) neg4(x, p);
    else
        for (int i = 0; i < 4; ++i) p[i] = x[i];
    bool big;
    mulk4(p, p, z, big);
    if (big) [[unlikely]]
        mul_slow(x, x, z);
}

}  // namespace e4ru
