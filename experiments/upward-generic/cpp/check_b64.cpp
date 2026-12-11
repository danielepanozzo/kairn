// The kernels of upward_generic.hpp in binary64 and binary32 on the hardware, rounding upward, at
// K = 2..8, against an exact oracle (a fixed-point integer of 68 words for binary64, 10 for binary32,
// in units eta^2, which holds every sum of limbs and every sum of products of two limbs): the four
// conclusions of the proofs' statements (I1 canonical result, I2 empty exactly when an operand is,
// I3 every exact result on members a member, I5' a bounded result has the exact range within Omega;
// check_tiny.cpp says them in full), on random canonical operands in classes: random limbs (the
// admissible ones, uniformly, the farthest, zero), the tightest expansions of random exact values
// (thin and wide intervals), deep cancellation (y close to -x for the sum, to x for the difference,
// t close to -x for x + t), near overflow (heads near Omega, the heads' product just below Omega
// with the farthest later limbs, in the four sign kinds), near underflow (subnormal heads, products
// near eta), the specials (empty, unbounded, [0, 0] with signed zeros, +-Omega heads; t +-0, +-inf,
// NaN, +-Omega, subnormal).
//
// And against the shipped kernels:
//   K = 4, double: kairn/upward4.hpp's kernels (include/kairn/gen/upward4.hpp), in the form this file
//   is compiled for (the register form by default; the two-number form with
//   -DKAIRN_UPWARD_FORM=KAIRN_UPWARD_FORM_NUMBERS): bit for bit for add, sub, neg, mul, sqr (a NaN
//   equal to every NaN), and by value and state for add_num and mul_num (the shipped ones are the
//   folded networks);
//   K = 2, double: kairn/upward2.hpp's kernels (a different network): the cases where the results
//   differ, and whether the generic one is tighter or looser.
//
// Usage: check_b64 N [--threads T] [--seed S] [--k 2,3,...] [--type double|float|both]
//        (N random cases per kernel, K and type)
#include <algorithm>
#include <array>
#include <atomic>
#include <cfenv>
#include <cinttypes>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <random>
#include <string>
#include <thread>
#include <vector>

#include "kairn/upward4.hpp"
#include "upward_generic.hpp"

// -DUG_PRINTED: the kernels judged (and compared with the shipped ones) are those of the template
// printed from the description (include/kairn/gen/upward_generic.hpp since step G5, before it
// ../printed/upward_generic_printed.hpp; GENERATOR.md), in
// the same form, each result also compared bit for bit with the prototype's (a NaN equal to every
// NaN); a difference fails the run. And binary32 in the register form (ugp::RegOpsF, step G4b),
// which the prototype does not have: compared with the prototype's two-number form of binary32, bit
// for bit on x86-64 (MINPS, MAXPS are the two-number form's a < b ? a : b, a > b ? a : b), by value
// on arm64 (FMINNM and FMAXNM choose between +0 and -0 otherwise: the signs of zeros may differ; the
// tests compare that form bit for bit with the interpreter in the NEON form,
// gen/tests/test_upward_generic_cxx.py).
#ifdef UG_PRINTED
#include "kairn/gen/upward_generic.hpp"
namespace ugp = ::kairn::gen::upward_generic;
template <class O>
struct PrintedOps;
template <>
struct PrintedOps<ug::RegOps> {
    using type = ugp::RegOps;
};
template <class T>
struct PrintedOps<ug::NumbersOps<ug::HardArith<T>>> {
    using type = ugp::NumbersOps<ugp::HardArith<T>>;
};
struct FloatRegister : ug::NumbersOps<ug::HardArith<float>> {};
template <>
struct PrintedOps<FloatRegister> {
    using type = ugp::RegOpsF;
};
template <class O>
constexpr bool bitwise = true;   // compared with the prototype bit for bit, or by value
#if defined(__aarch64__)
template <>
constexpr bool bitwise<FloatRegister> = false;
#endif
static std::atomic<long> proto_cases{0}, proto_diffs{0};
#endif

#pragma STDC FENV_ACCESS ON

namespace sh = kairn::gen::upward;
using u128 = unsigned __int128;

enum Kern { ADD, SUB, NEG, ADD_NUM, MUL, MUL_NUM, SQR, MUL_SPECIAL, NKERN };
static const char* KNAME[NKERN] = {"add", "sub", "neg", "add_num", "mul", "mul_num", "sqr", "mul_special"};
static const char* CONCL[4] = {"I1", "I2", "I3", "I5'"};
static bool is_binary(int k) { return k == ADD || k == SUB || k == MUL || k == MUL_SPECIAL; }
static bool is_num(int k) { return k == ADD_NUM || k == MUL_NUM; }
static bool is_product(int k) { return k == MUL || k == MUL_NUM || k == SQR || k == MUL_SPECIAL; }

// --------------------------------------------------------------------------------------------
// The formats

template <class T>
struct FP;
template <>
struct FP<double> {
    static constexpr int P = 53, EMIN = -1074, LOW = -2148, W = 68;
    using bits = std::uint64_t;
    static void split(double d, bool& neg, std::uint64_t& m, int& e) {
        const bits b = std::bit_cast<bits>(d);
        neg = (b >> 63) != 0;
        const int be = static_cast<int>((b >> 52) & 0x7ff);
        m = b & 0x000fffffffffffffu;
        if (be == 0) {
            e = -1074;
        } else {
            m |= std::uint64_t(1) << 52;
            e = be - 1075;
        }
    }
    static const char* name() { return "binary64"; }
};
template <>
struct FP<float> {
    static constexpr int P = 24, EMIN = -149, LOW = -298, W = 10;
    using bits = std::uint32_t;
    static void split(float d, bool& neg, std::uint64_t& m, int& e) {
        const bits b = std::bit_cast<bits>(d);
        neg = (b >> 31) != 0;
        const int be = static_cast<int>((b >> 23) & 0xff);
        m = b & 0x007fffffu;
        if (be == 0) {
            e = -149;
        } else {
            m |= std::uint32_t(1) << 23;
            e = be - 150;
        }
    }
    static const char* name() { return "binary32"; }
};

// --------------------------------------------------------------------------------------------
// The exact oracle: two's complement integers of W words in units 2^LOW

template <class T>
struct Big {
    static constexpr int W = FP<T>::W;
    std::uint64_t w[W] = {};
    // += or -= m 2^sh (sh >= 0, m < 2^107)
    void add_mag(u128 m, int sh, bool negative) {
        if (m == 0) return;
        const int q = sh / 64, r = sh % 64;
        const std::uint64_t lo = static_cast<std::uint64_t>(m), hi = static_cast<std::uint64_t>(m >> 64);
        std::uint64_t parts[3];
        if (r == 0) {
            parts[0] = lo;
            parts[1] = hi;
            parts[2] = 0;
        } else {
            parts[0] = lo << r;
            parts[1] = (lo >> (64 - r)) | (hi << r);
            parts[2] = hi >> (64 - r);
        }
        std::uint64_t carry = 0;
        if (!negative) {
            for (int i = q; i < W; ++i) {
                const std::uint64_t a = i - q < 3 ? parts[i - q] : 0;
                if (i - q >= 3 && carry == 0) break;
                const std::uint64_t old = w[i];
                const std::uint64_t s1 = old + a;
                const std::uint64_t c1 = s1 < old;
                const std::uint64_t s2 = s1 + carry;
                const std::uint64_t c2 = s2 < s1;
                w[i] = s2;
                carry = c1 | c2;
            }
        } else {
            for (int i = q; i < W; ++i) {
                const std::uint64_t a = i - q < 3 ? parts[i - q] : 0;
                if (i - q >= 3 && carry == 0) break;
                const std::uint64_t old = w[i];
                const std::uint64_t d1 = old - a;
                const std::uint64_t b1 = old < a;
                const std::uint64_t d2 = d1 - carry;
                const std::uint64_t b2 = d1 < carry;
                w[i] = d2;
                carry = b1 | b2;
            }
        }
    }
    void add_num(T d, bool negate = false) {   // += d (finite)
        bool neg;
        std::uint64_t m;
        int e;
        FP<T>::split(d, neg, m, e);
        add_mag(m, e - FP<T>::LOW, neg != negate);
    }
    void add_prod(T a, T b, bool negate = false) {   // += a b (finite)
        bool na, nb;
        std::uint64_t ma, mb;
        int ea, eb;
        FP<T>::split(a, na, ma, ea);
        FP<T>::split(b, nb, mb, eb);
        add_mag(static_cast<u128>(ma) * mb, ea + eb - FP<T>::LOW, (na != nb) != negate);
    }
    void add(const Big& o, bool negate = false) {
        std::uint64_t carry = negate ? 1 : 0;
        for (int i = 0; i < W; ++i) {
            const std::uint64_t a = negate ? ~o.w[i] : o.w[i];
            const std::uint64_t s1 = w[i] + a;
            const std::uint64_t c1 = s1 < a;
            const std::uint64_t s2 = s1 + carry;
            const std::uint64_t c2 = s2 < s1;
            w[i] = s2;
            carry = c1 | c2;
        }
    }
    int sign() const {
        if (w[W - 1] >> 63) return -1;
        for (int i = W - 1; i >= 0; --i)
            if (w[i]) return 1;
        return 0;
    }
    Big neg() const {
        Big r;
        r.add(*this, true);
        return r;
    }
    // The bits [s, s + 64) of a nonnegative value.
    std::uint64_t bits_at(int s) const {
        const int q = s / 64, r = s % 64;
        const std::uint64_t a = q < W ? w[q] : 0, b = q + 1 < W ? w[q + 1] : 0;
        return r == 0 ? a : (a >> r) | (b << (64 - r));
    }
    bool any_below(int s) const {   // a bit below s set (nonnegative value)
        const int q = s / 64, r = s % 64;
        for (int i = 0; i < q && i < W; ++i)
            if (w[i]) return true;
        return r != 0 && q < W && (w[q] & ((std::uint64_t(1) << r) - 1)) != 0;
    }
    int top_bit() const {   // of a nonnegative value, -1 for 0
        for (int i = W - 1; i >= 0; --i)
            if (w[i]) return 64 * i + 63 - __builtin_clzll(w[i]);
        return -1;
    }
    // RU(value) in the format T, with IEEE overflow (+inf above, -max below).
    T ru() const {
        const int sg = sign();
        if (sg == 0) return T(0);
        const Big mag = sg < 0 ? neg() : *this;
        const int tb = mag.top_bit();
        const int E = tb + FP<T>::LOW;
        int q = E - FP<T>::P + 1;
        if (q < FP<T>::EMIN) q = FP<T>::EMIN;
        const int s = q - FP<T>::LOW;
        std::uint64_t m = mag.bits_at(s) & ((FP<T>::P == 64) ? ~0ull : ((std::uint64_t(1) << FP<T>::P) - 1));
        if (tb - s >= FP<T>::P) m = mag.bits_at(s);   // never: the top bit is at most s + P - 1
        const bool rest = mag.any_below(s);
        if (sg > 0 && rest) ++m;
        const T maxv = std::numeric_limits<T>::max();
        // exact: m has at most P + 1 bits
        const long double v = std::ldexp(static_cast<long double>(m), q);
        if (sg > 0) return v > static_cast<long double>(maxv) ? std::numeric_limits<T>::infinity() : static_cast<T>(v);
        return -v < -static_cast<long double>(maxv) ? -maxv : static_cast<T>(-v);
    }
};

template <class T>
static int cmp(const Big<T>& a, const Big<T>& b) {
    Big<T> d = a;
    d.add(b, true);
    return d.sign();
}

// An extended exact value: k = 0 finite, +1 +inf, -1 -inf, 2 NaN.
template <class T>
struct XB {
    int k = 0;
    Big<T> v;
};
template <class T, int K>
static Big<T> val(const std::array<T, K>& b) {
    Big<T> s;
    for (T d : b) s.add_num(d);
    return s;
}
template <class T, int K>
static XB<T> xval(const std::array<T, K>& b) {
    XB<T> r;
    if (b[0] != b[0]) r.k = 2;
    else if (std::isinf(b[0])) r.k = b[0] > 0 ? 1 : -1;
    else r.v = val<T, K>(b);
    return r;
}
template <class T>
static XB<T> negx(const XB<T>& a) {
    XB<T> r = a;
    if (a.k == 1 || a.k == -1) r.k = -a.k;
    if (a.k == 0) r.v = a.v.neg();
    return r;
}
template <class T>
static XB<T> addx(const XB<T>& a, const XB<T>& b) {
    if (a.k == 2 || b.k == 2) return XB<T>{2, {}};
    if (a.k != 0) return a;
    if (b.k != 0) return b;
    XB<T> r = a;
    r.v.add(b.v);
    return r;
}
template <class T>
static int sgnx(const XB<T>& a) { return a.k != 0 ? a.k : a.v.sign(); }
template <class T>
static bool ltx(const XB<T>& a, const XB<T>& b) {
    if (a.k != b.k) return a.k < b.k;
    return a.k == 0 && cmp<T>(a.v, b.v) < 0;
}
// The product of two bounds (corners of a range of reals: 0 times an infinity is 0).
template <class T, int K>
static XB<T> mulb(const XB<T>& a, const std::array<T, K>& al, bool aneg, const XB<T>& b, const std::array<T, K>& bl, bool bneg) {
    // a = (aneg ? -1 : 1) sum(al), the same for b
    if (a.k == 2 || b.k == 2) return XB<T>{2, {}};
    if (a.k == 0 && b.k == 0) {
        XB<T> r;
        for (T x : al)
            for (T y : bl) r.v.add_prod(x, y, aneg != bneg);
        return r;
    }
    const int s = sgnx(a) * sgnx(b);
    XB<T> r;
    r.k = s;
    return r;
}

// --------------------------------------------------------------------------------------------
// Canonical states, under the rounding mode upward (the hardware's h + l is RU(h + l))

template <class T>
static bool upper_pair(T h, T l) {
    if (!std::isfinite(h) || !std::isfinite(l)) return false;
    volatile T s = h + l;   // rounded upward
    if (s != h) return false;
    if (std::fabs(h) == std::numeric_limits<T>::max() && l != 0) return false;
    return true;
}
template <class T, int K>
static bool bound_ok(const std::array<T, K>& b) {
    if (b[0] == std::numeric_limits<T>::infinity()) {
        for (int i = 1; i < K; ++i)
            if (b[i] != 0) return false;
        return true;
    }
    for (int i = 0; i + 1 < K; ++i)
        if (!upper_pair<T>(b[i], b[i + 1])) return false;
    if (!std::isfinite(b[K - 1])) return false;
    if (std::fabs(b[0]) == std::numeric_limits<T>::max())
        for (int i = 1; i < K; ++i)
            if (b[i] != 0) return false;
    return true;
}
template <class T, int K>
struct St {
    std::array<T, K> u, n;
};
template <class T, int K>
static bool empty_state(const St<T, K>& s) {
    if (s.u[0] == s.u[0] || s.n[0] == s.n[0]) return false;
    for (int i = 1; i < K; ++i)
        if (!(s.u[i] != s.u[i] || s.u[i] == 0) || !(s.n[i] != s.n[i] || s.n[i] == 0)) return false;
    return true;
}
template <class T, int K>
static bool order_ok(const std::array<T, K>& u, const std::array<T, K>& n) {
    if (u[0] == std::numeric_limits<T>::infinity() || n[0] == std::numeric_limits<T>::infinity()) return true;
    Big<T> s = val<T, K>(u);
    s.add(val<T, K>(n));
    return s.sign() >= 0;
}
template <class T, int K>
static bool canonical(const St<T, K>& s) {
    if (empty_state<T, K>(s)) return true;
    return bound_ok<T, K>(s.u) && bound_ok<T, K>(s.n) && order_ok<T, K>(s.u, s.n);
}

// --------------------------------------------------------------------------------------------
// The conclusions

template <class T, int K>
static int judge(int k, const St<T, K>& x, const St<T, K>& y, T t, const St<T, K>& z) {
    int bad = 0;
    if (!canonical<T, K>(z)) bad |= 1;
    const bool xe = empty_state<T, K>(x), ye = is_binary(k) && empty_state<T, K>(y);
    if (empty_state<T, K>(z) != (xe || ye)) bad |= 2;
    if (xe || ye) return bad;
    const XB<T> b = xval<T, K>(x.u), na = xval<T, K>(x.n), d = xval<T, K>(y.u), nc = xval<T, K>(y.n);
    const XB<T> a = negx(na), c = negx(nc);
    XB<T> lo, hi;
    const bool tfin = std::isfinite(t);
    std::array<T, K> tl{};
    tl[0] = t;
    XB<T> tx;
    if (tfin) tx.v.add_num(t);
    switch (k) {
    case ADD: lo = addx(a, c); hi = addx(b, d); break;
    case SUB: lo = addx(a, negx(d)); hi = addx(b, negx(c)); break;
    case NEG: lo = negx(b); hi = negx(a); break;
    case ADD_NUM:
        if (!tfin) {
            lo.k = -1;
            hi.k = 1;
        } else {
            lo = addx(a, tx);
            hi = addx(b, tx);
        }
        break;
    case MUL:
    case MUL_SPECIAL: {
        const XB<T> cs[4] = {mulb<T, K>(a, x.n, true, c, y.n, true), mulb<T, K>(a, x.n, true, d, y.u, false),
                             mulb<T, K>(b, x.u, false, c, y.n, true), mulb<T, K>(b, x.u, false, d, y.u, false)};
        lo = hi = cs[0];
        for (const auto& v : cs) {
            if (ltx(v, lo)) lo = v;
            if (ltx(hi, v)) hi = v;
        }
        break;
    }
    case MUL_NUM:
        if (!tfin) {
            if (a.k == 0 && b.k == 0 && a.v.sign() == 0 && b.v.sign() == 0) {
                lo = hi = XB<T>{};
            } else {
                lo.k = -1;
                hi.k = 1;
            }
        } else {
            const XB<T> p1 = mulb<T, K>(a, x.n, true, tx, tl, false), p2 = mulb<T, K>(b, x.u, false, tx, tl, false);
            lo = ltx(p2, p1) ? p2 : p1;
            hi = ltx(p1, p2) ? p2 : p1;
        }
        break;
    case SQR: {
        const XB<T> p1 = mulb<T, K>(a, x.n, true, a, x.n, true), p2 = mulb<T, K>(b, x.u, false, b, x.u, false);
        hi = ltx(p1, p2) ? p2 : p1;
        if (sgnx(a) <= 0 && sgnx(b) >= 0)
            lo = XB<T>{};
        else
            lo = ltx(p2, p1) ? p2 : p1;
        break;
    }
    }
    (void)is_product;
    auto at_least = [&](const std::array<T, K>& zb, const XB<T>& need) {   // xval(zb) >= need
        if (zb[0] != zb[0]) return false;
        if (zb[0] == std::numeric_limits<T>::infinity()) return true;
        if (zb[0] == -std::numeric_limits<T>::infinity()) return need.k == -1;
        if (need.k == 1) return false;
        if (need.k == -1) return true;
        return cmp<T>(val<T, K>(zb), need.v) >= 0;
    };
    if (!at_least(z.u, hi) || !at_least(z.n, negx(lo))) bad |= 4;
    if (std::isfinite(z.u[0]) && std::isfinite(z.n[0])) {
        Big<T> om;
        om.add_num(std::numeric_limits<T>::max());
        if (lo.k != 0 || hi.k != 0 || cmp<T>(hi.v, om) > 0 || cmp<T>(lo.v, om.neg()) < 0) bad |= 8;
    }
    return bad;
}

// --------------------------------------------------------------------------------------------
// The kernels: the template in a form O, and the shipped ones

template <class O, class T, int K>
static St<T, K> run(int k, const St<T, K>& x, const St<T, K>& y, T t) {
    using KK = ug::Kernels<O, K>;
    std::array<typename O::V, K> xv, yv, z;
    for (int i = 0; i < K; ++i) {
        xv[i] = O::make(x.u[i], x.n[i]);
        yv[i] = O::make(y.u[i], y.n[i]);
    }
    switch (k) {
    case ADD: z = KK::add(xv, yv); break;
    case SUB: z = KK::sub(xv, yv); break;
    case NEG: z = KK::neg(xv); break;
    case ADD_NUM: z = KK::add_num(xv, t); break;
    case MUL: z = KK::mul(xv, yv); break;
    case MUL_NUM: z = KK::mul_num(xv, t); break;
    case SQR: z = KK::sqr(xv); break;
    default: z = KK::mul_special_entry(xv, yv); break;
    }
    St<T, K> r;
    for (int i = 0; i < K; ++i) {
        r.u[i] = O::upper(z[i]);
        r.n[i] = O::nlower(z[i]);
    }
#ifdef UG_PRINTED
    using PO = typename PrintedOps<O>::type;
    using PK = ugp::Kernels<PO, K>;
    std::array<typename PO::V, K> xp, yp, zp;
    for (int i = 0; i < K; ++i) {
        xp[i] = PO::make(x.u[i], x.n[i]);
        yp[i] = PO::make(y.u[i], y.n[i]);
    }
    switch (k) {
    case ADD: zp = PK::add(xp, yp); break;
    case SUB: zp = PK::sub(xp, yp); break;
    case NEG: zp = PK::neg(xp); break;
    case ADD_NUM: zp = PK::add_num(xp, t); break;
    case MUL: zp = PK::mul(xp, yp); break;
    case MUL_NUM: zp = PK::mul_num(xp, t); break;
    case SQR: zp = PK::sqr(xp); break;
    default: zp = PK::mul_special(xp, yp); break;
    }
    auto same = [](T a, T b) { return (a != a && b != b) || (bitwise<O> ? std::memcmp(&a, &b, sizeof a) == 0 : a == b); };
    bool differ = false;
    for (int i = 0; i < K; ++i) {
        const T u = PO::upper(zp[i]), n = PO::nlower(zp[i]);
        differ = differ || !same(r.u[i], u) || !same(r.n[i], n);
        r.u[i] = u;
        r.n[i] = n;
    }
    ++proto_cases;
    if (differ && proto_diffs++ < 5) {
        std::fprintf(stderr, "printed differs from the prototype: %s K=%d %s\n", KNAME[k], K, FP<T>::name());
        for (int i = 0; i < K; ++i)
            std::fprintf(stderr, "  x %a %a  y %a %a  printed %a %a\n", double(x.u[i]), double(x.n[i]), double(y.u[i]), double(y.n[i]),
                         double(r.u[i]), double(r.n[i]));
        std::fprintf(stderr, "  t %a\n", double(t));
    }
#endif
    return r;
}

using SP = sh::pair<double>;
static SP mk(double u, double n) { return sh::pair_make(u, n); }
static St<double, 4> shipped4(int k, const St<double, 4>& x, const St<double, 4>& y, double t) {
    SP x0 = mk(x.u[0], x.n[0]), x1 = mk(x.u[1], x.n[1]), x2 = mk(x.u[2], x.n[2]), x3 = mk(x.u[3], x.n[3]);
    SP y0 = mk(y.u[0], y.n[0]), y1 = mk(y.u[1], y.n[1]), y2 = mk(y.u[2], y.n[2]), y3 = mk(y.u[3], y.n[3]);
    SP z[4];
    switch (k) {
    case ADD: sh::upward_add_4(x0, x1, x2, x3, y0, y1, y2, y3, z[0], z[1], z[2], z[3]); break;
    case SUB: sh::upward_sub_4(x0, x1, x2, x3, y0, y1, y2, y3, z[0], z[1], z[2], z[3]); break;
    case NEG: sh::upward_neg_4(x0, x1, x2, x3, z[0], z[1], z[2], z[3]); break;
    case ADD_NUM: sh::upward_add_num_4(x0, x1, x2, x3, t, z[0], z[1], z[2], z[3]); break;
    case MUL: sh::upward_mul_4(x0, x1, x2, x3, y0, y1, y2, y3, z[0], z[1], z[2], z[3]); break;
    case MUL_NUM: sh::upward_mul_num_4(x0, x1, x2, x3, t, z[0], z[1], z[2], z[3]); break;
    case SQR: sh::upward_sqr_4(x0, x1, x2, x3, z[0], z[1], z[2], z[3]); break;
    default: sh::upward_mul_special_4(x0, x1, x2, x3, y0, y1, y2, y3, z[0], z[1], z[2], z[3]); break;
    }
    St<double, 4> r;
    for (int i = 0; i < 4; ++i) {
        r.u[i] = sh::pair_upper(z[i]);
        r.n[i] = sh::pair_nlower(z[i]);
    }
    return r;
}
static St<double, 2> shipped2(int k, const St<double, 2>& x, const St<double, 2>& y, double t) {
    SP xh = mk(x.u[0], x.n[0]), xl = mk(x.u[1], x.n[1]), yh = mk(y.u[0], y.n[0]), yl = mk(y.u[1], y.n[1]);
    SP z[2];
    switch (k) {
    case ADD: sh::upward_add_2(xh, xl, yh, yl, z[0], z[1]); break;
    case SUB: sh::upward_sub_2(xh, xl, yh, yl, z[0], z[1]); break;
    case NEG: sh::upward_neg_2(xh, xl, z[0], z[1]); break;
    case ADD_NUM: sh::upward_add_num_2(xh, xl, t, z[0], z[1]); break;
    case MUL: sh::upward_mul_2(xh, xl, yh, yl, z[0], z[1]); break;
    case MUL_NUM: sh::upward_mul_num_2(xh, xl, t, z[0], z[1]); break;
    case SQR: sh::upward_sqr_2(xh, xl, z[0], z[1]); break;
    default: sh::upward_mul_special_2(xh, xl, yh, yl, z[0], z[1]); break;
    }
    St<double, 2> r;
    for (int i = 0; i < 2; ++i) {
        r.u[i] = sh::pair_upper(z[i]);
        r.n[i] = sh::pair_nlower(z[i]);
    }
    return r;
}

template <class T>
static bool same_bits(T a, T b) {
    if (a != a && b != b) return true;
    return std::bit_cast<typename FP<T>::bits>(a) == std::bit_cast<typename FP<T>::bits>(b);
}
template <class T, int K>
static bool same_state_bits(const St<T, K>& a, const St<T, K>& b) {
    for (int i = 0; i < K; ++i)
        if (!same_bits(a.u[i], b.u[i]) || !same_bits(a.n[i], b.n[i])) return false;
    return true;
}
// -1, 0, 1: xval(a) against xval(b) (NaN against NaN 0; NaN against a number 2).
template <class T, int K>
static int cmp_bound(const std::array<T, K>& a, const std::array<T, K>& b) {
    const XB<T> x = xval<T, K>(a), y = xval<T, K>(b);
    if (x.k == 2 || y.k == 2) return x.k == y.k ? 0 : 2;
    if (ltx(x, y)) return -1;
    if (ltx(y, x)) return 1;
    return 0;
}

// --------------------------------------------------------------------------------------------
// Random operands

template <class T, int K>
struct Gen {
    std::mt19937_64 rng;
    explicit Gen(std::uint64_t seed) : rng(seed) {}
    double uni() { return std::uniform_real_distribution<double>(0, 1)(rng); }
    int pick(int n) { return static_cast<int>(rng() % static_cast<std::uint64_t>(n)); }
    static constexpr T MAXV = std::numeric_limits<T>::max();
    static constexpr T INFV = std::numeric_limits<T>::infinity();
    static constexpr T ETA = std::numeric_limits<T>::denorm_min();
    static constexpr int EMAXE = std::numeric_limits<T>::max_exponent;   // 1024 / 128

    T mant() { return static_cast<T>(1 + uni()); }   // in [1, 2]
    T signed_(T v) { return (rng() & 1) ? -v : v; }
    // A head: cls 0 moderate, 1 near overflow, 2 near underflow, 3 anywhere.
    T head(int cls) {
        T v;
        switch (cls) {
        case 1: v = (uni() < 0.3) ? MAXV : std::nextafter(MAXV, T(0)) * static_cast<T>(1 - std::ldexp(uni(), -pick(20))); break;
        case 2: v = std::ldexp(mant(), std::numeric_limits<T>::min_exponent - 1 - pick(FP<T>::P + 4)); break;
        case 3: v = std::ldexp(mant(), pick(2 * EMAXE + FP<T>::P) - EMAXE - FP<T>::P); break;
        default: v = std::ldexp(mant(), pick(161) - 80); break;
        }
        if (uni() < 0.03) v = 0;
        if (!std::isfinite(v)) v = MAXV;
        return signed_(v);
    }
    // A later limb after h: in (-gap, 0], gap = h - pred(h): zero, the farthest, small, or random.
    T later(T h, double far, double zero) {
        if (h == 0 || !(std::fabs(h) < MAXV)) return (rng() & 1) ? -T(0) : T(0);
        const T gap = h - std::nextafter(h, -INFV);   // exact
        const double r = uni();
        T l;
        if (r < zero) {
            l = (rng() & 1) ? -T(0) : T(0);
        } else if (r < zero + far) {
            l = std::nextafter(-gap, T(0));
        } else {
            const int eg = std::ilogb(gap);
            const int e = eg - 1 - pick(2 * FP<T>::P + 8);
            l = -std::ldexp(mant(), e);
            if (!(l > -gap)) l = std::nextafter(-gap, T(0));
        }
        return l;
    }
    std::array<T, K> limbwise(T h, double far = 0.25, double zero = 0.1) {
        std::array<T, K> b;
        b[0] = h;
        for (int i = 1; i < K; ++i) b[i] = later(b[i - 1], far, zero);
        return b;
    }
    std::array<T, K> inf_bound() {
        std::array<T, K> b;
        b[0] = INFV;
        for (int i = 1; i < K; ++i) b[i] = (rng() & 1) ? -T(0) : T(0);
        return b;
    }
    // The tightest upper expansion of an exact value.
    std::array<T, K> peel(Big<T> r) {
        std::array<T, K> b{};
        for (int i = 0; i < K; ++i) {
            const T z = r.ru();
            if (i == 0 && z == INFV) return inf_bound();
            b[i] = z;
            if (i == 0 && std::fabs(z) == MAXV) {
                for (int j = 1; j < K; ++j) b[j] = T(0);
                break;
            }
            r.add_num(z, true);
        }
        return b;
    }
    // A random exact value: a sum of a few numbers of decreasing magnitude.
    Big<T> value(int cls) {
        Big<T> v;
        T d = head(cls);
        const int n = 1 + pick(K + 2);
        for (int i = 0; i < n && d != 0 && std::isfinite(d); ++i) {
            v.add_num(d);
            const int drop = FP<T>::P - 3 + pick(FP<T>::P + 6);
            const T nd = std::ldexp(std::fabs(d), -drop) * mant();
            d = signed_(nd);
        }
        return v;
    }
    St<T, K> special() {
        const T nan = std::numeric_limits<T>::quiet_NaN();
        St<T, K> s;
        switch (pick(6)) {
        case 0:
            s.u[0] = s.n[0] = nan;
            for (int i = 1; i < K; ++i) {
                const T c[3] = {nan, T(0), -T(0)};
                s.u[i] = c[pick(3)];
                s.n[i] = c[pick(3)];
            }
            return s;
        case 1: return {inf_bound(), inf_bound()};
        case 2:
            for (int i = 0; i < K; ++i) {
                s.u[i] = (rng() & 1) ? -T(0) : T(0);
                s.n[i] = (rng() & 1) ? -T(0) : T(0);
            }
            return s;
        case 3: {
            St<T, K> h = from_values(pick(4));
            if (rng() & 1)
                h.u = inf_bound();
            else
                h.n = inf_bound();
            return h;
        }
        default: {
            std::array<T, K> a{}, b = limbwise(head(pick(4)));
            a[0] = signed_(MAXV);
            St<T, K> h = (rng() & 1) ? St<T, K>{a, b} : St<T, K>{b, a};
            if (!order_ok<T, K>(h.u, h.n)) std::swap(h.u, h.n);
            if (!order_ok<T, K>(h.u, h.n)) h.n = inf_bound();
            return h;
        }
        }
    }
    St<T, K> from_values(int cls) {
        const Big<T> b = value(cls);
        Big<T> a = b;
        const double r = uni();
        if (r < 0.3) {
        } else if (r < 0.55) {   // a few units of a low limb
            std::array<T, K> u = peel(b);
            T last = u[K - 1] != 0 ? u[K - 1] : u[0];
            if (std::isfinite(last) && last != 0) a.add_num(std::ldexp(std::fabs(last), -pick(FP<T>::P)), true);
        } else {
            Big<T> w = value(cls);
            if (w.sign() < 0) w = w.neg();
            a.add(w, true);
        }
        return {peel(b), peel(a.neg())};
    }
    St<T, K> from_limbs(int cls) {
        for (int tries = 0; tries < 8; ++tries) {
            St<T, K> s{limbwise(head(cls)), limbwise(head(cls))};
            if (order_ok<T, K>(s.u, s.n)) return s;
            std::swap(s.u, s.n);
            if (order_ok<T, K>(s.u, s.n)) return s;
        }
        return {limbwise(head(cls)), inf_bound()};
    }
    St<T, K> state() {
        const double r = uni();
        const int cls = r < 0.6 ? 0 : (r < 0.72 ? 1 : (r < 0.86 ? 2 : 3));
        const double c = uni();
        if (c < 0.07) return special();
        if (c < 0.5) return from_values(cls);
        return from_limbs(cls);
    }
    // Deep cancellation: y close to -x (sum) or to x (difference), from the exact values.
    St<T, K> cancel(const St<T, K>& x, bool same) {
        if (!std::isfinite(x.u[0]) || !std::isfinite(x.n[0])) return state();
        Big<T> b = val<T, K>(x.u), a = val<T, K>(x.n).neg();
        Big<T> lo = same ? a : b.neg(), hi = same ? b : a.neg();
        if (uni() < 0.5) {   // nudge by a small amount
            T last = x.u[K - 1] != 0 ? x.u[K - 1] : x.u[0];
            if (last != 0) {
                const T dlt = std::ldexp(std::fabs(last), -pick(FP<T>::P));
                if (rng() & 1) hi.add_num(dlt);
                else lo.add_num(dlt, true);
            }
        }
        if (cmp<T>(hi, lo) < 0) std::swap(hi, lo);
        return {peel(hi), peel(lo.neg())};
    }
    // The other bound of an operand whose bound is B (test_upward4.py's edge_other).
    std::array<T, K> other(const std::array<T, K>& B, int sign) {
        for (int tries = 0; tries < 50; ++tries) {
            std::array<T, K> o = (rng() & 1) ? limbwise(head(0)) : peel(value(0));
            if (!std::isfinite(o[0])) continue;
            const Big<T> vo = val<T, K>(o);
            if ((sign == 0 && vo.sign() >= 0) || (sign != 0 && vo.sign() <= 0 && cmp<T>(vo.neg(), val<T, K>(B)) <= 0)) return o;
        }
        return std::array<T, K>{};
    }
    // Products near overflow (or near eta): heads p0 q0 just below Omega (or eta), later limbs mostly
    // the farthest, the four sign kinds.
    void edge(bool square, St<T, K>& x, St<T, K>& y) {
        const bool low = uni() < 0.25;
        T p0, q0;
        if (square) {
            p0 = low ? std::sqrt(ETA) : std::sqrt(std::nextafter(MAXV, T(0)));
            p0 = std::nextafter(p0, T(0));   // rounded upward: step below
            while (!low && p0 * p0 > std::nextafter(MAXV, T(0))) p0 = std::nextafter(p0, T(0));
            for (int s = pick(3); s > 0; --s) p0 = std::nextafter(p0, T(0));
            q0 = p0;
        } else {
            p0 = std::ldexp(mant(), low ? std::numeric_limits<T>::min_exponent - pick(20) - 1 : pick(EMAXE - 1) - pick(20));
            if (low) {
                q0 = std::ldexp(T(1), FP<T>::EMIN + 1 + pick(8)) / p0;   // p0 q0 near eta
                q0 = std::fabs(q0);
            } else {
                q0 = std::nextafter(MAXV, T(0)) / p0;   // rounded upward: then step down until p0 q0 <= pred(Omega)
                while (q0 > 0 && p0 * q0 > std::nextafter(MAXV, T(0))) q0 = std::nextafter(q0, T(0));
            }
            for (int s = pick(3); s > 0; --s) q0 = std::nextafter(q0, T(0));
            if (!(q0 > 0) || !std::isfinite(q0)) q0 = T(1);
        }
        std::array<T, K> P = limbwise(p0, 0.7, 0.05), Q = square ? P : limbwise(q0, 0.7, 0.05);
        const int kind = pick(4);
        if (square) {
            static constexpr int SIGNS[4] = {1, -1, 0, 0};
            const int sign = SIGNS[kind];
            const std::array<T, K> Ob = other(P, sign);
            x = sign >= 0 ? St<T, K>{P, Ob} : St<T, K>{Ob, P};
            y = x;
            return;
        }
        static constexpr int SX[4] = {1, -1, 1, 0}, SY[4] = {1, -1, -1, 0};
        St<T, K> X_{P, other(P, SX[kind])}, Y_{Q, other(Q, SY[kind])};
        if (kind == 2) std::swap(Y_.u, Y_.n);
        if (kind == 1) {
            std::swap(X_.u, X_.n);
            std::swap(Y_.u, Y_.n);
        }
        x = X_;
        y = Y_;
    }
    T number() {
        const double r = uni();
        if (r < 0.03) return std::numeric_limits<T>::quiet_NaN();
        if (r < 0.06) return signed_(INFV);
        if (r < 0.1) return signed_(T(0));
        if (r < 0.14) return signed_(MAXV);
        if (r < 0.18) return signed_(std::ldexp(mant(), std::numeric_limits<T>::min_exponent - 1 - pick(FP<T>::P)));
        return head(uni() < 0.8 ? 0 : 3);
    }
    void operands(int k, St<T, K>& x, St<T, K>& y, T& t) {
        t = 0;
        x = state();
        y = state();
        const double r = uni();
        if ((k == ADD || k == SUB) && r < 0.3) y = cancel(x, k == SUB);
        if ((k == MUL || k == SQR) && r < 0.3) edge(k == SQR, x, y);
        if (is_num(k)) {
            t = number();
            if (k == ADD_NUM && r < 0.2 && std::isfinite(x.u[0])) t = -x.u[0];
        }
    }
};

// --------------------------------------------------------------------------------------------
// The runs

template <class T, int K>
static std::string text(int k, const St<T, K>& x, const St<T, K>& y, T t, const St<T, K>& z) {
    auto lim = [](const std::array<T, K>& b) {
        std::string s = "(";
        char buf[64];
        for (int i = 0; i < K; ++i) {
            std::snprintf(buf, sizeof buf, "%a", static_cast<double>(b[i]));
            s += (i ? ", " : "") + std::string(buf);
        }
        return s + ")";
    };
    std::string s = "x = U " + lim(x.u) + " N " + lim(x.n);
    if (is_binary(k)) s += "; y = U " + lim(y.u) + " N " + lim(y.n);
    if (is_num(k)) {
        char buf[64];
        std::snprintf(buf, sizeof buf, "%a", static_cast<double>(t));
        s += "; t = " + std::string(buf);
    }
    return s + " -> z = U " + lim(z.u) + " N " + lim(z.n);
}

struct Stats {
    long cases = 0, fails = 0, by[4] = {0, 0, 0, 0};
    std::string first;
    // against the shipped kernels: bits differ, value/state differ; K = 2: tighter, looser, mixed
    long sh_cases = 0, sh_bits = 0, sh_value = 0, tighter = 0, looser = 0, mixed = 0;
    std::string sh_first;
    void merge(const Stats& o) {
        cases += o.cases;
        fails += o.fails;
        for (int i = 0; i < 4; ++i) by[i] += o.by[i];
        if (first.empty()) first = o.first;
        sh_cases += o.sh_cases;
        sh_bits += o.sh_bits;
        sh_value += o.sh_value;
        tighter += o.tighter;
        looser += o.looser;
        mixed += o.mixed;
        if (sh_first.empty()) sh_first = o.sh_first;
    }
};

#if KAIRN_UPWARD_FORM == KAIRN_UPWARD_FORM_NUMBERS
using CmpOps = ug::NumbersOps<ug::HardArith<double>>;   // the shipped form: two numbers
static const char* FORM = "numbers";
#else
using CmpOps = ug::RegOps;   // the shipped form: one register
static const char* FORM = "register";
#endif

template <class O, class T, int K>
static void one_case(int k, Gen<T, K>& g, Stats& st) {
    St<T, K> x, y;
    T t;
    g.operands(k, x, y, t);
    if (!canonical<T, K>(x) || !canonical<T, K>(y)) {
        std::fprintf(stderr, "generator: not canonical (%s K=%d): %s\n", FP<T>::name(), K, text<T, K>(k, x, y, t, x).c_str());
        std::abort();
    }
    const St<T, K> z = run<O, T, K>(k, x, y, t);
    const int bad = judge<T, K>(k, x, y, t, z);
    ++st.cases;
    if (bad) {
        ++st.fails;
        std::string w;
        for (int i = 0; i < 4; ++i)
            if (bad & (1 << i)) {
                ++st.by[i];
                w += std::string(w.empty() ? "" : ",") + CONCL[i];
            }
        if (st.first.empty()) st.first = "[" + w + "] " + text<T, K>(k, x, y, t, z);
    }
    if constexpr (std::is_same_v<T, double> && std::is_same_v<O, CmpOps> && (K == 4 || K == 2)) {
        St<double, K> s;
        if constexpr (K == 4)
            s = shipped4(k, x, y, t);
        else
            s = shipped2(k, x, y, t);
        ++st.sh_cases;
        const bool bits = same_state_bits<T, K>(z, s);
        const int cu = cmp_bound<T, K>(z.u, s.u), cn = cmp_bound<T, K>(z.n, s.n);
        const bool value = cu == 0 && cn == 0 && empty_state<T, K>(z) == empty_state<T, K>(s);
        if (!bits) ++st.sh_bits;
        if (!value) {
            ++st.sh_value;
            if (cu != 2 && cn != 2) {
                if (cu <= 0 && cn <= 0) ++st.tighter;
                else if (cu >= 0 && cn >= 0) ++st.looser;
                else ++st.mixed;
            } else {
                ++st.mixed;
            }
        }
        if ((K == 4 ? (k == ADD_NUM || k == MUL_NUM ? !value : !bits) : !value) && st.sh_first.empty())
            st.sh_first = text<T, K>(k, x, y, t, z) + " | shipped U (" + std::to_string(s.u[0]) + ", ...) N (" + std::to_string(s.n[0]) + ", ...)";
    }
}

struct Opts {
    long n = 100000;
    int threads = 1;
    std::uint64_t seed = 1;
    std::vector<int> ks;
    bool dbl = true, flt = true;
};

template <class O, class T, int K>
static long run_all(const Opts& o, const char* form) {
    long failed = 0;
    for (int k = 0; k < NKERN; ++k) {
        std::vector<Stats> per(o.threads);
        std::vector<std::thread> th;
        for (int w = 0; w < o.threads; ++w)
            th.emplace_back([&, w] {
                std::fesetround(FE_UPWARD);
                Gen<T, K> g(o.seed * 1000003u + static_cast<std::uint64_t>(k) * 7919u + static_cast<std::uint64_t>(w) * 104729u + K * 31u +
                            (std::is_same_v<T, float> ? 17u : 0u));
                const long mine = o.n / o.threads + (w < o.n % o.threads ? 1 : 0);
                for (long i = 0; i < mine; ++i) one_case<O, T, K>(k, g, per[w]);
            });
        for (auto& t : th) t.join();
        Stats st;
        for (auto& s : per) st.merge(s);
        std::printf("%s K=%d %-8s %-11s %10ld cases: %ld failed (I1 %ld, I2 %ld, I3 %ld, I5' %ld)", FP<T>::name(), K, form, KNAME[k], st.cases,
                    st.fails, st.by[0], st.by[1], st.by[2], st.by[3]);
        if (st.sh_cases) {
            if (K == 4)
                std::printf("; shipped upward4 (%s form): %ld differ in bits, %ld in value or state", FORM, st.sh_bits, st.sh_value);
            else
                std::printf("; shipped upward2: %ld differ in bits, %ld in value or state (generic tighter %ld, looser %ld, mixed %ld)",
                            st.sh_bits, st.sh_value, st.tighter, st.looser, st.mixed);
        }
        std::printf("\n");
        if (st.fails) std::printf("    first failure: %s\n", st.first.c_str());
        if (K == 4 && !st.sh_first.empty()) std::printf("    first difference from the shipped kernel: %s\n", st.sh_first.c_str());
        std::fflush(stdout);
        failed += st.fails;
    }
    return failed;
}

template <int K>
static long run_k(const Opts& o) {
    long failed = 0;
    if (o.dbl) {
        failed += run_all<ug::RegOps, double, K>(o, "register");
        failed += run_all<ug::NumbersOps<ug::HardArith<double>>, double, K>(o, "numbers");
    }
    if (o.flt) {
        failed += run_all<ug::NumbersOps<ug::HardArith<float>>, float, K>(o, "numbers");
#ifdef UG_PRINTED
        failed += run_all<FloatRegister, float, K>(o, "register");
#endif
    }
    return failed;
}

int main(int argc, char** argv) {
    Opts o;
    if (argc < 2) {
        std::fprintf(stderr, "usage: check_b64 N [--threads T] [--seed S] [--k 2,3,..] [--type double|float|both]\n");
        return 2;
    }
    o.n = std::atol(argv[1]);
    for (int a = 2; a < argc; ++a) {
        const std::string w = argv[a];
        if (w == "--threads") o.threads = std::atoi(argv[++a]);
        else if (w == "--seed") o.seed = std::strtoull(argv[++a], nullptr, 10);
        else if (w == "--type") {
            const std::string t = argv[++a];
            o.dbl = t != "float";
            o.flt = t != "double";
        } else if (w == "--k") {
            for (const char* p = argv[++a]; *p; ++p)
                if (*p >= '2' && *p <= '8') o.ks.push_back(*p - '0');
        }
    }
    if (o.ks.empty()) o.ks = {2, 3, 4, 5, 6, 7, 8};
    std::printf("check_b64: %ld cases per kernel, K and type; shipped kernels in the %s form\n", o.n, FORM);
    long failed = 0;
    for (int K : o.ks) {
        switch (K) {
        case 2: failed += run_k<2>(o); break;
        case 3: failed += run_k<3>(o); break;
        case 4: failed += run_k<4>(o); break;
        case 5: failed += run_k<5>(o); break;
        case 6: failed += run_k<6>(o); break;
        case 7: failed += run_k<7>(o); break;
        case 8: failed += run_k<8>(o); break;
        }
    }
#ifdef UG_PRINTED
    std::printf("printed template: %ld cases, %ld differ from the prototype\n", proto_cases.load(), proto_diffs.load());
    failed += proto_diffs.load();
#endif
    std::printf("check_b64 done: %ld failed\n", failed);
    return failed ? 1 : 0;
}
