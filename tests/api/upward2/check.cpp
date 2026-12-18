// api.upward2.check and its variants: the exact checks of kairn::upward::Interval<double, 2>
// (include/kairn/upward2.hpp; docs/concepts/upward.md), ported from the checks of the experimental
// two-limb header it replaces (step M8 of docs/developer/design/upward-multi.md). Requires the
// rounding mode upward set by kairn::upward::Scope and the options of docs/concepts/upward.md (GCC
// and Clang -frounding-math): every operation of the type below runs inside a Scope (the functions
// on arrays hold their own); the checks themselves run under rounding to nearest.
//
// For each class of operands (n pairs each, from a fixed seed, the same with every compiler) and
// each operation (+, -, *, the square, x + t, x - t, t - x, x * t, -x, the conversion from the
// default type, the functions on arrays): the result must be canonical (the empty set exactly when
// an operand is; otherwise each pair (h, l) upper-normalized, l <= 0 and |l| below the gap under h,
// and the two pairs not crossed), contain the exact range (exact arithmetic, exact.hpp), and, where
// the operands are bounded and the exact range is within 2^1023 in magnitude, have each bound
// within A |v| + B of the exact one v: the statements I4' of the design page, A = 64 u^2 and B =
// 16 eta for the sums, 40 u^2 and 8 eta for the products and the square, 4 u^2 and 0 for the
// conversion, u = 2^-53 (whether each is proved: docs/proofs/index.md). The same operands through
// the default kairn::Interval<double, 2> are checked the same way (a check of the checker), and the
// excess of each bound over the exact one, relative, in units of u^2 = 2^-106, is printed for both.
// The sum and the difference on arrays must give the operators' results (the same values); the
// product on arrays has a kernel of its own (upward_mul_sel2_2) with the operator's statement, judged
// as the operator, its differences from the operator's results counted and printed, but where its
// result has a head +-MAX, which only the operator's kernel returns (it must then be the operator's
// result). The members: lower()
// and upper() the tightest numbers outside the bounds, the predicates their definitions, width()
// and radius() at least the exact ones and within the sum's bound of them (and the width at most
// one number above RU of the width, as the experimental header's), the conversions to and from one
// limb, and the conversion to the default type the same bounds. Then every pair of a list of
// special values: the result must contain the exact range in the extended reals (0 times infinity
// is 0) and be canonical, and is compared with Interval<double, 2>'s. Last, the product on arrays near
// Omega, on operands of the shape of its old fault (run_near_omega). The exact operations of stage
// S1 (abs, min, max, ieee1788::less, ieee1788::strictLess, is_common()) on every pair of operands of
// the classes and of the special values, and on pairs that share bounds, against their definitions
// on the exact bounds (check_exact). Exit status 0 when nothing failed.
//
// Built with KAIRN_TEST_FLOAT (api.upward2.check.float and its variants), the same checks of
// kairn::upward::Interval<float, 2> against kairn::Interval<float, 2>: the constants of binary32
// (u = 2^-24, so u^2 = 2^-48, eta = 2^-149, the hypothesis of I4' 2^127), operand classes and special
// values scaled to its range and precision, and near Omega the factorizations of pred(MAX) in
// binary32 (no operands of the old fault there: it was found in binary64). Every float is a double,
// so the exact arithmetic and the bounds read are those of the double program.
//
// Usage: kairn-api-upward2-check [N per class (default 2000000)] [seed] [threads]
#include <kairn/kairn.hpp>
#include <kairn/upward2.hpp>

#include <algorithm>
#include <atomic>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <limits>
#include <mutex>
#include <string>
#include <thread>
#include <vector>

#include "exact.hpp"

namespace {

using x2test::Exact;
// The limbs of the type under test; the checker's own numbers are doubles (every float is one).
#if defined(KAIRN_TEST_FLOAT)
using L = float;
#else
using L = double;
#endif
using U2 = kairn::upward::Interval<L, 2>;
using U1 = kairn::upward::Interval<L>;
using I2 = kairn::Interval<L, 2>;
using kairn::unverified;

constexpr bool kFloat = sizeof(L) == 4;
const char* const kFormat = kFloat ? "float" : "double";
constexpr double kInf = std::numeric_limits<double>::infinity();
constexpr double kMax = std::numeric_limits<L>::max();
constexpr double kU = kFloat ? 0x1p-24 : 0x1p-53;
constexpr double kU2 = kFloat ? 0x1p-48 : 0x1p-106;
constexpr double kEta = kFloat ? 0x1p-149 : 0x1p-1074;
// The hypothesis of I4': every member of the exact range at most 2^(emax - 1) in magnitude.
constexpr double kHalfOverflow = kFloat ? 0x1p127 : 0x1p1023;
// The operands' scale: the exponents of the chained operands and the relative half-widths of the
// narrow ones (2^-20 to 2^-100 in binary64, 2^-10 to 2^-50 in binary32: a pair of limbs holds 106 or
// 48 bits).
constexpr int kChain = kFloat ? 15 : 30;
constexpr int kRelMin = kFloat ? 10 : 20;
constexpr int kRelMax = kFloat ? 50 : 100;
// The next number of the format after v (a number of the format) toward `to`.
double next_l(double v, double to) { return double(std::nextafter(L(v), L(to))); }

struct Rng {
    std::uint64_t s;
    std::uint64_t next() {
        std::uint64_t z = (s += 0x9e3779b97f4a7c15u);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
        return z ^ (z >> 31);
    }
    double unit() { return double(next() >> 11) * 0x1p-53; }
    int range(int a, int b) { return a + int(next() % std::uint64_t(b - a + 1)); }
};

// --- Operands: the default form, (l0, l1, h0, h1), each bound normalized to nearest ------------------

struct P2 {
    L h, l;
};
P2 renorm(L a, L b) {   // |a| >= |b|, rounding to nearest
    const L s = a + b;
    return {s, b - (s - a)};
}
bool lt(P2 a, P2 b) { return a.h < b.h || (a.h == b.h && a.l < b.l); }
P2 number(Rng& g, int kmin, int kmax) {
    const L sign = (g.next() & 1) ? L(1) : L(-1);
    const L m = L(1) + L(g.unit());
    const int k = g.range(kmin, kmax);
    const L h = sign * std::ldexp(m, k);
    const int kind = g.range(0, 7);
    L l = L(double(h) * (g.unit() - 0.5) * kU);
    if (kind == 0) l = 0;
    if (kind == 1) l = std::ldexp(l, -g.range(1, kFloat ? 20 : 40));
    P2 p = renorm(h, l);
    if (!(std::fabs(p.h) <= L(kMax))) p = {std::copysign(L(kMax), h), L(0)};
    return {p.h, p.l + L(0)};
}
struct DI {
    L l0, l1, h0, h1;
};
DI put(P2 lo, P2 hi) {
    if (lt(hi, lo)) std::swap(lo, hi);
    return {lo.h + L(0), lo.l + L(0), hi.h + L(0), hi.l + L(0)};
}
// Kinds: 0 narrow (half-width 2^-rel of the center), 1 two unrelated bounds, 2 around zero, 3 a
// point, 4 one bound zero, 5 [0, 0].
DI interval(Rng& g, int kind, int kmin, int kmax, int rel) {
    const P2 c = number(g, kmin, kmax);
    if (kind == 0) {
        const L w = L(std::fabs(double(c.h)) * std::ldexp(0.5 + 0.5 * g.unit(), -rel));
        // A bound beyond the overflow threshold is the largest finite number of its sign, as number()
        // makes it: the center within 2^-rel of MAX would otherwise give a bound -inf + inf (seen
        // in binary32, whose kRelMin is 10, once in the full tier's million cases of the class
        // near overflow; never reached in binary64, whose streams are unchanged).
        const auto finite = [](P2 p) { return std::fabs(p.h) <= L(kMax) ? p : P2{std::copysign(L(kMax), p.h), L(0)}; };
        return put(finite(renorm(c.h, c.l - w)), finite(renorm(c.h, c.l + w)));
    }
    if (kind == 1) return put(c, number(g, kmin, kmax));
    if (kind == 2) {
        const P2 d = number(g, kmin, kmax);
        return put({-std::fabs(c.h), c.h < 0 ? c.l : -c.l}, {std::fabs(d.h), d.h < 0 ? -d.l : d.l});
    }
    if (kind == 3) return put(c, c);
    if (kind == 4) return put(c, {0.0, 0.0});
    return {0.0, 0.0, 0.0, 0.0};
}

// --- Bounds in the extended reals --------------------------------------------------------------------

// A bound: -inf, +inf, or the finite value h + l.
struct XV {
    int inf;   // -1, 0, +1
    double h, l;
};
XV xv(double h, double l) {
    if (h == kInf) return {1, 0, 0};
    if (h == -kInf) return {-1, 0, 0};
    return {0, h, l};
}
// The bounds of a result of the type, exactly: lower -(nh + nl), upper uh + ul.
struct Res {
    bool empty;
    XV lo, hi;
    L uh, nh, ul, nl;
};
Res res_of(const U2& z) {
    L p[4];
    z.to_limbs(p);
    Res r{};
    r.uh = p[0];
    r.nh = p[1];
    r.ul = p[2];
    r.nl = p[3];
    r.empty = p[0] != p[0] || p[1] != p[1];
    r.hi = xv(p[0], p[2]);
    r.lo = p[1] == kInf ? XV{-1, 0, 0} : XV{0, -p[1], -p[3]};
    return r;
}
Res res_of(const I2& z) {
    Res r{};
    const L l0 = z.lower().limb[0], l1 = z.lower().limb[1], h0 = z.upper().limb[0], h1 = z.upper().limb[1];
    r.empty = l0 == kInf && h0 == -kInf;
    r.lo = xv(l0, l1);
    r.hi = xv(h0, h1);
    return r;
}
Res res_of(const DI& x) { return res_of(I2::from_limbs(&x.l0)); }

// The sign of a - b, a and b bounds.
int cmp_xv(const XV& a, const XV& b, Exact& t) {
    if (a.inf || b.inf) return a.inf == b.inf ? 0 : (a.inf - b.inf > 0 ? 1 : -1);
    t.clear();
    t.add(a.h);
    t.add(a.l);
    t.sub(b.h);
    t.sub(b.l);
    return t.sign();
}

// A corner of a product: 0 (a zero factor), +-inf, or the exact product of two finite bounds.
struct Corner {
    int inf;    // -1, 0, +1 (0: finite or zero)
    bool zero;  // exactly zero
    double a0, a1, b0, b1;
};
int sgn(const XV& v) {
    if (v.inf) return v.inf;
    return v.h > 0 ? 1 : v.h < 0 ? -1 : (v.l > 0 ? 1 : v.l < 0 ? -1 : 0);
}
Corner corner(const XV& a, const XV& b) {
    const int sa = sgn(a), sb = sgn(b);
    if (sa == 0 || sb == 0) return {0, true, 0, 0, 0, 0};
    if (a.inf || b.inf) return {sa * sb, false, 0, 0, 0, 0};
    return {0, false, a.h, a.l, b.h, b.l};
}
// The sign of v - c for a bound v and a corner c; the value of v - c and of c (approximate).
int cmp_corner(const XV& v, const Corner& c, Exact& t, double* diff = nullptr, double* cval = nullptr) {
    if (v.inf || c.inf) {
        if (diff) *diff = 0;
        if (cval) *cval = 0;
        return v.inf == c.inf ? 0 : (v.inf - c.inf > 0 ? 1 : -1);
    }
    t.clear();
    if (!c.zero) {
        t.add_product(c.a0, c.b0);
        t.add_product(c.a0, c.b1);
        t.add_product(c.a1, c.b0);
        t.add_product(c.a1, c.b1);
    }
    if (cval) *cval = t.value();
    t.sub(v.h);
    t.sub(v.l);
    const int s = -t.sign();
    if (diff) *diff = -t.value();
    return s;
}

// --- The check of one result ---------------------------------------------------------------------------

enum Op { ADD, SUB, MUL, SQR, ADD_NUM, SUB_NUM, NUM_SUB, MUL_NUM, NEG, CONV, ARR_ADD, ARR_SUB, ARR_MUL, N_OPS };
const char* const kOpName[N_OPS] = {"add", "sub", "mul", "sqr", "add_num", "sub_num", "num_sub", "mul_num", "neg", "conv",
                                    "arrays.add", "arrays.sub", "arrays.mul"};
// The operator of a function on arrays.
Op judged(Op op) { return op == ARR_ADD ? ADD : op == ARR_SUB ? SUB : op == ARR_MUL ? MUL : op; }
// The constants of the width bound of each operation (I4'), in units of u^2 and eta.
void constants(Op op, double& a, double& b) {
    switch (judged(op)) {
    case ADD:
    case SUB:
    case ADD_NUM:
    case SUB_NUM:
    case NUM_SUB:
    case NEG: a = 64, b = 16; break;
    case CONV: a = 4, b = 0; break;
    default: a = 40, b = 8; break;
    }
}

// The functions on arrays on n pairs of operands: z[k] = x[k] op y[k].
void apply_arrays(Op op, const std::vector<U2>& x, const std::vector<U2>& y, std::vector<U2>& z) {
    const std::size_t n = x.size();
    std::vector<L> a(12 * n);
    L* uh[3];
    L* ul[3];
    L* nh[3];
    L* nl[3];
    for (int k = 0; k < 3; ++k) {
        uh[k] = &a[(4 * k) * n];
        ul[k] = &a[(4 * k + 1) * n];
        nh[k] = &a[(4 * k + 2) * n];
        nl[k] = &a[(4 * k + 3) * n];
    }
    for (std::size_t i = 0; i < n; ++i) {
        L p[4], q[4];
        x[i].to_limbs(p);   // uh, nh, ul, nl
        y[i].to_limbs(q);
        uh[0][i] = p[0], nh[0][i] = p[1], ul[0][i] = p[2], nl[0][i] = p[3];
        uh[1][i] = q[0], nh[1][i] = q[1], ul[1][i] = q[2], nl[1][i] = q[3];
    }
    const kairn::upward::View<const L, 2> cx(uh[0], ul[0], nh[0], nl[0], n), cy(uh[1], ul[1], nh[1], nl[1], n);
    const kairn::upward::View<L, 2> vz(uh[2], ul[2], nh[2], nl[2], n);
    if (op == ARR_ADD) kairn::upward::add(vz, cx, cy);
    else if (op == ARR_SUB) kairn::upward::sub(vz, cx, cy);
    else kairn::upward::mul(vz, unverified(cx), cy);
    z.resize(n);
    for (std::size_t i = 0; i < n; ++i) {
        const L r[4] = {uh[2][i], nh[2][i], ul[2][i], nl[2][i]};
        z[i] = U2::from_limbs(r);
    }
}

struct Verdict {
    bool ok = true;
    bool canonical = true;
    bool tight = true;
    std::string why;
    // The excess of each bound over the exact one, and the exact bound (approximate), when both
    // are finite; flags when not measured.
    double ex[2] = {0, 0}, ref[2] = {0, 0};
    bool measured[2] = {false, false};
};

// Upper-normalized: l <= 0 and h + l > pred(h); a head +inf, +-MAX or 0: l == 0; no head -inf, no NaN.
bool normalized_pair(double h, double l) {
    if (h != h || l != l || h == -kInf) return false;
    if (h == kInf || std::fabs(h) == kMax || h == 0) return l == 0;
    if (l > 0) return false;
    const double gap = h - next_l(h, -kInf);   // exact
    return -l < gap;
}
// A canonical state (the class comment of kairn::upward::Interval<T, 2>), written here from the
// definition: the empty set, quiet NaN heads and second limbs NaN or zero; otherwise two
// upper-normalized pairs, (+inf, 0) for an unbounded side, and lo <= hi, in exact arithmetic.
bool quiet(L v) {
    if (v == v) return false;
    // The leading bit of the fraction: bit 51 of a double, bit 22 of a float.
    if constexpr (kFloat) {
        std::uint32_t b;
        std::memcpy(&b, &v, 4);
        return (b & 0x00400000u) != 0;
    } else {
        std::uint64_t b;
        std::memcpy(&b, &v, 8);
        return (b & 0x0008000000000000u) != 0;
    }
}
bool canonical(const Res& z, Exact& e) {
    if (z.uh != z.uh || z.nh != z.nh)
        return quiet(z.uh) && quiet(z.nh) && (z.ul != z.ul || z.ul == 0) && (z.nl != z.nl || z.nl == 0);
    if (!normalized_pair(z.uh, z.ul) || !normalized_pair(z.nh, z.nl)) return false;
    if (z.uh == kInf || z.nh == kInf) return true;
    e.clear();
    e.add(z.uh);
    e.add(z.ul);
    e.add(z.nh);
    e.add(z.nl);
    return e.sign() >= 0;
}

// x op y (y unused for the unary ones; t the number of the operations with a number), the operands
// as the default form's bounds (exactly the values the type holds), z the result.
Verdict judge(Op op, const Res& x, const Res& y, double t, const Res& z, bool type_result, Exact& e) {
    Verdict v;
    op = judged(op);
    const bool unary = op == SQR || op == NEG || op == CONV || op == ADD_NUM || op == SUB_NUM || op == NUM_SUB || op == MUL_NUM;
    const bool empty_in = x.empty || (!unary && y.empty);
    if (type_result && !canonical(z, e)) {
        v.canonical = false;
        v.why = "the result is not canonical; ";
    }
    if (empty_in) {
        if (!z.empty) {
            v.ok = false;
            v.why += "an empty operand, a result that is not empty";
        }
        return v;
    }
    if (z.empty) {
        v.ok = false;
        v.why += "nonempty operands, an empty result";
        return v;
    }
    const XV ty = std::fabs(t) < kInf ? XV{0, t, 0.0} : XV{t > 0 ? 1 : -1, 0, 0};
    const XV nty = std::fabs(t) < kInf ? XV{0, -t, 0.0} : XV{t > 0 ? -1 : 1, 0, 0};
    const bool t_whole = !(std::fabs(t) < kInf);   // the interval of a number that is not finite is the whole line
    // Sums: compare z.lo with al + bl, z.hi with ah + bh, in the extended reals.
    auto check_sum = [&](const XV& al, const XV& bl, const XV& ah, const XV& bh) {
        for (int side = 0; side < 2; ++side) {
            const XV& a = side ? ah : al;
            const XV& b = side ? bh : bl;
            const XV& zb = side ? z.hi : z.lo;
            const int inf = a.inf ? a.inf : b.inf;   // never -inf + +inf for canonical operands
            if (inf) {
                if (zb.inf != inf) {
                    v.ok = false;
                    v.why += side ? "upper bound below an infinite upper bound; " : "lower bound above an infinite lower bound; ";
                }
                continue;
            }
            if (zb.inf) {
                if (zb.inf != (side ? 1 : -1)) {
                    v.ok = false;
                    v.why += "an infinite bound on the wrong side; ";
                }
                continue;
            }
            e.clear();
            e.add(a.h);
            e.add(a.l);
            e.add(b.h);
            e.add(b.l);
            const double refv = e.value();
            e.sub(zb.h);
            e.sub(zb.l);
            const int s = e.sign();   // exact - z
            const bool good = side ? s <= 0 : s >= 0;
            if (!good) {
                v.ok = false;
                v.why += side ? "upper bound below the exact one; " : "lower bound above the exact one; ";
            }
            v.ex[side] = std::fabs(e.value());
            v.ref[side] = refv;
            v.measured[side] = true;
        }
    };
    auto check_corners = [&](const std::vector<Corner>& cs) {
        // z.lo <= every corner, z.hi >= every corner; the excess over the extreme corner.
        for (int side = 0; side < 2; ++side) {
            const XV& zb = side ? z.hi : z.lo;
            double best = kInf, bestref = 0;
            bool finite_all = !zb.inf;
            for (const Corner& c : cs) {
                double diff = 0, cval = 0;
                const int s = cmp_corner(zb, c, e, &diff, &cval);   // sign of zb - c
                if (side ? s < 0 : s > 0) {
                    v.ok = false;
                    v.why += side ? "upper bound below a product of bounds; " : "lower bound above a product of bounds; ";
                }
                if (c.inf) finite_all = false;
                const double d = std::fabs(diff);
                if (d < best) {
                    best = d;
                    bestref = cval;
                }
            }
            if (finite_all) {
                v.ex[side] = best;
                v.ref[side] = bestref;
                v.measured[side] = true;
            }
        }
    };
    switch (op) {
    case ADD: check_sum(x.lo, y.lo, x.hi, y.hi); break;
    case SUB: {
        const XV nyl{-y.hi.inf, -y.hi.h, -y.hi.l}, nyh{-y.lo.inf, -y.lo.h, -y.lo.l};
        check_sum(x.lo, nyl, x.hi, nyh);
        break;
    }
    case ADD_NUM:
    case SUB_NUM:
    case NUM_SUB:
        if (t_whole) {
            if (!(z.lo.inf == -1 && z.hi.inf == 1)) {
                v.ok = false;
                v.why += "an operation with a number that is not finite: not the whole line; ";
            }
        } else if (op == ADD_NUM) {
            check_sum(x.lo, ty, x.hi, ty);
        } else if (op == SUB_NUM) {
            check_sum(x.lo, nty, x.hi, nty);
        } else {   // t - x = [t - hi, t - lo]
            check_sum(ty, XV{-x.hi.inf, -x.hi.h, -x.hi.l}, ty, XV{-x.lo.inf, -x.lo.h, -x.lo.l});
        }
        break;
    case NEG: check_sum(XV{-x.hi.inf, -x.hi.h, -x.hi.l}, XV{0, 0, 0}, XV{-x.lo.inf, -x.lo.h, -x.lo.l}, XV{0, 0, 0}); break;
    case CONV: check_sum(x.lo, XV{0, 0, 0}, x.hi, XV{0, 0, 0}); break;
    case SQR: {
        // The range of t^2 over x: [lo^2, hi^2] (lo >= 0), [hi^2, lo^2] (hi <= 0), [0, max] otherwise.
        const int sl = sgn(x.lo), sh = sgn(x.hi);
        std::vector<Corner> lc, hc;
        if (sl >= 0) {
            lc = {corner(x.lo, x.lo)};
            hc = {corner(x.hi, x.hi)};
        } else if (sh <= 0) {
            lc = {corner(x.hi, x.hi)};
            hc = {corner(x.lo, x.lo)};
        } else {
            lc = {Corner{0, true, 0, 0, 0, 0}};
            hc = {corner(x.lo, x.lo), corner(x.hi, x.hi)};
        }
        double diff = 0, cval = 0;
        int s = cmp_corner(z.lo, lc[0], e, &diff, &cval);
        if (s > 0) {
            v.ok = false;
            v.why += "square: lower bound above the exact one; ";
        }
        if (!z.lo.inf && !lc[0].inf) {
            v.ex[0] = std::fabs(diff);
            v.ref[0] = cval;
            v.measured[0] = true;
        }
        double best = kInf, bestref = 0;
        bool fin = !z.hi.inf;
        for (const Corner& c : hc) {
            s = cmp_corner(z.hi, c, e, &diff, &cval);
            if (s < 0) {
                v.ok = false;
                v.why += "square: upper bound below the exact one; ";
            }
            if (c.inf) fin = false;
            if (std::fabs(diff) < best) {
                best = std::fabs(diff);
                bestref = cval;
            }
        }
        if (fin) {
            v.ex[1] = best;
            v.ref[1] = bestref;
            v.measured[1] = true;
        }
        break;
    }
    default: {   // the products
        std::vector<Corner> cs;
        if (op == MUL_NUM) {
            if (t_whole) {
                const XV w0{-1, 0, 0}, w1{1, 0, 0};
                cs = {corner(x.lo, w0), corner(x.lo, w1), corner(x.hi, w0), corner(x.hi, w1)};
            } else {
                cs = {corner(x.lo, ty), corner(x.hi, ty)};
            }
        } else {
            cs = {corner(x.lo, y.lo), corner(x.lo, y.hi), corner(x.hi, y.lo), corner(x.hi, y.hi)};
        }
        check_corners(cs);
        break;
    }
    }
    // I4': for bounded operands (and a finite number) whose exact range is within 2^1023 in
    // magnitude (2^127 in binary32), a bounded result, each bound within A |v| + B of the exact one.
    // Tested where the magnitude of the exact range, estimated on the heads, is at most 2^1022
    // (2^126; half the hypothesis, so that the estimate cannot cross it). The exact bounds are those measured above
    // (a sum, a product of bounds, 0 for the square across zero); the excess, computed exactly and
    // rounded to nearest, is compared with a margin of 2^-40 for that rounding.
    if (type_result) {
        const bool bounded = !x.lo.inf && !x.hi.inf && (unary || (!y.lo.inf && !y.hi.inf)) && !t_whole;
        double mag = 0;
        auto upd = [&](double a) { mag = std::max(mag, std::fabs(a)); };
        if (bounded) {
            switch (op) {
            case ADD: upd(x.lo.h + y.lo.h), upd(x.hi.h + y.hi.h); break;
            case SUB: upd(x.lo.h - y.hi.h), upd(x.hi.h - y.lo.h); break;
            case ADD_NUM: upd(x.lo.h + t), upd(x.hi.h + t); break;
            case SUB_NUM: upd(x.lo.h - t), upd(x.hi.h - t); break;
            case NUM_SUB: upd(t - x.hi.h), upd(t - x.lo.h); break;
            case NEG:
            case CONV: upd(x.lo.h), upd(x.hi.h); break;
            case SQR: upd(x.lo.h * x.lo.h), upd(x.hi.h * x.hi.h); break;
            case MUL_NUM: upd(x.lo.h * t), upd(x.hi.h * t); break;
            default: upd(x.lo.h * y.lo.h), upd(x.lo.h * y.hi.h), upd(x.hi.h * y.lo.h), upd(x.hi.h * y.hi.h); break;
            }
        }
        if (bounded && mag <= kHalfOverflow / 2) {
            if (z.lo.inf || z.hi.inf || !v.measured[0] || !v.measured[1]) {
                v.tight = false;
                v.why += "bounded operands, an exact range within half the hypothesis, an unbounded result; ";
            } else {
                double a = 0, b = 0;
                constants(op, a, b);
                for (int side = 0; side < 2; ++side) {
                    const double limit = (a * kU2 * std::fabs(v.ref[side]) + b * kEta) * (1 + 0x1p-40);
                    if (v.ex[side] > limit) {
                        v.tight = false;
                        v.why += side ? "upper bound beyond the width bound of its statement; "
                                      : "lower bound beyond the width bound of its statement; ";
                    }
                }
            }
        }
    }
    return v;
}

// --- The operations under test -------------------------------------------------------------------------

U2 apply(Op op, const U2& x, const U2& y, L t) {
    kairn::upward::Scope scope;
    switch (op) {
    case ADD: return x + y;
    case SUB: return x - y;
    case MUL: return unverified(x) * y;
    case SQR: return kairn::upward::sqr(unverified(x));
    case ADD_NUM: return x + t;
    case SUB_NUM: return x - t;
    case NUM_SUB: return t - x;
    case MUL_NUM: return unverified(x) * t;
    case NEG: return -x;
    default: return x;
    }
}
I2 apply_default(Op op, const I2& x, const I2& y, L t) {
    switch (judged(op)) {
    case ADD: return x + y;
    case SUB: return x - y;
    case SQR: return x * x;
    case ADD_NUM: return x + I2(t);
    case SUB_NUM: return x - I2(t);
    case NUM_SUB: return I2(t) - x;
    case MUL_NUM: return x * I2(t);
    case NEG: return -x;
    case CONV: return x;
    default: return x * y;
    }
}
U2 to_type(const DI& d) {
    const I2 k = I2::from_limbs(&d.l0);   // the default type, before the scope (it assumes rounding to nearest)
    kairn::upward::Scope scope;
    return kairn::upward::from_interval(k);
}
// The default interval of the type's value (kairn::upward::to_interval, under rounding to nearest).
// Its limbs are first tested canonical here (in every build), and a failure is counted and printed
// with the interval.
std::atomic<long> conversion_failures{0};
I2 to_default(const U2& z) {
    const I2 r = kairn::upward::to_interval(z);
    if (!kairn::detail::canonical_interval(r.lower(), r.upper())) {
        L p[4];
        z.to_limbs(p);
        if (conversion_failures++ < 5)
            std::printf("  CONVERSION not canonical: (%a %a | %a %a) gives [%a %a, %a %a]\n", p[0], p[1], p[2], p[3],
                        r.lower().limb[0], r.lower().limb[1], r.upper().limb[0], r.upper().limb[1]);
        return I2::whole();
    }
    return r;
}

// --- Statistics ------------------------------------------------------------------------------------------

struct Stat {
    long n = 0, bad = 0, noncanonical = 0, loose = 0, zero_ref = 0, exact = 0;
    std::vector<float> rel;
    std::string first_bad;
    void add(const Verdict& v, const std::string& what) {
        ++n;
        if (!v.ok) ++bad;
        if (!v.canonical) ++noncanonical;
        if (!v.tight) ++loose;
        if ((!v.ok || !v.canonical || !v.tight) && first_bad.empty()) first_bad = what + ": " + v.why;
        for (int s = 0; s < 2; ++s) {
            if (!v.measured[s]) continue;
            if (v.ex[s] == 0) ++exact;
            if (v.ref[s] == 0) ++zero_ref;
            else rel.push_back(float(v.ex[s] / std::fabs(v.ref[s]) / kU2));
        }
    }
    bool failed() const { return bad || noncanonical || loose; }
    double q(double f) {
        if (rel.empty()) return 0;
        const std::size_t k = std::min(rel.size() - 1, std::size_t(f * double(rel.size())));
        std::nth_element(rel.begin(), rel.begin() + long(k), rel.end());
        return rel[k];
    }
    double mx() { return rel.empty() ? 0 : *std::max_element(rel.begin(), rel.end()); }
};

// The members: lower() the greatest number <= the lower bound and upper() the least >= the upper
// bound; each predicate exactly its definition on the stored bounds; width() and radius() at least
// the exact ones, within the sum's bound of them, and the width at most one number above RU of it;
// the conversion to one limb containing x, the conversion back exact.
std::atomic<long> member_checks{0}, member_failures{0};
std::string check_members(const U2& x, const Res& rx, Exact& e) {
    member_checks++;
    std::string why;
    if (rx.empty) {
        if (x.certainly_positive() || x.certainly_negative() || x.contains_zero()) why += "a predicate true of the empty set; ";
        if (!(x.lower() == kInf && x.upper() == -kInf)) why += "the bounds of the empty set; ";
        L w, r;
        {
            kairn::upward::Scope scope;
            w = kairn::upward::width(x);
            r = kairn::upward::radius(x);
        }
        if (!(w != w && r != r)) why += "the width or the radius of the empty set is not NaN; ";
        return why;
    }
    auto tight = [&](L b, const XV& bound, bool upper) {
        if (bound.inf) return b == (bound.inf > 0 ? kInf : -kInf);
        const XV bv{0, b, 0.0};
        const int s = cmp_xv(bound, bv, e);   // bound - b
        if (upper ? s > 0 : s < 0) return false;
        const XV nb{0, next_l(b, upper ? -kInf : kInf), 0.0};
        const int s2 = cmp_xv(bound, nb, e);
        return upper ? s2 > 0 : s2 < 0;
    };
    if (!tight(x.lower(), rx.lo, false)) why += "lower() not tight; ";
    if (!tight(x.upper(), rx.hi, true)) why += "upper() not tight; ";
    const XV zero{0, 0.0, 0.0};
    const int sl = rx.lo.inf ? rx.lo.inf : cmp_xv(rx.lo, zero, e), sh = rx.hi.inf ? rx.hi.inf : cmp_xv(rx.hi, zero, e);
    if (x.certainly_positive() != (sl > 0)) why += "certainly_positive; ";
    if (x.certainly_negative() != (sh < 0)) why += "certainly_negative; ";
    if (x.contains_zero() != (sl <= 0 && sh >= 0)) why += "contains_zero; ";
    if (x.is_finite() != (!rx.lo.inf && !rx.hi.inf)) why += "is_finite; ";
    L w, r;
    {
        kairn::upward::Scope scope;
        w = kairn::upward::width(x);
        r = kairn::upward::radius(x);
    }
    if (rx.lo.inf || rx.hi.inf) {
        if (w != kInf || r != kInf) why += "width or radius of an unbounded interval; ";
    } else {
        e.clear();
        e.add(rx.hi.h);
        e.add(rx.hi.l);
        e.sub(rx.lo.h);
        e.sub(rx.lo.l);
        const double wv = e.value();
        Exact half = e;
        half.mul(0.5);
        const L ruw = x2test::ru_in<L>(e), rur = x2test::ru_in<L>(half);
        if (!(w >= ruw)) why += "width below the exact width; ";
        if (!(r >= rur)) why += "radius below the exact radius; ";
        if (w > std::nextafter(ruw, L(kInf))) why += "width more than one number above RU(width); ";
        // The statement: W <= w <= RU(W + 64 u^2 W + 16 eta), for W within 2^1023 (2^127).
        if (wv <= kHalfOverflow) {
            Exact limit = e;
            limit.add_product(wv, 64 * kU2 * (1 + 0x1p-40));   // 64 u^2 W, a little above
            limit.add(16 * kEta);
            if (w > x2test::ru_in<L>(limit)) why += "width beyond the width bound of its statement; ";
        }
    }
    const U1 o(x);
    L q[2];
    o.to_limbs(q);
    const XV ohi = q[0] == kInf ? XV{1, 0, 0} : XV{0, q[0], 0.0}, olo = q[1] == kInf ? XV{-1, 0, 0} : XV{0, -q[1], 0.0};
    if (!(rx.hi.inf ? ohi.inf == 1 : (ohi.inf == 1 || cmp_xv(ohi, rx.hi, e) >= 0))) why += "to one limb: upper bound below; ";
    if (!(rx.lo.inf ? olo.inf == -1 : (olo.inf == -1 || cmp_xv(olo, rx.lo, e) <= 0))) why += "to one limb: lower bound above; ";
    if (!(q[0] == x.upper() && -q[1] == x.lower())) why += "to one limb: not the heads; ";
    const U2 back(o);
    L b4[4];
    back.to_limbs(b4);
    if (!(b4[0] == q[0] && b4[1] == q[1] && b4[2] == 0 && b4[3] == 0)) why += "from one limb not exact; ";
    if (!why.empty()) member_failures++;
    return why;
}

std::mutex out_mutex;
std::atomic<int> failures{0};

std::string hex(const DI& d) {
    char b[160];
    std::snprintf(b, sizeof b, "[%a %a, %a %a]", d.l0, d.l1, d.h0, d.h1);
    return b;
}
std::string hex(const U2& z) {
    L p[4];
    z.to_limbs(p);
    char b[160];
    std::snprintf(b, sizeof b, "(%a %a | %a %a)", p[0], p[1], p[2], p[3]);
    return b;
}
// The same values (a zero of either sign, any NaN): a function on arrays against the operator.
bool same_values(const U2& a, const U2& b) {
    L p[4], q[4];
    a.to_limbs(p);
    b.to_limbs(q);
    for (int i = 0; i < 4; ++i)
        if (!(p[i] == q[i] || (p[i] != p[i] && q[i] != q[i]))) return false;
    return true;
}

// Stage S3 (x / y, x /= y, x / t, t / x, recip, sqrt): the operator against the composition written
// out by the program, the default interval's operation under rounding to nearest outside any scope
// between kairn::upward::to_interval and kairn::upward::from_interval (in a Scope); the same values,
// and the result contains the default result.
std::atomic<long> s3_checks{0}, s3_failures{0};
U2 to_type_of(const I2& d) {
    kairn::upward::Scope scope;
    return kairn::upward::from_interval(d);
}
bool contains_default(const U2& z, const I2& d) { return kairn::ieee1788::subset(d, to_default(z)); }

// --- The exact operations of stage S1 ----------------------------------------------------------------
//
// abs, min, max, ieee1788::less, ieee1788::strictLess and is_common() against their definitions on
// the exact bounds: abs(X) = [mig X, mag X] (mig 0 when 0 is a member), min(X, Y) = [min(a, c),
// min(b, d)] and max(X, Y) = [max(a, c), max(b, d)], each the empty set exactly when an operand is,
// canonical, and its bounds exactly the expected ones; less true for two empty sets, otherwise for
// two nonempty operands with a <= c and b <= d; strictLess the same with a < c or both -inf, and
// b < d or both +inf; is_common() nonempty with both bounds finite. On the pair (x, y) and on pairs
// that share bounds, so that the comparisons meet equal bounds: (y, x), (x, x), (min(x, y), x),
// (x, max(x, y)), (abs(x), x), (x, abs(x)). Exact operations, the same in every mode: no Scope.
std::atomic<long> exact_checks{0}, exact_failures{0};
XV xneg(const XV& v) { return v.inf ? XV{-v.inf, 0.0, 0.0} : XV{0, -v.h, -v.l}; }
XV xmin(const XV& a, const XV& b, Exact& e) { return cmp_xv(b, a, e) < 0 ? b : a; }
XV xmax(const XV& a, const XV& b, Exact& e) { return cmp_xv(a, b, e) < 0 ? b : a; }
// z has the expected bounds: the same emptiness, the same values.
bool same_bounds(const Res& z, bool empty, const XV& lo, const XV& hi, Exact& e) {
    if (z.empty || empty) return z.empty == empty;
    return cmp_xv(z.lo, lo, e) == 0 && cmp_xv(z.hi, hi, e) == 0;
}
std::string check_exact_pair(const U2& x, const U2& y, Exact& e) {
    const Res rx = res_of(x), ry = res_of(y);
    const bool ex = rx.empty, ey = ry.empty, em = ex || ey;
    const XV zero{0, 0.0, 0.0};
    std::string why;
    {
        const Res rz = res_of(kairn::upward::abs(x));
        XV lo = zero, hi = zero;
        if (!ex) {
            hi = xmax(xneg(rx.lo), rx.hi, e);
            if (cmp_xv(rx.lo, zero, e) > 0) lo = rx.lo;
            else if (cmp_xv(rx.hi, zero, e) < 0) lo = xneg(rx.hi);
        }
        if (!canonical(rz, e) || !same_bounds(rz, ex, lo, hi, e)) why += "abs; ";
    }
    {
        const Res rz = res_of((kairn::upward::min)(x, y));
        const XV lo = em ? zero : xmin(rx.lo, ry.lo, e), hi = em ? zero : xmin(rx.hi, ry.hi, e);
        if (!canonical(rz, e) || !same_bounds(rz, em, lo, hi, e)) why += "min; ";
    }
    {
        const Res rz = res_of((kairn::upward::max)(x, y));
        const XV lo = em ? zero : xmax(rx.lo, ry.lo, e), hi = em ? zero : xmax(rx.hi, ry.hi, e);
        if (!canonical(rz, e) || !same_bounds(rz, em, lo, hi, e)) why += "max; ";
    }
    bool less = ex && ey, strict = ex && ey;
    if (!em) {
        const int lo = cmp_xv(rx.lo, ry.lo, e), hi = cmp_xv(rx.hi, ry.hi, e);
        less = lo <= 0 && hi <= 0;
        strict = (lo < 0 || (rx.lo.inf == -1 && ry.lo.inf == -1)) && (hi < 0 || (rx.hi.inf == 1 && ry.hi.inf == 1));
    }
    if (kairn::upward::ieee1788::less(x, y) != less) why += "ieee1788::less; ";
    if (kairn::upward::ieee1788::strictLess(x, y) != strict) why += "ieee1788::strictLess; ";
    if (x.is_common() != (!ex && !rx.lo.inf && !rx.hi.inf)) why += "is_common; ";
    if (x.is_common() != x.is_finite()) why += "is_common differs from is_finite; ";
    return why;
}
void check_exact(const U2& x, const U2& y, Exact& e, const char* where) {
    const U2 mn = (kairn::upward::min)(x, y), mx = (kairn::upward::max)(x, y), ax = kairn::upward::abs(x);
    const U2 pairs[][2] = {{x, y}, {y, x}, {x, x}, {mn, x}, {x, mx}, {ax, x}, {x, ax}};
    for (const auto& p : pairs) {
        exact_checks++;
        const std::string why = check_exact_pair(p[0], p[1], e);
        if (why.empty()) continue;
        if (exact_failures++ < 6) {
            std::lock_guard<std::mutex> lock(out_mutex);
            std::printf("  EXACT %s: x=%s y=%s: %s\n", where, hex(p[0]).c_str(), hex(p[1]).c_str(), why.c_str());
        }
    }
}

// One class: n cases of operands from make, every operation.
void run_class(const char* cls, long n, std::uint64_t seed, const std::function<void(Rng&, DI&, DI&, L&)>& make,
               bool chained) {
    Rng g{seed};
    Exact e;
    std::vector<Stat> mine(N_OPS), dflt(N_OPS);
    std::vector<long> tighter(N_OPS), same(N_OPS), wider(N_OPS);
    std::vector<U2> cx, cy;
    long arrays_differ = 0, mul_tighter = 0, mul_wider = 0, mul_mixed = 0;
    std::string first_arrays;
    for (long i = 0; i < n; ++i) {
        DI dx, dy;
        L t = 0;
        make(g, dx, dy, t);
        U2 x = to_type(dx), y = to_type(dy);
        if (chained) {
            // Operands that are results of earlier operations of the type.
            const DI dw = interval(g, g.range(0, 4), -kChain, kChain, g.range(kRelMin, kRelMax));
            const U2 w = to_type(dw);
            const int k = g.range(0, 3);
            x = k == 0 ? apply(ADD, x, w, 0) : k == 1 ? apply(MUL, x, w, 0) : k == 2 ? apply(SUB, x, w, 0) : apply(SQR, x, w, 0);
            y = g.range(0, 1) ? apply(MUL, y, x, 0) : apply(ADD, y, x, 0);
        }
        const Res rx = res_of(x), ry = res_of(y);
        // The conversion: x of the type encloses the default x, within its bound.
        if (!chained) {
            const Res rd = res_of(dx);
            const Verdict vc = judge(CONV, rd, rd, 0, rx, true, e);
            mine[CONV].add(vc, std::string(cls) + " conv " + hex(dx));
        }
        // And back: to_interval gives the same bounds exactly.
        {
            const Res back = res_of(to_default(x));
            const bool same_lo = (back.lo.inf == rx.lo.inf) && (rx.lo.inf || cmp_xv(back.lo, rx.lo, e) == 0);
            const bool same_hi = (back.hi.inf == rx.hi.inf) && (rx.hi.inf || cmp_xv(back.hi, rx.hi, e) == 0);
            if (!(same_lo && same_hi) && !rx.empty) {
                Verdict vb;
                vb.ok = false;
                vb.why = "to_interval does not give the same bounds";
                mine[CONV].add(vb, std::string(cls) + " to_interval " + hex(x));
            }
        }
        const I2 kx = to_default(x), ky = to_default(y);
        if ((i & 3) == 0) {
            const std::string why = check_members(x, rx, e);
            if (!why.empty() && member_failures < 6) {
                std::lock_guard<std::mutex> lock(out_mutex);
                std::printf("  MEMBERS %s: x=%s: %s\n", cls, hex(x).c_str(), why.c_str());
            }
        }
        check_exact(x, y, e, cls);
        cx.push_back(x);
        cy.push_back(y);
        for (Op op : {ADD, SUB, MUL, SQR, ADD_NUM, SUB_NUM, NUM_SUB, MUL_NUM, NEG}) {
            const U2 z = apply(op, x, y, t);
            const Res rz = res_of(z);
            const Verdict v = judge(op, rx, ry, t, rz, true, e);
            if (!v.ok || !v.canonical || !v.tight) {
                std::lock_guard<std::mutex> lock(out_mutex);
                if (mine[op].bad + mine[op].noncanonical + mine[op].loose < 3)
                    std::printf("  INVALID %s %s: x=%s y=%s t=%a z=%s: %s\n", kOpName[op], cls, hex(x).c_str(), hex(y).c_str(), t,
                                hex(z).c_str(), v.why.c_str());
            }
            mine[op].add(v, kOpName[op]);
            const I2 kz = apply_default(op, kx, ky, t);
            Verdict vk = judge(op == SQR ? MUL : op, res_of(kx), res_of(ky), t, res_of(kz), false, e);
            if (op == SQR) {
                // The default has no square: x * x encloses the square; judged as the product x x.
                vk = judge(MUL, res_of(kx), res_of(kx), t, res_of(kz), false, e);
            }
            dflt[op].add(vk, "default");
            for (int s = 0; s < 2; ++s) {
                if (!v.measured[s] || !vk.measured[s]) continue;
                (v.ex[s] < vk.ex[s] ? tighter[op] : v.ex[s] == vk.ex[s] ? same[op] : wider[op])++;
            }
        }
        // The functions on arrays, on chunks of 256 cases (so that their vector path runs).
        if (cx.size() == 256 || i == n - 1) {
            for (Op op : {ARR_ADD, ARR_SUB, ARR_MUL}) {
                std::vector<U2> cz;
                apply_arrays(op, cx, cy, cz);
                for (std::size_t k = 0; k < cz.size(); ++k) {
                    const Res rz = res_of(cz[k]);
                    const Verdict v = judge(op, res_of(cx[k]), res_of(cy[k]), 0, rz, true, e);
                    mine[op].add(v, kOpName[op]);
                    if (!v.ok || !v.canonical || !v.tight) {
                        std::lock_guard<std::mutex> lock(out_mutex);
                        if (mine[op].bad + mine[op].noncanonical + mine[op].loose < 3)
                            std::printf("  INVALID %s %s: x=%s y=%s z=%s: %s\n", kOpName[op], cls, hex(cx[k]).c_str(),
                                        hex(cy[k]).c_str(), hex(cz[k]).c_str(), v.why.c_str());
                    }
                    const U2 w = apply(judged(op), cx[k], cy[k], 0);
                    if (same_values(cz[k], w)) continue;
                    L zp[4];
                    cz[k].to_limbs(zp);
                    // The product on arrays returns a head +-MAX only from upward_mul_2, the operator's
                    // kernel (its fast path's heads are below MAX: decision 12 of the design page).
                    if (op != ARR_MUL || std::fabs(zp[0]) == kMax || std::fabs(zp[1]) == kMax) {
                        ++arrays_differ;
                        if (first_arrays.empty())
                            first_arrays = std::string(kOpName[op]) + " x=" + hex(cx[k]) + " y=" + hex(cy[k]) + " z=" + hex(cz[k]);
                        continue;
                    }
                    // The product on arrays (upward_mul_sel2_2) against the operator's (upward_mul_2):
                    // counted per bound, for information.
                    const Res ro = res_of(w);
                    const int lo = cmp_xv(rz.lo, ro.lo, e), hi = cmp_xv(rz.hi, ro.hi, e);
                    (lo >= 0 && hi <= 0 ? mul_tighter : lo <= 0 && hi >= 0 ? mul_wider : mul_mixed)++;
                }
            }
            cx.clear();
            cy.clear();
        }
    }
    std::lock_guard<std::mutex> lock(out_mutex);
    for (int o = 0; o < N_OPS; ++o) {
        const Op op = Op(o);
        Stat& s = mine[op];
        if (s.n == 0) continue;
        std::printf("%-10s %-40s type    n=%ld invalid=%ld noncanonical=%ld beyond_bound=%ld exact_bounds=%ld median=%.3g "
                    "p99=%.3g max=%.3g (u^2) zero_ref=%ld\n",
                    kOpName[op], cls, s.n, s.bad, s.noncanonical, s.loose, s.exact, s.q(0.5), s.q(0.99), s.mx(), s.zero_ref);
        if (!s.first_bad.empty()) std::printf("  first: %s\n", s.first_bad.c_str());
        if (s.failed()) failures += 1;
        if (op == CONV || op >= ARR_ADD) continue;
        Stat& k = dflt[op];
        std::printf("%-10s %-40s default n=%ld invalid=%ld median=%.3g p99=%.3g max=%.3g (u^2); per bound: type tighter %ld, "
                    "equal %ld, wider %ld\n",
                    kOpName[op], cls, k.n, k.bad, k.q(0.5), k.q(0.99), k.mx(), tighter[op], same[op], wider[op]);
        if (k.bad) {
            std::printf("  THE CHECKER REJECTS A RESULT OF THE DEFAULT INTERVAL: the check is wrong (%s)\n", k.first_bad.c_str());
            failures += 1;
        }
    }
    if (arrays_differ) {
        std::printf("arrays     %-40s %ld results differ from the operators', first: %s\n", cls, arrays_differ, first_arrays.c_str());
        failures += 1;
    }
    std::printf("arrays.mul %-40s against the operator's product: tighter %ld, wider %ld, mixed %ld, the rest the same\n", cls,
                mul_tighter, mul_wider, mul_mixed);
    std::fflush(stdout);
}

// --- Special values ----------------------------------------------------------------------------------

void run_special() {
#if defined(KAIRN_TEST_FLOAT)
    // The same shapes at the exponents and precision of binary32 (a second limb below half the gap
    // around its head).
    const L inf = std::numeric_limits<L>::infinity(), om = std::numeric_limits<L>::max();
    const L eta = std::numeric_limits<L>::denorm_min(), mn = std::numeric_limits<L>::min();
    const std::vector<DI> v = {
        {inf, 0, -inf, 0},              // empty
        {-inf, 0, inf, 0},              // the whole line
        {-inf, 0, -3, 0x1p-26f},
        {-inf, 0, 0, 0},
        {-inf, 0, 5, 0},
        {-inf, 0, -om, 0},
        {2, -0x1p-25f, inf, 0},
        {0, 0, inf, 0},
        {-7, 0, inf, 0},
        {om, 0, inf, 0},
        {0, 0, 0, 0},
        {-1, 0, 0, 0},
        {0, 0, 1, 0x1p-24f},
        {1, 0, 1, 0},
        {-3, 0x1p-23f, 2, -0x1p-24f},
        {om, 0, om, 0},
        {-om, 0, -om, 0},
        {0x1p127f, 0, om, 0},
        {-om, 0, om, 0},
        {om, -0x1p102f, om, 0},
        {0x1.8p127f, 0x1p102f, 0x1.8p127f, 0x1p102f},
        {0x1p60f, 0x1p35f, 0x1p61f, 0},
        {-0x1p61f, 0, -0x1p60f, -0x1p35f},
        {0x1p-60f, 0, 0x1p-59f, 0x1p-84f},
        {eta, 0, eta, 0},
        {-eta, 0, eta, 0},
        {mn, 0, mn + eta, 0},          // (a second limb is always zero in a canonical pair there:
        {-(mn + eta), 0, 4 * eta, 0},  //  every sum of subnormal numbers is exact)
        {0x1p-110f, 0x1p-140f, 0x1p-109f, 0},
        {1 + 0x1p-23f, 0x1p-48f, 1 + 0x1p-22f, 0},
        {-2, 0, -2, 0},
        {0.5f, 0, 3, 0},
    };
    const L ts[] = {0.0f, -0.0f, 1.0f, -2.5f, 0x1p-149f, 0x1p100f, -0x1p100f, om, inf, -inf, std::numeric_limits<L>::quiet_NaN()};
#else
    const double om = kMax, eta = std::numeric_limits<double>::denorm_min(), mn = std::numeric_limits<double>::min();
    const std::vector<DI> v = {
        {kInf, 0, -kInf, 0},            // empty
        {-kInf, 0, kInf, 0},            // the whole line
        {-kInf, 0, -3, 0x1p-55},
        {-kInf, 0, 0, 0},
        {-kInf, 0, 5, 0},
        {-kInf, 0, -om, 0},
        {2, -0x1p-54, kInf, 0},
        {0, 0, kInf, 0},
        {-7, 0, kInf, 0},
        {om, 0, kInf, 0},
        {0, 0, 0, 0},
        {-1, 0, 0, 0},
        {0, 0, 1, 0x1p-53},
        {1, 0, 1, 0},
        {-3, 0x1p-52, 2, -0x1p-53},
        {om, 0, om, 0},
        {-om, 0, -om, 0},
        {0x1p1023, 0, om, 0},
        {-om, 0, om, 0},
        {om, -0x1p969, om, 0},
        {0x1.8p1023, 0x1p969, 0x1.8p1023, 0x1p969},
        {0x1p600, 0x1p546, 0x1p601, 0},
        {-0x1p601, 0, -0x1p600, -0x1p546},
        {0x1p-600, 0, 0x1p-599, 0x1p-653},
        {eta, 0, eta, 0},
        {-eta, 0, eta, 0},
        {mn, 0, mn + eta, 0},          // (a second limb is always zero in a canonical pair there:
        {-(mn + eta), 0, 4 * eta, 0},  //  every sum of subnormal numbers is exact)
        {0x1p-1000, 0x1p-1060, 0x1p-999, 0},
        {1 + 0x1p-52, 0x1p-106, 1 + 0x1p-51, 0},
        {-2, 0, -2, 0},
        {0.5, 0, 3, 0},
    };
    const double ts[] = {0.0, -0.0, 1.0, -2.5, 0x1p-1074, 0x1p1000, -0x1p1000, om, kInf, -kInf, std::numeric_limits<double>::quiet_NaN()};
#endif
    Exact e;
    long pairs = 0, bad = 0, noncanonical = 0, loose = 0;
    // Against Interval<T, 2> (T the limbs): the same bounds; a structural difference (a bound infinite in one
    // result and finite in the other, or one result empty), each listed; or a difference of finite
    // values only (the last bits of a bound), counted as tighter, wider or mixed, a few listed.
    long same = 0, structural = 0, f_tighter = 0, f_wider = 0, f_mixed = 0;
    std::vector<std::string> diffs, finite_examples;
    auto compare_with_default = [&](const char* name, const std::string& operands, const Res& rz, const Res& rk) {
        if (rz.empty || rk.empty) {
            if (rz.empty == rk.empty) ++same;
            else {
                ++structural;
                diffs.push_back(std::string(name) + " " + operands + ": one empty, the other not");
            }
            return;
        }
        const int lo = cmp_xv(rz.lo, rk.lo, e), hi = cmp_xv(rz.hi, rk.hi, e);
        if (lo == 0 && hi == 0) {
            ++same;
            return;
        }
        char b[360];
        auto txt = [](const XV& x) {
            char s[64];
            if (x.inf) std::snprintf(s, sizeof s, "%sinf", x.inf > 0 ? "+" : "-");
            else std::snprintf(s, sizeof s, "%a%+a", x.h, x.l);
            return std::string(s);
        };
        std::snprintf(b, sizeof b, "%s %s: type [%s, %s], default [%s, %s]", name, operands.c_str(), txt(rz.lo).c_str(), txt(rz.hi).c_str(),
                      txt(rk.lo).c_str(), txt(rk.hi).c_str());
        const char* how = lo >= 0 && hi <= 0 ? "type tighter" : lo <= 0 && hi >= 0 ? "type wider" : "mixed";
        if (rz.lo.inf != rk.lo.inf || rz.hi.inf != rk.hi.inf) {
            ++structural;
            diffs.push_back(std::string(how) + ": " + b);
            return;
        }
        (lo >= 0 && hi <= 0 ? f_tighter : lo <= 0 && hi >= 0 ? f_wider : f_mixed)++;
        if (finite_examples.size() < 6) finite_examples.push_back(std::string(how) + ": " + b);
    };
    auto count = [&](const Verdict& vz, const std::string& what) {
        ++pairs;
        if (!vz.ok) ++bad;
        if (!vz.canonical) ++noncanonical;
        if (!vz.tight) ++loose;
        if (!vz.ok || !vz.canonical || !vz.tight) std::printf("  SPECIAL INVALID %s: %s\n", what.c_str(), vz.why.c_str());
    };
    for (const DI& dx : v) {
        const U2 x = to_type(dx);
        const Res rx = res_of(x);
        const I2 kx = I2::from_limbs(&dx.l0);
        count(judge(CONV, res_of(dx), res_of(dx), 0, rx, true, e), "conv " + hex(dx));
        compare_with_default("conv", hex(dx), res_of(to_default(x)), res_of(kx));
        {
            const std::string why = check_members(x, rx, e);
            if (!why.empty()) std::printf("  SPECIAL MEMBERS %s: %s\n", hex(dx).c_str(), why.c_str());
        }
        for (Op op : {SQR, NEG}) {
            const U2 z = apply(op, x, x, 0);
            count(judge(op, rx, rx, 0, res_of(z), true, e), std::string(kOpName[op]) + " " + hex(dx));
            if (op == NEG) compare_with_default(kOpName[op], hex(dx), res_of(to_default(z)), res_of(-kx));
        }
        for (L t : ts) {
            for (Op op : {ADD_NUM, SUB_NUM, NUM_SUB, MUL_NUM}) {
                const U2 z = apply(op, x, x, t);
                char tb[48];
                std::snprintf(tb, sizeof tb, " t=%a", t);
                count(judge(op, rx, rx, t, res_of(z), true, e), std::string(kOpName[op]) + " " + hex(dx) + tb);
                compare_with_default(kOpName[op], hex(dx) + tb, res_of(to_default(z)), res_of(apply_default(op, kx, kx, t)));
            }
        }
        for (const DI& dy : v) {
            const U2 y = to_type(dy);
            const Res ry = res_of(y);
            const I2 ky = I2::from_limbs(&dy.l0);
            check_exact(x, y, e, "special values");
            for (Op op : {ADD, SUB, MUL}) {
                const U2 z = apply(op, x, y, 0);
                count(judge(op, rx, ry, 0, res_of(z), true, e),
                      std::string(kOpName[op]) + " x=" + hex(dx) + " y=" + hex(dy) + " z=" + hex(z));
                // Against the default on the operands as the default gives them (the conversion of
                // a bound MAX with a positive second limb differs, and is reported above).
                compare_with_default(kOpName[op], "x=" + hex(dx) + " y=" + hex(dy), res_of(to_default(z)),
                                     res_of(apply_default(op, kx, ky, 0)));
            }
            // Stage S3: x / y and x /= y bit for bit the composition written out by the program (the
            // default intervals and their quotient under rounding to nearest, outside any scope; the
            // conversion back in a Scope), so that the scope to nearest of the operator is seen to
            // take effect; and the result contains the default quotient.
            {
                U2 z, za;
                {
                    kairn::upward::Scope scope;
                    z = x / y;
                    za = x;
                    za /= y;
                }
                const I2 d = to_default(x) / to_default(y);
                const U2 w = to_type_of(d);
                const std::string what = "x=" + hex(dx) + " y=" + hex(dy);
                ++s3_checks;
                if (!same_values(z, w) || !same_values(za, z) || !contains_default(z, d)) {
                    ++s3_failures;
                    std::printf("  S3 x / y %s: %s, the composition %s\n", what.c_str(), hex(z).c_str(), hex(w).c_str());
                }
            }
        }
        // Stage S3 of one operand: recip, sqrt, x / t and t / x, the same way.
        {
            U2 r, s;
            {
                kairn::upward::Scope scope;
                r = kairn::upward::recip(x);
                s = kairn::upward::sqrt(x);
            }
            const I2 dr = kairn::recip(to_default(x)), ds = kairn::sqrt(to_default(x));
            s3_checks += 2;
            if (!same_values(r, to_type_of(dr)) || !contains_default(r, dr)) {
                ++s3_failures;
                std::printf("  S3 recip %s: %s, the composition %s\n", hex(dx).c_str(), hex(r).c_str(), hex(to_type_of(dr)).c_str());
            }
            if (!same_values(s, to_type_of(ds)) || !contains_default(s, ds)) {
                ++s3_failures;
                std::printf("  S3 sqrt %s: %s, the composition %s\n", hex(dx).c_str(), hex(s).c_str(), hex(to_type_of(ds)).c_str());
            }
            for (L t : ts) {
                U2 a, b;
                {
                    kairn::upward::Scope scope;
                    a = x / t;
                    b = t / x;
                }
                const I2 da = to_default(x) / I2(t), db = I2(t) / to_default(x);
                s3_checks += 2;
                if (!same_values(a, to_type_of(da)) || !same_values(b, to_type_of(db))) {
                    ++s3_failures;
                    std::printf("  S3 x / t, t / x %s t=%a: %s and %s\n", hex(dx).c_str(), double(t), hex(a).c_str(), hex(b).c_str());
                }
            }
        }
    }
    long arrays_differ = 0, mul_differ = 0;
    {   // Every pair through the functions on arrays, in one call each, against the operators (the
        // product on arrays has a kernel of its own: its differences from the operator's are counted).
        std::vector<U2> ax, ay, az;
        for (const DI& dx : v)
            for (const DI& dy : v) {
                ax.push_back(to_type(dx));
                ay.push_back(to_type(dy));
            }
        for (Op op : {ARR_ADD, ARR_SUB, ARR_MUL}) {
            apply_arrays(op, ax, ay, az);
            for (std::size_t k = 0; k < az.size(); ++k) {
                count(judge(op, res_of(ax[k]), res_of(ay[k]), 0, res_of(az[k]), true, e),
                      std::string(kOpName[op]) + " x=" + hex(ax[k]) + " y=" + hex(ay[k]) + " z=" + hex(az[k]));
                if (same_values(az[k], apply(judged(op), ax[k], ay[k], 0))) continue;
                L zp[4];
                az[k].to_limbs(zp);
                if (op == ARR_MUL && std::fabs(zp[0]) != kMax && std::fabs(zp[1]) != kMax) {   // a head +-MAX: the operator's
                    ++mul_differ;
                    continue;
                }
                ++arrays_differ;
                std::printf("  SPECIAL ARRAYS %s x=%s y=%s: %s, the operator %s\n", kOpName[op], hex(ax[k]).c_str(), hex(ay[k]).c_str(),
                            hex(az[k]).c_str(), hex(apply(judged(op), ax[k], ay[k], 0)).c_str());
            }
        }
    }
    std::printf("special values: %ld cases, invalid=%ld, noncanonical=%ld, beyond_bound=%ld, sums and differences on arrays "
                "differing from the operators=%ld, products on arrays differing from the operator's=%ld (allowed); against "
                "Interval<%s, 2>: same %ld, structural differences %ld (listed), finite values differing: type tighter "
                "%ld, type wider %ld, mixed %ld\n",
                pairs, bad, noncanonical, loose, arrays_differ, mul_differ, kFormat, same, structural, f_tighter, f_wider,
                f_mixed);
    for (const std::string& d : finite_examples) std::printf("  finite example, %s\n", d.c_str());
    std::sort(diffs.begin(), diffs.end());
    for (const std::string& d : diffs) std::printf("  STRUCTURAL %s\n", d.c_str());
    if (bad || noncanonical || loose || arrays_differ) failures += 1;
}

// --- Near Omega: the operands of the product on arrays' old fault -------------------------------------
//
// Decision 12 of the design page: a candidate of upward_mul_sel2_2 whose two heads are negative (the
// negated lower bounds of two positive operands, say), which the masks pick beside the greater one,
// computes a c rounded up; when a c is just below pred(MAX) its head p + w can round up to MAX with a
// second limb that is not zero, and the lexicographic maximum returned that pair, which is not
// canonical. The kernel now tests the candidates' heads too and takes upward_mul_2 there. The
// operands of that shape: heads b and d with b d = pred(MAX) exactly (their mantissas a
// factorization of (2^52 - 1) 2^53, the exponent split at random), each bound's lower pair
// (-pred(b), -(U - delta)) with U = b - pred(b) and delta a few units of U 2^-53 (a = b - delta, just
// above pred(b)), the upper pair (b, a second limb in [-delta, 0]), the signs at random; and the
// operands of that shape on which the old listing gave a pair (MAX, l), l < 0 (the binary64 search
// of step M7d). Each result of the product on arrays must be canonical and within the operator's
// bound, and the operator's result itself on the operands found and wherever its head is +-MAX (the
// fast path no longer returns such a head: such an element went through upward_mul_2). In binary32
// the same shape: (2^23 - 1) 2^24 factorized, delta a few units of U 2^-24, no operands found.
U2 near_omega_bound(L b, int j, int k) {
    const L pb = std::nextafter(b, L(0)), U = b - pb, step = U * L(kU);
    const L p[4] = {b, j ? -pb : -b, k ? -L(k) * step : L(0), j ? -(U - L(j) * step) : L(0)};   // uh, nh, ul, nl
    return U2::from_limbs(p);
}
U2 negated(const U2& x) {
    L p[4], q[4];
    x.to_limbs(p);
    q[0] = p[1], q[1] = p[0], q[2] = p[3], q[3] = p[2];
    return U2::from_limbs(q);
}

void run_near_omega(long n, std::uint64_t seed) {
    // The factorizations of (2^(P - 1) - 1) 2^P into two mantissas of P bits (P = 53 in binary64, 24
    // in binary32): (D 2^i, ((2^(P - 1) - 1) / D) 2^(P - i)).
    constexpr int P = std::numeric_limits<L>::digits;
#if defined(KAIRN_TEST_FLOAT)
    const std::uint64_t primes[] = {47, 178481};   // 2^23 - 1
#else
    const std::uint64_t primes[] = {3, 5, 53, 157, 1613, 2731, 8191};   // 2^52 - 1
#endif
    std::vector<std::uint64_t> divs = {1};
    for (std::uint64_t p : primes) {
        const std::size_t m = divs.size();
        for (std::size_t i = 0; i < m; ++i) divs.push_back(divs[i] * p);
    }
    const std::uint64_t lo = std::uint64_t(1) << (P - 1), hi = std::uint64_t(1) << P, all = hi / 2 - 1;
    std::vector<std::pair<L, L>> mant;
    for (std::uint64_t d : divs)
        for (int i = 0; i <= P; ++i) {
            if (d >= (hi >> i)) break;
            const std::uint64_t mb = d << i, q = all / d;
            if (mb < lo || q >= (hi >> (P - i))) continue;
            const std::uint64_t md = q << (P - i);
            if (md >= lo && md < hi) mant.emplace_back(L(mb), L(md));
        }
    Rng g{seed};
    std::vector<U2> cx, cy;
    std::vector<bool> found;
    // b = Mb 2^eb, d = Md 2^(S - eb): b d = (2^(P - 1) - 1) 2^(S + P) = pred(MAX), S = 919 in binary64
    // ((2^52 - 1) 2^972), 81 in binary32 ((2^23 - 1) 2^105).
    constexpr int S = kFloat ? 81 : 919;
    for (long i = 0; i < n && !mant.empty(); ++i) {
        const auto& m = mant[std::size_t(g.next() % mant.size())];
        const int eb = kFloat ? g.range(-23, 104) : g.range(-100, 967);
        const L b = std::ldexp(m.first, eb), d = std::ldexp(m.second, S - eb);
        if (!(d < L(kInf)) || d < L(kFloat ? 0x1p-100 : 0x1p-900)) continue;
        const int jx = g.range(0, 5), jy = g.range(0, 5);
        U2 x = near_omega_bound(b, jx, jx ? g.range(0, jx) : 0), y = near_omega_bound(d, jy, jy ? g.range(0, jy) : 0);
        if (g.range(0, 1)) x = negated(x);
        if (g.range(0, 1)) y = negated(y);
        cx.push_back(x);
        cy.push_back(y);
        found.push_back(false);
    }
    // Found by the search: the old listing gave the upper or the negated lower bound (MAX, l), l < 0.
    std::size_t known_count = 0;
#if !defined(KAIRN_TEST_FLOAT)
    const double known[][8] = {
        {-0x1.a7f2bffffffffp+52, 0x1.a7f2cp+52, -0x1.fffffffffffffp-1, 0, -0x1.352b790e7ffffp+971, 0x1.352b790e8p+971, -0x1.fffffffffffffp+918, 0},
        {-0x1.4dfb6f87fffffp+627, 0x1.4dfb6f88p+627, -0x1.fffffffffffffp+574, -0x1p+522, -0x1.8873bbfffffffp+396, 0x1.8873bcp+396,
         -0x1.fffffffffffffp+343, 0},
        {-0x1.555ffffffffffp+796, 0x1.556p+796, -0x1.fffffffffffffp+743, 0, 0x1.7ff4005ffdp+227, -0x1.7ff4005ffcfffp+227, -0x1p+122,
         -0x1.fffffffffffffp+174},
        {0x1.f4d9d8b4p+888, -0x1.f4d9d8b3fffffp+888, -0x1p+783, -0x1.fffffffffffffp+835, -0x1.05b2d7fffffffp+135, 0x1.05b2d8p+135,
         -0x1.fffffffffffffp+82, 0},
    };
    for (const auto& k : known) {
        cx.push_back(U2::from_limbs(k));
        cy.push_back(U2::from_limbs(k + 4));
        found.push_back(true);
        ++known_count;
    }
#endif
    std::vector<U2> cz;
    apply_arrays(ARR_MUL, cx, cy, cz);
    Exact e;
    long bad = 0, at_max = 0, same = 0;
    for (std::size_t k = 0; k < cz.size(); ++k) {
        const Verdict v = judge(ARR_MUL, res_of(cx[k]), res_of(cy[k]), 0, res_of(cz[k]), true, e);
        const U2 w = apply(MUL, cx[k], cy[k], 0);
        L p[4];
        cz[k].to_limbs(p);
        const bool head_max = std::fabs(p[0]) == kMax || std::fabs(p[1]) == kMax;
        at_max += head_max;
        const bool agrees = same_values(cz[k], w);
        same += agrees;
        if (!v.ok || !v.canonical || !v.tight || ((found[k] || head_max) && !agrees)) {
            if (++bad <= 3)
                std::printf("  NEAR OMEGA arrays.mul x=%s y=%s z=%s, the operator %s: %s\n", hex(cx[k]).c_str(), hex(cy[k]).c_str(),
                            hex(cz[k]).c_str(), hex(w).c_str(), v.ok && v.canonical && v.tight ? "not the operator's result" : v.why.c_str());
        }
    }
    std::printf("near Omega: %zu products on arrays (%zu of the old fault's operands found by the search), failed %ld, a head +-MAX "
                "%ld, the operator's result %ld\n",
                cz.size(), known_count, bad, at_max, same);
    if (bad) failures += 1;
}

}  // namespace

int main(int argc, char** argv) {
    const long n = argc > 1 ? std::atol(argv[1]) : 2000000;
    const std::uint64_t seed = argc > 2 ? std::strtoull(argv[2], nullptr, 0) : 20261127u;
    const int threads = argc > 3 ? std::atoi(argv[3]) : 8;
    std::printf("kairn-api-upward2-check: kairn::upward::Interval<%s, 2>, n=%ld per class, seed=%llu, threads=%d, "
                "KAIRN_UPWARD_FORM %d (1 SSE2, 2 NEON, 3 numbers), KAIRN_UPWARD_ARRAYS %d, KAIRN_CHECKS %d\n",
                kFormat, n, static_cast<unsigned long long>(seed), threads, KAIRN_UPWARD_FORM, KAIRN_UPWARD_ARRAYS, KAIRN_CHECKS);
    auto mix = [](Rng& g, int kmin, int kmax) { return interval(g, g.range(0, 4), kmin, kmax, g.range(kRelMin, kRelMax)); };
    auto num = [](Rng& g, int kmin, int kmax) -> L {
        const int k = g.range(0, 9);
        if (k == 0) return L(0);
        if (k == 1) return std::ldexp(L(1), g.range(kmin, kmax));
        const P2 p = number(g, kmin, kmax);
        return p.h;
    };
    // The classes' exponents: binary64's, and binary32's at its range and precision.
    constexpr int R = kFloat ? 30 : 60;                        // the classes of moderate numbers
    constexpr int A = kFloat ? 60 : 500;                       // any kind
    constexpr int bench = kFloat ? 40 : 80;                    // the benchmark's relative half-width
    constexpr int tiny_lo = kFloat ? -149 : -1074, tiny_hi = kFloat ? -100 : -900, tiny_t = kFloat ? -70 : -600;
    constexpr int huge_lo = kFloat ? 100 : 900, huge_hi = kFloat ? 127 : 1023, huge_t = kFloat ? 70 : 600;
    constexpr int other = kFloat ? 30 : 200;                   // the other operand of tiny and huge
    constexpr int canc_lo = kFloat ? 15 : 30, canc_hi = kFloat ? 55 : 110;
    struct Cls {
        const char* name;
        std::function<void(Rng&, DI&, DI&, L&)> make;
        bool chained;
    };
    const std::vector<Cls> classes = {
        {kFloat ? "as the benchmark (narrow 2^-40, 2^+-8)" : "as the benchmark (narrow 2^-80, 2^+-8)", [&](Rng& g, DI& x, DI& y, L& t) {
             x = interval(g, 0, -8, 8, bench);
             y = interval(g, 0, -8, 8, bench);
             t = num(g, -8, 8);
         }, false},
        {kFloat ? "points, 2^+-30" : "points, 2^+-60", [&](Rng& g, DI& x, DI& y, L& t) {
             x = interval(g, 3, -R, R, 0);
             y = interval(g, 3, -R, R, 0);
             t = num(g, -R, R);
         }, false},
        {kFloat ? "narrow 2^-10..2^-50, 2^+-30" : "narrow 2^-20..2^-100, 2^+-60", [&](Rng& g, DI& x, DI& y, L& t) {
             x = interval(g, 0, -R, R, g.range(kRelMin, kRelMax));
             y = interval(g, 0, -R, R, g.range(kRelMin, kRelMax));
             t = num(g, -R, R);
         }, false},
        {kFloat ? "wide (unrelated bounds), 2^+-30" : "wide (unrelated bounds), 2^+-60", [&](Rng& g, DI& x, DI& y, L& t) {
             x = interval(g, 1, -R, R, 0);
             y = interval(g, 1, -R, R, 0);
             t = num(g, -R, R);
         }, false},
        {kFloat ? "around zero, 2^+-30" : "around zero, 2^+-60", [&](Rng& g, DI& x, DI& y, L& t) {
             x = interval(g, 2, -R, R, 0);
             y = g.range(0, 1) ? interval(g, 2, -R, R, 0) : mix(g, -R, R);
             t = num(g, -R, R);
         }, false},
        {"zeros (a bound 0, [0, 0])", [&](Rng& g, DI& x, DI& y, L& t) {
             x = interval(g, g.range(4, 5), -R, R, 0);
             y = g.range(0, 1) ? interval(g, g.range(4, 5), -R, R, 0) : mix(g, -R, R);
             t = num(g, -R, R);
         }, false},
        {kFloat ? "any kind, 2^+-60" : "any kind, 2^+-500", [&](Rng& g, DI& x, DI& y, L& t) {
             x = mix(g, -A, A);
             y = mix(g, -A, A);
             t = num(g, -A, A);
         }, false},
        {kFloat ? "tiny (second limbs underflow), 2^-149..2^-100" : "tiny (second limbs underflow), 2^-1074..2^-900",
         [&](Rng& g, DI& x, DI& y, L& t) {
             x = mix(g, tiny_lo, tiny_hi);
             y = g.range(0, 1) ? mix(g, tiny_lo, tiny_hi) : mix(g, -other, other);
             t = num(g, tiny_t, 0);
         }, false},
        {kFloat ? "huge (near overflow), 2^100..2^127" : "huge (near overflow), 2^900..2^1023", [&](Rng& g, DI& x, DI& y, L& t) {
             x = mix(g, huge_lo, huge_hi);
             y = g.range(0, 1) ? mix(g, huge_lo, huge_hi) : mix(g, -other, other);
             t = num(g, 0, huge_t);
         }, false},
        {"cancellation (y near -x)", [&](Rng& g, DI& x, DI& y, L& t) {
             x = mix(g, -8, 8);
             const int j = g.range(canc_lo, canc_hi);
             const L d = g.range(0, 3) == 0 ? L(0) : L((g.unit() - 0.5) * std::ldexp(std::fabs(x.h0) + std::fabs(x.l0), -j));
             y = put(renorm(-x.h0, -x.h1 + d), renorm(-x.l0, -x.l1 + L(d * g.unit())));
             t = -x.h0;
         }, false},
        {"results of earlier operations", [&](Rng& g, DI& x, DI& y, L& t) {
             x = mix(g, -kChain, kChain);
             y = mix(g, -kChain, kChain);
             t = num(g, -kChain, kChain);
         }, true},
    };
    std::vector<std::thread> pool;
    std::atomic<std::size_t> next{0};
    for (int k = 0; k < threads; ++k) {
        pool.emplace_back([&]() {
            for (;;) {
                const std::size_t i = next++;
                if (i >= classes.size()) break;
                run_class(classes[i].name, n, seed + 100 * (i + 1), classes[i].make, classes[i].chained);
            }
        });
    }
    for (std::thread& t : pool) t.join();
    run_special();
    run_near_omega(std::max(1000L, n / 10), seed + 7);
    if (std::fegetround() != FE_TONEAREST) {
        std::printf("the rounding mode was left changed\n");
        failures += 1;
    }
    std::printf("conversions to Interval<%s, 2> whose limbs are not canonical: %ld\n", kFormat, conversion_failures.load());
    std::printf("members (bounds, predicates, width, radius, to and from one limb): %ld checked, %ld failed\n", member_checks.load(),
                member_failures.load());
    if (member_failures) failures += 1;
    std::printf("exact operations of stage S1 (abs, min, max, ieee1788::less, ieee1788::strictLess, is_common): %ld pairs "
                "checked, %ld failed\n",
                exact_checks.load(), exact_failures.load());
    if (exact_failures) failures += 1;
    std::printf("stage S3 (x / y, x /= y, x / t, t / x, recip, sqrt) on the special values against the composition "
                "written out: %ld checked, %ld failed\n",
                s3_checks.load(), s3_failures.load());
    if (s3_failures) failures += 1;
    if (conversion_failures) failures += 1;
    std::printf(failures ? "FAILED: %d\n" : "ok (%d failures)\n", failures.load());
    return failures ? 1 : 0;
}
