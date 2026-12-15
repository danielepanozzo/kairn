// api.upward4.check and its variants: the exact checks of kairn::upward::Interval<double, 4>
// (include/kairn/upward4.hpp; docs/developer/design/upward-k.md), ported from the checks of the
// experimental four-limb header it replaces (step G6 of the design page). Every operation below is
// written with the kairn::unverified marker, which compiles whatever gen/upward4.hpp says of the
// kernels (all are proved; the marker was needed while none was). Requires the rounding mode
// upward set by kairn::upward::Scope and the options of docs/concepts/upward.md (GCC and Clang
// -frounding-math): every operation of the
// type below runs inside a Scope (the functions on arrays hold their own); the checks themselves run
// under rounding to nearest.
//
// For each class of operands (n pairs each, from a fixed seed, the same with every compiler) and
// each operation (+, -, *, the square, x + t, x - t, t - x, x * t, -x, the functions on arrays): the
// result must be canonical (the empty set exactly when an operand is, with quiet NaN heads and later
// limbs NaN or zero; otherwise each adjacent pair of limbs (h, l) upper-normalized, l <= 0 and |l|
// below the gap under h, zero later limbs after a head +inf or +-MAX, and the two expansions not
// crossed) and contain the exact range (exact arithmetic, ../upward2/exact.hpp; in the extended reals,
// 0 times infinity being 0), which is the kernels' statement (gen/claims_upward4.json; no bound of
// the width is stated yet, stage 2 of the design page): the excess of each bound over the exact one,
// relative, in units of u^4 = 2^-212, is printed (median, 99th percentile, largest), not judged. For
// x op t with t not finite: the whole line, and for x * t [0, 0] when x is [0, 0]. The functions on
// arrays must give the operators' results bit for bit. The compositions (the operations that are not
// one kernel: x - t, t - x, t + x, t * x, the compound assignments, the conversion to the default type,
// and an expression of several operations inlined into one function) must give, bit for bit, the
// kernels they are made of, called one at a time from functions that are not inlined, so that no
// compiler fuses, folds or moves an operation across the boundary of a kernel (rule U4' of
// docs/developer/design/upward-multi.md, at the level of the type). The members: lower() and upper()
// the tightest numbers outside the bounds, the conversions to one and two limbs the tightest one-limb
// and two-limb intervals around x (the best upper limbs of each bound), those from one and two limbs
// exact, the conversion from the default type canonical, containing its operand and within 16 u^4 of
// each bound where the bound is at most 2^1022 in magnitude (its statement), the conversion to the
// default type canonical and containing x, the predicates their definitions, width() and radius() at
// least the exact ones (how many widths are more than one number above RU of the width is printed,
// not judged: no bound of the width is stated at four limbs, and under a cancellation deeper than
// the four limbs the sum's excess is relative to the operands, not to the result). Then every pair of a
// list of special values (empty, unbounded, zero, subnormal, near MAX, full tails), every operation,
// against the exact range, through the functions on arrays too, and compared in structure with
// Interval<double, 2>. The exact operations of stage S1 (abs, min, max, ieee1788::less,
// ieee1788::strictLess, is_common(), written with the marker) on every pair of operands of the
// classes and of the special values, and on pairs that share bounds, against their definitions on
// the exact bounds (check_exact). Exit status 0 when nothing failed.
//
// Built with KAIRN_TEST_FLOAT (api.upward4.check.float and its variants), the same checks of
// kairn::upward::Interval<float, 4>: the constants of binary32 (u = 2^-24, so u^4 = 2^-96, the
// hypothesis of the conversion's statement 2^127), operand classes, gaps and special values scaled to
// its range and precision (four limbs hold 96 bits, not 212). Every float is a double, so the exact
// arithmetic is that of the double program; the best four-limb bounds are taken in binary32.
//
// Usage: kairn-api-upward4-check [N per class (default 2000000)] [seed] [threads]
#include <kairn/kairn.hpp>
#include <kairn/upward4.hpp>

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

#include "../upward2/exact.hpp"

namespace {

using x2test::Exact;
// The limbs of the type under test; the checker's own numbers are doubles (every float is one).
#if defined(KAIRN_TEST_FLOAT)
using L = float;
#else
using L = double;
#endif
using U4 = kairn::upward::Interval<L, 4>;
using U2 = kairn::upward::Interval<L, 2>;
using U1 = kairn::upward::Interval<L>;
using I2 = kairn::Interval<L, 2>;
using kairn::unverified;

constexpr bool kFloat = sizeof(L) == 4;
const char* const kFormat = kFloat ? "float" : "double";
constexpr L kInf = std::numeric_limits<L>::infinity();
constexpr L kMax = std::numeric_limits<L>::max();
constexpr L kNaN = std::numeric_limits<L>::quiet_NaN();
constexpr double kU4 = kFloat ? 0x1p-96 : 0x1p-212;
// The hypothesis of the conversion's statement: every bound at most 2^(emax - 1) in magnitude.
constexpr double kHalfOverflow = kFloat ? 0x1p127 : 0x1p1023;
// The operands' scale: the bits of a limb, the exponents of the chained operands, and the relative
// half-widths of the narrow ones (2^-20 to 2^-200 in binary64, 2^-10 to 2^-90 in binary32: four
// limbs hold 212 or 96 bits).
constexpr int kP = std::numeric_limits<L>::digits;
constexpr int kChain = kFloat ? 15 : 30;
constexpr int kRelMin = kFloat ? 10 : 20;
constexpr int kRelMax = kFloat ? 90 : 200;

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

// --- Expansions and intervals as stored --------------------------------------------------------------

struct Q4 {
    L a[4];
};
// The stored state: u the upper expansion (lane 0), n the negated lower one (lane 1).
struct I4 {
    Q4 u, n;
};
const I4 kEmpty{{{kNaN, kNaN, kNaN, kNaN}}, {{kNaN, kNaN, kNaN, kNaN}}};
I4 state(const U4& x) {
    L p[8];
    x.to_limbs(p);
    return I4{{{p[0], p[2], p[4], p[6]}}, {{p[1], p[3], p[5], p[7]}}};
}
U4 of_state(const I4& s) {
    const L p[8] = {s.u.a[0], s.n.a[0], s.u.a[1], s.n.a[1], s.u.a[2], s.n.a[2], s.u.a[3], s.n.a[3]};
    return U4::from_limbs(p);
}
void add_q(Exact& e, const Q4& q, bool negate = false) {
    for (int i = 0; i < 4; ++i) e.add(negate ? -q.a[i] : q.a[i]);
}

// The invariant of one expansion (finite, below MAX: each pair (a, b) with b <= 0 and a + b > pred(a);
// a head +inf or +-MAX: zero later limbs; no NaN, no -inf).
bool normalized_pair(L h, L l) {
    if (h != h || l != l || h == -kInf || std::fabs(l) == kInf) return false;
    if (l > 0) return false;
    if (h == 0) return l == 0;
    const L gap = h - std::nextafter(h, -kInf);   // exact
    return -l < gap;
}
bool normalized_q(const Q4& q) {
    if (q.a[0] != q.a[0] || q.a[0] == -kInf) return false;
    if (q.a[0] == kInf || std::fabs(q.a[0]) == kMax) return q.a[1] == 0 && q.a[2] == 0 && q.a[3] == 0;
    return normalized_pair(q.a[0], q.a[1]) && normalized_pair(q.a[1], q.a[2]) && normalized_pair(q.a[2], q.a[3]);
}
bool is_empty_state(const I4& s) { return s.u.a[0] != s.u.a[0]; }
bool quiet(L v) {
    if (v == v) return false;
    // The leading bit of the fraction: bit 51 of a double, bit 22 of a float.
    if constexpr (kFloat) {
        std::uint32_t b;
        std::memcpy(&b, &v, 4);
        return (b & (std::uint32_t(1) << 22)) != 0;
    } else {
        std::uint64_t b;
        std::memcpy(&b, &v, 8);
        return (b & (std::uint64_t(1) << 51)) != 0;
    }
}
bool canonical(const I4& s) {
    if (s.u.a[0] != s.u.a[0] || s.n.a[0] != s.n.a[0]) {
        if (!quiet(s.u.a[0]) || !quiet(s.n.a[0])) return false;
        for (int i = 1; i < 4; ++i)
            if (!(s.u.a[i] != s.u.a[i] || s.u.a[i] == 0) || !(s.n.a[i] != s.n.a[i] || s.n.a[i] == 0)) return false;
        return true;
    }
    if (!normalized_q(s.u) || !normalized_q(s.n)) return false;
    if (s.u.a[0] == kInf || s.n.a[0] == kInf) return true;
    Exact e;   // -N <= U
    add_q(e, s.u);
    add_q(e, s.n);
    return e.sign() >= 0;
}

// --- Operands ------------------------------------------------------------------------------------------

// A normalized expansion: a0 of magnitude 2^[kmin, kmax], each later limb -f gap(a_i) with f in [0, 1)
// by the shape: 0 random, 1 a gap (f = r 2^-g, g up to 150, 70 in binary32), 2 near a full gap (f = 1 -
// r 2^-g, g below the precision), 3 truncated (the limbs from a random place on zero), 4 a mixture per
// limb.
Q4 number4(Rng& g, int kmin, int kmax, int shape) {
    Q4 q{};
    const L sign = (g.next() & 1) ? L(1) : L(-1);
    q.a[0] = sign * std::ldexp(L(1) + L(g.unit()), g.range(kmin, kmax));
    if (!(std::fabs(q.a[0]) <= kMax)) q.a[0] = sign * kMax;
    if (std::fabs(q.a[0]) == kMax) return q;
    const int stop = shape == 3 ? g.range(1, 4) : 4;
    for (int i = 0; i + 1 < 4; ++i) {
        if (i + 1 >= stop || q.a[i] == 0) break;
        const int sh = shape == 4 ? g.range(0, 2) : shape == 3 ? 0 : shape;
        double f = g.unit();
        if (sh == 1) f = std::ldexp(f, -g.range(1, kFloat ? 70 : 150));
        if (sh == 2) f = 1.0 - std::ldexp(f, -g.range(1, kP - 1));
        const L gap = q.a[i] - std::nextafter(q.a[i], -kInf);
        L l = L(-(f * gap));
        if (!normalized_pair(q.a[i], l)) l = 0;
        q.a[i + 1] = l + L(0);
    }
    return q;
}
Exact val(const Q4& q) {
    Exact e;
    add_q(e, q);
    return e;
}
Q4 up4(const Exact& v) {
    Q4 q;
    x2test::upper4_in<L>(v, q.a);
    return q;
}
// The interval [lo, hi] (exact values, lo <= hi) as stored: U = upper4(hi), N = upper4(-lo).
I4 make(const Exact& lo, const Exact& hi) {
    Exact m = lo;
    m.mul(-1.0);
    return I4{up4(hi), up4(m)};
}
// Kinds: 0 narrow (half-width 2^-rel of the center), 1 two unrelated bounds, 2 around zero, 3 a point,
// 4 one bound zero, 5 [0, 0].
I4 interval4(Rng& g, int kind, int kmin, int kmax, int rel, int shape) {
    const Q4 c = number4(g, kmin, kmax, shape);
    Exact cv = val(c);
    if (kind == 0) {
        const double w = std::fabs(c.a[0]) * std::ldexp(0.5 + 0.5 * g.unit(), -rel);
        Exact lo = cv, hi = cv;
        lo.sub(w);
        hi.add(w);
        return make(lo, hi);
    }
    if (kind == 1) {
        Exact dv = val(number4(g, kmin, kmax, shape));
        Exact t = dv;
        t.add(cv, true);
        return t.sign() >= 0 ? make(cv, dv) : make(dv, cv);
    }
    if (kind == 2) {
        Exact dv = val(number4(g, kmin, kmax, shape));
        if (cv.sign() > 0) cv.mul(-1.0);
        if (dv.sign() < 0) dv.mul(-1.0);
        return make(cv, dv);
    }
    if (kind == 3) return make(cv, cv);
    if (kind == 4) {
        Exact z;
        return cv.sign() >= 0 ? make(z, cv) : make(cv, z);
    }
    Exact z;
    return make(z, z);
}

// --- Bounds in the extended reals ------------------------------------------------------------------------

// A bound: -inf, +inf, or the finite value of q (negated for a lower bound).
struct XV {
    int inf;   // -1, 0, +1
    Q4 q;      // the value is q.a[0] + ... + q.a[3]
};
struct Res {
    bool empty;
    XV lo, hi;
};
Res res_of(const I4& s) {
    Res r{};
    r.empty = is_empty_state(s);
    if (s.u.a[0] == kInf) r.hi = {1, {}};
    else r.hi = {0, s.u};
    if (s.n.a[0] == kInf) r.lo = {-1, {}};
    else r.lo = {0, {{-s.n.a[0], -s.n.a[1], -s.n.a[2], -s.n.a[3]}}};
    return r;
}
XV negx(const XV& v) { return {-v.inf, {{-v.q.a[0], -v.q.a[1], -v.q.a[2], -v.q.a[3]}}}; }
int sgn(const XV& v) {
    if (v.inf) return v.inf;
    return val(v.q).sign();
}

struct Verdict {
    bool ok = true;
    bool canonical = true;
    bool tight = true;   // the conversion from the default type: within its statement's bound
    std::string why;
    double ex[2] = {0, 0}, ref[2] = {0, 0};
    bool measured[2] = {false, false};
};

enum Op { ADD, SUB, MUL, SQR, ADD_NUM, SUB_NUM, NUM_SUB, MUL_NUM, NEG, CONV, TO_I2, TO_U2, FROM_U2, TO_U1, FROM_U1, BOUNDS,
          ARR_ADD, ARR_SUB, ARR_MUL, COMPOSE, N_OPS };
const char* const kOpName[N_OPS] = {"add", "sub", "mul", "sqr", "add_num", "sub_num", "num_sub", "mul_num", "neg", "from_i2",
                                    "to_i2", "to_u2", "from_u2", "to_u1", "from_u1", "members", "arrays.add", "arrays.sub",
                                    "arrays.mul", "compositions"};
Op judged(Op op) { return op == ARR_ADD ? ADD : op == ARR_SUB ? SUB : op == ARR_MUL ? MUL : op; }

// A product of two bounds (extended reals; 0 times an infinity is 0), compared with a bound v: the sign
// of v - corner, and |v - corner| and the corner's value (approximate) when both are finite.
int cmp_corner(const XV& v, const XV& a, const XV& b, Exact& t, double* diff, double* cval, bool* finite) {
    const int sa = sgn(a), sb = sgn(b);
    *finite = false;
    if (sa == 0 || sb == 0) {   // the corner is 0
        if (v.inf) return v.inf;
        *finite = true;
        t.clear();
        add_q(t, v.q);
        *cval = 0;
        *diff = t.value();
        return t.sign();
    }
    if (a.inf || b.inf) {
        const int ci = sa * sb;
        return v.inf == ci ? 0 : (v.inf - ci > 0 ? 1 : -1);
    }
    if (v.inf) return v.inf;
    t.clear();
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) t.add_product(a.q.a[i], b.q.a[j]);
    *cval = t.value();
    for (int i = 0; i < 4; ++i) t.sub(v.q.a[i]);
    *finite = true;
    *diff = -t.value();
    return -t.sign();
}

bool whole(const Res& z) { return !z.empty && z.lo.inf == -1 && z.hi.inf == 1; }
bool point_zero(const Res& x) { return !x.empty && sgn(x.lo) == 0 && sgn(x.hi) == 0; }

Verdict judge(Op op, const Res& x, const Res& y, L t, const Res& z, const I4* zs, Exact& e) {
    Verdict v;
    op = judged(op);
    const bool unary = op != ADD && op != SUB && op != MUL;
    const bool empty_in = x.empty || (!unary && y.empty);
    if (zs && !canonical(*zs)) {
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
    const bool t_whole = !(std::fabs(t) < kInf);
    const XV ty = t_whole ? XV{t > 0 ? 1 : -1, {}} : XV{0, {{t, 0, 0, 0}}};
    const XV zero{0, {}};
    auto check_sum = [&](const XV& al, const XV& bl, const XV& ah, const XV& bh) {
        for (int side = 0; side < 2; ++side) {
            const XV& a = side ? ah : al;
            const XV& b = side ? bh : bl;
            const XV& zb = side ? z.hi : z.lo;
            const int inf = a.inf ? a.inf : b.inf;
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
            add_q(e, a.q);
            add_q(e, b.q);
            const double refv = e.value();
            add_q(e, zb.q, true);
            const int s = e.sign();   // exact - z
            if (!(side ? s <= 0 : s >= 0)) {
                v.ok = false;
                v.why += side ? "upper bound below the exact one; " : "lower bound above the exact one; ";
            }
            v.ex[side] = std::fabs(e.value());
            v.ref[side] = refv;
            v.measured[side] = true;
        }
    };
    // z.lo <= every corner of cl, z.hi >= every corner of ch; the excess over the extreme corner.
    auto check_corners = [&](const std::vector<std::pair<XV, XV>>& cl, const std::vector<std::pair<XV, XV>>& ch) {
        for (int side = 0; side < 2; ++side) {
            const XV& zb = side ? z.hi : z.lo;
            double best = kInf, bestref = 0;
            bool fin = !zb.inf;
            for (const auto& c : side ? ch : cl) {
                double diff = 0, cval = 0;
                bool finite = false;
                const int s = cmp_corner(zb, c.first, c.second, e, &diff, &cval, &finite);
                if (side ? s < 0 : s > 0) {
                    v.ok = false;
                    v.why += side ? "upper bound below a product of bounds; " : "lower bound above a product of bounds; ";
                }
                if (!finite) fin = false;
                if (std::fabs(diff) < best) {
                    best = std::fabs(diff);
                    bestref = cval;
                }
            }
            if (fin) {
                v.ex[side] = best;
                v.ref[side] = bestref;
                v.measured[side] = true;
            }
        }
    };
    auto expect_whole = [&](const char* what) {
        if (!whole(z)) {
            v.ok = false;
            v.why += what;
        }
    };
    switch (op) {
    case ADD: check_sum(x.lo, y.lo, x.hi, y.hi); break;
    case SUB: check_sum(x.lo, negx(y.hi), x.hi, negx(y.lo)); break;
    case ADD_NUM:
        if (t_whole) expect_whole("x + t for t not finite: not the whole line; ");
        else check_sum(x.lo, ty, x.hi, ty);
        break;
    case SUB_NUM:
        if (t_whole) expect_whole("x - t for t not finite: not the whole line; ");
        else check_sum(x.lo, negx(ty), x.hi, negx(ty));
        break;
    case NUM_SUB:
        if (t_whole) expect_whole("t - x for t not finite: not the whole line; ");
        else check_sum(ty, negx(x.hi), ty, negx(x.lo));
        break;
    case NEG: check_sum(negx(x.hi), zero, negx(x.lo), zero); break;
    case SQR: {
        const int sl = sgn(x.lo), sh = sgn(x.hi);
        if (sl >= 0) check_corners({{x.lo, x.lo}}, {{x.hi, x.hi}});
        else if (sh <= 0) check_corners({{x.hi, x.hi}}, {{x.lo, x.lo}});
        else check_corners({{zero, zero}}, {{x.lo, x.lo}, {x.hi, x.hi}});
        break;
    }
    case MUL_NUM:
        if (t_whole) {
            if (point_zero(x)) {
                if (!point_zero(z)) {
                    v.ok = false;
                    v.why += "[0, 0] * t for t not finite: not [0, 0]; ";
                }
            } else {
                expect_whole("x * t for t not finite and x not [0, 0]: not the whole line; ");
            }
        } else {
            const std::vector<std::pair<XV, XV>> cs = {{x.lo, ty}, {x.hi, ty}};
            check_corners(cs, cs);
        }
        break;
    case MUL: {
        const std::vector<std::pair<XV, XV>> cs = {{x.lo, y.lo}, {x.lo, y.hi}, {x.hi, y.lo}, {x.hi, y.hi}};
        check_corners(cs, cs);
        break;
    }
    default: check_sum(x.lo, zero, x.hi, zero); break;   // the conversions: contain x
    }
    // The conversion from the default type: where both bounds are within 2^1022 in magnitude (half the
    // hypothesis 2^1023 of its statement, so that the estimate on the heads cannot cross it; 2^126 and
    // 2^127 in binary32), bounded, each bound outward of the exact one by at most 16 u^4 of it (a margin
    // of 2^-40 for the excess computed exactly and rounded to nearest).
    if (op == CONV && !x.lo.inf && !x.hi.inf && std::fabs(x.lo.q.a[0]) <= kHalfOverflow / 2 &&
        std::fabs(x.hi.q.a[0]) <= kHalfOverflow / 2) {
        if (z.lo.inf || z.hi.inf || !v.measured[0] || !v.measured[1]) {
            v.tight = false;
            v.why += "a bounded operand within half the hypothesis, an unbounded result; ";
        } else {
            for (int side = 0; side < 2; ++side)
                if (v.ex[side] > 16 * kU4 * std::fabs(v.ref[side]) * (1 + 0x1p-40)) {
                    v.tight = false;
                    v.why += side ? "upper bound beyond 16 u^4 of the exact one; " : "lower bound beyond 16 u^4 of the exact one; ";
                }
        }
    }
    return v;
}

// --- The operations under test -----------------------------------------------------------------------------

U4 apply(Op op, const U4& x, const U4& y, L t) {
    kairn::upward::Scope scope;
    switch (op) {
    case ADD: return unverified(x) + y;
    case SUB: return unverified(x) - y;
    case MUL: return unverified(x) * y;
    case SQR: return kairn::upward::sqr(unverified(x));
    case ADD_NUM: return unverified(x) + t;
    case SUB_NUM: return unverified(x) - t;
    case NUM_SUB: return t - unverified(x);
    case MUL_NUM: return unverified(x) * t;
    case NEG: return -unverified(x);
    default: return x;
    }
}

// The functions on arrays on n pairs of operands: z[k] = x[k] op y[k], each in one call.
void apply_arrays(Op op, const std::vector<U4>& x, const std::vector<U4>& y, std::vector<U4>& z) {
    const std::size_t n = x.size();
    std::vector<L> a(24 * n + 1);
    using V = kairn::upward::View<L, 4>;
    auto view = [&](int k) {
        L* p[8];
        for (int i = 0; i < 8; ++i) p[i] = &a[(8 * std::size_t(k) + std::size_t(i)) * n];
        return V(p[0], p[1], p[2], p[3], p[4], p[5], p[6], p[7], n);
    };
    const V vx = view(0), vy = view(1), vz = view(2);
    for (std::size_t i = 0; i < n; ++i) {
        const I4 p = state(x[i]), q = state(y[i]);
        for (int k = 0; k < 4; ++k) {
            vx.u[k][i] = p.u.a[k], vx.n[k][i] = p.n.a[k];
            vy.u[k][i] = q.u.a[k], vy.n[k][i] = q.n.a[k];
        }
    }
    using CV = kairn::upward::View<const L, 4>;
    if (op == ARR_ADD) kairn::upward::add(vz, unverified(CV(vx)), CV(vy));
    else if (op == ARR_SUB) kairn::upward::sub(vz, unverified(CV(vx)), CV(vy));
    else kairn::upward::mul(vz, unverified(CV(vx)), CV(vy));
    z.resize(n);
    for (std::size_t i = 0; i < n; ++i) {
        I4 s;
        for (int k = 0; k < 4; ++k) s.u.a[k] = vz.u[k][i], s.n.a[k] = vz.n[k][i];
        z[i] = of_state(s);
    }
}

// --- The compositions (rule U4' at the level of the type) ----------------------------------------------
//
// Each operation through a function that is not inlined, so that its kernel is compiled alone; the
// compositions written inline, in one function, must give the same bits. The caller holds the Scope.
#if defined(__GNUC__)
#define CHECK_NOINLINE __attribute__((noinline))
#else
#define CHECK_NOINLINE
#endif
CHECK_NOINLINE U4 one_add(const U4& x, const U4& y) { return unverified(x) + y; }
CHECK_NOINLINE U4 one_sub(const U4& x, const U4& y) { return unverified(x) - y; }
CHECK_NOINLINE U4 one_mul(const U4& x, const U4& y) { return unverified(x) * y; }
CHECK_NOINLINE U4 one_sqr(const U4& x) { return kairn::upward::sqr(unverified(x)); }
CHECK_NOINLINE U4 one_add_num(const U4& x, L t) { return unverified(x) + t; }
CHECK_NOINLINE U4 one_mul_num(const U4& x, L t) { return unverified(x) * t; }
CHECK_NOINLINE U4 one_neg(const U4& x) { return -unverified(x); }
CHECK_NOINLINE L one_negate(L t) { return -t; }
CHECK_NOINLINE U2 one_to_u2(const U4& x) { return U2(unverified(x)); }
CHECK_NOINLINE I2 one_to_interval2(const U2& x) { return kairn::upward::to_interval(unverified(x)); }

bool same_bits(const U4& a, const U4& b) {
    L p[8], q[8];
    a.to_limbs(p);
    b.to_limbs(q);
    return std::memcmp(p, q, sizeof p) == 0;
}
bool same_bits(const I2& a, const I2& b) {
    const L p[4] = {a.lower().limb[0], a.lower().limb[1], a.upper().limb[0], a.upper().limb[1]};
    const L q[4] = {b.lower().limb[0], b.lower().limb[1], b.upper().limb[0], b.upper().limb[1]};
    return std::memcmp(p, q, sizeof p) == 0;
}

// The compositions on x, y, t: the first that differs, or nullptr.
const char* check_compositions(const U4& x, const U4& y, L t) {
    {
        kairn::upward::Scope scope;
        if (!same_bits(t + unverified(x), one_add_num(x, t))) return "t + x is not x + t";
        if (!same_bits(t * unverified(x), one_mul_num(x, t))) return "t * x is not x * t";
        if (!same_bits(unverified(x) - t, one_add_num(x, one_negate(t)))) return "x - t is not x + (-t)";
        if (!same_bits(t - unverified(x), one_neg(one_add_num(x, one_negate(t))))) return "t - x is not -(x + (-t))";
        U4 a = x;
        a += unverified(y);
        if (!same_bits(a, one_add(x, y))) return "x += y is not x + y";
        a = x;
        a -= unverified(y);
        if (!same_bits(a, one_sub(x, y))) return "x -= y is not x - y";
        a = x;
        a *= unverified(y);
        if (!same_bits(a, one_mul(x, y))) return "x *= y is not x * y";
        a = x;
        a += unverified(t);
        if (!same_bits(a, one_add_num(x, t))) return "x += t is not x + t";
        a = x;
        a -= unverified(t);
        if (!same_bits(a, one_add_num(x, one_negate(t)))) return "x -= t is not x + (-t)";
        a = x;
        a *= unverified(t);
        if (!same_bits(a, one_mul_num(x, t))) return "x *= t is not x * t";
        // An expression of several kernels inlined into this function, against the same kernels one
        // at a time: sqr(x * y + t) - (x - y) * t, and -(x * x) + y * t.
        const U4 p = unverified(x) * y;
        const U4 q = unverified(p) + t;
        const U4 r = kairn::upward::sqr(unverified(q));
        const U4 d = unverified(x) - y;
        const U4 inl = unverified(r) - unverified(d) * t;
        const U4 one = one_sub(one_sqr(one_add_num(one_mul(x, y), t)), one_mul_num(one_sub(x, y), t));
        if (!same_bits(inl, one)) return "sqr(x * y + t) - (x - y) * t inlined is not its kernels one at a time";
        const U4 inl2 = unverified(-unverified(unverified(x) * x)) + unverified(y) * t;
        const U4 one2 = one_add(one_neg(one_mul(x, x)), one_mul_num(y, t));
        if (!same_bits(inl2, one2)) return "-(x * x) + y * t inlined is not its kernels one at a time";
    }
    // The conversion to the default type: the conversion to two limbs, then two limbs' conversion.
    if (!same_bits(kairn::upward::to_interval(unverified(x)), one_to_interval2(one_to_u2(x))))
        return "to_interval(x) is not to_interval(Interval<T, 2>(x))";
    return nullptr;
}

// --- Statistics ------------------------------------------------------------------------------------------

struct Stat {
    long n = 0, bad = 0, noncanonical = 0, loose = 0, exact = 0, zero_ref = 0;
    long differ = 0;   // the functions on arrays and the compositions: results not bit for bit
    // The members: widths more than one number above RU of the exact width, and the largest such
    // width's excess relative to the exact width (measured, not judged: see check_members).
    long wide = 0;
    double widest = 0;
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
            else rel.push_back(float(std::min(1e30, v.ex[s] / std::fabs(v.ref[s]) / kU4)));
        }
    }
    bool failed() const { return bad || noncanonical || loose || differ; }
    double q(double f) {
        if (rel.empty()) return 0;
        const std::size_t k = std::min(rel.size() - 1, std::size_t(f * double(rel.size())));
        std::nth_element(rel.begin(), rel.begin() + long(k), rel.end());
        return rel[k];
    }
    double mx() { return rel.empty() ? 0 : *std::max_element(rel.begin(), rel.end()); }
};

std::mutex out_mutex;
std::atomic<int> failures{0};

std::string hex(const I4& s) {
    char b[400];
    std::snprintf(b, sizeof b, "U(%a %a %a %a) N(%a %a %a %a)", s.u.a[0], s.u.a[1], s.u.a[2], s.u.a[3], s.n.a[0], s.n.a[1],
                  s.n.a[2], s.n.a[3]);
    return b;
}

// The default two-limb interval of a stored state, containing it (each bound rounded outward to two
// limbs, nearest-normalized), for the checks of from_interval; and back.
I2 default_of(const I4& s) {
    if (is_empty_state(s)) return I2::empty();
    auto bound = [&](const Q4& q, bool upper, L& h0, L& h1) {
        // upper: a canonical pair >= q's value; lower (q negated): one <= -value.
        if (q.a[0] == kInf) {
            h0 = upper ? kInf : -kInf;
            h1 = 0;
            return;
        }
        Exact v = val(q);
        if (!upper) v.mul(-1.0);
        h0 = L(v.value());
        Exact r = v;
        r.sub(h0);
        L l = L(r.value());
        // l moved outward until h0 + l is on the right side of v
        Exact t;
        for (int it = 0; it < 4; ++it) {
            t = v;
            t.sub(h0);
            t.sub(l);
            const int sg = t.sign();   // v - (h0 + l)
            if (upper ? sg <= 0 : sg >= 0) break;
            l = std::nextafter(l, upper ? kInf : -kInf);
        }
        const L ss = h0 + l;   // normalized to nearest (exact Fast2Sum, |h0| >= |l|)
        h1 = l - (ss - h0);
        h0 = ss;
    };
    L l0, l1, h0, h1;
    bound(s.u, true, h0, h1);
    bound(s.n, false, l0, l1);
    const L p[4] = {l0, l1 + L(0), h0, h1 + L(0)};
    return I2::from_limbs(p);
}
I4 state_of_default(const I2& k) {
    I4 s;
    const L l0 = k.lower().limb[0], l1 = k.lower().limb[1], h0 = k.upper().limb[0], h1 = k.upper().limb[1];
    if (l0 == kInf && h0 == -kInf) return kEmpty;
    s.u = h0 == kInf ? Q4{{kInf, 0, 0, 0}} : Q4{{h0, h1, 0, 0}};
    s.n = l0 == -kInf ? Q4{{kInf, 0, 0, 0}} : Q4{{-l0, -l1, 0, 0}};
    return s;   // not normalized: only its values are used
}

bool same_values(const I4& a, const I4& b) {
    for (int i = 0; i < 4; ++i)
        if (!(a.u.a[i] == b.u.a[i]) || !(a.n.a[i] == b.n.a[i])) return false;
    return true;
}
// The best upper expansion's first k limbs of a bound of x (the upper expansion q itself): the
// tightest k-limb bound outside it, for the conversions to one and two limbs.
bool best_limbs(const Q4& q, const L* got, int k) {
    if (q.a[0] == kInf) {
        for (int i = 0; i < k; ++i)
            if (got[i] != (i ? L(0) : kInf)) return false;
        return true;
    }
    Q4 best;
    x2test::upper4_in<L>(val(q), best.a);
    Exact v = val(q);
    for (int i = 0; i < k; ++i) {
        if (i + 1 == k) {
            // the last limb: RU of the rest, the tightest number above it
            for (int j = 0; j < i; ++j) v.sub(best.a[j]);
            if (got[i] != x2test::ru_in<L>(v) + L(0)) return false;
        } else if (got[i] != best.a[i]) {
            return false;
        }
    }
    return true;
}

// The conversions and the members, for one interval x of the type: each result must contain x (as a
// set) and be the tightest of its kind where it is stated, the members their definitions.
void check_members(const U4& x, const I4& xs, Stat* st, Exact& e, const std::string& cls) {
    const Res rx = res_of(xs);
    auto put = [&](Op op, const Verdict& v) { st[op].add(v, cls + " " + kOpName[op] + " " + hex(xs)); };
    // From the default interval: the default interval of x's bounds (rounded outward), converted.
    {
        const I2 k = default_of(xs);
        U4 z;
        {
            kairn::upward::Scope scope;
            z = kairn::upward::from_interval<4>(unverified(k));
        }
        const I4 zs = state(z);
        put(CONV, judge(CONV, res_of(state_of_default(k)), rx, 0, res_of(zs), &zs, e));
        // To the default interval, under rounding to nearest: canonical, and containing x.
        const I2 back = kairn::upward::to_interval(unverified(x));
        Verdict vb;
        const kairn::Expansion<L, 2> lo = back.lower(), hi = back.upper();
        if (!rx.empty && !kairn::detail::canonical_interval(lo, hi)) {
            vb.ok = false;
            vb.why = "to_interval: not canonical";
        } else {
            vb = judge(TO_I2, rx, rx, 0, res_of(state_of_default(back)), nullptr, e);
        }
        put(TO_I2, vb);
    }
    // To and from the two-limb round-up type, and the one-limb one.
    {
        const U2 w(unverified(x));
        L p[4];
        w.to_limbs(p);
        I4 ws{{{p[0], p[2], 0, 0}}, {{p[1], p[3], 0, 0}}};
        if (rx.empty) ws = kEmpty;
        Verdict vw = judge(TO_U2, rx, rx, 0, res_of(ws), &ws, e);
        if (!rx.empty) {
            const L gu[2] = {p[0], p[2]}, gn[2] = {p[1], p[3]};
            if (!best_limbs(xs.u, gu, 2) || !best_limbs(xs.n, gn, 2)) {
                vw.ok = false;
                vw.why += "not the tightest two-limb interval around x; ";
            }
        }
        put(TO_U2, vw);
        const U4 b(unverified(w));
        const I4 bs = state(b);
        Verdict vf = judge(FROM_U2, res_of(ws), rx, 0, res_of(bs), &bs, e);
        if (!rx.empty && !same_values(bs, ws)) {
            vf.ok = false;
            vf.why += "the conversion from two limbs is not exact; ";
        }
        put(FROM_U2, vf);
        const U1 o(unverified(x));
        L q[2];
        o.to_limbs(q);
        I4 os{{{q[0], 0, 0, 0}}, {{q[1], 0, 0, 0}}};
        if (rx.empty) os = kEmpty;
        Verdict vo1 = judge(TO_U1, rx, rx, 0, res_of(os), &os, e);
        if (!rx.empty && (!best_limbs(xs.u, q, 1) || !best_limbs(xs.n, q + 1, 1))) {
            vo1.ok = false;
            vo1.why += "not the tightest one-limb interval around x; ";
        }
        put(TO_U1, vo1);
        const I4 fs = state(U4(unverified(o)));
        Verdict vo = judge(FROM_U1, res_of(os), rx, 0, res_of(fs), &fs, e);
        if (!rx.empty && !same_values(fs, os)) {
            vo.ok = false;
            vo.why += "the conversion from one limb is not exact; ";
        }
        put(FROM_U1, vo);
    }
    // The bounds as numbers (tight: the greatest number <= lo, the least >= hi), the predicates, the
    // width (>= hi - lo, and at most one number above RU of it) and the radius.
    {
        Verdict v;
        const auto m = unverified(x);
        if (!rx.empty) {
            auto tight = [&](L b, const XV& bound, bool upper) {
                if (bound.inf) return b == (bound.inf > 0 ? kInf : -kInf);
                e.clear();
                add_q(e, bound.q);
                e.sub(b);
                const int s = e.sign();   // bound - b
                if (upper ? s > 0 : s < 0) return false;
                const L nb = std::nextafter(b, upper ? -kInf : kInf);
                e.clear();
                add_q(e, bound.q);
                e.sub(nb);
                const int s2 = e.sign();
                return upper ? s2 > 0 : s2 < 0;   // the next number inward is on the wrong side
            };
            if (!tight(m.lower(), rx.lo, false)) v.why += "lower() is not the greatest number below the lower bound; ";
            if (!tight(m.upper(), rx.hi, true)) v.why += "upper() is not the least number above the upper bound; ";
            const int sl = sgn(rx.lo), sh = sgn(rx.hi);
            if (m.certainly_positive() != (sl > 0)) v.why += "certainly_positive; ";
            if (m.certainly_negative() != (sh < 0)) v.why += "certainly_negative; ";
            if (m.contains_zero() != (sl <= 0 && sh >= 0)) v.why += "contains_zero; ";
            if (m.is_empty()) v.why += "is_empty of a nonempty interval; ";
            if (x.is_finite() != (!rx.lo.inf && !rx.hi.inf)) v.why += "is_finite; ";
            L w, r;
            {
                kairn::upward::Scope scope;
                w = kairn::upward::width(m);
                r = kairn::upward::radius(m);
            }
            if (rx.lo.inf || rx.hi.inf) {
                if (w != kInf || r != kInf) v.why += "width or radius of an unbounded interval not +inf; ";
            } else {
                e.clear();
                add_q(e, rx.hi.q);
                add_q(e, rx.lo.q, true);
                Exact half = e;
                half.mul(0.5);
                const L ruw = x2test::ru_in<L>(e), rur = x2test::ru_in<L>(half);
                if (!(w >= ruw)) v.why += "width below the exact width; ";
                if (!(r >= rur)) v.why += "radius below the exact radius; ";
                // Measured, not judged: no bound of the width is stated at four limbs (stage 2 of the
                // design page), and the width is the head of the sum x + (-x), whose excess under a
                // cancellation deeper than the four limbs' 212 bits (96 in binary32) is relative to the operands, not
                // to the result (step G6 found widths 2^-17 above the exact one, relative to it, on
                // intervals whose width is 2^-249 of their bounds).
                if (w > std::nextafter(ruw, kInf)) {
                    ++st[BOUNDS].wide;
                    e.clear();
                    e.add(w);
                    add_q(e, rx.hi.q, true);
                    add_q(e, rx.lo.q);
                    const double rel = e.value() / std::fabs(ruw);
                    if (rel > st[BOUNDS].widest) st[BOUNDS].widest = rel;
                }
            }
        } else {
            if (m.certainly_positive() || m.certainly_negative() || m.contains_zero() || x.is_finite())
                v.why += "a predicate true of the empty set; ";
            if (!m.is_empty()) v.why += "is_empty of the empty set; ";
            if (!(m.lower() == kInf && m.upper() == -kInf)) v.why += "the bounds of the empty set are not (+inf, -inf); ";
            L w, r;
            {
                kairn::upward::Scope scope;
                w = kairn::upward::width(m);
                r = kairn::upward::radius(m);
            }
            if (w == w || r == r) v.why += "width or radius of the empty set not NaN; ";
        }
        if (!v.why.empty()) v.ok = false;
        put(BOUNDS, v);
    }
}

// One class: n cases of operands from make, every operation.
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
// The sign of a - b, a and b bounds.
int cmp_x4(const XV& a, const XV& b, Exact& e) {
    if (a.inf || b.inf) return a.inf == b.inf ? 0 : (a.inf - b.inf > 0 ? 1 : -1);
    e.clear();
    add_q(e, a.q);
    add_q(e, b.q, true);
    return e.sign();
}
XV xmin4(const XV& a, const XV& b, Exact& e) { return cmp_x4(b, a, e) < 0 ? b : a; }
XV xmax4(const XV& a, const XV& b, Exact& e) { return cmp_x4(a, b, e) < 0 ? b : a; }
// z has the expected bounds: canonical, the same emptiness, the same values.
bool same_bounds(const I4& zs, bool empty, const XV& lo, const XV& hi, Exact& e) {
    if (!canonical(zs)) return false;
    const Res z = res_of(zs);
    if (z.empty || empty) return z.empty == empty;
    return cmp_x4(z.lo, lo, e) == 0 && cmp_x4(z.hi, hi, e) == 0;
}
std::string check_exact_pair(const U4& x, const U4& y, Exact& e) {
    const Res rx = res_of(state(x)), ry = res_of(state(y));
    const bool ex = rx.empty, ey = ry.empty, em = ex || ey;
    const XV zero{0, {}};
    std::string why;
    {
        XV lo = zero, hi = zero;
        if (!ex) {
            hi = xmax4(negx(rx.lo), rx.hi, e);
            if (sgn(rx.lo) > 0) lo = rx.lo;
            else if (sgn(rx.hi) < 0) lo = negx(rx.hi);
        }
        if (!same_bounds(state(kairn::upward::abs(unverified(x))), ex, lo, hi, e)) why += "abs; ";
    }
    if (!same_bounds(state((kairn::upward::min)(unverified(x), y)), em, em ? zero : xmin4(rx.lo, ry.lo, e),
                     em ? zero : xmin4(rx.hi, ry.hi, e), e))
        why += "min; ";
    if (!same_bounds(state((kairn::upward::max)(unverified(x), y)), em, em ? zero : xmax4(rx.lo, ry.lo, e),
                     em ? zero : xmax4(rx.hi, ry.hi, e), e))
        why += "max; ";
    bool less = ex && ey, strict = ex && ey;
    if (!em) {
        const int lo = cmp_x4(rx.lo, ry.lo, e), hi = cmp_x4(rx.hi, ry.hi, e);
        less = lo <= 0 && hi <= 0;
        strict = (lo < 0 || (rx.lo.inf == -1 && ry.lo.inf == -1)) && (hi < 0 || (rx.hi.inf == 1 && ry.hi.inf == 1));
    }
    if (kairn::upward::ieee1788::less(unverified(x), y) != less) why += "ieee1788::less; ";
    if (kairn::upward::ieee1788::strictLess(unverified(x), y) != strict) why += "ieee1788::strictLess; ";
    const bool common = unverified(x).is_common();
    if (common != (!ex && !rx.lo.inf && !rx.hi.inf)) why += "is_common; ";
    if (common != x.is_finite()) why += "is_common differs from is_finite; ";
    return why;
}
void check_exact(const U4& x, const U4& y, Exact& e, const char* where) {
    const U4 mn = (kairn::upward::min)(unverified(x), y), mx = (kairn::upward::max)(unverified(x), y);
    const U4 ax = kairn::upward::abs(unverified(x));
    const U4 pairs[][2] = {{x, y}, {y, x}, {x, x}, {mn, x}, {x, mx}, {ax, x}, {x, ax}};
    for (const auto& p : pairs) {
        exact_checks++;
        const std::string why = check_exact_pair(p[0], p[1], e);
        if (why.empty()) continue;
        if (exact_failures++ < 6) {
            std::lock_guard<std::mutex> lock(out_mutex);
            std::printf("  EXACT %s: x=%s y=%s: %s\n", where, hex(state(p[0])).c_str(), hex(state(p[1])).c_str(),
                        why.c_str());
        }
    }
}

void run_class(const char* cls, long n, std::uint64_t seed, const std::function<void(Rng&, I4&, I4&, L&)>& make_ops,
               bool chained) {
    static const Op kOps[] = {ADD, SUB, MUL, SQR, ADD_NUM, SUB_NUM, NUM_SUB, MUL_NUM, NEG};
    Rng g{seed};
    Exact e;
    std::vector<Stat> mine(N_OPS);
    std::vector<U4> cx, cy;
    for (long i = 0; i < n; ++i) {
        I4 sx, sy;
        L t = 0;
        make_ops(g, sx, sy, t);
        U4 x = of_state(sx), y = of_state(sy);
        if (chained) {
            const I4 sw = interval4(g, g.range(0, 4), -kChain, kChain, g.range(kRelMin, kRelMax), g.range(0, 4));
            const U4 w = of_state(sw);
            const int k = g.range(0, 3);
            x = k == 0 ? apply(ADD, x, w, 0) : k == 1 ? apply(MUL, x, w, 0) : k == 2 ? apply(SUB, x, w, 0) : apply(SQR, x, w, 0);
            y = g.range(0, 1) ? apply(MUL, y, x, 0) : apply(ADD, y, x, 0);
            sx = state(x);
            sy = state(y);
        }
        const Res rx = res_of(sx), ry = res_of(sy);
        if (!canonical(sx) || !canonical(sy)) {
            std::lock_guard<std::mutex> lock(out_mutex);
            std::printf("  OPERAND NOT CANONICAL %s: %s / %s\n", cls, hex(sx).c_str(), hex(sy).c_str());
            failures += 1;
            continue;
        }
        if ((i & 3) == 0) check_members(x, sx, mine.data(), e, cls);
        check_exact(x, y, e, cls);
        if ((i & 7) == 0) {
            ++mine[COMPOSE].n;
            if (const char* what = check_compositions(x, y, t)) {
                std::lock_guard<std::mutex> lock(out_mutex);
                if (mine[COMPOSE].differ++ < 3)
                    std::printf("  COMPOSITION %s: x=%s y=%s t=%a: %s\n", cls, hex(sx).c_str(), hex(sy).c_str(), t, what);
            }
        }
        cx.push_back(x);
        cy.push_back(y);
        for (Op op : kOps) {
            const U4 z = apply(op, x, y, t);
            const I4 zs = state(z);
            const Verdict v = judge(op, rx, ry, t, res_of(zs), &zs, e);
            if (!v.ok || !v.canonical) {
                std::lock_guard<std::mutex> lock(out_mutex);
                if (mine[op].bad + mine[op].noncanonical < 3)
                    std::printf("  INVALID %s %s: x=%s y=%s t=%a z=%s: %s\n", kOpName[op], cls, hex(sx).c_str(), hex(sy).c_str(), t,
                                hex(zs).c_str(), v.why.c_str());
            }
            mine[op].add(v, kOpName[op]);
        }
        if (cx.size() == 256 || i == n - 1) {
            for (Op op : {ARR_ADD, ARR_SUB, ARR_MUL}) {
                std::vector<U4> cz;
                apply_arrays(op, cx, cy, cz);
                for (std::size_t k = 0; k < cz.size(); ++k) {
                    const I4 zs = state(cz[k]);
                    const U4 r = apply(judged(op), cx[k], cy[k], 0);   // the type's operator
                    if (!same_bits(cz[k], r)) {
                        std::lock_guard<std::mutex> lock(out_mutex);
                        if (mine[op].differ++ < 3)
                            std::printf("  DIFFERS %s %s: x=%s y=%s arrays %s, operator %s\n", kOpName[op], cls,
                                        hex(state(cx[k])).c_str(), hex(state(cy[k])).c_str(), hex(zs).c_str(), hex(state(r)).c_str());
                    }
                    const Verdict v = judge(op, res_of(state(cx[k])), res_of(state(cy[k])), 0, res_of(zs), &zs, e);
                    mine[op].add(v, kOpName[op]);
                }
            }
            cx.clear();
            cy.clear();
        }
    }
    std::lock_guard<std::mutex> lock(out_mutex);
    for (int o = 0; o < N_OPS; ++o) {
        Stat& s = mine[std::size_t(o)];
        if (s.n == 0) continue;
        const long over = long(std::count_if(s.rel.begin(), s.rel.end(), [](float r) { return r > 1000.f; }));
        if (o == COMPOSE)
            std::printf("%-12s %-46s n=%ld differ=%ld\n", kOpName[o], cls, s.n, s.differ);
        else if (o == BOUNDS)
            std::printf("%-12s %-46s n=%ld invalid=%ld; widths more than one number above RU(width): %ld, the largest "
                        "excess %.3g of the width (measured, not a statement)\n",
                        kOpName[o], cls, s.n, s.bad, s.wide, s.widest);
        else
            std::printf("%-12s %-46s n=%ld invalid=%ld noncanonical=%ld loose=%ld exact_bounds=%ld median=%.3g p99=%.3g max=%.3g "
                        "(u^4) above_1000=%ld zero_ref=%ld%s\n",
                        kOpName[o], cls, s.n, s.bad, s.noncanonical, s.loose, s.exact, s.q(0.5), s.q(0.99), s.mx(), over, s.zero_ref,
                        o >= ARR_ADD && o <= ARR_MUL ? (" differ=" + std::to_string(s.differ)).c_str() : "");
        if (!s.first_bad.empty()) std::printf("  first: %s\n", s.first_bad.c_str());
        if (s.failed()) failures += 1;
    }
    std::fflush(stdout);
}

// --- Special values ----------------------------------------------------------------------------------

void run_special() {
    const L om = kMax, eta = std::numeric_limits<L>::denorm_min(), mn = std::numeric_limits<L>::min();
    // Default intervals (l0, l1, h0, h1), converted by from_interval<4>, and four-limb expansions.
    struct DI {
        L l0, l1, h0, h1;
    };
#if defined(KAIRN_TEST_FLOAT)
    // The same shapes at the exponents and precision of binary32.
    const std::vector<DI> v2 = {
        {kInf, 0, -kInf, 0}, {-kInf, 0, kInf, 0}, {-kInf, 0, -3, 0x1p-26f}, {-kInf, 0, 0, 0}, {-kInf, 0, 5, 0}, {-kInf, 0, -om, 0},
        {2, -0x1p-25f, kInf, 0}, {0, 0, kInf, 0}, {-7, 0, kInf, 0}, {om, 0, kInf, 0}, {0, 0, 0, 0}, {-1, 0, 0, 0}, {0, 0, 1, 0x1p-24f},
        {1, 0, 1, 0}, {-3, 0x1p-23f, 2, -0x1p-24f}, {om, 0, om, 0}, {-om, 0, -om, 0}, {0x1p127f, 0, om, 0}, {-om, 0, om, 0},
        {om, -0x1p102f, om, 0}, {0x1.8p127f, 0x1p102f, 0x1.8p127f, 0x1p102f}, {0x1p60f, 0x1p35f, 0x1p61f, 0},
        {-0x1p61f, 0, -0x1p60f, -0x1p35f}, {0x1p-60f, 0, 0x1p-59f, 0x1p-84f}, {eta, 0, eta, 0}, {-eta, 0, eta, 0},
        {mn, 0, mn + eta, 0}, {-(mn + eta), 0, 4 * eta, 0}, {0x1p-110f, 0x1p-140f, 0x1p-109f, 0}, {1 + 0x1p-23f, 0x1p-48f, 1 + 0x1p-22f, 0},
        {-2, 0, -2, 0}, {0.5f, 0, 3, 0}};
#else
    const std::vector<DI> v2 = {
        {kInf, 0, -kInf, 0}, {-kInf, 0, kInf, 0}, {-kInf, 0, -3, 0x1p-55}, {-kInf, 0, 0, 0}, {-kInf, 0, 5, 0}, {-kInf, 0, -om, 0},
        {2, -0x1p-54, kInf, 0}, {0, 0, kInf, 0}, {-7, 0, kInf, 0}, {om, 0, kInf, 0}, {0, 0, 0, 0}, {-1, 0, 0, 0}, {0, 0, 1, 0x1p-53},
        {1, 0, 1, 0}, {-3, 0x1p-52, 2, -0x1p-53}, {om, 0, om, 0}, {-om, 0, -om, 0}, {0x1p1023, 0, om, 0}, {-om, 0, om, 0},
        {om, -0x1p969, om, 0}, {0x1.8p1023, 0x1p969, 0x1.8p1023, 0x1p969}, {0x1p600, 0x1p546, 0x1p601, 0},
        {-0x1p601, 0, -0x1p600, -0x1p546}, {0x1p-600, 0, 0x1p-599, 0x1p-653}, {eta, 0, eta, 0}, {-eta, 0, eta, 0},
        {mn, 0, mn + eta, 0}, {-(mn + eta), 0, 4 * eta, 0}, {0x1p-1000, 0x1p-1060, 0x1p-999, 0}, {1 + 0x1p-52, 0x1p-106, 1 + 0x1p-51, 0},
        {-2, 0, -2, 0}, {0.5, 0, 3, 0}};
#endif
    std::vector<U4> v;
    for (const DI& d : v2) {
        const I2 k = I2::from_limbs(&d.l0);
        kairn::upward::Scope scope;
        v.push_back(kairn::upward::from_interval<4>(unverified(k)));
    }
    // Four-limb ones: full expansions, near-full tails (carries), a tail of subnormal limbs, near MAX.
#if defined(KAIRN_TEST_FLOAT)
    const Q4 one4{{1.0f, -0x1.fffffep-25f, -0x1.fffffep-49f, -0x1.fffffep-73f}};
    const Q4 m4{{-1.0f, -0x1.8p-24f, -0x1p-48f, 0}};
    const Q4 t4{{0x1p-120f, -0x1.8p-145f, 0, 0}};
    const Q4 h4{{0x1.fffffcp127f, -0x1p103f, -0x1p78f, -0x1p53f}};
#else
    const Q4 one4{{1.0, -0x1.fffffffffffffp-54, -0x1.fffffffffffffp-107, -0x1.fffffffffffffp-160}};
    const Q4 m4{{-1.0, -0x1.8p-53, -0x1p-106, 0}};
    const Q4 t4{{0x1p-1000, -0x1.8p-1054, 0, 0}};
    const Q4 h4{{0x1.ffffffffffffep1023, -0x1p970, -0x1p916, -0x1p862}};
#endif
    auto neg_up = [](const Q4& q) {
        Exact e = val(q);
        e.mul(-1.0);
        return up4(e);
    };
    v.push_back(of_state(I4{one4, neg_up(one4)}));
    v.push_back(of_state(I4{one4, one4}));   // [-1 + tail, 1 - tail]
    v.push_back(of_state(I4{neg_up(m4), m4}));
    v.push_back(of_state(I4{t4, neg_up(t4)}));
    v.push_back(of_state(I4{h4, h4}));
    v.push_back(of_state(I4{Q4{{kInf, 0, 0, 0}}, h4}));
    v.push_back(of_state(I4{h4, neg_up(h4)}));   // a point near MAX: its square and sums overflow
    v.push_back(U4::whole());
    v.push_back(U4::empty());
#if defined(KAIRN_TEST_FLOAT)
    const L ts[] = {0.0f, -0.0f, 1.0f, -2.5f, 0x1p-149f, 0x1p100f, -0x1p100f, om, -om, kInf, -kInf, kNaN};
    const L big = -0x1p100f;
#else
    const L ts[] = {0.0, -0.0, 1.0, -2.5, 0x1p-1074, 0x1p1000, -0x1p1000, om, -om, kInf, -kInf, kNaN};
    const L big = -0x1p1000;
#endif
    Exact e;
    long pairs = 0, bad = 0, noncanonical = 0, same = 0, differ = 0, compositions = 0;
    std::vector<std::string> diffs;
    auto record = [&](const char* name, const std::string& operands, const Verdict& vz) {
        ++pairs;
        if (!vz.ok || !vz.tight) ++bad;
        if (!vz.canonical) ++noncanonical;
        if (!vz.ok || !vz.canonical || !vz.tight) std::printf("  SPECIAL INVALID %s %s: %s\n", name, operands.c_str(), vz.why.c_str());
    };
    // Against the round-up interval of two limbs on the same operands, converted to two limbs: the
    // structure (empty, which bounds are infinite) is compared and the differences listed; the finite
    // bounds are not compared.
    auto structure = [](const I4& s) {
        if (is_empty_state(s)) return std::string("empty");
        return std::string(s.n.a[0] == kInf ? "-inf" : "fin") + "," + (s.u.a[0] == kInf ? "+inf" : "fin");
    };
    auto compare2 = [&](const char* name, const std::string& operands, const I4& zs, const U2& w) {
        L p[4];
        w.to_limbs(p);
        const I4 ws{{{p[0], p[2], 0, 0}}, {{p[1], p[3], 0, 0}}};
        if (structure(zs) == structure(ws)) ++same;
        else {
            ++differ;
            diffs.push_back(std::string(name) + " " + operands + ": four limbs " + structure(zs) + ", two limbs " + structure(ws));
        }
    };
    std::vector<Stat> members(N_OPS);
    for (std::size_t i = 0; i < v.size(); ++i) {
        const U4& x = v[i];
        const I4 sx = state(x);
        const Res rx = res_of(sx);
        const std::string hx = hex(sx);
        if (!canonical(sx)) {
            std::printf("  SPECIAL OPERAND NOT CANONICAL %s\n", hx.c_str());
            ++bad;
        }
        check_members(x, sx, members.data(), e, "special");
        const U2 x2(unverified(x));
        for (Op op : {SQR, NEG}) {
            const U4 z = apply(op, x, x, 0);
            const I4 zs = state(z);
            record(kOpName[op], hx, judge(op, rx, rx, 0, res_of(zs), &zs, e));
            kairn::upward::Scope scope;
            compare2(kOpName[op], hx, zs, op == NEG ? -unverified(x2) : kairn::upward::sqr(unverified(x2)));
        }
        for (L t : ts) {
            for (Op op : {ADD_NUM, SUB_NUM, NUM_SUB, MUL_NUM}) {
                const U4 z = apply(op, x, x, t);
                const I4 zs = state(z);
                char tb[48];
                std::snprintf(tb, sizeof tb, " t=%a", t);
                record(kOpName[op], hx + tb, judge(op, rx, rx, t, res_of(zs), &zs, e));
                kairn::upward::Scope scope;
                compare2(kOpName[op], hx + tb, zs,
                         op == ADD_NUM   ? unverified(x2) + t
                         : op == SUB_NUM ? unverified(x2) - t
                         : op == NUM_SUB ? t - unverified(x2)
                                         : unverified(x2) * t);
            }
        }
        for (std::size_t j = 0; j < v.size(); ++j) {
            const U4& y = v[j];
            const I4 sy = state(y);
            const Res ry = res_of(sy);
            const U2 y2(unverified(y));
            check_exact(x, y, e, "special values");
            for (Op op : {ADD, SUB, MUL}) {
                const U4 z = apply(op, x, y, 0);
                const I4 zs = state(z);
                record(kOpName[op], "x=" + hx + " y=" + hex(sy), judge(op, rx, ry, 0, res_of(zs), &zs, e));
                kairn::upward::Scope scope;
                compare2(kOpName[op], "x=" + hx + " y=" + hex(sy), zs,
                         op == ADD ? unverified(x2) + y2 : op == SUB ? unverified(x2) - y2 : unverified(x2) * y2);
            }
            for (L t : {L(0), L(1), big, kInf, kNaN}) {
                ++compositions;
                if (const char* what = check_compositions(x, y, t)) {
                    std::printf("  SPECIAL COMPOSITION x=%s y=%s t=%a: %s\n", hx.c_str(), hex(sy).c_str(), t, what);
                    ++bad;
                }
            }
        }
    }
    for (int o = 0; o < N_OPS; ++o)
        if (members[std::size_t(o)].failed()) {
            std::printf("  SPECIAL MEMBER INVALID %s: %s\n", kOpName[o], members[std::size_t(o)].first_bad.c_str());
            ++bad;
        }
    {   // Every pair through the functions on arrays, in one call each, bit for bit the operators.
        std::vector<U4> ax, ay, az;
        for (const auto& a : v)
            for (const auto& b : v) {
                ax.push_back(a);
                ay.push_back(b);
            }
        for (Op op : {ARR_ADD, ARR_SUB, ARR_MUL}) {
            apply_arrays(op, ax, ay, az);
            for (std::size_t k = 0; k < az.size(); ++k) {
                const I4 zs = state(az[k]);
                Verdict vz = judge(op, res_of(state(ax[k])), res_of(state(ay[k])), 0, res_of(zs), &zs, e);
                const U4 r = apply(judged(op), ax[k], ay[k], 0);   // the type's operator
                if (!same_bits(az[k], r)) {
                    vz.ok = false;
                    vz.why += "not bit for bit the type's operator's result " + hex(state(r)) + "; ";
                }
                record(kOpName[op], hex(state(ax[k])) + " " + hex(state(ay[k])), vz);
            }
        }
    }
    std::printf("special values: %zu intervals, %ld cases, %ld of compositions, invalid=%ld, noncanonical=%ld; against the two-limb "
                "type: same structure %ld, different %ld (listed)\n",
                v.size(), pairs, compositions, bad, noncanonical, same, differ);
    std::sort(diffs.begin(), diffs.end());
    for (const std::string& d : diffs) std::printf("  STRUCTURE %s\n", d.c_str());
    if (bad || noncanonical) failures += 1;
}

}  // namespace

int main(int argc, char** argv) {
    const long n = argc > 1 ? std::atol(argv[1]) : 2000000;
    const std::uint64_t seed = argc > 2 ? std::strtoull(argv[2], nullptr, 0) : 20261127u;
    const int threads = argc > 3 ? std::atoi(argv[3]) : 8;
    std::printf("kairn-api-upward4-check: kairn::upward::Interval<%s, 4>, n=%ld per class, seed=%llu, threads=%d, "
                "KAIRN_UPWARD_FORM %d (1 SSE2, 2 NEON, 3 numbers), KAIRN_UPWARD_ARRAYS %d, KAIRN_CHECKS %d\n",
                kFormat, n, static_cast<unsigned long long>(seed), threads, KAIRN_UPWARD_FORM, KAIRN_UPWARD_ARRAYS, KAIRN_CHECKS);
    auto mix = [](Rng& g, int kmin, int kmax) {
        return interval4(g, g.range(0, 4), kmin, kmax, g.range(kRelMin, kRelMax), g.range(0, 4));
    };
    auto num = [](Rng& g, int kmin, int kmax) -> L {
        const int k = g.range(0, 9);
        if (k == 0) return L(0);
        if (k == 1) return std::ldexp(L(1), g.range(kmin, kmax));
        return number4(g, kmin, kmax, 0).a[0];
    };
    // The classes' exponents and gaps: binary64's, and binary32's at its range and precision.
    constexpr int R = kFloat ? 30 : 60;                    // the classes of moderate numbers
    constexpr int A = kFloat ? 60 : 500;                   // any kind
    constexpr int G = kFloat ? 15 : 30;                    // the exponents of the pairs of far magnitudes
    constexpr int bench = kFloat ? 40 : 80;                // the benchmark's relative half-width
    constexpr int tiny_lo = kFloat ? -149 : -1074, tiny_hi = kFloat ? -50 : -800, tiny_t = kFloat ? -70 : -600;
    constexpr int huge_lo = kFloat ? 100 : 900, huge_hi = kFloat ? 127 : 1023, huge_t = kFloat ? 70 : 600;
    constexpr int other = kFloat ? 30 : 200;               // the other operand of tiny and huge
    constexpr int over_lo = kFloat ? 20 : 100, over_hi = kFloat ? 107 : 923, over_j = kFloat ? 30 : 60;
    constexpr int canc_lo = kFloat ? 15 : 30, canc_hi = kFloat ? 95 : 210;
    constexpr int apart = kFloat ? 120 : 300;
    constexpr int partial = kFloat ? 22 : 48;
    // The benchmark's operands: two-limb intervals of half-width 2^-80 (2^-40), converted exactly.
    auto bench_like = [](Rng& g) {
        const Q4 c = number4(g, -8, 8, 0);
        Exact cv;
        cv.add(c.a[0]);
        cv.add(c.a[1]);
        const double w = std::fabs(c.a[0]) * std::ldexp(0.5 + 0.5 * g.unit(), -bench);
        Exact lo = cv, hi = cv;
        lo.sub(w);
        hi.add(w);
        return make(lo, hi);
    };
    // A pair of the classes of far magnitudes: x at 2^k, y at 2^(k - d).
    auto gap_pair = [](Rng& g, I4& x, I4& y, L& t, int dmin, int dmax) {
        const int k = g.range(-G, G), d = g.range(dmin, dmax);
        x = interval4(g, g.range(0, 4), k, k, g.range(kRelMin, kRelMax), g.range(0, 4));
        y = interval4(g, g.range(0, 4), k - d, k - d, g.range(kRelMin, kRelMax), g.range(0, 4));
        const bool swapped = (g.next() & 1) != 0;
        if (swapped) std::swap(x, y);
        t = std::ldexp(L(1) + L(g.unit()), swapped ? k : k - d) * L((g.next() & 1) ? 1 : -1);
    };
    // The sign of an interval's midpoint side: +1 when its upper bound is not below -lower, else -1.
    auto sgn_of = [](const I4& x) {
        Exact e;
        add_q(e, x.u);
        add_q(e, x.n, true);   // U + (-N) = hi + lo
        return e.sign() >= 0 ? 1 : -1;
    };
    auto negated = [](const I4& x) { return I4{x.n, x.u}; };
    struct Cls {
        const char* name;
        std::function<void(Rng&, I4&, I4&, L&)> make;
        bool chained;
    };
    // The gaps of the classes "gap": below the precision, around it, just above it, two limbs, beyond
    // the four limbs, and all of them.
    constexpr int gap_a = kFloat ? 10 : 20, gap_b = kFloat ? 20 : 40, gap_c0 = kFloat ? 21 : 50, gap_c1 = kFloat ? 27 : 56;
    constexpr int gap_d = kFloat ? 30 : 60, gap_e = kFloat ? 50 : 100, gap_f = kFloat ? 120 : 300, gap_all = kFloat ? 130 : 1000;
    const std::vector<Cls> classes = {
        {kFloat ? "as the benchmark (two limbs, 2^-40, 2^+-8)" : "as the benchmark (two limbs, 2^-80, 2^+-8)",
         [&](Rng& g, I4& x, I4& y, L& t) {
             x = bench_like(g);
             y = bench_like(g);
             t = num(g, -8, 8);
         }, false},
        {kFloat ? "points, 2^+-30" : "points, 2^+-60", [&](Rng& g, I4& x, I4& y, L& t) {
             x = interval4(g, 3, -R, R, 0, 0);
             y = interval4(g, 3, -R, R, 0, 0);
             t = num(g, -R, R);
         }, false},
        {kFloat ? "narrow 2^-10..2^-90, 2^+-30" : "narrow 2^-20..2^-200, 2^+-60", [&](Rng& g, I4& x, I4& y, L& t) {
             x = interval4(g, 0, -R, R, g.range(kRelMin, kRelMax), 0);
             y = interval4(g, 0, -R, R, g.range(kRelMin, kRelMax), 0);
             t = num(g, -R, R);
         }, false},
        {kFloat ? "wide (unrelated bounds), 2^+-30" : "wide (unrelated bounds), 2^+-60", [&](Rng& g, I4& x, I4& y, L& t) {
             x = interval4(g, 1, -R, R, 0, 0);
             y = interval4(g, 1, -R, R, 0, 0);
             t = num(g, -R, R);
         }, false},
        {kFloat ? "around zero, 2^+-30" : "around zero, 2^+-60", [&](Rng& g, I4& x, I4& y, L& t) {
             x = interval4(g, 2, -R, R, 0, 0);
             y = g.range(0, 1) ? interval4(g, 2, -R, R, 0, 0) : mix(g, -R, R);
             t = num(g, -R, R);
         }, false},
        {"zeros (a bound 0, [0, 0])", [&](Rng& g, I4& x, I4& y, L& t) {
             x = interval4(g, g.range(4, 5), -R, R, 0, 0);
             y = g.range(0, 1) ? interval4(g, g.range(4, 5), -R, R, 0, 0) : mix(g, -R, R);
             t = num(g, -R, R);
         }, false},
        {kFloat ? "any kind, 2^+-60" : "any kind, 2^+-500", [&](Rng& g, I4& x, I4& y, L& t) {
             x = mix(g, -A, A);
             y = mix(g, -A, A);
             t = num(g, -A, A);
         }, false},
        {kFloat ? "tiny (later limbs underflow), 2^-149..2^-50" : "tiny (later limbs underflow), 2^-1074..2^-800",
         [&](Rng& g, I4& x, I4& y, L& t) {
             x = mix(g, tiny_lo, tiny_hi);
             y = g.range(0, 1) ? mix(g, tiny_lo, tiny_hi) : mix(g, -other, other);
             t = num(g, tiny_t, 0);
         }, false},
        {kFloat ? "huge (near overflow), 2^100..2^127" : "huge (near overflow), 2^900..2^1023", [&](Rng& g, I4& x, I4& y, L& t) {
             x = mix(g, huge_lo, huge_hi);
             y = g.range(0, 1) ? mix(g, huge_lo, huge_hi) : mix(g, -other, other);
             t = num(g, 0, huge_t);
         }, false},
        // The products and sums near MAX: x at 2^100..2^923 (2^20..2^107), y and t with |x| |y| within
        // 2^-j of MAX (j up to 60, 30 in binary32), below or above it, so that a leading product rounds
        // to MAX, beyond it, or not.
        {kFloat ? "overflow (products and sums within 2^-30 of MAX)" : "overflow (products and sums within 2^-60 of MAX)",
         [&](Rng& g, I4& x, I4& y, L& t) {
             const int k = g.range(over_lo, over_hi);
             x = interval4(g, g.range(0, 1) ? 0 : 3, k, k, g.range(kRelMin, kRelMax), g.range(0, 4));
             const L hx = std::max(std::fabs(x.u.a[0]), std::fabs(x.n.a[0]));
             const double f = 1 + (g.range(0, 1) ? 1 : -1) * std::ldexp(g.unit(), -g.range(0, over_j));
             const L yh = L(double(kMax) / double(hx) * f);
             Exact c;
             c.add((g.next() & 1) ? yh : -yh);
             const double w = yh * std::ldexp(g.unit(), -g.range(kRelMin, kRelMax));
             Exact lo = c, hi = c;
             lo.sub(w);
             hi.add(w);
             y = g.range(0, 3) ? make(lo, hi) : make(c, c);
             if (g.range(0, 3) == 0) {   // a sum near MAX: y beside x's bound
                 Exact s = val(x.u);
                 s.mul(-1.0);
                 s.add(double(kMax) * ((g.next() & 1) ? 1 : -1));
                 y = make(s, s);
             }
             t = (g.next() & 1) ? yh : -yh;
         }, false},
        {kFloat ? "cancellation (y near -x, 15..95 bits)" : "cancellation (y near -x, 30..210 bits)", [&](Rng& g, I4& x, I4& y, L& t) {
             x = mix(g, -8, 8);
             // y: -x moved by a relative 2^-j, its bounds made from x's exactly.
             const Res r = res_of(x);
             const int j = g.range(canc_lo, canc_hi);
             Exact lo, hi;
             add_q(lo, r.hi.q, true);   // -hi
             add_q(hi, r.lo.q, true);   // -lo
             const double d = g.range(0, 3) == 0 ? 0.0 : (g.unit() - 0.5) * std::ldexp(std::fabs(x.u.a[0]) + std::fabs(x.n.a[0]), -j);
             lo.add(d);
             hi.add(d);
             hi.add(std::fabs(d) * g.unit());
             y = make(lo, hi);
             t = -x.u.a[0];
         }, false},
        {kFloat ? "limbs with gaps (a later limb far below), 2^+-30" : "limbs with gaps (a later limb far below), 2^+-60",
         [&](Rng& g, I4& x, I4& y, L& t) {
             x = interval4(g, g.range(0, 3), -R, R, g.range(kRelMin, kRelMax), g.range(1, 4));
             y = interval4(g, g.range(0, 3), -R, R, g.range(kRelMin, kRelMax), g.range(1, 4));
             t = num(g, -R, R);
         }, false},
        {kFloat ? "magnitudes apart (y up to 2^-120 of x)" : "magnitudes apart (y up to 2^-300 of x)", [&](Rng& g, I4& x, I4& y, L& t) {
             const int k = g.range(-G, G), d = g.range(0, apart);
             x = interval4(g, g.range(0, 3), k, k, g.range(kRelMin, kRelMax), g.range(0, 4));
             y = interval4(g, g.range(0, 3), k - d, k - d, g.range(kRelMin, kRelMax), g.range(0, 4));
             if (g.next() & 1) std::swap(x, y);
             t = std::ldexp(L(1) + L(g.unit()), k - d) * L((g.next() & 1) ? 1 : -1);
         }, false},
        {"results of earlier operations", [&](Rng& g, I4& x, I4& y, L& t) {
             x = mix(g, -kChain, kChain);
             y = mix(g, -kChain, kChain);
             t = num(g, -kChain, kChain);
         }, true},
        // The sums of far magnitudes: y's first limbs 2^-d of x's (d from dmin to dmax), every kind but
        // [0, 0], signs random, x and y swapped at random; t of the smaller magnitude when x is the
        // larger, of the larger otherwise.
        {kFloat ? "gap 2^-10" : "gap 2^-20", [&](Rng& g, I4& x, I4& y, L& t) { gap_pair(g, x, y, t, gap_a, gap_a); }, false},
        {kFloat ? "gap 2^-20" : "gap 2^-40", [&](Rng& g, I4& x, I4& y, L& t) { gap_pair(g, x, y, t, gap_b, gap_b); }, false},
        {kFloat ? "gap 2^-21..2^-27" : "gap 2^-50..2^-56", [&](Rng& g, I4& x, I4& y, L& t) { gap_pair(g, x, y, t, gap_c0, gap_c1); },
         false},
        {kFloat ? "gap 2^-30" : "gap 2^-60", [&](Rng& g, I4& x, I4& y, L& t) { gap_pair(g, x, y, t, gap_d, gap_d); }, false},
        {kFloat ? "gap 2^-50" : "gap 2^-100", [&](Rng& g, I4& x, I4& y, L& t) { gap_pair(g, x, y, t, gap_e, gap_e); }, false},
        {kFloat ? "gap 2^-120" : "gap 2^-300", [&](Rng& g, I4& x, I4& y, L& t) { gap_pair(g, x, y, t, gap_f, gap_f); }, false},
        {kFloat ? "gap 2^-0..2^-130, x > 0 > y" : "gap 2^-0..2^-1000, x > 0 > y", [&](Rng& g, I4& x, I4& y, L& t) {
             gap_pair(g, x, y, t, 0, gap_all);
             if (sgn_of(x) < 0) x = negated(x);
             if (sgn_of(y) > 0) y = negated(y);
         }, false},
        {kFloat ? "partial cancellation (y near -x, 1..22 bits)" : "partial cancellation (y near -x, 1..48 bits)",
         [&](Rng& g, I4& x, I4& y, L& t) {
             x = mix(g, -kChain, kChain);
             const Res r = res_of(x);
             const int j = g.range(1, partial);
             Exact lo, hi;
             add_q(lo, r.hi.q, true);
             add_q(hi, r.lo.q, true);
             const double d = (g.unit() - 0.5) * std::ldexp(std::fabs(x.u.a[0]) + std::fabs(x.n.a[0]), -j);
             lo.add(d);
             hi.add(d);
             hi.add(std::fabs(d) * g.unit());
             y = make(lo, hi);
             t = L(-x.u.a[0] * (1 + std::ldexp(g.unit(), -g.range(1, partial))));
         }, false},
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
    if (std::fegetround() != FE_TONEAREST) {
        std::printf("the rounding mode was left changed\n");
        failures += 1;
    }
    std::printf("exact operations of stage S1 (abs, min, max, ieee1788::less, ieee1788::strictLess, is_common): %ld pairs "
                "checked, %ld failed\n",
                exact_checks.load(), exact_failures.load());
    if (exact_failures) failures += 1;
    std::printf(failures ? "FAILED: %d\n" : "ok (%d failures)\n", failures.load());
    return failures ? 1 : 0;
}
