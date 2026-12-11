// api.upward_k.check.KK and its variants: the exact checks of kairn::upward::Interval<double, K>
// (include/kairn/upward_k.hpp, the generic kernels of include/kairn/gen/upward_generic.hpp;
// docs/developer/design/upward-k.md, "Any number of limbs") at K = KAIRN_TEST_K limbs (3 by default;
// 3 or 5 and more), the checks of the four-limb type (../upward4/check.cpp) written for K limbs. Every
// operation below is written with the kairn::unverified marker, which compiles whatever the header
// says of the kernels. Requires the rounding mode upward set by kairn::upward::Scope and the options of
// docs/concepts/upward.md (GCC and Clang -frounding-math): every operation of the type below runs
// inside a Scope (the functions on arrays hold their own); the checks themselves run under rounding
// to nearest.
//
// For each class of operands (n pairs each, from a fixed seed, the same with every compiler) and
// each operation (+, -, *, the square, x + t, x - t, t - x, x * t, -x, the functions on arrays): the
// result must be canonical (the empty set exactly when an operand is, with quiet NaN heads and later
// limbs NaN or zero; otherwise each adjacent pair of limbs (h, l) upper-normalized, l <= 0 and |l|
// below the gap under h, zero later limbs after a head +inf or +-MAX, and the two expansions not
// crossed) and contain the exact range (exact arithmetic, ../upward2/exact.hpp; in the extended reals,
// 0 times infinity being 0), which is the generic kernels' statement (no bound of the width is
// stated: the excess of each bound over the exact one, relative, in units of u^K, is printed, median,
// 99th percentile, largest, not judged). For x op t with t not finite: the whole line, and for x * t
// [0, 0] when x is [0, 0]. The functions on arrays must give the operators' results bit for bit. The
// compositions (x - t, t - x, t + x, t * x, the compound assignments, the conversion to the default
// type, and an expression of several operations inlined into one function) must give, bit for bit,
// the kernels they are made of, called one at a time from functions that are not inlined (rule U4'
// at the level of the type). The members: lower() and upper() the tightest numbers outside the
// bounds; the conversions between limb counts (to and from one, two and four limbs, and another K
// wider and, where there is one, narrower): to fewer limbs the tightest interval of that many limbs
// around x (the best upper limbs of each bound), to more limbs exact, and back exact; the conversion
// from the default type canonical, containing its operand and within 16 u^min(K, 4) of each bound
// where the bound is at most 2^1022 in magnitude (the four-limb conversion's statement, its first K
// limbs or followed by zero limbs: argued, judged here), the conversion to the default type canonical
// and containing x, the predicates their definitions, width() and radius() at least the exact ones
// (how many widths are more than one number above RU of the width is printed, not judged). Then
// every pair of a list of special values (empty, unbounded, zero, subnormal, near MAX, full tails),
// every operation, against the exact range, through the functions on arrays too, and compared in
// structure with Interval<double, 2>. Exit status 0 when nothing failed.
//
// Built with KAIRN_TEST_FLOAT (api.upward_k.check.float.KK and its variants), the same checks of
// kairn::upward::Interval<float, K>: the constants of binary32, operand classes, gaps and special
// values scaled to its range and precision. Every float is a double, so the exact arithmetic is that
// of the double program; the best bounds are taken in binary32.
//
// Usage: kairn-api-upward-k-check [N per class (default 200000)] [seed] [threads]

// The wider K of the conversions (KW below) is K + 1: at K = 8, the default of
// KAIRN_UPWARD_MAX_LIMBS, it is above the cap, so this program, a single file, raises the cap to it.
#if defined(KAIRN_TEST_K) && !defined(KAIRN_UPWARD_MAX_LIMBS)
#if KAIRN_TEST_K >= 8
#define KAIRN_UPWARD_MAX_LIMBS (KAIRN_TEST_K + 1)
#endif
#endif
#include <kairn/kairn.hpp>
#include <kairn/upward_k.hpp>

#include <algorithm>
#include <array>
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

#ifndef KAIRN_TEST_K
#define KAIRN_TEST_K 3
#endif

namespace {

using x2test::Exact;
#if defined(KAIRN_TEST_FLOAT)
using L = float;
#else
using L = double;
#endif
constexpr int K = KAIRN_TEST_K;
static_assert(K == 3 || K >= 5, "the limb counts of kairn/upward_k.hpp");
using UK = kairn::upward::Interval<L, K>;
using U4 = kairn::upward::Interval<L, 4>;
using U2 = kairn::upward::Interval<L, 2>;
using U1 = kairn::upward::Interval<L>;
using I2 = kairn::Interval<L, 2>;
using kairn::unverified;
// Another generic K wider than K, and one narrower where there is one (0 otherwise).
constexpr int KW = K + 1 == 4 ? K + 2 : K + 1;
constexpr int KN = K - 1 >= 3 && K - 1 != 4 ? K - 1 : K - 2 >= 5 ? K - 2 : 0;

constexpr bool kFloat = sizeof(L) == 4;
const char* const kFormat = kFloat ? "float" : "double";
constexpr L kInf = std::numeric_limits<L>::infinity();
constexpr L kMax = std::numeric_limits<L>::max();
constexpr L kNaN = std::numeric_limits<L>::quiet_NaN();
constexpr int kP = std::numeric_limits<L>::digits;
constexpr double pow2(int e) {
    double r = 1;
    for (; e < 0; ++e) r *= 0.5;
    for (; e > 0; --e) r *= 2;
    return r;
}
constexpr double kUK = pow2(-kP * K);   // u^K, the unit of the excess printed
// The conversion from the default type: within 16 u^min(K, 4) of each bound.
constexpr double kConv = 16 * pow2(-kP * (K < 4 ? K : 4));
constexpr double kHalfOverflow = kFloat ? 0x1p127 : 0x1p1023;
constexpr int kChain = kFloat ? 15 : 30;
constexpr int kRelMin = kFloat ? 10 : 20;
constexpr int kRelMax = kP * K - (kFloat ? 6 : 12);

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

struct Q {
    L a[K];
};
// The stored state: u the upper expansion (lane 0), n the negated lower one (lane 1).
struct IS {
    Q u, n;
};
Q qnum(L t) {
    Q q{};
    q.a[0] = t;
    return q;
}
IS empty_state() {
    IS s;
    for (int i = 0; i < K; ++i) s.u.a[i] = s.n.a[i] = kNaN;
    return s;
}
const IS kEmpty = empty_state();
template <int J>
IS state_of(const kairn::upward::Interval<L, J>& x) {
    L p[2 * J];
    x.to_limbs(p);
    IS s{};
    for (int i = 0; i < K && i < J; ++i) {
        s.u.a[i] = p[2 * i];
        s.n.a[i] = p[2 * i + 1];
    }
    return s;
}
IS state(const UK& x) { return state_of<K>(x); }
UK of_state(const IS& s) {
    L p[2 * K];
    for (int i = 0; i < K; ++i) {
        p[2 * i] = s.u.a[i];
        p[2 * i + 1] = s.n.a[i];
    }
    return UK::from_limbs(p);
}
void add_q(Exact& e, const Q& q, bool negate = false) {
    for (int i = 0; i < K; ++i) e.add(negate ? -q.a[i] : q.a[i]);
}

bool normalized_pair(L h, L l) {
    if (h != h || l != l || h == -kInf || std::fabs(l) == kInf) return false;
    if (l > 0) return false;
    if (h == 0) return l == 0;
    const L gap = h - std::nextafter(h, -kInf);   // exact
    return -l < gap;
}
bool normalized_q(const Q& q) {
    if (q.a[0] != q.a[0] || q.a[0] == -kInf) return false;
    if (q.a[0] == kInf || std::fabs(q.a[0]) == kMax) {
        for (int i = 1; i < K; ++i)
            if (q.a[i] != 0) return false;
        return true;
    }
    for (int i = 0; i + 1 < K; ++i)
        if (!normalized_pair(q.a[i], q.a[i + 1])) return false;
    return true;
}
bool is_empty_state(const IS& s) { return s.u.a[0] != s.u.a[0]; }
bool quiet(L v) {
    if (v == v) return false;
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
bool canonical(const IS& s) {
    if (s.u.a[0] != s.u.a[0] || s.n.a[0] != s.n.a[0]) {
        if (!quiet(s.u.a[0]) || !quiet(s.n.a[0])) return false;
        for (int i = 1; i < K; ++i)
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

// The best upper expansion of v in K limbs of L: z0 = RU(v), z_i = RU of the exact rest below the
// limbs before it; (+inf, 0, ...) above the largest finite number, zero later limbs after a first
// limb +-MAX.
void upper_k(const Exact& v, L* z, int k = K) {
    Exact r = v;
    for (int i = 0; i < k; ++i) {
        z[i] = x2test::ru_in<L>(r);
        if (i == 0 && (z[0] == kInf || std::fabs(z[0]) == kMax)) {
            for (int j = 1; j < k; ++j) z[j] = L(0);
            return;
        }
        r.sub(double(z[i]));
    }
    for (int i = 0; i < k; ++i) z[i] += L(0);   // no -0 limb
}

// --- Operands ------------------------------------------------------------------------------------------

// A normalized expansion: a0 of magnitude 2^[kmin, kmax], each later limb -f gap(a_i) with f in [0, 1)
// by the shape: 0 random, 1 a gap (f = r 2^-g), 2 near a full gap (f = 1 - r 2^-g, g below the
// precision), 3 truncated (the limbs from a random place on zero), 4 a mixture per limb.
Q number_k(Rng& g, int kmin, int kmax, int shape) {
    Q q{};
    const L sign = (g.next() & 1) ? L(1) : L(-1);
    q.a[0] = sign * std::ldexp(L(1) + L(g.unit()), g.range(kmin, kmax));
    if (!(std::fabs(q.a[0]) <= kMax)) q.a[0] = sign * kMax;
    if (std::fabs(q.a[0]) == kMax) return q;
    const int stop = shape == 3 ? g.range(1, K) : K;
    for (int i = 0; i + 1 < K; ++i) {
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
Exact val(const Q& q) {
    Exact e;
    add_q(e, q);
    return e;
}
Q up_k(const Exact& v) {
    Q q;
    upper_k(v, q.a);
    return q;
}
IS make(const Exact& lo, const Exact& hi) {
    Exact m = lo;
    m.mul(-1.0);
    return IS{up_k(hi), up_k(m)};
}
// Kinds: 0 narrow (half-width 2^-rel of the center), 1 two unrelated bounds, 2 around zero, 3 a point,
// 4 one bound zero, 5 [0, 0].
IS interval_k(Rng& g, int kind, int kmin, int kmax, int rel, int shape) {
    const Q c = number_k(g, kmin, kmax, shape);
    Exact cv = val(c);
    if (kind == 0) {
        const double w = std::fabs(c.a[0]) * std::ldexp(0.5 + 0.5 * g.unit(), -rel);
        Exact lo = cv, hi = cv;
        lo.sub(w);
        hi.add(w);
        return make(lo, hi);
    }
    if (kind == 1) {
        Exact dv = val(number_k(g, kmin, kmax, shape));
        Exact t = dv;
        t.add(cv, true);
        return t.sign() >= 0 ? make(cv, dv) : make(dv, cv);
    }
    if (kind == 2) {
        Exact dv = val(number_k(g, kmin, kmax, shape));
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

struct XV {
    int inf;   // -1, 0, +1
    Q q;       // the value is q.a[0] + ... + q.a[K - 1]
};
struct Res {
    bool empty;
    XV lo, hi;
};
Q negq(const Q& q) {
    Q r;
    for (int i = 0; i < K; ++i) r.a[i] = -q.a[i];
    return r;
}
Res res_of(const IS& s) {
    Res r{};
    r.empty = is_empty_state(s);
    if (s.u.a[0] == kInf) r.hi = {1, {}};
    else r.hi = {0, s.u};
    if (s.n.a[0] == kInf) r.lo = {-1, {}};
    else r.lo = {0, negq(s.n)};
    return r;
}
XV negx(const XV& v) { return {-v.inf, negq(v.q)}; }
int sgn(const XV& v) {
    if (v.inf) return v.inf;
    return val(v.q).sign();
}

struct Verdict {
    bool ok = true;
    bool canonical = true;
    bool tight = true;   // the conversion from the default type: within its bound
    std::string why;
    double ex[2] = {0, 0}, ref[2] = {0, 0};
    bool measured[2] = {false, false};
};

enum Op { ADD, SUB, MUL, SQR, ADD_NUM, SUB_NUM, NUM_SUB, MUL_NUM, NEG, CONV, TO_I2, TO_1, FROM_1, TO_2, FROM_2, TO_4,
          FROM_4, TO_W, FROM_W, TO_N, FROM_N, BOUNDS, ARR_ADD, ARR_SUB, ARR_MUL, COMPOSE, N_OPS };
const char* const kOpName[N_OPS] = {"add", "sub", "mul", "sqr", "add_num", "sub_num", "num_sub", "mul_num", "neg",
                                    "from_i2", "to_i2", "to_1", "from_1", "to_2", "from_2", "to_4", "from_4",
                                    "to_wider", "from_wider", "to_narrower", "from_narrower", "members", "arrays.add",
                                    "arrays.sub", "arrays.mul", "compositions"};
Op judged(Op op) { return op == ARR_ADD ? ADD : op == ARR_SUB ? SUB : op == ARR_MUL ? MUL : op; }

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
    for (int i = 0; i < K; ++i)
        for (int j = 0; j < K; ++j) t.add_product(a.q.a[i], b.q.a[j]);
    *cval = t.value();
    for (int i = 0; i < K; ++i) t.sub(v.q.a[i]);
    *finite = true;
    *diff = -t.value();
    return -t.sign();
}

bool whole(const Res& z) { return !z.empty && z.lo.inf == -1 && z.hi.inf == 1; }
bool point_zero(const Res& x) { return !x.empty && sgn(x.lo) == 0 && sgn(x.hi) == 0; }

Verdict judge(Op op, const Res& x, const Res& y, L t, const Res& z, const IS* zs, Exact& e) {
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
    const XV ty = t_whole ? XV{t > 0 ? 1 : -1, {}} : XV{0, qnum(t)};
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
    if (op == CONV && !x.lo.inf && !x.hi.inf && std::fabs(x.lo.q.a[0]) <= kHalfOverflow / 2 &&
        std::fabs(x.hi.q.a[0]) <= kHalfOverflow / 2) {
        if (z.lo.inf || z.hi.inf || !v.measured[0] || !v.measured[1]) {
            v.tight = false;
            v.why += "a bounded operand within half the hypothesis, an unbounded result; ";
        } else {
            for (int side = 0; side < 2; ++side)
                if (v.ex[side] > kConv * std::fabs(v.ref[side]) * (1 + 0x1p-40)) {
                    v.tight = false;
                    v.why += side ? "upper bound beyond 16 u^min(K, 4) of the exact one; "
                                  : "lower bound beyond 16 u^min(K, 4) of the exact one; ";
                }
        }
    }
    return v;
}

// --- The operations under test -----------------------------------------------------------------------------

UK apply(Op op, const UK& x, const UK& y, L t) {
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
void apply_arrays(Op op, const std::vector<UK>& x, const std::vector<UK>& y, std::vector<UK>& z) {
    const std::size_t n = x.size();
    std::vector<L> a(6 * K * n + 1);
    using V = kairn::upward::View<L, K>;
    auto view = [&](int k) {
        std::array<L*, K> u, nl;
        for (int i = 0; i < K; ++i) {
            u[std::size_t(i)] = &a[(2 * K * std::size_t(k) + 2 * std::size_t(i)) * n];
            nl[std::size_t(i)] = &a[(2 * K * std::size_t(k) + 2 * std::size_t(i) + 1) * n];
        }
        return V(u, nl, n);
    };
    const V vx = view(0), vy = view(1), vz = view(2);
    for (std::size_t i = 0; i < n; ++i) {
        const IS p = state(x[i]), q = state(y[i]);
        for (int k = 0; k < K; ++k) {
            vx.u[k][i] = p.u.a[k], vx.n[k][i] = p.n.a[k];
            vy.u[k][i] = q.u.a[k], vy.n[k][i] = q.n.a[k];
        }
    }
    using CV = kairn::upward::View<const L, K>;
    if (op == ARR_ADD) kairn::upward::add(vz, unverified(CV(vx)), CV(vy));
    else if (op == ARR_SUB) kairn::upward::sub(vz, unverified(CV(vx)), CV(vy));
    else kairn::upward::mul(vz, unverified(CV(vx)), CV(vy));
    z.resize(n);
    for (std::size_t i = 0; i < n; ++i) {
        IS s;
        for (int k = 0; k < K; ++k) s.u.a[k] = vz.u[k][i], s.n.a[k] = vz.n[k][i];
        z[i] = of_state(s);
    }
}

// --- The compositions (rule U4' at the level of the type) ----------------------------------------------

#if defined(__GNUC__)
#define CHECK_NOINLINE __attribute__((noinline))
#else
#define CHECK_NOINLINE
#endif
CHECK_NOINLINE UK one_add(const UK& x, const UK& y) { return unverified(x) + y; }
CHECK_NOINLINE UK one_sub(const UK& x, const UK& y) { return unverified(x) - y; }
CHECK_NOINLINE UK one_mul(const UK& x, const UK& y) { return unverified(x) * y; }
CHECK_NOINLINE UK one_sqr(const UK& x) { return kairn::upward::sqr(unverified(x)); }
CHECK_NOINLINE UK one_add_num(const UK& x, L t) { return unverified(x) + t; }
CHECK_NOINLINE UK one_mul_num(const UK& x, L t) { return unverified(x) * t; }
CHECK_NOINLINE UK one_neg(const UK& x) { return -unverified(x); }
CHECK_NOINLINE L one_negate(L t) { return -t; }
CHECK_NOINLINE U2 one_to_u2(const UK& x) { return U2(unverified(x)); }
CHECK_NOINLINE I2 one_to_interval2(const U2& x) { return kairn::upward::to_interval(unverified(x)); }

bool same_bits(const UK& a, const UK& b) {
    L p[2 * K], q[2 * K];
    a.to_limbs(p);
    b.to_limbs(q);
    return std::memcmp(p, q, sizeof p) == 0;
}
bool same_bits(const I2& a, const I2& b) {
    const L p[4] = {a.lower().limb[0], a.lower().limb[1], a.upper().limb[0], a.upper().limb[1]};
    const L q[4] = {b.lower().limb[0], b.lower().limb[1], b.upper().limb[0], b.upper().limb[1]};
    return std::memcmp(p, q, sizeof p) == 0;
}

const char* check_compositions(const UK& x, const UK& y, L t) {
    {
        kairn::upward::Scope scope;
        if (!same_bits(t + unverified(x), one_add_num(x, t))) return "t + x is not x + t";
        if (!same_bits(t * unverified(x), one_mul_num(x, t))) return "t * x is not x * t";
        if (!same_bits(unverified(x) - t, one_add_num(x, one_negate(t)))) return "x - t is not x + (-t)";
        if (!same_bits(t - unverified(x), one_neg(one_add_num(x, one_negate(t))))) return "t - x is not -(x + (-t))";
        UK a = x;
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
        const UK p = unverified(x) * y;
        const UK q = unverified(p) + t;
        const UK r = kairn::upward::sqr(unverified(q));
        const UK d = unverified(x) - y;
        const UK inl = unverified(r) - unverified(d) * t;
        const UK one = one_sub(one_sqr(one_add_num(one_mul(x, y), t)), one_mul_num(one_sub(x, y), t));
        if (!same_bits(inl, one)) return "sqr(x * y + t) - (x - y) * t inlined is not its kernels one at a time";
        const UK inl2 = unverified(-unverified(unverified(x) * x)) + unverified(y) * t;
        const UK one2 = one_add(one_neg(one_mul(x, x)), one_mul_num(y, t));
        if (!same_bits(inl2, one2)) return "-(x * x) + y * t inlined is not its kernels one at a time";
    }
    if (!same_bits(kairn::upward::to_interval(unverified(x)), one_to_interval2(one_to_u2(x))))
        return "to_interval(x) is not to_interval(Interval<T, 2>(x))";
    return nullptr;
}

// --- Statistics ------------------------------------------------------------------------------------------

struct Stat {
    long n = 0, bad = 0, noncanonical = 0, loose = 0, exact = 0, zero_ref = 0;
    long differ = 0;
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
            else rel.push_back(float(std::min(1e30, v.ex[s] / std::fabs(v.ref[s]) / kUK)));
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

std::string hex(const IS& s) {
    std::string r = "U(";
    char b[48];
    for (int i = 0; i < K; ++i) {
        std::snprintf(b, sizeof b, i ? " %a" : "%a", double(s.u.a[i]));
        r += b;
    }
    r += ") N(";
    for (int i = 0; i < K; ++i) {
        std::snprintf(b, sizeof b, i ? " %a" : "%a", double(s.n.a[i]));
        r += b;
    }
    return r + ")";
}

// The default two-limb interval of a stored state, containing it, for the checks of from_interval.
I2 default_of(const IS& s) {
    if (is_empty_state(s)) return I2::empty();
    auto bound = [&](const Q& q, bool upper, L& h0, L& h1) {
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
        Exact t;
        for (int it = 0; it < 4; ++it) {
            t = v;
            t.sub(h0);
            t.sub(l);
            const int sg = t.sign();   // v - (h0 + l)
            if (upper ? sg <= 0 : sg >= 0) break;
            l = std::nextafter(l, upper ? kInf : -kInf);
        }
        const L ss = h0 + l;
        h1 = l - (ss - h0);
        h0 = ss;
    };
    L l0, l1, h0, h1;
    bound(s.u, true, h0, h1);
    bound(s.n, false, l0, l1);
    const L p[4] = {l0, l1 + L(0), h0, h1 + L(0)};
    return I2::from_limbs(p);
}
IS state_of_default(const I2& k) {
    IS s{};
    const L l0 = k.lower().limb[0], l1 = k.lower().limb[1], h0 = k.upper().limb[0], h1 = k.upper().limb[1];
    if (l0 == kInf && h0 == -kInf) return kEmpty;
    s.u = qnum(h0 == kInf ? kInf : h0);
    if (h0 != kInf) s.u.a[1] = h1;
    s.n = qnum(l0 == -kInf ? kInf : -l0);
    if (l0 != -kInf) s.n.a[1] = -l1;
    return s;   // not normalized: only its values are used
}

bool same_values(const IS& a, const IS& b) {
    for (int i = 0; i < K; ++i)
        if (!(a.u.a[i] == b.u.a[i]) || !(a.n.a[i] == b.n.a[i])) return false;
    return true;
}
// The best upper expansion's first k limbs of a bound of x (the upper expansion q itself): the
// tightest k-limb bound outside it, for the conversions to fewer limbs.
bool best_limbs(const Q& q, const L* got, int k) {
    if (q.a[0] == kInf) {
        for (int i = 0; i < k; ++i)
            if (got[i] != (i ? L(0) : kInf)) return false;
        return true;
    }
    Q best;
    upper_k(val(q), best.a);
    Exact v = val(q);
    for (int i = 0; i < k; ++i) {
        if (i + 1 == k) {
            for (int j = 0; j < i; ++j) v.sub(best.a[j]);
            if (got[i] != x2test::ru_in<L>(v) + L(0)) return false;
        } else if (got[i] != best.a[i]) {
            return false;
        }
    }
    return true;
}

// The conversion of x to J limbs and back: to fewer limbs (J < K) the tightest J-limb interval around
// x, to more limbs (J > K) x with zero limbs after it; back, exact (the J-limb interval with zero
// limbs, or x).
template <int J>
void check_move(const UK& x, const IS& xs, const Res& rx, Op to, Op from, Stat* st, Exact& e, const std::string& cls) {
    using UJ = kairn::upward::Interval<L, J>;
    auto put = [&](Op op, const Verdict& v) { st[op].add(v, cls + " " + kOpName[op] + " " + hex(xs)); };
    const UJ w(x);
    L p[2 * J];
    w.to_limbs(p);
    IS ws = state_of<J>(w);   // its first min(J, K) limbs, zeros after
    Verdict vt;
    if (rx.empty) {
        if (!(p[0] != p[0] && p[1] != p[1])) {
            vt.ok = false;
            vt.why = "the empty set converted is not empty; ";
        }
        ws = kEmpty;
    } else if (J < K) {
        vt = judge(to, rx, rx, 0, res_of(ws), &ws, e);
        L gu[2 * J], gn[2 * J];
        for (int i = 0; i < J; ++i) gu[i] = p[2 * i], gn[i] = p[2 * i + 1];
        if (!best_limbs(xs.u, gu, J) || !best_limbs(xs.n, gn, J)) {
            vt.ok = false;
            vt.why += "not the tightest interval of fewer limbs around x; ";
        }
    } else {
        bool zeros = true;
        for (int i = K; i < J; ++i) zeros = zeros && p[2 * i] == 0 && p[2 * i + 1] == 0;
        if (!zeros || !same_values(ws, xs)) {
            vt.ok = false;
            vt.why += "the conversion to more limbs is not x followed by zero limbs; ";
        }
    }
    put(to, vt);
    const UK b(w);
    const IS bs = state(b);
    Verdict vf = judge(from, res_of(ws), rx, 0, res_of(bs), &bs, e);
    if (!rx.empty && !same_values(bs, J < K ? ws : xs)) {
        vf.ok = false;
        vf.why += "the conversion back is not exact; ";
    }
    put(from, vf);
}

// The conversions and the members, for one interval x of the type.
void check_members(const UK& x, const IS& xs, Stat* st, Exact& e, const std::string& cls) {
    const Res rx = res_of(xs);
    auto put = [&](Op op, const Verdict& v) { st[op].add(v, cls + " " + kOpName[op] + " " + hex(xs)); };
    {
        const I2 k = default_of(xs);
        UK z;
        {
            kairn::upward::Scope scope;
            z = kairn::upward::from_interval<K>(unverified(k));
        }
        const IS zs = state(z);
        put(CONV, judge(CONV, res_of(state_of_default(k)), rx, 0, res_of(zs), &zs, e));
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
    check_move<1>(x, xs, rx, TO_1, FROM_1, st, e, cls);
    check_move<2>(x, xs, rx, TO_2, FROM_2, st, e, cls);
    check_move<4>(x, xs, rx, TO_4, FROM_4, st, e, cls);
    check_move<KW>(x, xs, rx, TO_W, FROM_W, st, e, cls);
    if constexpr (KN != 0) check_move<KN>(x, xs, rx, TO_N, FROM_N, st, e, cls);
    {
        Verdict v;
        const auto m = unverified(x);
        if (!rx.empty) {
            auto tight = [&](L b, const XV& bound, bool upper) {
                if (bound.inf) return b == (bound.inf > 0 ? kInf : -kInf);
                e.clear();
                add_q(e, bound.q);
                e.sub(b);
                const int s = e.sign();
                if (upper ? s > 0 : s < 0) return false;
                const L nb = std::nextafter(b, upper ? -kInf : kInf);
                e.clear();
                add_q(e, bound.q);
                e.sub(nb);
                const int s2 = e.sign();
                return upper ? s2 > 0 : s2 < 0;
            };
            if (!tight(m.lower(), rx.lo, false)) v.why += "lower() is not the greatest number below the lower bound; ";
            if (!tight(m.upper(), rx.hi, true)) v.why += "upper() is not the least number above the upper bound; ";
            if (x.lower() != m.lower() || x.upper() != m.upper()) v.why += "the members differ from the marked ones; ";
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

void report(const char* cls, std::vector<Stat>& mine) {
    for (int o = 0; o < N_OPS; ++o) {
        Stat& s = mine[std::size_t(o)];
        if (s.n == 0) continue;
        const long over = long(std::count_if(s.rel.begin(), s.rel.end(), [](float r) { return r > 1000.f; }));
        if (o == COMPOSE)
            std::printf("%-13s %-46s n=%ld differ=%ld\n", kOpName[o], cls, s.n, s.differ);
        else if (o == BOUNDS)
            std::printf("%-13s %-46s n=%ld invalid=%ld; widths more than one number above RU(width): %ld, the largest "
                        "excess %.3g of the width (measured, not a statement)\n",
                        kOpName[o], cls, s.n, s.bad, s.wide, s.widest);
        else
            std::printf("%-13s %-46s n=%ld invalid=%ld noncanonical=%ld loose=%ld exact_bounds=%ld median=%.3g p99=%.3g "
                        "max=%.3g (u^K) above_1000=%ld zero_ref=%ld%s\n",
                        kOpName[o], cls, s.n, s.bad, s.noncanonical, s.loose, s.exact, s.q(0.5), s.q(0.99), s.mx(), over,
                        s.zero_ref, o >= ARR_ADD && o <= ARR_MUL ? (" differ=" + std::to_string(s.differ)).c_str() : "");
        if (!s.first_bad.empty()) std::printf("  first: %s\n", s.first_bad.c_str());
        if (s.failed()) failures += 1;
    }
    std::fflush(stdout);
}

// One class: n cases of operands from make, every operation.
void run_class(const char* cls, long n, std::uint64_t seed, const std::function<void(Rng&, IS&, IS&, L&)>& make_ops,
               bool chained) {
    static const Op kOps[] = {ADD, SUB, MUL, SQR, ADD_NUM, SUB_NUM, NUM_SUB, MUL_NUM, NEG};
    Rng g{seed};
    Exact e;
    std::vector<Stat> mine(N_OPS);
    std::vector<UK> cx, cy;
    for (long i = 0; i < n; ++i) {
        IS sx, sy;
        L t = 0;
        make_ops(g, sx, sy, t);
        UK x = of_state(sx), y = of_state(sy);
        if (chained) {
            const IS sw = interval_k(g, g.range(0, 4), -kChain, kChain, g.range(kRelMin, kRelMax), g.range(0, 4));
            const UK w = of_state(sw);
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
        if ((i & 7) == 0) {
            ++mine[COMPOSE].n;
            if (const char* what = check_compositions(x, y, t)) {
                std::lock_guard<std::mutex> lock(out_mutex);
                if (mine[COMPOSE].differ++ < 3)
                    std::printf("  COMPOSITION %s: x=%s y=%s t=%a: %s\n", cls, hex(sx).c_str(), hex(sy).c_str(), double(t), what);
            }
        }
        cx.push_back(x);
        cy.push_back(y);
        for (Op op : kOps) {
            const UK z = apply(op, x, y, t);
            const IS zs = state(z);
            const Verdict v = judge(op, rx, ry, t, res_of(zs), &zs, e);
            if (!v.ok || !v.canonical) {
                std::lock_guard<std::mutex> lock(out_mutex);
                if (mine[op].bad + mine[op].noncanonical < 3)
                    std::printf("  INVALID %s %s: x=%s y=%s t=%a z=%s: %s\n", kOpName[op], cls, hex(sx).c_str(),
                                hex(sy).c_str(), double(t), hex(zs).c_str(), v.why.c_str());
            }
            mine[op].add(v, kOpName[op]);
        }
        if (cx.size() == 256 || i == n - 1) {
            for (Op op : {ARR_ADD, ARR_SUB, ARR_MUL}) {
                std::vector<UK> cz;
                apply_arrays(op, cx, cy, cz);
                for (std::size_t k = 0; k < cz.size(); ++k) {
                    const IS zs = state(cz[k]);
                    const UK r = apply(judged(op), cx[k], cy[k], 0);
                    if (!same_bits(cz[k], r)) {
                        std::lock_guard<std::mutex> lock(out_mutex);
                        if (mine[op].differ++ < 3)
                            std::printf("  DIFFERS %s %s: x=%s y=%s arrays %s, operator %s\n", kOpName[op], cls,
                                        hex(state(cx[k])).c_str(), hex(state(cy[k])).c_str(), hex(zs).c_str(),
                                        hex(state(r)).c_str());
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
    report(cls, mine);
}

// --- Special values ----------------------------------------------------------------------------------

L gap_of(L h) { return h - std::nextafter(h, -kInf); }
// An expansion of head h whose later limbs are each -f gap(limb before), f[i] for limb i + 1 (zero
// limbs where the gap underflows).
Q tail(L h, std::initializer_list<double> f) {
    Q q{};
    q.a[0] = h;
    int i = 0;
    for (double fi : f) {
        if (i + 1 >= K) break;
        const L l = L(-(fi * double(gap_of(q.a[i]))));
        q.a[i + 1] = normalized_pair(q.a[i], l) ? l + L(0) : L(0);
        ++i;
    }
    return q;
}
// A full tail: each later limb just below the gap of the one before.
Q full(L h) {
    Q q{};
    q.a[0] = h;
    for (int i = 0; i + 1 < K; ++i) {
        const L l = -std::nextafter(gap_of(q.a[i]), L(0));
        q.a[i + 1] = normalized_pair(q.a[i], l) ? l + L(0) : L(0);
    }
    return q;
}

void run_special() {
    const L om = kMax, eta = std::numeric_limits<L>::denorm_min(), mn = std::numeric_limits<L>::min();
    struct DI {
        L l0, l1, h0, h1;
    };
#if defined(KAIRN_TEST_FLOAT)
    const std::vector<DI> v2 = {
        {kInf, 0, -kInf, 0}, {-kInf, 0, kInf, 0}, {-kInf, 0, -3, 0x1p-26f}, {-kInf, 0, 0, 0}, {-kInf, 0, 5, 0}, {-kInf, 0, -om, 0},
        {2, -0x1p-25f, kInf, 0}, {0, 0, kInf, 0}, {-7, 0, kInf, 0}, {om, 0, kInf, 0}, {0, 0, 0, 0}, {-1, 0, 0, 0}, {0, 0, 1, 0x1p-24f},
        {1, 0, 1, 0}, {-3, 0x1p-23f, 2, -0x1p-24f}, {om, 0, om, 0}, {-om, 0, -om, 0}, {0x1p127f, 0, om, 0}, {-om, 0, om, 0},
        {om, -0x1p102f, om, 0}, {0x1.8p127f, 0x1p102f, 0x1.8p127f, 0x1p102f}, {0x1p60f, 0x1p35f, 0x1p61f, 0},
        {-0x1p61f, 0, -0x1p60f, -0x1p35f}, {0x1p-60f, 0, 0x1p-59f, 0x1p-84f}, {eta, 0, eta, 0}, {-eta, 0, eta, 0},
        {mn, 0, mn + eta, 0}, {-(mn + eta), 0, 4 * eta, 0}, {0x1p-110f, 0x1p-140f, 0x1p-109f, 0}, {1 + 0x1p-23f, 0x1p-48f, 1 + 0x1p-22f, 0},
        {-2, 0, -2, 0}, {0.5f, 0, 3, 0}};
    const L tiny_head = 0x1p-120f;
#else
    const std::vector<DI> v2 = {
        {kInf, 0, -kInf, 0}, {-kInf, 0, kInf, 0}, {-kInf, 0, -3, 0x1p-55}, {-kInf, 0, 0, 0}, {-kInf, 0, 5, 0}, {-kInf, 0, -om, 0},
        {2, -0x1p-54, kInf, 0}, {0, 0, kInf, 0}, {-7, 0, kInf, 0}, {om, 0, kInf, 0}, {0, 0, 0, 0}, {-1, 0, 0, 0}, {0, 0, 1, 0x1p-53},
        {1, 0, 1, 0}, {-3, 0x1p-52, 2, -0x1p-53}, {om, 0, om, 0}, {-om, 0, -om, 0}, {0x1p1023, 0, om, 0}, {-om, 0, om, 0},
        {om, -0x1p969, om, 0}, {0x1.8p1023, 0x1p969, 0x1.8p1023, 0x1p969}, {0x1p600, 0x1p546, 0x1p601, 0},
        {-0x1p601, 0, -0x1p600, -0x1p546}, {0x1p-600, 0, 0x1p-599, 0x1p-653}, {eta, 0, eta, 0}, {-eta, 0, eta, 0},
        {mn, 0, mn + eta, 0}, {-(mn + eta), 0, 4 * eta, 0}, {0x1p-1000, 0x1p-1060, 0x1p-999, 0}, {1 + 0x1p-52, 0x1p-106, 1 + 0x1p-51, 0},
        {-2, 0, -2, 0}, {0.5, 0, 3, 0}};
    const L tiny_head = 0x1p-1000;
#endif
    std::vector<UK> v;
    for (const DI& d : v2) {
        const I2 k = I2::from_limbs(&d.l0);
        kairn::upward::Scope scope;
        v.push_back(kairn::upward::from_interval<K>(unverified(k)));
    }
    // K-limb ones: full expansions, near-full tails (carries), a tail of subnormal limbs, near MAX.
    const Q oneK = full(L(1));
    const Q mK = tail(L(-1), {0.75, 0.5});
    const Q tK = tail(tiny_head, {0.75});
    const Q hK = tail(std::nextafter(om, L(0)), {0.5, 0.25, 0.25, 0.25, 0.25, 0.25, 0.25});
    auto neg_up = [](const Q& q) {
        Exact e = val(q);
        e.mul(-1.0);
        return up_k(e);
    };
    v.push_back(of_state(IS{oneK, neg_up(oneK)}));
    v.push_back(of_state(IS{oneK, oneK}));   // [-1 + tail, 1 - tail]
    v.push_back(of_state(IS{neg_up(mK), mK}));
    v.push_back(of_state(IS{tK, neg_up(tK)}));
    v.push_back(of_state(IS{hK, hK}));
    v.push_back(of_state(IS{qnum(kInf), hK}));
    v.push_back(of_state(IS{hK, neg_up(hK)}));   // a point near MAX: its square and sums overflow
    v.push_back(UK::whole());
    v.push_back(UK::empty());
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
    auto structure = [](const IS& s) {
        if (is_empty_state(s)) return std::string("empty");
        return std::string(s.n.a[0] == kInf ? "-inf" : "fin") + "," + (s.u.a[0] == kInf ? "+inf" : "fin");
    };
    auto compare2 = [&](const char* name, const std::string& operands, const IS& zs, const U2& w) {
        const IS ws = state_of<2>(w);
        if (structure(zs) == structure(ws)) ++same;
        else {
            ++differ;
            diffs.push_back(std::string(name) + " " + operands + ": K limbs " + structure(zs) + ", two limbs " + structure(ws));
        }
    };
    std::vector<Stat> members(N_OPS);
    for (std::size_t i = 0; i < v.size(); ++i) {
        const UK& x = v[i];
        const IS sx = state(x);
        const Res rx = res_of(sx);
        const std::string hx = hex(sx);
        if (!canonical(sx)) {
            std::printf("  SPECIAL OPERAND NOT CANONICAL %s\n", hx.c_str());
            ++bad;
        }
        check_members(x, sx, members.data(), e, "special");
        const U2 x2(unverified(x));
        for (Op op : {SQR, NEG}) {
            const UK z = apply(op, x, x, 0);
            const IS zs = state(z);
            record(kOpName[op], hx, judge(op, rx, rx, 0, res_of(zs), &zs, e));
            kairn::upward::Scope scope;
            compare2(kOpName[op], hx, zs, op == NEG ? -unverified(x2) : kairn::upward::sqr(unverified(x2)));
        }
        for (L t : ts) {
            for (Op op : {ADD_NUM, SUB_NUM, NUM_SUB, MUL_NUM}) {
                const UK z = apply(op, x, x, t);
                const IS zs = state(z);
                char tb[48];
                std::snprintf(tb, sizeof tb, " t=%a", double(t));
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
            const UK& y = v[j];
            const IS sy = state(y);
            const Res ry = res_of(sy);
            const U2 y2(unverified(y));
            for (Op op : {ADD, SUB, MUL}) {
                const UK z = apply(op, x, y, 0);
                const IS zs = state(z);
                record(kOpName[op], "x=" + hx + " y=" + hex(sy), judge(op, rx, ry, 0, res_of(zs), &zs, e));
                kairn::upward::Scope scope;
                compare2(kOpName[op], "x=" + hx + " y=" + hex(sy), zs,
                         op == ADD ? unverified(x2) + y2 : op == SUB ? unverified(x2) - y2 : unverified(x2) * y2);
            }
            for (L t : {L(0), L(1), big, kInf, kNaN}) {
                ++compositions;
                if (const char* what = check_compositions(x, y, t)) {
                    std::printf("  SPECIAL COMPOSITION x=%s y=%s t=%a: %s\n", hx.c_str(), hex(sy).c_str(), double(t), what);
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
    {
        std::vector<UK> ax, ay, az;
        for (const auto& a : v)
            for (const auto& b : v) {
                ax.push_back(a);
                ay.push_back(b);
            }
        for (Op op : {ARR_ADD, ARR_SUB, ARR_MUL}) {
            apply_arrays(op, ax, ay, az);
            for (std::size_t k = 0; k < az.size(); ++k) {
                const IS zs = state(az[k]);
                Verdict vz = judge(op, res_of(state(ax[k])), res_of(state(ay[k])), 0, res_of(zs), &zs, e);
                const UK r = apply(judged(op), ax[k], ay[k], 0);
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
    const long n = argc > 1 ? std::atol(argv[1]) : 200000;
    const std::uint64_t seed = argc > 2 ? std::strtoull(argv[2], nullptr, 0) : 20261210u;
    const int threads = argc > 3 ? std::atoi(argv[3]) : 8;
    std::printf("kairn-api-upward-k-check: kairn::upward::Interval<%s, %d>, n=%ld per class, seed=%llu, threads=%d, "
                "KAIRN_UPWARD_FORM %d (1 SSE2, 2 NEON, 3 numbers), KAIRN_UPWARD_FLATTEN_FROM %d, KAIRN_CHECKS %d\n",
                kFormat, K, n, static_cast<unsigned long long>(seed), threads, KAIRN_UPWARD_FORM, KAIRN_UPWARD_FLATTEN_FROM,
                KAIRN_CHECKS);
    auto mix = [](Rng& g, int kmin, int kmax) {
        return interval_k(g, g.range(0, 4), kmin, kmax, g.range(kRelMin, kRelMax), g.range(0, 4));
    };
    auto num = [](Rng& g, int kmin, int kmax) -> L {
        const int k = g.range(0, 9);
        if (k == 0) return L(0);
        if (k == 1) return std::ldexp(L(1), g.range(kmin, kmax));
        return number_k(g, kmin, kmax, 0).a[0];
    };
    constexpr int R = kFloat ? 30 : 60;
    constexpr int A = kFloat ? 60 : 500;
    constexpr int G = kFloat ? 15 : 30;
    constexpr int bench = kFloat ? 40 : 80;
    constexpr int tiny_lo = kFloat ? -149 : -1074, tiny_hi = kFloat ? -50 : -800, tiny_t = kFloat ? -70 : -600;
    constexpr int huge_lo = kFloat ? 100 : 900, huge_hi = kFloat ? 127 : 1023, huge_t = kFloat ? 70 : 600;
    constexpr int other = kFloat ? 30 : 200;
    constexpr int over_lo = kFloat ? 20 : 100, over_hi = kFloat ? 107 : 923, over_j = kFloat ? 30 : 60;
    constexpr int canc_lo = kFloat ? 15 : 30, canc_hi = kP * K - (kFloat ? 1 : 2);
    constexpr int apart = kFloat ? 120 : 300;
    constexpr int partial = kFloat ? 22 : 48;
    auto bench_like = [](Rng& g) {
        const Q c = number_k(g, -8, 8, 0);
        Exact cv;
        cv.add(c.a[0]);
        cv.add(c.a[1]);
        const double w = std::fabs(c.a[0]) * std::ldexp(0.5 + 0.5 * g.unit(), -bench);
        Exact lo = cv, hi = cv;
        lo.sub(w);
        hi.add(w);
        return make(lo, hi);
    };
    auto gap_pair = [](Rng& g, IS& x, IS& y, L& t, int dmin, int dmax) {
        const int k = g.range(-G, G), d = g.range(dmin, dmax);
        x = interval_k(g, g.range(0, 4), k, k, g.range(kRelMin, kRelMax), g.range(0, 4));
        y = interval_k(g, g.range(0, 4), k - d, k - d, g.range(kRelMin, kRelMax), g.range(0, 4));
        const bool swapped = (g.next() & 1) != 0;
        if (swapped) std::swap(x, y);
        t = std::ldexp(L(1) + L(g.unit()), swapped ? k : k - d) * L((g.next() & 1) ? 1 : -1);
    };
    auto sgn_of = [](const IS& x) {
        Exact e;
        add_q(e, x.u);
        add_q(e, x.n, true);
        return e.sign() >= 0 ? 1 : -1;
    };
    auto negated = [](const IS& x) { return IS{x.n, x.u}; };
    struct Cls {
        const char* name;
        std::function<void(Rng&, IS&, IS&, L&)> make;
        bool chained;
    };
    // The gaps of the classes "gap": below the precision, around it, just above it, two limbs, beyond
    // the K limbs (binary64), and all of them.
    constexpr int gap_a = kFloat ? 10 : 20, gap_b = kFloat ? 20 : 40, gap_c0 = kFloat ? 21 : 50, gap_c1 = kFloat ? 27 : 56;
    constexpr int gap_d = kFloat ? 30 : 60, gap_e = kFloat ? 50 : 100;
    constexpr int gap_f = kFloat ? 120 : (53 * K + 50 > 300 ? 53 * K + 50 : 300), gap_all = kFloat ? 130 : 1000;
    const std::vector<Cls> classes = {
        {kFloat ? "as the benchmark (two limbs, 2^-40, 2^+-8)" : "as the benchmark (two limbs, 2^-80, 2^+-8)",
         [&](Rng& g, IS& x, IS& y, L& t) {
             x = bench_like(g);
             y = bench_like(g);
             t = num(g, -8, 8);
         }, false},
        {kFloat ? "points, 2^+-30" : "points, 2^+-60", [&](Rng& g, IS& x, IS& y, L& t) {
             x = interval_k(g, 3, -R, R, 0, 0);
             y = interval_k(g, 3, -R, R, 0, 0);
             t = num(g, -R, R);
         }, false},
        {"narrow (relative 2^-10.. or 2^-20..2^-(pK - 12)), 2^+-R", [&](Rng& g, IS& x, IS& y, L& t) {
             x = interval_k(g, 0, -R, R, g.range(kRelMin, kRelMax), 0);
             y = interval_k(g, 0, -R, R, g.range(kRelMin, kRelMax), 0);
             t = num(g, -R, R);
         }, false},
        {"wide (unrelated bounds), 2^+-R", [&](Rng& g, IS& x, IS& y, L& t) {
             x = interval_k(g, 1, -R, R, 0, 0);
             y = interval_k(g, 1, -R, R, 0, 0);
             t = num(g, -R, R);
         }, false},
        {"around zero, 2^+-R", [&](Rng& g, IS& x, IS& y, L& t) {
             x = interval_k(g, 2, -R, R, 0, 0);
             y = g.range(0, 1) ? interval_k(g, 2, -R, R, 0, 0) : mix(g, -R, R);
             t = num(g, -R, R);
         }, false},
        {"zeros (a bound 0, [0, 0])", [&](Rng& g, IS& x, IS& y, L& t) {
             x = interval_k(g, g.range(4, 5), -R, R, 0, 0);
             y = g.range(0, 1) ? interval_k(g, g.range(4, 5), -R, R, 0, 0) : mix(g, -R, R);
             t = num(g, -R, R);
         }, false},
        {"any kind, 2^+-A", [&](Rng& g, IS& x, IS& y, L& t) {
             x = mix(g, -A, A);
             y = mix(g, -A, A);
             t = num(g, -A, A);
         }, false},
        {"tiny (later limbs underflow)", [&](Rng& g, IS& x, IS& y, L& t) {
             x = mix(g, tiny_lo, tiny_hi);
             y = g.range(0, 1) ? mix(g, tiny_lo, tiny_hi) : mix(g, -other, other);
             t = num(g, tiny_t, 0);
         }, false},
        {"huge (near overflow)", [&](Rng& g, IS& x, IS& y, L& t) {
             x = mix(g, huge_lo, huge_hi);
             y = g.range(0, 1) ? mix(g, huge_lo, huge_hi) : mix(g, -other, other);
             t = num(g, 0, huge_t);
         }, false},
        {"overflow (products and sums near MAX)", [&](Rng& g, IS& x, IS& y, L& t) {
             const int k = g.range(over_lo, over_hi);
             x = interval_k(g, g.range(0, 1) ? 0 : 3, k, k, g.range(kRelMin, kRelMax), g.range(0, 4));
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
             if (g.range(0, 3) == 0) {
                 Exact s = val(x.u);
                 s.mul(-1.0);
                 s.add(double(kMax) * ((g.next() & 1) ? 1 : -1));
                 y = make(s, s);
             }
             t = (g.next() & 1) ? yh : -yh;
         }, false},
        {"cancellation (y near -x, to pK bits)", [&](Rng& g, IS& x, IS& y, L& t) {
             x = mix(g, -8, 8);
             const Res r = res_of(x);
             const int j = g.range(canc_lo, canc_hi);
             Exact lo, hi;
             add_q(lo, r.hi.q, true);
             add_q(hi, r.lo.q, true);
             const double d = g.range(0, 3) == 0 ? 0.0 : (g.unit() - 0.5) * std::ldexp(std::fabs(x.u.a[0]) + std::fabs(x.n.a[0]), -j);
             lo.add(d);
             hi.add(d);
             hi.add(std::fabs(d) * g.unit());
             y = make(lo, hi);
             t = -x.u.a[0];
         }, false},
        {"limbs with gaps (a later limb far below), 2^+-R", [&](Rng& g, IS& x, IS& y, L& t) {
             x = interval_k(g, g.range(0, 3), -R, R, g.range(kRelMin, kRelMax), g.range(1, 4));
             y = interval_k(g, g.range(0, 3), -R, R, g.range(kRelMin, kRelMax), g.range(1, 4));
             t = num(g, -R, R);
         }, false},
        {"magnitudes apart", [&](Rng& g, IS& x, IS& y, L& t) {
             const int k = g.range(-G, G), d = g.range(0, apart);
             x = interval_k(g, g.range(0, 3), k, k, g.range(kRelMin, kRelMax), g.range(0, 4));
             y = interval_k(g, g.range(0, 3), k - d, k - d, g.range(kRelMin, kRelMax), g.range(0, 4));
             if (g.next() & 1) std::swap(x, y);
             t = std::ldexp(L(1) + L(g.unit()), k - d) * L((g.next() & 1) ? 1 : -1);
         }, false},
        {"results of earlier operations", [&](Rng& g, IS& x, IS& y, L& t) {
             x = mix(g, -kChain, kChain);
             y = mix(g, -kChain, kChain);
             t = num(g, -kChain, kChain);
         }, true},
        {"gap a", [&](Rng& g, IS& x, IS& y, L& t) { gap_pair(g, x, y, t, gap_a, gap_a); }, false},
        {"gap b", [&](Rng& g, IS& x, IS& y, L& t) { gap_pair(g, x, y, t, gap_b, gap_b); }, false},
        {"gap c (around the precision)", [&](Rng& g, IS& x, IS& y, L& t) { gap_pair(g, x, y, t, gap_c0, gap_c1); }, false},
        {"gap d", [&](Rng& g, IS& x, IS& y, L& t) { gap_pair(g, x, y, t, gap_d, gap_d); }, false},
        {"gap e", [&](Rng& g, IS& x, IS& y, L& t) { gap_pair(g, x, y, t, gap_e, gap_e); }, false},
        {"gap f (beyond the limbs)", [&](Rng& g, IS& x, IS& y, L& t) { gap_pair(g, x, y, t, gap_f, gap_f); }, false},
        {"gap any, x > 0 > y", [&](Rng& g, IS& x, IS& y, L& t) {
             gap_pair(g, x, y, t, 0, gap_all);
             if (sgn_of(x) < 0) x = negated(x);
             if (sgn_of(y) > 0) y = negated(y);
         }, false},
        {"partial cancellation (y near -x)", [&](Rng& g, IS& x, IS& y, L& t) {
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
    std::printf(failures ? "FAILED: %d\n" : "ok (%d failures)\n", failures.load());
    return failures ? 1 : 0;
}
