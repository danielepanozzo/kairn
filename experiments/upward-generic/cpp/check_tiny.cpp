// The kernels of upward_generic.hpp at K = 2..8 on the emulated formats of tiny.hpp, against an exact
// oracle: the four conclusions of the proofs' statements (proofs/gen/Upward4Statements.v, in the words
// of proofs/theories/IeeeUpwardVocabularyK.v), for canonical operands:
//   I1  the result is a canonical state (upward_k);
//   I2  it is empty exactly when an operand (an interval operand) is;
//   I3  every exact result on members is a member: the exact supremum of the range at most xval(ZU),
//       the exact infimum at least -xval(ZN), infinite bounds included;
//   I5' a result with finite heads (upward_bounded_k) has the exact range within [-Omega, Omega].
// The oracle is exact: a number of the format is an integer number of units eta = 2^emin, a sum of
// limbs a 64-bit integer, a product of two sums a 128-bit integer in units eta^2.
//
// Modes (K in 2..8, the format by its precision P and its maximal exponent EMAX, Flocq's):
//   check_tiny count K P EMAX                       the numbers of bounds and of canonical states
//   check_tiny exhaustive K P EMAX [options]        every canonical state (pairs for x op y, every
//                                                   number t of the format and its specials for x op t)
//   check_tiny random K P EMAX N [options]          N cases per kernel in operand classes (below)
//   check_tiny dump K P EMAX N [options]            N random cases per kernel, the inputs and the
//                                                   template's outputs, for crosscheck_python.py
// Options: --threads T, --seed S, --kernels a,b,..., --zeros plus (later limbs +0 only, in exhaustive),
//          --empties some (8 empty states instead of all).
// The random classes: limbs drawn among the admissible ones (uniformly, the farthest, zero); the
// tightest upper expansions of random exact values (peeled), thin and wide; the specials (empty,
// unbounded, zero, +-Omega heads); sums with deep cancellation; products near overflow (the heads'
// product just below Omega, later limbs the farthest, the four sign kinds, as gen/tests/
// test_upward4.py's edge cases); t among every number and the specials.
#include <algorithm>
#include <array>
#include <atomic>
#include <cinttypes>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <mutex>
#include <random>
#include <string>
#include <thread>
#include <vector>

#include "upward_generic_tiny.hpp"
#include "upward_generic.hpp"

// -DUG_PRINTED: the kernels judged (and dumped) are those of the template printed from the
// description (include/kairn/gen/upward_generic.hpp since step G5, before it
// ../printed/upward_generic_printed.hpp; GENERATOR.md), each result also compared bit for bit with
// the prototype's (a NaN equal to every NaN); a difference fails the run. Needs -frounding-math with
// GCC (kairn/upward.hpp, which the printed kernels follow, refuses a build without it).
#ifdef UG_PRINTED
#include "kairn/upward.hpp"
#include "kairn/gen/upward_generic.hpp"
namespace ugp = ::kairn::gen::upward_generic;
static std::atomic<long> proto_cases{0}, proto_diffs{0};
#endif

using O = ug::NumbersOps<tiny::Arith>;
using V = O::V;
using i128 = __int128;

enum Kern { ADD, SUB, NEG, ADD_NUM, MUL, MUL_NUM, SQR, MUL_SPECIAL, NKERN };
static const char* KNAME[NKERN] = {"add", "sub", "neg", "add_num", "mul", "mul_num", "sqr", "mul_special"};
static const char* CONCL[4] = {"I1", "I2", "I3", "I5'"};
static bool is_binary(int k) { return k == ADD || k == SUB || k == MUL || k == MUL_SPECIAL; }
static bool is_num(int k) { return k == ADD_NUM || k == MUL_NUM; }
static bool is_product(int k) { return k == MUL || k == MUL_NUM || k == SQR || k == MUL_SPECIAL; }

template <int K>
using Limbs = std::array<double, K>;
template <int K>
struct St {
    Limbs<K> u, n;
};

// --------------------------------------------------------------------------------------------
// Exact values

// An extended exact value: k = 0 finite (v in units eta^s), +1 +inf, -1 -inf, 2 NaN.
struct X {
    int k;
    i128 v;
};
static i128 scale_to(i128 v, int s) { return s == 2 ? v * (static_cast<i128>(1) << (-tiny::F.emin)) : v; }

template <int K>
static i128 val(const Limbs<K>& b) {
    i128 s = 0;
    for (double d : b) s += tiny::units(d);
    return s;
}
template <int K>
static X xval(const Limbs<K>& b) {
    if (b[0] != b[0]) return {2, 0};
    if (b[0] == tiny::INF) return {1, 0};
    if (b[0] == -tiny::INF) return {-1, 0};
    return {0, val<K>(b)};
}
static X neg(X a) { return a.k == 2 ? a : X{a.k == 0 ? 0 : -a.k, -a.v}; }
static X addx(X a, X b) {   // never +inf + -inf here
    if (a.k == 2 || b.k == 2) return {2, 0};
    if (a.k != 0) return a;
    if (b.k != 0) return b;
    return {0, a.v + b.v};
}
static int sgn(X a) { return a.k != 0 ? a.k : (a.v > 0) - (a.v < 0); }
static X mulx(X a, X b) {   // 0 times an infinity is 0 (the corners of a range of reals)
    if (a.k == 2 || b.k == 2) return {2, 0};
    if (a.k == 0 && b.k == 0) return {0, a.v * b.v};
    const int s = sgn(a) * sgn(b);
    return s == 0 ? X{0, 0} : X{s, 0};
}
static bool lt(X a, X b) {   // a < b, both not NaN
    if (a.k != b.k) return a.k < b.k;   // -inf < finite < +inf
    return a.k == 0 && a.v < b.v;
}

// --------------------------------------------------------------------------------------------
// Canonical states (IeeeUpwardVocabularyK.v)

static bool upper_pair(double h, double l) {
    if (!std::isfinite(h) || !std::isfinite(l)) return false;
    if (tiny::ru<false>(h + l, 0) != h) return false;   // ru_real(h + l) = h: no overflow
    if (std::fabs(h) == tiny::F.omega && l != 0) return false;
    return true;
}
template <int K>
static bool bound_ok(const Limbs<K>& b) {
    if (b[0] == tiny::INF) {
        for (int i = 1; i < K; ++i)
            if (b[i] != 0) return false;
        return true;
    }
    for (int i = 0; i < K; ++i)
        if (!std::isfinite(b[i])) return false;
    for (int i = 0; i + 1 < K; ++i)
        if (!upper_pair(b[i], b[i + 1])) return false;
    if (std::fabs(b[0]) == tiny::F.omega)
        for (int i = 1; i < K; ++i)
            if (b[i] != 0) return false;
    return true;
}
template <int K>
static bool empty_state(const St<K>& s) {
    if (s.u[0] == s.u[0] || s.n[0] == s.n[0]) return false;
    for (int i = 1; i < K; ++i)
        if (!(s.u[i] != s.u[i] || s.u[i] == 0) || !(s.n[i] != s.n[i] || s.n[i] == 0)) return false;
    return true;
}
template <int K>
static bool order_ok(const Limbs<K>& u, const Limbs<K>& n) {
    if (u[0] == tiny::INF || n[0] == tiny::INF) return true;
    return val<K>(u) + val<K>(n) >= 0;
}
template <int K>
static bool canonical(const St<K>& s) {
    if (empty_state<K>(s)) return true;
    return bound_ok<K>(s.u) && bound_ok<K>(s.n) && order_ok<K>(s.u, s.n);
}

// --------------------------------------------------------------------------------------------
// The kernels

template <int K>
static St<K> run(int k, const St<K>& x, const St<K>& y, double t) {
    using KK = ug::Kernels<O, K>;
    std::array<V, K> xv, yv, z;
    for (int i = 0; i < K; ++i) {
        xv[i] = {x.u[i], x.n[i]};
        yv[i] = {y.u[i], y.n[i]};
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
    St<K> r;
    for (int i = 0; i < K; ++i) {
        r.u[i] = z[i].u;
        r.n[i] = z[i].n;
    }
#ifdef UG_PRINTED
    using PO = ugp::NumbersOps<tiny::Arith>;
    using PK = ugp::Kernels<PO, K>;
    std::array<PO::V, K> xp, yp, zp;
    for (int i = 0; i < K; ++i) {
        xp[i] = {x.u[i], x.n[i]};
        yp[i] = {y.u[i], y.n[i]};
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
    auto same = [](double a, double b) { return (a != a && b != b) || std::memcmp(&a, &b, sizeof a) == 0; };
    bool differ = false;
    for (int i = 0; i < K; ++i) {
        differ = differ || !same(r.u[i], zp[i].u) || !same(r.n[i], zp[i].n);
        r.u[i] = zp[i].u;
        r.n[i] = zp[i].n;
    }
    ++proto_cases;
    if (differ && proto_diffs++ < 5) {
        std::fprintf(stderr, "printed differs from the prototype: %s K=%d\n", KNAME[k], K);
        for (int i = 0; i < K; ++i)
            std::fprintf(stderr, "  x %a %a  y %a %a  printed %a %a\n", x.u[i], x.n[i], y.u[i], y.n[i], r.u[i], r.n[i]);
        std::fprintf(stderr, "  t %a\n", t);
    }
#endif
    return r;
}

// The line that ends a run of the printed template: its comparison with the prototype.
static int printed_summary(int status) {
#ifdef UG_PRINTED
    std::fprintf(stderr, "printed template: %ld cases, %ld differ from the prototype\n", proto_cases.load(), proto_diffs.load());
    if (proto_diffs.load()) return 1;
#endif
    return status;
}

// The exact range of kernel k on nonempty operands: [lo, hi] in units eta^s.
template <int K>
static void range(int k, const St<K>& x, const St<K>& y, double t, X& lo, X& hi, int& s) {
    const X a = neg(xval<K>(x.n)), b = xval<K>(x.u);
    const X c = neg(xval<K>(y.n)), d = xval<K>(y.u);
    const bool tfin = std::isfinite(t);
    const X tx{0, tfin ? static_cast<i128>(tiny::units(t)) : 0};
    s = is_product(k) ? 2 : 1;
    switch (k) {
    case ADD: lo = addx(a, c); hi = addx(b, d); return;
    case SUB: lo = addx(a, neg(d)); hi = addx(b, neg(c)); return;
    case NEG: lo = neg(b); hi = neg(a); return;
    case ADD_NUM:
        if (!tfin) {
            lo = {-1, 0};
            hi = {1, 0};
        } else {
            lo = addx(a, tx);
            hi = addx(b, tx);
        }
        return;
    case MUL:
    case MUL_SPECIAL: {
        X cs[4] = {mulx(a, c), mulx(a, d), mulx(b, c), mulx(b, d)};
        lo = hi = cs[0];
        for (const X& v : cs) {
            if (lt(v, lo)) lo = v;
            if (lt(hi, v)) hi = v;
        }
        return;
    }
    case MUL_NUM:
        if (!tfin) {
            if (a.k == 0 && b.k == 0 && a.v == 0 && b.v == 0) {
                lo = hi = {0, 0};   // {0} times every real
            } else {
                lo = {-1, 0};
                hi = {1, 0};
            }
        } else {
            X p1 = mulx(a, tx), p2 = mulx(b, tx);
            lo = lt(p2, p1) ? p2 : p1;
            hi = lt(p1, p2) ? p2 : p1;
        }
        return;
    case SQR: {
        X p1 = mulx(a, a), p2 = mulx(b, b);
        hi = lt(p1, p2) ? p2 : p1;
        if (sgn(a) <= 0 && sgn(b) >= 0)
            lo = {0, 0};
        else
            lo = lt(p2, p1) ? p2 : p1;
        return;
    }
    }
}

// The four conclusions: a bit per failed one (1 I1, 2 I2, 4 I3, 8 I5').
template <int K>
static int judge(int k, const St<K>& x, const St<K>& y, double t, const St<K>& z) {
    int bad = 0;
    if (!canonical<K>(z)) bad |= 1;
    const bool xe = empty_state<K>(x), ye = is_binary(k) && empty_state<K>(y);
    const bool ze = empty_state<K>(z);
    if (ze != (xe || ye)) bad |= 2;
    if (xe || ye) return bad;   // no member: I3 and I5' hold
    X lo, hi;
    int s;
    range<K>(k, x, y, t, lo, hi, s);
    // I3: xval(ZU) >= hi and -xval(ZN) <= lo.
    auto at_least = [&](const Limbs<K>& zb, X need) {   // xval(zb) >= need
        if (zb[0] != zb[0]) return false;
        if (zb[0] == tiny::INF) return true;
        if (zb[0] == -tiny::INF) return need.k == -1;
        if (need.k == 1) return false;
        if (need.k == -1) return true;
        return scale_to(val<K>(zb), s) >= need.v;
    };
    if (!at_least(z.u, hi) || !at_least(z.n, neg(lo))) bad |= 4;
    // I5': bounded (both heads finite) -> the range within Omega.
    if (std::isfinite(z.u[0]) && std::isfinite(z.n[0])) {
        const i128 om = scale_to(tiny::units(tiny::F.omega), s);
        if (lo.k != 0 || hi.k != 0 || hi.v > om || lo.v < -om) bad |= 8;
    }
    return bad;
}

// --------------------------------------------------------------------------------------------
// The numbers of the format, the bounds and the states

struct Vals {
    std::vector<double> v;                // every finite number, ascending, -0 before +0
    std::vector<std::vector<int>> next;   // the admissible later limbs of each (ascending)
    int izero = 0, imzero = 0;
    int idx(double x) const {
        if (x == 0) return std::signbit(x) ? imzero : izero;
        return static_cast<int>(std::lower_bound(v.begin(), v.end(), x) - v.begin());
    }
};
static Vals make_vals() {
    Vals vs;
    vs.v = tiny::finite_values();
    vs.next.resize(vs.v.size());
    for (std::size_t i = 0; i < vs.v.size(); ++i) {
        if (vs.v[i] == 0) (std::signbit(vs.v[i]) ? vs.imzero : vs.izero) = static_cast<int>(i);
        for (std::size_t j = 0; j < vs.v.size(); ++j)
            if (upper_pair(vs.v[i], vs.v[j])) vs.next[i].push_back(static_cast<int>(j));
    }
    return vs;
}

template <int K>
static void bounds_rec(const Vals& vs, Limbs<K>& b, int i, bool all_zeros, std::vector<Limbs<K>>& out) {
    if (i == K) {
        out.push_back(b);
        return;
    }
    for (int j : vs.next[vs.idx(b[i - 1])]) {
        const double l = vs.v[j];
        if (l == 0 && std::signbit(l) && !all_zeros) continue;
        b[i] = l;
        bounds_rec<K>(vs, b, i + 1, all_zeros, out);
    }
}
template <int K>
static std::vector<Limbs<K>> all_bounds(const Vals& vs, bool all_zeros) {
    std::vector<Limbs<K>> out;
    Limbs<K> b{};
    for (double h : vs.v) {
        b[0] = h;
        bounds_rec<K>(vs, b, 1, all_zeros, out);
    }
    // +inf followed by zeros
    const int nz = all_zeros ? (1 << (K - 1)) : 1;
    for (int m = 0; m < nz; ++m) {
        b[0] = tiny::INF;
        for (int i = 1; i < K; ++i) b[i] = (m >> (i - 1)) & 1 ? -0.0 : 0.0;
        out.push_back(b);
    }
    return out;
}

// A key that grows with a state's size: nonzero limbs, then their magnitudes' exponents.
template <int K>
static long simple_key(const St<K>& s) {
    long nz = 0, ex = 0;
    for (const auto* b : {&s.u, &s.n})
        for (double d : *b) {
            if (d != d || std::isinf(d)) {
                nz += 1;
                ex += 64;
            } else if (d != 0) {
                nz += 1;
                ex += std::abs(std::ilogb(d));
            } else if (std::signbit(d)) {
                ex += 1;
            }
        }
    return nz * 100000 + ex;
}

template <int K>
static std::vector<St<K>> empty_states(bool all) {
    std::vector<St<K>> out;
    const double nan = std::numeric_limits<double>::quiet_NaN();
    const double choice[3] = {nan, 0.0, -0.0};
    const int lanes = 2 * (K - 1);
    long total = 1;
    for (int i = 0; i < lanes; ++i) total *= 3;
    for (long m = 0; m < total; ++m) {
        St<K> s;
        s.u[0] = s.n[0] = nan;
        long r = m;
        for (int i = 1; i < K; ++i) {
            s.u[i] = choice[r % 3];
            r /= 3;
        }
        for (int i = 1; i < K; ++i) {
            s.n[i] = choice[r % 3];
            r /= 3;
        }
        if (all || m < 4 || m == total - 1 || m % (total / 4 + 1) == 0) out.push_back(s);
    }
    return out;
}

template <int K>
static std::vector<St<K>> all_states(const Vals& vs, bool all_zeros, bool all_empties) {
    auto bs = all_bounds<K>(vs, all_zeros);
    std::vector<St<K>> out;
    for (const auto& u : bs)
        for (const auto& n : bs)
            if (order_ok<K>(u, n)) out.push_back({u, n});
    for (const auto& e : empty_states<K>(all_empties)) out.push_back(e);
    std::stable_sort(out.begin(), out.end(), [](const St<K>& a, const St<K>& b) { return simple_key<K>(a) < simple_key<K>(b); });
    return out;
}

// --------------------------------------------------------------------------------------------
// Random operands

template <int K>
struct Gen {
    const Vals& vs;
    std::mt19937_64 rng;
    Gen(const Vals& v, std::uint64_t seed) : vs(v), rng(seed) {}
    double uni() { return std::uniform_real_distribution<double>(0, 1)(rng); }
    int pick(int n) { return static_cast<int>(rng() % static_cast<std::uint64_t>(n)); }

    double later(double prev, double far, double zero) {
        const auto& nx = vs.next[vs.idx(prev)];
        const double r = uni();
        if (r < zero) return (rng() & 1) ? -0.0 : 0.0;
        if (r < zero + far) return vs.v[nx.front()];
        if (r < zero + far + 0.15) {   // small: among the last few nonzero
            const int lo = std::max(0, static_cast<int>(nx.size()) - 4);
            return vs.v[nx[lo + pick(static_cast<int>(nx.size()) - lo)]];
        }
        return vs.v[nx[pick(static_cast<int>(nx.size()))]];
    }
    Limbs<K> limbwise(double head, double far = 0.25, double zero = 0.1) {
        Limbs<K> b;
        b[0] = head;
        for (int i = 1; i < K; ++i) b[i] = later(b[i - 1], far, zero);
        return b;
    }
    double any_head() {
        const double r = uni();
        if (r < 0.04) return tiny::F.omega;
        if (r < 0.08) return -tiny::F.omega;
        if (r < 0.12) return (rng() & 1) ? -0.0 : 0.0;
        return vs.v[pick(static_cast<int>(vs.v.size()))];
    }
    Limbs<K> inf_bound() {
        Limbs<K> b;
        b[0] = tiny::INF;
        for (int i = 1; i < K; ++i) b[i] = (rng() & 1) ? -0.0 : 0.0;
        return b;
    }
    // The tightest upper expansion of the exact value r (units): z_i = RU(remainder).
    Limbs<K> peel(i128 r) {
        Limbs<K> b;
        const i128 om = tiny::units(tiny::F.omega);
        if (r > om) return inf_bound();
        if (r <= -om) {
            b.fill(0.0);
            b[0] = -tiny::F.omega;
            return b;
        }
        for (int i = 0; i < K; ++i) {
            const double z = tiny::ru<true>(static_cast<double>(r) * tiny::F.eta, 0);
            b[i] = z;
            r -= tiny::units(z);
            if (i == 0 && std::fabs(z) == tiny::F.omega) {
                for (int j = 1; j < K; ++j) b[j] = 0.0;
                break;
            }
        }
        return b;
    }
    i128 rand_value() {   // a random exact value, magnitudes log-uniform from eta to 2 Omega
        const int span = tiny::F.emax - tiny::F.emin + 1;
        const int e = pick(span + 1);   // bits above eta
        i128 m = e == 0 ? 0 : (static_cast<i128>(1) << (e - 1)) + (static_cast<i128>(rng()) & ((static_cast<i128>(1) << (e - 1)) - 1));
        return (rng() & 1) ? -m : m;
    }
    i128 rand_width(i128 base) {
        const double r = uni();
        if (r < 0.25) return 0;
        if (r < 0.5) return static_cast<i128>(rng() % 8);
        if (r < 0.75) {
            i128 m = base < 0 ? -base : base;
            return m == 0 ? 1 : static_cast<i128>(rng() % static_cast<std::uint64_t>(std::min<i128>(m, (i128)1 << 60) + 1));
        }
        i128 w = rand_value();
        return w < 0 ? -w : w;
    }
    St<K> special() {
        const double nan = std::numeric_limits<double>::quiet_NaN();
        St<K> s;
        switch (pick(6)) {
        case 0:   // empty
            s.u[0] = s.n[0] = nan;
            for (int i = 1; i < K; ++i) {
                const double c[3] = {nan, 0.0, -0.0};
                s.u[i] = c[pick(3)];
                s.n[i] = c[pick(3)];
            }
            return s;
        case 1: return {inf_bound(), inf_bound()};   // the whole line
        case 2: {   // [0, 0], signed zeros
            for (int i = 0; i < K; ++i) {
                s.u[i] = (rng() & 1) ? -0.0 : 0.0;
                s.n[i] = (rng() & 1) ? -0.0 : 0.0;
            }
            return s;
        }
        case 3: {   // a half-line
            St<K> h = from_values();
            if (rng() & 1)
                h.u = inf_bound();
            else
                h.n = inf_bound();
            return h;
        }
        default: {   // +-Omega heads
            Limbs<K> a{}, b{};
            a[0] = (rng() & 1) ? tiny::F.omega : -tiny::F.omega;
            b = limbwise(any_head());
            St<K> h = (rng() & 1) ? St<K>{a, b} : St<K>{b, a};
            if (!order_ok<K>(h.u, h.n)) std::swap(h.u, h.n);
            if (!order_ok<K>(h.u, h.n)) h.n = inf_bound();
            return h;
        }
        }
    }
    St<K> from_values() {   // [a, b] peeled
        const i128 b = rand_value();
        const i128 a = b - rand_width(b);
        return {peel(b), peel(-a)};
    }
    St<K> from_limbs() {
        for (int tries = 0; tries < 8; ++tries) {
            St<K> s{limbwise(any_head()), limbwise(any_head())};
            if (order_ok<K>(s.u, s.n)) return s;
            std::swap(s.u, s.n);
            if (order_ok<K>(s.u, s.n)) return s;
        }
        return {limbwise(any_head()), inf_bound()};
    }
    St<K> state() {
        const double r = uni();
        if (r < 0.08) return special();
        if (r < 0.5) return from_values();
        return from_limbs();
    }
    // The greatest number of the format at most x > 0 (units), or 0.
    double floor_number(i128 x) {
        double best = 0;
        for (double d : vs.v)
            if (d > 0 && tiny::units(d) <= x) best = d;
        return best;
    }
    // The other bound of an operand whose bound is B: sign 0 an interval that contains zero, +1 one
    // at least 0 (the negated lower bound at most 0), -1 one at most 0 (gen/tests/test_upward4.py).
    Limbs<K> other(const Limbs<K>& B, int sign) {
        for (int tries = 0; tries < 200; ++tries) {
            Limbs<K> o = (rng() & 1) ? limbwise(any_head()) : peel(rand_value());
            if (!std::isfinite(o[0])) continue;
            const i128 vo = val<K>(o);
            if ((sign == 0 && vo >= 0) || (sign != 0 && vo <= 0 && -vo <= val<K>(B))) return o;
        }
        Limbs<K> z{};
        return z;   // +0: [0, B] or [-B, 0]
    }
    // Products near overflow: P, Q with heads p0 q0 just below Omega, later limbs mostly the
    // farthest; the four sign kinds (test_upward4.py edge_operands, edge_cases).
    void edge(bool square, St<K>& x, St<K>& y) {
        const i128 top = tiny::units(tiny::pred(tiny::F.omega));
        const i128 top2 = top * (static_cast<i128>(1) << (-tiny::F.emin));   // pred(Omega) in units eta^2
        double p0 = 0, q0 = 0;
        for (int tries = 0; tries < 100 && (p0 == 0 || q0 == 0); ++tries) {
            if (square) {
                // the greatest number p0 with p0^2 <= pred(Omega)
                p0 = 0;
                for (double d : vs.v)
                    if (d > 0 && static_cast<i128>(tiny::units(d)) * tiny::units(d) <= top2) p0 = d;
                q0 = p0;
            } else {
                std::vector<double> pos;
                for (double d : vs.v)
                    if (d > 0) pos.push_back(d);
                p0 = pos[pick(static_cast<int>(pos.size()))];
                // q0 = the greatest number with p0 q0 <= top (units: p0 q0 / eta <= top)
                q0 = floor_number(top2 / tiny::units(p0));
            }
            for (int s = pick(3); s > 0 && q0 > 0; --s) {
                q0 = tiny::pred(q0);
                if (square) p0 = q0;
            }
            if (!(q0 > 0)) p0 = q0 = 0;
        }
        if (p0 == 0) p0 = q0 = tiny::F.eta;
        Limbs<K> P = limbwise(p0, 0.7, 0.05), Q = square ? P : limbwise(q0, 0.7, 0.05);
        const int kind = pick(4);
        if (square) {
            static constexpr int SIGNS[4] = {1, -1, 0, 0};
            const int sign = SIGNS[kind];
            Limbs<K> Ob = other(P, sign);
            x = sign >= 0 ? St<K>{P, Ob} : St<K>{Ob, P};
            y = x;
            return;
        }
        static constexpr int SX[4] = {1, -1, 1, 0}, SY[4] = {1, -1, -1, 0};
        const int sx = SX[kind], sy = SY[kind];
        St<K> X_{P, other(P, sx)}, Y_{Q, other(Q, sy)};
        if (kind == 2) std::swap(Y_.u, Y_.n);
        if (kind == 1) {
            std::swap(X_.u, X_.n);
            std::swap(Y_.u, Y_.n);
        }
        x = X_;
        y = Y_;
    }
    // Deep cancellation: y close to -x (sum) or to x (difference), from the exact values.
    St<K> cancel(const St<K>& x, bool same) {
        if (!std::isfinite(x.u[0]) || !std::isfinite(x.n[0])) return state();
        const i128 b = val<K>(x.u), a = -val<K>(x.n);
        i128 d1 = static_cast<i128>(rng() % 5) - 2, d2 = static_cast<i128>(rng() % 5) - 2;
        if (rng() & 1) d1 = d2 = 0;
        i128 lo, hi;
        if (same) {
            lo = a + d1;
            hi = b + d2;
        } else {
            lo = -b + d1;
            hi = -a + d2;
        }
        if (hi < lo) std::swap(lo, hi);
        return {peel(hi), peel(-lo)};
    }
    double number() {
        const double r = uni();
        if (r < 0.03) return std::numeric_limits<double>::quiet_NaN();
        if (r < 0.06) return (rng() & 1) ? tiny::INF : -tiny::INF;
        if (r < 0.1) return (rng() & 1) ? -0.0 : 0.0;
        if (r < 0.14) return (rng() & 1) ? tiny::F.omega : -tiny::F.omega;
        return vs.v[pick(static_cast<int>(vs.v.size()))];
    }
    // One case of kernel k.
    void operands(int k, St<K>& x, St<K>& y, double& t) {
        t = 0;
        x = state();
        y = state();
        const double r = uni();
        if ((k == ADD || k == SUB) && r < 0.3) y = cancel(x, k == SUB);
        if ((k == MUL || k == SQR) && r < 0.3) edge(k == SQR, x, y);
        if (is_num(k)) {
            t = number();
            if (k == ADD_NUM && r < 0.25 && std::isfinite(x.u[0])) {
                const double h = x.u[0];   // t near -b: the heads cancel
                const int j = pick(static_cast<int>(vs.v.size()));
                t = (rng() & 1) ? -h : vs.v[j];
            }
        }
    }
};

// --------------------------------------------------------------------------------------------
// Statistics and reports

template <int K>
static std::string case_text(int k, const St<K>& x, const St<K>& y, double t, const St<K>& z) {
    auto lim = [](const Limbs<K>& b) {
        std::string s = "(";
        for (int i = 0; i < K; ++i) s += (i ? ", " : "") + tiny::text(b[i]);
        return s + ")";
    };
    std::string s = "x = U " + lim(x.u) + " N " + lim(x.n);
    if (is_binary(k)) s += "; y = U " + lim(y.u) + " N " + lim(y.n);
    if (is_num(k)) s += "; t = " + tiny::text(t);
    s += " -> z = U " + lim(z.u) + " N " + lim(z.n);
    return s;
}

struct Stats {
    long cases = 0, fails = 0;
    long by[4] = {0, 0, 0, 0};
    long best_key = -1;
    std::string best;
    void merge(const Stats& o) {
        cases += o.cases;
        fails += o.fails;
        for (int i = 0; i < 4; ++i) by[i] += o.by[i];
        if (o.best_key >= 0 && (best_key < 0 || o.best_key < best_key)) {
            best_key = o.best_key;
            best = o.best;
        }
    }
};

template <int K>
static void one(int k, const St<K>& x, const St<K>& y, double t, Stats& st) {
    const St<K> z = run<K>(k, x, y, t);
    const int bad = judge<K>(k, x, y, t, z);
    ++st.cases;
    if (!bad) return;
    ++st.fails;
    for (int i = 0; i < 4; ++i)
        if (bad & (1 << i)) ++st.by[i];
    const long key = simple_key<K>(x) + (is_binary(k) ? simple_key<K>(y) : 0) + (is_num(k) ? 1 : 0);
    if (st.best_key < 0 || key < st.best_key) {
        st.best_key = key;
        std::string w;
        for (int i = 0; i < 4; ++i)
            if (bad & (1 << i)) w += std::string(w.empty() ? "" : ",") + CONCL[i];
        st.best = "[" + w + "] " + case_text<K>(k, x, y, t, z);
    }
}

struct Opts {
    int threads = 1;
    std::uint64_t seed = 1;
    std::vector<int> kernels;
    bool all_zeros = true, all_empties = true;
};

static void report(int K, int k, const Stats& st) {
    std::printf("K=%d %s %-11s %12ld cases: %ld failed (I1 %ld, I2 %ld, I3 %ld, I5' %ld)\n", K, tiny::F.name().c_str(), KNAME[k],
                st.cases, st.fails, st.by[0], st.by[1], st.by[2], st.by[3]);
    if (st.fails) std::printf("    smallest: %s\n", st.best.c_str());
    std::fflush(stdout);
}

template <int K>
static int exhaustive(int p, int emax, const Opts& o) {
    tiny::set_format(p, emax);
    const Vals vs = make_vals();
    const auto states = all_states<K>(vs, o.all_zeros, o.all_empties);
    std::vector<double> nums = vs.v;
    nums.push_back(tiny::INF);
    nums.push_back(-tiny::INF);
    nums.push_back(std::numeric_limits<double>::quiet_NaN());
    std::printf("K=%d %s exhaustive: %zu states (zeros %s, empties %s), %zu numbers t\n", K, tiny::F.name().c_str(), states.size(),
                o.all_zeros ? "all signs" : "+0 later limbs", o.all_empties ? "all" : "some", nums.size());
    long total = 0, failed = 0;
    for (int k : o.kernels) {
        const long outer = static_cast<long>(states.size());
        std::atomic<long> next{0};
        std::vector<Stats> per(o.threads);
        std::vector<std::thread> th;
        for (int w = 0; w < o.threads; ++w)
            th.emplace_back([&, w] {
                tiny::set_format(p, emax);
                for (;;) {
                    const long i = next.fetch_add(1);
                    if (i >= outer) break;
                    const St<K>& x = states[i];
                    if (is_binary(k))
                        for (const auto& y : states) one<K>(k, x, y, 0, per[w]);
                    else if (is_num(k))
                        for (double t : nums) one<K>(k, x, x, t, per[w]);
                    else
                        one<K>(k, x, x, 0, per[w]);
                }
            });
        for (auto& t : th) t.join();
        Stats st;
        for (auto& s : per) st.merge(s);
        report(K, k, st);
        total += st.cases;
        failed += st.fails;
    }
    std::printf("K=%d %s exhaustive done: %ld cases, %ld failed\n", K, tiny::F.name().c_str(), total, failed);
    return failed ? 1 : 0;
}

template <int K>
static int random_mode(int p, int emax, long n, const Opts& o) {
    tiny::set_format(p, emax);
    const Vals vs = make_vals();
    long total = 0, failed = 0;
    for (int k : o.kernels) {
        std::vector<Stats> per(o.threads);
        std::vector<std::thread> th;
        for (int w = 0; w < o.threads; ++w)
            th.emplace_back([&, w] {
                tiny::set_format(p, emax);
                Gen<K> g(vs, o.seed * 1000003u + static_cast<std::uint64_t>(k) * 7919u + static_cast<std::uint64_t>(w) * 104729u + K);
                const long mine = n / o.threads + (w < n % o.threads ? 1 : 0);
                for (long i = 0; i < mine; ++i) {
                    St<K> x, y;
                    double t;
                    g.operands(k, x, y, t);
                    if (!canonical<K>(x) || !canonical<K>(y)) {
                        std::fprintf(stderr, "generator: not canonical: %s\n", case_text<K>(k, x, y, t, x).c_str());
                        std::abort();
                    }
                    one<K>(k, x, y, t, per[w]);
                }
            });
        for (auto& t : th) t.join();
        Stats st;
        for (auto& s : per) st.merge(s);
        report(K, k, st);
        total += st.cases;
        failed += st.fails;
    }
    std::printf("K=%d %s random done: %ld cases, %ld failed\n", K, tiny::F.name().c_str(), total, failed);
    return failed ? 1 : 0;
}

template <int K>
static int dump(int p, int emax, long n, const Opts& o) {
    tiny::set_format(p, emax);
    const Vals vs = make_vals();
    Gen<K> g(vs, o.seed);
    std::printf("format %s %d\n", tiny::F.name().c_str(), K);
    for (int k : o.kernels)
        for (long i = 0; i < n; ++i) {
            St<K> x, y;
            double t;
            g.operands(k, x, y, t);
            const St<K> z = run<K>(k, x, y, t);
            std::printf("%s", KNAME[k]);
            for (int j = 0; j < K; ++j) std::printf(" %s %s", tiny::text(x.u[j]).c_str(), tiny::text(x.n[j]).c_str());
            if (is_binary(k))
                for (int j = 0; j < K; ++j) std::printf(" %s %s", tiny::text(y.u[j]).c_str(), tiny::text(y.n[j]).c_str());
            if (is_num(k)) std::printf(" %s", tiny::text(t).c_str());
            std::printf(" ->");
            for (int j = 0; j < K; ++j) std::printf(" %s %s", tiny::text(z.u[j]).c_str(), tiny::text(z.n[j]).c_str());
            std::printf("\n");
        }
    return 0;
}

template <int K>
static int count(int p, int emax) {
    tiny::set_format(p, emax);
    const Vals vs = make_vals();
    for (int zeros = 1; zeros >= 0; --zeros) {
        auto bs = all_bounds<K>(vs, zeros);
        long st = 0;
        for (const auto& u : bs)
            for (const auto& n : bs)
                if (order_ok<K>(u, n)) ++st;
        std::printf("K=%d %s: %zu finite numbers, %zu bounds, %ld nonempty states (zeros %s), %zu empty states\n", K,
                    tiny::F.name().c_str(), vs.v.size(), bs.size(), st, zeros ? "all signs" : "+0 later limbs",
                    empty_states<K>(true).size());
    }
    return 0;
}

template <int K>
static int dispatch(const std::string& mode, int p, int emax, long n, const Opts& o) {
    if (mode == "count") return count<K>(p, emax);
    if (mode == "exhaustive") return exhaustive<K>(p, emax, o);
    if (mode == "random") return random_mode<K>(p, emax, n, o);
    if (mode == "dump") return dump<K>(p, emax, n, o);
    std::fprintf(stderr, "unknown mode %s\n", mode.c_str());
    return 2;
}

int main(int argc, char** argv) {
    if (argc < 5) {
        std::fprintf(stderr, "usage: check_tiny count|exhaustive|random|dump K P EMAX [N] [options]\n");
        return 2;
    }
    const std::string mode = argv[1];
    const int K = std::atoi(argv[2]), p = std::atoi(argv[3]), emax = std::atoi(argv[4]);
    int a = 5;
    long n = 0;
    if (mode == "random" || mode == "dump") n = std::atol(argv[a++]);
    Opts o;
    for (; a < argc; ++a) {
        const std::string w = argv[a];
        if (w == "--threads") o.threads = std::atoi(argv[++a]);
        else if (w == "--seed") o.seed = std::strtoull(argv[++a], nullptr, 10);
        else if (w == "--zeros") o.all_zeros = std::string(argv[++a]) != "plus";
        else if (w == "--empties") o.all_empties = std::string(argv[++a]) != "some";
        else if (w == "--kernels") {
            std::string s = argv[++a];
            std::size_t pos = 0;
            while (pos <= s.size()) {
                const std::size_t c = s.find(',', pos);
                const std::string name = s.substr(pos, c == std::string::npos ? std::string::npos : c - pos);
                for (int k = 0; k < NKERN; ++k)
                    if (name == KNAME[k]) o.kernels.push_back(k);
                if (c == std::string::npos) break;
                pos = c + 1;
            }
        }
    }
    if (o.kernels.empty())
        for (int k = 0; k < NKERN; ++k) o.kernels.push_back(k);
    switch (K) {
    case 2: return printed_summary(dispatch<2>(mode, p, emax, n, o));
    case 3: return printed_summary(dispatch<3>(mode, p, emax, n, o));
    case 4: return printed_summary(dispatch<4>(mode, p, emax, n, o));
    case 5: return printed_summary(dispatch<5>(mode, p, emax, n, o));
    case 6: return printed_summary(dispatch<6>(mode, p, emax, n, o));
    case 7: return printed_summary(dispatch<7>(mode, p, emax, n, o));
    case 8: return printed_summary(dispatch<8>(mode, p, emax, n, o));
    }
    std::fprintf(stderr, "K is 2 to 8\n");
    return 2;
}
