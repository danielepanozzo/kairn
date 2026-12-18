// The round-up interval of two limbs, kairn::upward::Interval<double, 2> (include/kairn/upward2.hpp;
// bench/x2_data.hpp), backend x2, and the one-limb kairn::upward::Interval<double> on the same points,
// backend x2u. Until step M8 of docs/developer/design/upward-multi.md backend x2 timed the
// experimental two-limb header and the forms of its product and sum (experiments/upward2/README.md);
// the forms went with that header, and the type's operators are those of the generated kernels
// (include/kairn/gen/upward2.hpp); since stage S3 also the quotient and the root
// (tp/interval_div_2, tp/interval_sqrt_2: the default type's kernels to nearest inside a scope of
// their own, between the conversions). The products are marked (kairn::unverified), which compiles
// whether their kernels are proved or not: the same kernels. Requires the rounding mode upward set
// by kairn::upward::Scope and the options of docs/concepts/upward.md (GCC and Clang -frounding-math):
// bench/CMakeLists.txt compiles this file with the option of the target kairn::upward (and the flags
// of packed code), and every timed function here holds one Scope around its loop or chain.
//
// Arrays of the type, filled outside the timed functions (native storage), placed as up_data.hpp
// says. Each function has a reference: the same computation by the same kernels on operands read
// through volatile objects, which its results must equal bit for bit.
#include <kairn/upward.hpp>
#include <kairn/upward2.hpp>

#include <cstring>
#include <new>
#include <string>

#include "up_data.hpp"
#include "x2_data.hpp"

namespace {

namespace x2 = kairn_bench::x2;
namespace up = kairn_bench::up;
namespace ku = kairn::upward;
using kairn_bench::m2::Entry;
using kairn_bench::m2::kDeg;
using kairn_bench::m2::kN;
using U = ku::Interval<double, 2>;
using U1 = ku::Interval<double>;

// The product marked, and a wrapper whose operators are the type's with the product marked, for the
// expressions of x2_data.hpp (Horner, the determinant).
KB_X2_INLINE U mul(const U& x, const U& y) { return kairn::unverified(x) * y; }
struct W {
    U v;
    W() = default;
    W(const U& u) : v(u) {}
};
KB_X2_INLINE W operator+(const W& a, const W& b) { return {a.v + b.v}; }
KB_X2_INLINE W operator-(const W& a, const W& b) { return {a.v - b.v}; }
KB_X2_INLINE W operator*(const W& a, const W& b) { return {mul(a.v, b.v)}; }

// --- The operands ---------------------------------------------------------------------------------------

U from_default(const double* p) {
    const kairn::Interval<double, 2> k = kairn::Interval<double, 2>::from_limbs(p);   // before the scope
    ku::Scope scope;
    return ku::from_interval(k);
}

using x2::kRand;
struct TypeData {
    up::Placed a{kN * sizeof(U)}, b{kN * sizeof(U)}, c{kN * sizeof(U)}, r{kRand * sizeof(U)};
    U* xr = arr(r, 0, kRand);
    U* yr = arr(r, 1, kRand);
    U* fr = arr(r, 2, kRand);
    U* zr = arr(r, 8, kRand);
    U* x = arr(a, 0);
    U* y = arr(a, 1);
    U* f = arr(a, 2);
    U* h = arr(a, 3);
    U* z = arr(a, 8);
    U* xp = arr(b, 0);
    U* yp = arr(b, 1);
    U* xz = arr(b, 4);
    U* yz = arr(b, 5);
    U* zb = arr(b, 8);
    U* zc = arr(b, 10);
    U* px = arr(c, 0);
    U* py = arr(c, 1);
    U* pz = arr(c, 2);
    U* ht = arr(c, 3);
    U* zd = arr(c, 8);
    U1* qx = arr1(c, 4);
    U1* qy = arr1(c, 5);
    U1* qz = arr1(c, 6);
    U1* qt = arr1(c, 7);
    U1* zq = arr1(c, 10);
    U hc[kDeg + 1];
    U1 hc1[kDeg + 1];
    U s;
    static U* arr(const up::Placed& p, int k, int n = kN) {
        U* q = p.at<U>(k);
        for (int i = 0; i < n; ++i) new (q + i) U();
        return q;
    }
    static U1* arr1(const up::Placed& p, int k) {
        U1* q = p.at<U1>(k);
        for (int i = 0; i < kN; ++i) new (q + i) U1();
        return q;
    }
};
TypeData* g = nullptr;

// What a timed function reaches, held in its locals as a program holds the pointers of the arrays of
// its loop: the arrays' pointers copied from TypeData on entry, the coefficients' addresses, and the
// chain's result by reference. Reached through TypeData, a structure in memory, the pointers were
// loaded again in every iteration of the loops by Apple clang (a store, or an operation under strict
// floating point, might have changed them as far as it knew): the repair the one-limb units had
// (docs/developer/results/bench-upward.md, "What changed"), made here on 2026-11-27.
struct Local {
    U *x, *y, *f, *h, *z, *xp, *yp, *xz, *yz, *zb, *zc, *px, *py, *pz, *ht, *zd;
    U1 *qx, *qy, *qz, *qt, *zq;
    U *xr, *yr, *fr, *zr;
    const U* hc;
    const U1* hc1;
    U& s;
};
Local local(TypeData& d) {
    return {d.x,  d.y,  d.f,  d.h,  d.z,  d.xp, d.yp, d.xz, d.yz, d.zb, d.zc, d.px, d.py, d.pz,
            d.ht, d.zd, d.qx, d.qy, d.qz, d.qt, d.zq, d.xr, d.yr, d.fr, d.zr, d.hc, d.hc1, d.s};
}

void fill() {
    if (!g) g = new TypeData();
    const x2::Ops& o = x2::ops();
    for (int i = 0; i < kN; ++i) {
        g->x[i] = from_default(o.x + 4 * i);
        g->y[i] = from_default(o.y + 4 * i);
        g->f[i] = from_default(o.f + 4 * i);
        g->h[i] = from_default(o.h + 4 * i);
        g->xp[i] = from_default(o.xp + 4 * i);
        g->yp[i] = from_default(o.yp + 4 * i);
        g->xz[i] = from_default(o.xz + 4 * i);
        g->yz[i] = from_default(o.yz + 4 * i);
        g->px[i] = U(o.px[i]);
        g->py[i] = U(o.py[i]);
        g->pz[i] = U(o.pz[i]);
        g->ht[i] = U(o.ht[i]);
        g->qx[i] = U1(o.px[i]);
        g->qy[i] = U1(o.py[i]);
        g->qz[i] = U1(o.pz[i]);
        g->qt[i] = U1(o.ht[i]);
    }
    for (int k = 0; k <= kDeg; ++k) {
        g->hc[k] = U(o.hc[k]);
        g->hc1[k] = U1(o.hc[k]);
    }
    for (int j = 0; j < kRand; ++j) {
        g->xr[j] = from_default(o.xr + 4 * j);
        g->yr[j] = from_default(o.yr + 4 * j);
        g->fr[j] = from_default(o.fr + 4 * j);
    }
}
void clear() {
    std::memset(static_cast<void*>(g->zr), 0xff, kRand * sizeof(U));
    for (U* a : {g->z, g->zb, g->zc, g->zd}) std::memset(static_cast<void*>(a), 0xff, kN * sizeof(U));
    std::memset(static_cast<void*>(g->zq), 0xff, kN * sizeof(U1));
    std::memset(static_cast<void*>(&g->s), 0xff, sizeof(U));
}

// The argument of the next dependent Horner evaluation: h with z (a zero computed from the previous
// result, unknown to the compiler) added to its heads: exact, the same interval.
KB_X2_INLINE U arg(const U& h, double z) {
    double p[4];
    h.to_limbs(p);
    p[0] += z;
    p[1] += z;
    return U::from_limbs(p);
}
KB_X2_INLINE double zero_of(const U& p) {
    double q[4];
    p.to_limbs(q);
    return q[0] * 0.0;
}

// Point coordinates of the type, and of the one-limb type.
struct G3 {
    const Local& d;
    W x(int j) const { return {d.px[j]}; }
    W y(int j) const { return {d.py[j]}; }
    W z(int j) const { return {d.pz[j]}; }
};
struct G1 {
    const Local& d;
    const U1& x(int j) const { return d.qx[j]; }
    const U1& y(int j) const { return d.qy[j]; }
    const U1& z(int j) const { return d.qz[j]; }
};

}  // namespace

// --- The timed functions ------------------------------------------------------------------------------

#define KB_EACH(...)                                                                               \
    for (int i = 0; i < kN; ++i) {                                                                 \
        __VA_ARGS__;                                                                               \
    }

// X(B, SUF, KIND, KERNEL, VAR, BODY...)
#define KB_X2_LIST(X)                                                                              \
    X("x2", x2, tp, interval_add_2, native, KB_EACH(g->z[i] = g->x[i] + g->y[i]))                  \
    X("x2", x2, tp, interval_sub_2, native, KB_EACH(g->z[i] = g->x[i] - g->y[i]))                  \
    X("x2", x2, tp, interval_mul_2, native, KB_EACH(g->z[i] = mul(g->x[i], g->y[i])))              \
    X("x2", x2, tp, interval_mul_2pos, native, KB_EACH(g->zb[i] = mul(g->xp[i], g->yp[i])))        \
    X("x2", x2, tp, interval_mul_2zero, native, KB_EACH(g->zc[i] = mul(g->xz[i], g->yz[i])))       \
    X("x2", x2, tp, sqr_2, native, KB_EACH(g->z[i] = ku::sqr(kairn::unverified(g->x[i]))))         \
    X("x2", x2, tp, interval_div_2, native, KB_EACH(g->z[i] = g->x[i] / g->y[i]))                  \
    X("x2", x2, tp, interval_sqrt_2, native, KB_EACH(g->z[i] = ku::sqrt(g->f[i])))                 \
    X("x2", x2, sum, interval_add_2, native, U s; KB_EACH(s = s + g->x[i]) g->s = s;)              \
    X("x2", x2, prod, interval_mul_2, native, U p(1.0); KB_EACH(p = mul(p, g->f[i])) g->s = p;)    \
    X("x2", x2, tp, horner_i2, native, KB_EACH(g->z[i] = x2::horner2(g->hc, W(g->h[i])).v))        \
    X("x2", x2, lat, horner_i2, native, double zz = 0; U p;                                        \
      KB_EACH(p = x2::horner2(g->hc, W(arg(g->h[i], zz))).v; zz = zero_of(p)) g->s = p;)           \
    X("x2", x2, tp, horner_pt, native, KB_EACH(g->zd[i] = x2::horner2(g->hc, W(g->ht[i])).v))      \
    X("x2", x2, tp, det3pt, native, const G3 q{*g}; KB_EACH(g->zd[i] = x2::det3pt_at<W>(q, i).v))  \
    X("x2u", x2u, tp, det3pt, u1, const G1 q{*g}; KB_EACH(g->zq[i] = x2::det3pt_at<U1>(q, i)))     \
    X("x2u", x2u, tp, horner_pt, u1, KB_EACH(g->zq[i] = up::horner(g->hc1, g->qt[i])))

#define KB_X2_DEF(B, SUF, KIND, KERNEL, VAR, ...)                                                  \
    extern "C" KB_NOINLINE void kb_##SUF##_##KIND##_##KERNEL##__##VAR(void*) {                     \
        const Local lg = local(*g);                                                                \
        [[maybe_unused]] const Local* const g = &lg;                                               \
        ku::Scope scope;                                                                           \
        __VA_ARGS__                                                                                \
    }
KB_X2_LIST(KB_X2_DEF)

// The products of random signs, kRand per call.
#define KB_EACHR(...)                                                                              \
    for (int i = 0; i < kRand; ++i) {                                                              \
        __VA_ARGS__;                                                                               \
    }
#define KB_X2_RAND(X)                                                                              \
    X("x2", x2, tp, interval_mul_2rand, native, KB_EACHR(g->zr[i] = mul(g->xr[i], g->yr[i])))     \
    X("x2", x2, prod, interval_mul_2rand, native, U p(1.0); KB_EACHR(p = mul(p, g->fr[i])) g->s = p;)
KB_X2_RAND(KB_X2_DEF)

// --- The references: the same computations on operands read through volatile objects ---------------

namespace {

U vread(const U& a) {
    double t[4];
    a.to_limbs(t);
    volatile double v0 = t[0], v1 = t[1], v2 = t[2], v3 = t[3];
    t[0] = v0;
    t[1] = v1;
    t[2] = v2;
    t[3] = v3;
    return U::from_limbs(t);
}
U1 vread1(const U1& a) {
    double t[2];
    a.to_limbs(t);
    volatile double v0 = t[0], v1 = t[1];
    t[0] = v0;
    t[1] = v1;
    return U1::from_limbs(t);
}
struct VG3 {
    const TypeData& d;
    W x(int j) const { return {vread(d.px[j])}; }
    W y(int j) const { return {vread(d.py[j])}; }
    W z(int j) const { return {vread(d.pz[j])}; }
};
struct VG1 {
    const TypeData& d;
    U1 x(int j) const { return vread1(d.qx[j]); }
    U1 y(int j) const { return vread1(d.qy[j]); }
    U1 z(int j) const { return vread1(d.qz[j]); }
};

void put(const U& v, double* o) {
    double p[4];
    v.to_limbs(p);   // (uh, nh, ul, nl): the bounds are -(nh + nl) and uh + ul, exactly
    o[0] = -p[1];
    o[1] = -p[3];
    o[2] = p[0];
    o[3] = p[2];
}
void put1(const U1& v, double* o) {
    double p[2];
    v.to_limbs(p);   // (u, n)
    o[0] = -p[1];
    o[1] = 0;
    o[2] = p[0];
    o[3] = 0;
}

struct Name {
    std::string backend, kind, kernel, variant;
};
Name split(const char* s) {
    Name n;
    std::string t = s, part[4];
    std::size_t at = 0;
    for (int k = 0; k < 4; ++k) {
        const std::size_t slash = k < 3 ? t.find('/', at) : std::string::npos;
        part[k] = t.substr(at, slash == std::string::npos ? std::string::npos : slash - at);
        at = slash + 1;
    }
    return {part[0], part[1], part[2], part[3]};
}
U vmul(const U& a, const U& b) { return mul(vread(a), vread(b)); }
U vadd(const U& a, const U& b) { return vread(a) + vread(b); }
U vdet(int i) {
    const VG3 q{*g};
    return x2::det3pt_at<W>(q, i).v;
}

int reference(const char* name, double* out) {
    const Name n = split(name);
    ku::Scope scope;
    if (n.backend == "x2u") {
        const VG1 q{*g};
        for (int i = 0; i < kN; ++i) {
            if (n.kernel == "det3pt") put1(x2::det3pt_at<U1>(q, i), out + 4 * i);
            else put1(up::horner(g->hc1, vread1(g->qt[i])), out + 4 * i);
        }
        return kN;
    }
    if (n.kind == "tp") {
        const U *xa = g->x, *ya = g->y;
        int count = kN;
        if (n.kernel == "interval_mul_2pos") xa = g->xp, ya = g->yp;
        if (n.kernel == "interval_mul_2zero") xa = g->xz, ya = g->yz;
        if (n.kernel == "interval_mul_2rand") xa = g->xr, ya = g->yr, count = kRand;
        for (int i = 0; i < count; ++i) {
            U r;
            if (n.kernel == "interval_add_2") r = vadd(xa[i], ya[i]);
            else if (n.kernel == "interval_sub_2") r = vread(xa[i]) - vread(ya[i]);
            else if (n.kernel == "sqr_2") r = ku::sqr(kairn::unverified(vread(xa[i])));
            else if (n.kernel == "interval_div_2") r = vread(xa[i]) / vread(ya[i]);
            else if (n.kernel == "interval_sqrt_2") r = ku::sqrt(vread(g->f[i]));
            else if (n.kernel == "horner_i2") r = x2::horner2(g->hc, W(vread(g->h[i]))).v;
            else if (n.kernel == "horner_pt") r = x2::horner2(g->hc, W(vread(g->ht[i]))).v;
            else if (n.kernel == "det3pt") r = vdet(i);
            else r = vmul(xa[i], ya[i]);
            put(r, out + 4 * i);
        }
        return count;
    }
    U s;
    if (n.kind == "sum") {
        for (int i = 0; i < kN; ++i) s = vadd(s, g->x[i]);
    } else if (n.kind == "prod") {
        s = U(1.0);
        if (n.kernel == "interval_mul_2rand")
            for (int i = 0; i < kRand; ++i) s = vmul(s, g->fr[i]);
        else
            for (int i = 0; i < kN; ++i) s = vmul(s, g->f[i]);
    } else {   // lat/horner_i2
        double zz = 0;
        for (int i = 0; i < kN; ++i) {
            s = x2::horner2(g->hc, W(arg(vread(g->h[i]), zz))).v;
            zz = zero_of(s);
        }
    }
    put(s, out);
    return 1;
}

int read(const char* name, double* out) {
    const Name n = split(name);
    if (n.backend == "x2u") {
        for (int i = 0; i < kN; ++i) put1(g->zq[i], out + 4 * i);
        return kN;
    }
    if (n.kind != "tp") {
        put(g->s, out);
        return 1;
    }
    const U* r = g->z;
    int count = kN;
    if (n.kernel == "interval_mul_2pos") r = g->zb;
    if (n.kernel == "interval_mul_2zero") r = g->zc;
    if (n.kernel == "interval_mul_2rand") r = g->zr, count = kRand;
    if (n.kernel == "horner_pt" || n.kernel == "det3pt") r = g->zd;
    for (int i = 0; i < count; ++i) put(r[i], out + 4 * i);
    return count;
}

// A step of a chain: (l0, l1, h0, h1) of the state, as put() wrote it, back to the type exactly.
void step(const char* name, const double* before, int k, double* after) {
    const Name n = split(name);
    const double p[4] = {before[2], -before[0], before[3], -before[1]};
    const U s = U::from_limbs(p);
    ku::Scope scope;
    const U* fs = n.kernel == "interval_mul_2rand" ? g->fr : g->f;
    U r = n.kind == "sum" ? vadd(s, g->x[k]) : vmul(s, fs[k]);
    put(r, after);
}

x2::Unit unit{"x2", fill, clear, read, reference, step, nullptr};
x2::Unit unit_u{"x2u", fill, clear, read, reference, nullptr, nullptr};
[[maybe_unused]] const bool unit_registered =
    (unit.next = x2::units, x2::units = &unit, unit_u.next = x2::units, x2::units = &unit_u, true);

#define KB_X2_ROW(B, SUF, KIND, KERNEL, VAR, ...)                                                  \
    {B "/" #KIND "/" #KERNEL "/" #VAR, kb_##SUF##_##KIND##_##KERNEL##__##VAR, 64, 1, kN, 0, 0, x2::check},
#define KB_X2_ROWR(B, SUF, KIND, KERNEL, VAR, ...)                                                 \
    {B "/" #KIND "/" #KERNEL "/" #VAR, kb_##SUF##_##KIND##_##KERNEL##__##VAR, 64, 1, kRand, 0, 0, x2::check},
const Entry table[] = {
    KB_X2_LIST(KB_X2_ROW)
    KB_X2_RAND(KB_X2_ROWR)
    {nullptr, nullptr, 0, 0, 0, 0, 0, nullptr},
};
kairn_bench::m2::TableLink link{table, nullptr};
[[maybe_unused]] const bool registered =
    (link.next = kairn_bench::m2::m2_extra_tables, kairn_bench::m2::m2_extra_tables = &link, true);

}  // namespace
