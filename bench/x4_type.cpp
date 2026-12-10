// The round-up interval of four limbs, kairn::upward::Interval<double, 4> (include/kairn/upward4.hpp;
// bench/x4_data.hpp), backend x4, variant native: the type's operators. Every operation here is marked
// with kairn::unverified, which the type needed until its kernels were proved (version 0.7.0): the
// marker changes nothing at run time, and is kept so that the program stays the one the speed gate
// measured at commit 01555f8a. Requires the rounding mode upward set by kairn::upward::Scope and the
// options of docs/concepts/upward.md (GCC and Clang -frounding-math): bench/CMakeLists.txt compiles this
// file with the option of the target kairn::upward (and the flags of packed code), and every timed
// function here holds one Scope around its loop or chain.
//
// Also the backend x4a: the functions on arrays, kairn::upward::View<double, 4>, add, sub and mul on
// eight plain arrays of kN elements, X and Y (variant native, each function holding its own scope,
// called from code that rounds to nearest), and the loop of the type's operators over the same eight
// arrays, element by element inside one Scope (variant loop), against which they are measured; the
// arrays placed as up_data.hpp says. The reference of each: the same function on copies of its operands
// read through volatile objects. (Here, not in a unit of its own: this file is compiled with the option
// of kairn::upward and the flags of packed code, as the functions need.)
//
// Until the experimental four-limb header was removed, its operations were the variants of the backend
// x4 (and the forms of its product and sum, experiments/upward4/); the gate of the generated type
// against it, docs/developer/design/upward-k.md, "The speed gate".
#include <kairn/upward4.hpp>

#include <cstring>
#include <string>
#include <vector>

#include "x4_unit.hpp"

namespace {

namespace x4 = kairn_bench::x4;
namespace ku = kairn::upward;
using kairn::unverified;
using T = ku::Interval<double, 4>;

// The type's operators, each marked (the marker is kept: above).
struct Native {
    static KB_X2_INLINE T add(const T& a, const T& b) { return unverified(a) + b; }
    static KB_X2_INLINE T sub(const T& a, const T& b) { return unverified(a) - b; }
    static KB_X2_INLINE T mul(const T& a, const T& b) { return unverified(a) * b; }
    static KB_X2_INLINE T sqr(const T& a) { return ku::sqr(unverified(a)); }
    static KB_X2_INLINE T zero() { return T(); }
    static KB_X2_INLINE T one() { return T(unverified(1.0)); }
};

// Each interval of two limbs converted to four outside the timed functions (the conversion rounds:
// in a scope).
T four(const double* p) {
    const kairn::Interval<double, 2> k = kairn::Interval<double, 2>::from_limbs(p);   // before the scope
    ku::Scope scope;
    return ku::from_interval<4>(unverified(k));
}

x4::Data<T>* g = nullptr;

void fill() {
    if (!g) g = new x4::Data<T>();
    x4::fill(*g, four, [](double t) { return T(unverified(t)); });
}
void clear() { x4::clear_results(*g); }
void put(const T& v, double* o) {
    double p[8];
    v.to_limbs(p);   // u0 n0 u1 n1 u2 n2 u3 n3: lower -(n0 + n1 + n2 + n3), upper u0 + u1 + u2 + u3
    for (int i = 0; i < 4; ++i) {
        o[i] = -p[2 * i + 1];
        o[4 + i] = p[2 * i];
    }
}
int read(const char* name, double* out) { return x4::read_results(x4::parse(name).kernel, *g, put, out); }

int reference(const char* name, double* out) {
    {
        const x4::Local<T> d = x4::local(*g);
        ku::Scope scope;
        x4::run<T, Native>(x4::parse(name).kernel, d, x4::VRead{});
    }
    return read(name, out);
}
bool step(const char* name, const double* before, int k, double* after) {
    const x4::Name n = x4::parse(name);
    double p[8];
    for (int i = 0; i < 4; ++i) {
        p[2 * i] = before[4 + i];
        p[2 * i + 1] = -before[i];
    }
    const T s = T::from_limbs(p);
    T r;
    {
        ku::Scope scope;
        if (n.kernel == x4::K_SUM) r = Native::add(s, g->x[k]);
        else r = Native::mul(s, n.kernel == x4::K_PRODRAND ? g->fr[k] : g->f[k]);
    }
    put(r, after);
    return true;
}

x4::Unit unit{"x4", nullptr, true, fill, clear, read, reference, step, nullptr};
[[maybe_unused]] const bool unit_registered = (unit.next = x4::units, x4::units = &unit, true);

// --- The functions on arrays: backend x4a ------------------------------------------------------------------

using kairn_bench::m2::kN;
struct ArrData {
    kairn_bench::up::Placed a{kN * sizeof(double)}, b{kN * sizeof(double)}, c{kN * sizeof(double)};
    double* x[8];   // u0..u3, n0..n3
    double* y[8];
    double* z[8];
    ArrData() {
        for (int k = 0; k < 8; ++k) {
            x[k] = a.at<double>(k);
            y[k] = b.at<double>(k);
            z[k] = c.at<double>(k);
        }
    }
};
ArrData* ga = nullptr;

ku::View<const double, 4> cv(double* const* p) { return {p[0], p[1], p[2], p[3], p[4], p[5], p[6], p[7], std::size_t(kN)}; }
ku::View<double, 4> mv(double* const* p) { return {p[0], p[1], p[2], p[3], p[4], p[5], p[6], p[7], std::size_t(kN)}; }

void fill_one(const double* d, double* const* p, int i) {
    double q[8];
    four(d).to_limbs(q);   // u0 n0 u1 n1 u2 n2 u3 n3
    for (int j = 0; j < 4; ++j) {
        p[j][i] = q[2 * j];
        p[4 + j][i] = q[2 * j + 1];
    }
}
void afill() {
    if (!ga) ga = new ArrData();
    const kairn_bench::x2::Ops& o = kairn_bench::x2::ops();
    for (int i = 0; i < kN; ++i) {
        fill_one(o.x + 4 * i, ga->x, i);
        fill_one(o.y + 4 * i, ga->y, i);
    }
}
void aclear() {
    for (double* p : ga->z) std::memset(p, 0xff, kN * sizeof(double));
}
// Element i of eight arrays as 8 numbers: lower -(n0 + n1 + n2 + n3), upper u0 + u1 + u2 + u3.
void aput(double* const* p, int i, double* o) {
    for (int j = 0; j < 4; ++j) {
        o[j] = -p[4 + j][i];
        o[4 + j] = p[j][i];
    }
}
int aread(const char*, double* out) {
    for (int i = 0; i < kN; ++i) aput(ga->z, i, out + 8 * i);
    return kN;
}
// Element k of a view, and its store.
KB_X2_INLINE T element(const ku::View<const double, 4>& x, std::size_t k) {
    const double p[8] = {x.u[0][k], x.n[0][k], x.u[1][k], x.n[1][k], x.u[2][k], x.n[2][k], x.u[3][k], x.n[3][k]};
    return T::from_limbs(p);
}
KB_X2_INLINE void store(const ku::View<double, 4>& z, std::size_t k, const T& v) {
    double p[8];
    v.to_limbs(p);
    for (int j = 0; j < 4; ++j) {
        z.u[j][k] = p[2 * j];
        z.n[j][k] = p[2 * j + 1];
    }
}
// The loop of the type's operators over eight arrays, element by element, inside one Scope.
template <int K>
KB_X2_INLINE void loop_ops(const ku::View<double, 4>& z, const ku::View<const double, 4>& x, const ku::View<const double, 4>& y) {
    ku::Scope scope;
    for (std::size_t k = 0; k < z.size; ++k) {
        const T p = element(x, k), q = element(y, k);
        store(z, k, K == x4::K_ADD ? Native::add(p, q) : K == x4::K_SUB ? Native::sub(p, q) : Native::mul(p, q));
    }
}
template <int K>
KB_X2_INLINE void native_arrays(const ku::View<double, 4>& z, const ku::View<const double, 4>& x, const ku::View<const double, 4>& y) {
    if constexpr (K == x4::K_ADD) ku::add(z, unverified(x), y);
    else if constexpr (K == x4::K_SUB) ku::sub(z, unverified(x), y);
    else ku::mul(z, unverified(x), y);
}
template <int K>
void arrays_of(const std::string& variant, const ku::View<double, 4>& z, const ku::View<const double, 4>& x, const ku::View<const double, 4>& y) {
    if (variant == "loop") loop_ops<K>(z, x, y);
    else native_arrays<K>(z, x, y);
}
int areference(const char* name, double* out) {
    std::vector<double> buf(24 * kN);
    double* xs[8];
    double* ys[8];
    double* zs[8];
    for (int k = 0; k < 8; ++k) {
        xs[k] = buf.data() + k * kN;
        ys[k] = buf.data() + (8 + k) * kN;
        zs[k] = buf.data() + (16 + k) * kN;
        const volatile double* vx = ga->x[k];
        const volatile double* vy = ga->y[k];
        for (int i = 0; i < kN; ++i) {
            xs[k][i] = vx[i];
            ys[k][i] = vy[i];
        }
    }
    const x4::Name n = x4::parse(name);
    if (n.kernel == x4::K_ADD) arrays_of<x4::K_ADD>(n.variant, mv(zs), cv(xs), cv(ys));
    else if (n.kernel == x4::K_SUB) arrays_of<x4::K_SUB>(n.variant, mv(zs), cv(xs), cv(ys));
    else arrays_of<x4::K_MUL>(n.variant, mv(zs), cv(xs), cv(ys));
    for (int i = 0; i < kN; ++i) aput(zs, i, out + 8 * i);
    return kN;
}

x4::Unit aunit{"x4a", nullptr, true, afill, aclear, aread, areference, nullptr, nullptr};
[[maybe_unused]] const bool aunit_registered = (aunit.next = x4::units, x4::units = &aunit, true);

}  // namespace

extern "C" KB_NOINLINE void kb_x4a_tp_add__native(void*) { native_arrays<x4::K_ADD>(mv(ga->z), cv(ga->x), cv(ga->y)); }
extern "C" KB_NOINLINE void kb_x4a_tp_sub__native(void*) { native_arrays<x4::K_SUB>(mv(ga->z), cv(ga->x), cv(ga->y)); }
extern "C" KB_NOINLINE void kb_x4a_tp_mul__native(void*) { native_arrays<x4::K_MUL>(mv(ga->z), cv(ga->x), cv(ga->y)); }
extern "C" KB_NOINLINE void kb_x4a_tp_add__loop(void*) { loop_ops<x4::K_ADD>(mv(ga->z), cv(ga->x), cv(ga->y)); }
extern "C" KB_NOINLINE void kb_x4a_tp_sub__loop(void*) { loop_ops<x4::K_SUB>(mv(ga->z), cv(ga->x), cv(ga->y)); }
extern "C" KB_NOINLINE void kb_x4a_tp_mul__loop(void*) { loop_ops<x4::K_MUL>(mv(ga->z), cv(ga->x), cv(ga->y)); }

#define KB_SCOPE ku::Scope scope
#define KB_X4_TYPE_LIST(X)                                                                         \
    X("x4", x4, tp, add, native, K_ADD, Native, KB_SCOPE)                                          \
    X("x4", x4, tp, sub, native, K_SUB, Native, KB_SCOPE)                                          \
    X("x4", x4, tp, mul, native, K_MUL, Native, KB_SCOPE)                                          \
    X("x4", x4, tp, mulpos, native, K_MULPOS, Native, KB_SCOPE)                                    \
    X("x4", x4, tp, mulzero, native, K_MULZERO, Native, KB_SCOPE)                                  \
    X("x4", x4, tp, mulrand, native, K_MULRAND, Native, KB_SCOPE)                                  \
    X("x4", x4, tp, sqr, native, K_SQR, Native, KB_SCOPE)                                          \
    X("x4", x4, tp, sqrrand, native, K_SQRRAND, Native, KB_SCOPE)                                  \
    X("x4", x4, sum, add, native, K_SUM, Native, KB_SCOPE)                                         \
    X("x4", x4, prod, mul, native, K_PROD, Native, KB_SCOPE)                                       \
    X("x4", x4, prod, mulrand, native, K_PRODRAND, Native, KB_SCOPE)                               \
    X("x4", x4, tp, det3pt, native, K_DET, Native, KB_SCOPE)                                       \
    X("x4", x4, tp, horner_pt, native, K_HORNER_PT, Native, KB_SCOPE)                              \
    X("x4", x4, tp, horner_i, native, K_HORNER_I, Native, KB_SCOPE)

#define KB_X4_DEF(B, SUF, KIND, KERNEL, VAR, K, OPS, SCOPE) KB_X4_FN(SUF, KIND, KERNEL, VAR, K, OPS, SCOPE)
KB_X4_TYPE_LIST(KB_X4_DEF)

namespace {
const kairn_bench::m2::Entry table[] = {
    KB_X4_TYPE_LIST(KB_X4_ROW)
    {"x4a/tp/add/native", kb_x4a_tp_add__native, 64, 1, kN, 0, 0, kairn_bench::x4::check},
    {"x4a/tp/sub/native", kb_x4a_tp_sub__native, 64, 1, kN, 0, 0, kairn_bench::x4::check},
    {"x4a/tp/mul/native", kb_x4a_tp_mul__native, 64, 1, kN, 0, 0, kairn_bench::x4::check},
    {"x4a/tp/add/loop", kb_x4a_tp_add__loop, 64, 1, kN, 0, 0, kairn_bench::x4::check},
    {"x4a/tp/sub/loop", kb_x4a_tp_sub__loop, 64, 1, kN, 0, 0, kairn_bench::x4::check},
    {"x4a/tp/mul/loop", kb_x4a_tp_mul__loop, 64, 1, kN, 0, 0, kairn_bench::x4::check},
    {nullptr, nullptr, 0, 0, 0, 0, 0, nullptr},
};
kairn_bench::m2::TableLink link{table, nullptr};
[[maybe_unused]] const bool registered =
    (link.next = kairn_bench::m2::m2_extra_tables, kairn_bench::m2::m2_extra_tables = &link, true);
}  // namespace
