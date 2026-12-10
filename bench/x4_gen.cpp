// The generated kernels of the four-limb interval rounded upward (include/kairn/gen/upward4.hpp,
// UNVERIFIED; docs/developer/design/upward-k.md, "The speed gate, and the experimental header
// meanwhile") against the operations of the experimental header (include/kairn/experimental/upward4.hpp
// and upward4_arrays.hpp), backend x4g: the loops and chains of the benchmark of 1, 2 and 4 limbs
// (bench/x4_data.hpp) on the same operands, each twice, variant `hdr` (the header's operator or
// function) and variant `gen` (the generated kernel), and the functions on arrays, backend x4ga (`hdr`
// the header's, `gen` the generated array forms). EXPERIMENTAL, NOT VERIFIED. Requires the rounding
// mode upward set by kairn::upward::Scope and the options of docs/concepts/upward.md (GCC and Clang
// -frounding-math): bench/CMakeLists.txt compiles this file with the option of the target kairn::upward
// (and the flags of packed code), as x4_type.cpp, and every timed function here holds one Scope around
// its loop or chain (the functions on arrays as the header's: a scope of the registers around the call).
//
// The networks differ (the generic sum and the repaired product of the generated kernels, the header's
// accurate sum and product, and their fallbacks), so the two variants' results are not compared bit for
// bit: each is checked by x4_check.cpp as every function of the benchmark is, bit for bit against the
// same kernels on operands read through volatile objects, and in exact arithmetic (containment).
//
// The state of the generated kernels is the header's: four registers (u_i, n_i), the type's member r_,
// which the register form of the generated kernels takes as it is (SSE2 or NEON; the header has no
// other form).
#include <kairn/experimental/upward4.hpp>
#include <kairn/experimental/upward4_arrays.hpp>
#include <kairn/gen/upward4.hpp>
#include <kairn/upward.hpp>

#include <string>
#include <type_traits>
#include <vector>

#include "x4_unit.hpp"

namespace {

namespace x4 = kairn_bench::x4;
namespace u4 = kairn::experimental::upward4;
namespace d4 = kairn::experimental::upward4::detail;
namespace gu = kairn::gen::upward;
namespace ku = kairn::upward;
using T = u4::Interval;
static_assert(std::is_same_v<gu::pair<double>, d4::V>,
              "the generated kernels in the register form of the experimental header (SSE2 or NEON)");

// The header's operations, as x4_type.cpp's variant native.
struct Hdr {
    static KB_X2_INLINE T add(const T& a, const T& b) { return a + b; }
    static KB_X2_INLINE T sub(const T& a, const T& b) { return a - b; }
    static KB_X2_INLINE T mul(const T& a, const T& b) { return a * b; }
    static KB_X2_INLINE T sqr(const T& a) { return u4::sqr(a); }
    static KB_X2_INLINE T zero() { return T(); }
    static KB_X2_INLINE T one() { return T(1.0); }
};
// The generated kernels on the same state.
struct Gen : Hdr {
    static KB_X2_INLINE T add(const T& a, const T& b) {
        T z;
        gu::upward_add_4(a.r_.r0, a.r_.r1, a.r_.r2, a.r_.r3, b.r_.r0, b.r_.r1, b.r_.r2, b.r_.r3, z.r_.r0, z.r_.r1,
                         z.r_.r2, z.r_.r3);
        return z;
    }
    static KB_X2_INLINE T sub(const T& a, const T& b) {
        T z;
        gu::upward_sub_4(a.r_.r0, a.r_.r1, a.r_.r2, a.r_.r3, b.r_.r0, b.r_.r1, b.r_.r2, b.r_.r3, z.r_.r0, z.r_.r1,
                         z.r_.r2, z.r_.r3);
        return z;
    }
    static KB_X2_INLINE T mul(const T& a, const T& b) {
        T z;
        gu::upward_mul_4(a.r_.r0, a.r_.r1, a.r_.r2, a.r_.r3, b.r_.r0, b.r_.r1, b.r_.r2, b.r_.r3, z.r_.r0, z.r_.r1,
                         z.r_.r2, z.r_.r3);
        return z;
    }
    static KB_X2_INLINE T sqr(const T& a) {
        T z;
        gu::upward_sqr_4(a.r_.r0, a.r_.r1, a.r_.r2, a.r_.r3, z.r_.r0, z.r_.r1, z.r_.r2, z.r_.r3);
        return z;
    }
};

x4::Data<T>* g = nullptr;

void fill() {
    if (!g) g = new x4::Data<T>();
    x4::fill(
        *g,
        [](const double* p) {
            const kairn::Interval<double, 2> k = kairn::Interval<double, 2>::from_limbs(p);   // before the scope
            ku::Scope scope;
            return u4::from_interval(k);
        },
        [](double t) { return T(t); });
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

template <class Ops>
void ref_run(int k) {
    const x4::Local<T> d = x4::local(*g);
    ku::Scope scope;
    x4::run<T, Ops>(k, d, x4::VRead{});
}
int reference(const char* name, double* out) {
    const x4::Name n = x4::parse(name);
    if (n.variant == "gen") ref_run<Gen>(n.kernel);
    else ref_run<Hdr>(n.kernel);
    return read(name, out);
}
template <class Ops>
T step_of(int k, const T& s, int j) {
    ku::Scope scope;
    if (k == x4::K_SUM) return Ops::add(s, g->x[j]);
    return Ops::mul(s, k == x4::K_PRODRAND ? g->fr[j] : g->f[j]);
}
bool step(const char* name, const double* before, int k, double* after) {
    const x4::Name n = x4::parse(name);
    double p[8];
    for (int i = 0; i < 4; ++i) {
        p[2 * i] = before[4 + i];
        p[2 * i + 1] = -before[i];
    }
    const T s = T::from_limbs(p);
    const T r = n.variant == "gen" ? step_of<Gen>(n.kernel, s, k) : step_of<Hdr>(n.kernel, s, k);
    put(r, after);
    return true;
}

x4::Unit unit{"x4g", nullptr, true, fill, clear, read, reference, step, nullptr};
[[maybe_unused]] const bool unit_registered = (unit.next = x4::units, x4::units = &unit, true);

// --- The functions on arrays: backend x4ga ------------------------------------------------------------------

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

u4::View<const double> cv(double* const* p) { return {{p[0], p[1], p[2], p[3]}, {p[4], p[5], p[6], p[7]}, std::size_t(kN)}; }
u4::View<double> mv(double* const* p) { return {{p[0], p[1], p[2], p[3]}, {p[4], p[5], p[6], p[7]}, std::size_t(kN)}; }

void fill_one(const double* d, double* const* p, int i) {
    const kairn::Interval<double, 2> k = kairn::Interval<double, 2>::from_limbs(d);   // before the scope
    ku::Scope scope;
    const T v = u4::from_interval(k);
    double q[8];
    v.to_limbs(q);   // u0 n0 u1 n1 u2 n2 u3 n3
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
// The generated array forms, in the scope the header's functions hold (a scope of the registers);
// their arrays in the generated order, u0 n0 u1 n1 u2 n2 u3 n3.
template <int K>
void gen_arrays(double* const* z, double* const* x, double* const* y) {
    ku::detail::RegisterScope scope;
    const std::size_t n = kN;
    if constexpr (K == x4::K_ADD)
        gu::upward_add_4_arrays(x[0], x[4], x[1], x[5], x[2], x[6], x[3], x[7], y[0], y[4], y[1], y[5], y[2], y[6], y[3], y[7],
                                z[0], z[4], z[1], z[5], z[2], z[6], z[3], z[7], n);
    else if constexpr (K == x4::K_SUB)
        gu::upward_sub_4_arrays(x[0], x[4], x[1], x[5], x[2], x[6], x[3], x[7], y[0], y[4], y[1], y[5], y[2], y[6], y[3], y[7],
                                z[0], z[4], z[1], z[5], z[2], z[6], z[3], z[7], n);
    else
        gu::upward_mul_4_arrays(x[0], x[4], x[1], x[5], x[2], x[6], x[3], x[7], y[0], y[4], y[1], y[5], y[2], y[6], y[3], y[7],
                                z[0], z[4], z[1], z[5], z[2], z[6], z[3], z[7], n);
}
template <int K>
void hdr_arrays(double* const* z, double* const* x, double* const* y) {
    if constexpr (K == x4::K_ADD) u4::add(mv(z), cv(x), cv(y));
    else if constexpr (K == x4::K_SUB) u4::sub(mv(z), cv(x), cv(y));
    else u4::mul(mv(z), cv(x), cv(y));
}
template <int K>
void arrays_of(const std::string& variant, double* const* z, double* const* x, double* const* y) {
    if (variant == "gen") gen_arrays<K>(z, x, y);
    else hdr_arrays<K>(z, x, y);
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
    if (n.kernel == x4::K_ADD) arrays_of<x4::K_ADD>(n.variant, zs, xs, ys);
    else if (n.kernel == x4::K_SUB) arrays_of<x4::K_SUB>(n.variant, zs, xs, ys);
    else arrays_of<x4::K_MUL>(n.variant, zs, xs, ys);
    for (int i = 0; i < kN; ++i) aput(zs, i, out + 8 * i);
    return kN;
}

x4::Unit aunit{"x4ga", nullptr, true, afill, aclear, aread, areference, nullptr, nullptr};
[[maybe_unused]] const bool aunit_registered = (aunit.next = x4::units, x4::units = &aunit, true);

}  // namespace

extern "C" KB_NOINLINE void kb_x4ga_tp_add__hdr(void*) { hdr_arrays<x4::K_ADD>(ga->z, ga->x, ga->y); }
extern "C" KB_NOINLINE void kb_x4ga_tp_sub__hdr(void*) { hdr_arrays<x4::K_SUB>(ga->z, ga->x, ga->y); }
extern "C" KB_NOINLINE void kb_x4ga_tp_mul__hdr(void*) { hdr_arrays<x4::K_MUL>(ga->z, ga->x, ga->y); }
extern "C" KB_NOINLINE void kb_x4ga_tp_add__gen(void*) { gen_arrays<x4::K_ADD>(ga->z, ga->x, ga->y); }
extern "C" KB_NOINLINE void kb_x4ga_tp_sub__gen(void*) { gen_arrays<x4::K_SUB>(ga->z, ga->x, ga->y); }
extern "C" KB_NOINLINE void kb_x4ga_tp_mul__gen(void*) { gen_arrays<x4::K_MUL>(ga->z, ga->x, ga->y); }

#define KB_SCOPE ku::Scope scope
// Each function of the benchmark's kernels in the two variants, on the same operands.
#define KB_X4G_BOTH(X, KIND, KERNEL, K)                                                            \
    X("x4g", x4g, KIND, KERNEL, hdr, K, Hdr, KB_SCOPE)                                             \
    X("x4g", x4g, KIND, KERNEL, gen, K, Gen, KB_SCOPE)
#define KB_X4G_LIST(X)                                                                             \
    KB_X4G_BOTH(X, tp, add, K_ADD)                                                                 \
    KB_X4G_BOTH(X, tp, sub, K_SUB)                                                                 \
    KB_X4G_BOTH(X, tp, mul, K_MUL)                                                                 \
    KB_X4G_BOTH(X, tp, mulpos, K_MULPOS)                                                           \
    KB_X4G_BOTH(X, tp, mulzero, K_MULZERO)                                                         \
    KB_X4G_BOTH(X, tp, mulrand, K_MULRAND)                                                         \
    KB_X4G_BOTH(X, tp, sqr, K_SQR)                                                                 \
    KB_X4G_BOTH(X, tp, sqrrand, K_SQRRAND)                                                         \
    KB_X4G_BOTH(X, sum, add, K_SUM)                                                                \
    KB_X4G_BOTH(X, prod, mul, K_PROD)                                                              \
    KB_X4G_BOTH(X, prod, mulrand, K_PRODRAND)                                                      \
    KB_X4G_BOTH(X, tp, det3pt, K_DET)                                                              \
    KB_X4G_BOTH(X, tp, horner_pt, K_HORNER_PT)                                                     \
    KB_X4G_BOTH(X, tp, horner_i, K_HORNER_I)

#define KB_X4G_DEF(B, SUF, KIND, KERNEL, VAR, K, OPS, SCOPE) KB_X4_FN(SUF, KIND, KERNEL, VAR, K, OPS, SCOPE)
KB_X4G_LIST(KB_X4G_DEF)

namespace {
const kairn_bench::m2::Entry table[] = {
    KB_X4G_LIST(KB_X4_ROW)
    {"x4ga/tp/add/hdr", kb_x4ga_tp_add__hdr, 64, 1, kN, 0, 0, kairn_bench::x4::check},
    {"x4ga/tp/add/gen", kb_x4ga_tp_add__gen, 64, 1, kN, 0, 0, kairn_bench::x4::check},
    {"x4ga/tp/sub/hdr", kb_x4ga_tp_sub__hdr, 64, 1, kN, 0, 0, kairn_bench::x4::check},
    {"x4ga/tp/sub/gen", kb_x4ga_tp_sub__gen, 64, 1, kN, 0, 0, kairn_bench::x4::check},
    {"x4ga/tp/mul/hdr", kb_x4ga_tp_mul__hdr, 64, 1, kN, 0, 0, kairn_bench::x4::check},
    {"x4ga/tp/mul/gen", kb_x4ga_tp_mul__gen, 64, 1, kN, 0, 0, kairn_bench::x4::check},
    {nullptr, nullptr, 0, 0, 0, 0, 0, nullptr},
};
kairn_bench::m2::TableLink link{table, nullptr};
[[maybe_unused]] const bool registered =
    (link.next = kairn_bench::m2::m2_extra_tables, kairn_bench::m2::m2_extra_tables = &link, true);
}  // namespace
