// A measurement for docs/developer/design/upward-multi.md ("The four-limb fallback"): the four-limb
// sum, product and width of the experimental header (include/kairn/experimental/upward4.hpp) with
// fallbacks built only from operations of the kernel IR in place of its exact integer cold path, on
// the classes of operands of the exact checks, judged by their exact arithmetic. EXPERIMENTAL, a
// throwaway study: not a check, not part of the library, not registered with ctest. Compared, per
// operation:
//   H: the header (its tests of tightness, and the exact integer cold path);
//   A (the page's F-A): the fast network, kept lane by lane whenever its result satisfies the
//      invariant (no test of tightness); otherwise, for a sum, one more renormalization; otherwise the
//      two-limb normalization of the network's result (the two-limb sum of its pairs); for special
//      values and overflow, the two-limb kernel on the operands truncated to two limbs, padded (the
//      two-limb kernels: below);
//   B (the page's F-B): the header's tests, and on any failure the two-limb kernel on the truncated
//      operands, padded.
// For each, the containment of the exact range, the invariant, the paths taken, and the excess in
// u^4 = 2^-212 relative to the exact bound and to the operands' largest head; for the width, the
// excess in units of 2^-52 of the exact width. Build and run: see CMakeLists.txt.
//
// It includes the checks' program (experiments/upward4/tests/check.cpp) for its helpers, its exact
// arithmetic and its judge, with its main renamed, and classes.inc, a copy of the classes of
// operands of that program's main.
#define main x4_check_main
#include "check.cpp"
#undef main

namespace {
using d4::R4;
using d4::V;
using d4::M;

// The two-limb kernels, on the first two limbs of a state: until step M8 of the design page those of
// the experimental two-limb header (its add_r and mul_r), since then the generated kernels of
// kairn/upward2.hpp, upward_add_2 and upward_mul_2, which give the same bits but on the product's slow
// path (the page's figures were measured with the former).
namespace gk = kairn::gen::upward;
using GP = decltype(gk::pair_make(0.0, 0.0));
struct R2 {
    V h, l;
};
GP gp(V v) { return gk::pair_make(d4::lane0(v), d4::lane1(v)); }
V vp(const GP& g) {
    double q[2];
    gk::pair_store(q, g);
    return d4::vmake(q[0], q[1]);
}
R2 add_r(const R2& x, const R2& y) {
    GP h, l;
    gk::upward_add_2(gp(x.h), gp(x.l), gp(y.h), gp(y.l), h, l);
    return R2{vp(h), vp(l)};
}
R2 mul_r(const R2& x, const R2& y) {
    GP h, l;
    gk::upward_mul_2(gp(x.h), gp(x.l), gp(y.h), gp(y.l), h, l);
    return R2{vp(h), vp(l)};
}

R4 pad2(const R2& r) {
    const V z = d4::vzero();
    return R4{r.h, r.l, z, z};
}
R2 trunc2(const R4& x) { return R2{x.r0, x.r1}; }
R4 negr(const R4& x) { return R4{d4::swap(x.r0), d4::swap(x.r1), d4::swap(x.r2), d4::swap(x.r3)}; }

R4 sel(M m, const R4& a, const R4& b) {
    return R4{d4::blend(m, a.r0, b.r0), d4::blend(m, a.r1, b.r1), d4::blend(m, a.r2, b.r2), d4::blend(m, a.r3, b.r3)};
}
M okn(const R4& z) { return d4::normal_lanes(z.r0, z.r1, z.r2, z.r3); }
M finite4(const R4& z) {
    return d4::mandnot(d4::mall(), d4::mor(d4::mor(d4::nonfinite(z.r0), d4::nonfinite(z.r1)),
                                               d4::mor(d4::nonfinite(z.r2), d4::nonfinite(z.r3))));
}
// The two-limb normalization of four finite numbers: the proved two-limb sum of (z0, z1) and (z2, z3).
R4 norm2(const R4& z) { return pad2(add_r(R2{z.r0, z.r1}, R2{z.r2, z.r3})); }
// path: 0 fast, 1 one more renormalization, 2 the two-limb normalization of the network's result, 3 the
// two-limb kernel on the truncated operands (the special values); lane by lane.
R4 add_A(const R4& x, const R4& y, int& path) {
    R4 z;
    d4::qadd_accurate(x.r0, x.r1, x.r2, x.r3, y.r0, y.r1, y.r2, y.r3, z.r0, z.r1, z.r2, z.r3);
    const M okz = okn(z);
    if (d4::all_set(okz)) { path = 0; return z; }
    R4 w;
    d4::renorm4_sum(z.r0, z.r1, z.r2, z.r3, w.r0, w.r1, w.r2, w.r3);
    const M okw = okn(w), fin = finite4(z);
    path = d4::all_set(d4::mor(okz, okw)) ? 1 : d4::all_set(d4::mor(d4::mor(okz, okw), fin)) ? 2 : 3;
    return sel(okz, z, sel(okw, w, sel(fin, norm2(z), pad2(add_r(trunc2(x), trunc2(y))))));
}
// The width: the head of the sum of x and -x with the fallbacks of add_A.
double width_A(const R4& x, int& path) {
    const R4 s = add_A(x, negr(x), path);
    return d4::lane0(s.r0);
}
R4 add_B(const R4& x, const R4& y, int& path) {
    R4 z;
    d4::qadd_accurate(x.r0, x.r1, x.r2, x.r3, y.r0, y.r1, y.r2, y.r3, z.r0, z.r1, z.r2, z.r3);
    const M ok = d4::not_small(z.r0, d4::mul(d4::vmax(d4::vabs(x.r0), d4::vabs(y.r0)), d4::vset(0x1p-48)));
    if (d4::all_set(ok) && d4::normal(z)) { path = 0; return z; }
    path = 3;
    return pad2(add_r(trunc2(x), trunc2(y)));
}

template <bool kB>
R4 mul_one_X(const R4& p, const R4& q, const R4& x, const R4& y, int& path) {
    V pr;
    R4 z;
    M ok = d4::mall();
    d4::qmul(p.r0, p.r1, p.r2, p.r3, q.r0, q.r1, q.r2, q.r3, pr, z.r0, z.r1, z.r2, z.r3, ok);
    if (kB) {
        if (!d4::any(d4::big(pr)) && d4::normal(z) && d4::all_set(ok)) { path = 0; return z; }
        path = 3;
        return pad2(mul_r(trunc2(x), trunc2(y)));
    }
    const M nb = d4::mandnot(d4::mall(), d4::big(pr));
    const M okz = d4::mand(nb, okn(z)), fin = d4::mand(nb, finite4(z));
    if (d4::all_set(okz)) { path = 0; return z; }
    path = d4::all_set(d4::mor(okz, fin)) ? 2 : 3;
    return sel(okz, z, sel(fin, norm2(z), pad2(mul_r(trunc2(x), trunc2(y)))));
}
template <bool kB>
R4 mul_zz_X(const R4& x, const R4& y, int& path) {
    const R4 pa = d4::lanes4<1, 1>(x), qa = d4::lanes4<1, 0>(y), pb = d4::lanes4<0, 0>(x);
    V p1, p2;
    R4 a, b, z;
    M oka = d4::mall(), okb = d4::mall();
    d4::qmul(pa.r0, pa.r1, pa.r2, pa.r3, qa.r0, qa.r1, qa.r2, qa.r3, p1, a.r0, a.r1, a.r2, a.r3, oka);
    d4::qmul(pb.r0, pb.r1, pb.r2, pb.r3, y.r0, y.r1, y.r2, y.r3, p2, b.r0, b.r1, b.r2, b.r3, okb);
    const M ok = d4::mblend(d4::qmax(a.r0, a.r1, a.r2, a.r3, b.r0, b.r1, b.r2, b.r3, z.r0, z.r1, z.r2, z.r3), oka, okb);
    if (kB) {
        if (!d4::any(d4::mor(d4::big(p1), d4::big(p2))) && d4::normal(z) && d4::all_set(ok)) { path = 0; return z; }
        path = 3;
        return pad2(mul_r(trunc2(x), trunc2(y)));
    }
    const M nb = d4::mandnot(d4::mall(), d4::mor(d4::big(p1), d4::big(p2)));
    const M okz = d4::mand(nb, okn(z)), fin = d4::mand(nb, d4::mand(finite4(a), finite4(b)));
    if (d4::all_set(okz)) { path = 0; return z; }
    // Not normalized: normalize both candidates (two limbs), then the greater (sound: both canonical).
    const R4 na = norm2(a), nb2 = norm2(b);
    R4 zn;
    d4::qmax(na.r0, na.r1, na.r2, na.r3, nb2.r0, nb2.r1, nb2.r2, nb2.r3, zn.r0, zn.r1, zn.r2, zn.r3);
    path = d4::all_set(d4::mor(okz, fin)) ? 2 : 3;
    return sel(okz, z, sel(fin, zn, pad2(mul_r(trunc2(x), trunc2(y)))));
}
template <bool kB>
R4 mul_X(const R4& x, const R4& y, int& path) {
    const bool xn = d4::lane0(x.r0) <= 0, xp = d4::lane1(x.r0) <= 0;
    const bool yn = d4::lane0(y.r0) <= 0, yp = d4::lane1(y.r0) <= 0;
    R4 p, q;
    if (xp) {
        if (yp) d4::pick<10>(x, y, p, q);
        else if (yn) d4::pick<6>(x, y, p, q);
        else d4::pick<2>(x, y, p, q);
    } else if (xn) {
        if (yp) d4::pick<9>(x, y, p, q);
        else if (yn) d4::pick<5>(x, y, p, q);
        else d4::pick<1>(x, y, p, q);
    } else {
        if (yp) d4::pick<8>(x, y, p, q);
        else if (yn) d4::pick<4>(x, y, p, q);
        else return mul_zz_X<kB>(x, y, path);
    }
    return mul_one_X<kB>(p, q, x, y, path);
}

struct Acc {
    std::vector<double> rel, opnd;   // excess in u^4 relative to the exact bound, and to the operands' scale
    long n = 0, bad = 0, noncanon = 0, path[4] = {0, 0, 0, 0};
};
void put(Acc& a, const Verdict& v, double scale, int path) {
    a.n++;
    if (!v.ok) a.bad++;
    if (!v.normalized) a.noncanon++;
    a.path[path]++;
    const double w = worst_of(v);
    if (w >= 0) a.rel.push_back(w);
    double ex = -1;
    for (int s = 0; s < 2; ++s)
        if (v.measured[s]) ex = std::max(ex, v.ex[s]);
    if (ex >= 0 && scale > 0) a.opnd.push_back(ex / scale / kU4);
}
std::string summary(std::vector<double> v) {
    if (v.empty()) return "-";
    std::sort(v.begin(), v.end());
    char b[160];
    std::snprintf(b, sizeof b, "med %.3g p99 %.3g max %.3g", v[v.size() / 2], v[std::min(v.size() - 1, v.size() * 99 / 100)], v.back());
    return b;
}
double head_scale(const I4& s) {
    double m = 0;
    if (std::fabs(s.u.a[0]) < kInf) m = std::max(m, std::fabs(s.u.a[0]));
    if (std::fabs(s.n.a[0]) < kInf) m = std::max(m, std::fabs(s.n.a[0]));
    return m;
}
std::mutex out_mu;

void run(const char* cls, long n, std::uint64_t seed, const std::function<void(Rng&, I4&, I4&, double&)>& make_ops) {
    Rng g{seed};
    Exact e;
    // index: 0 sum H, 1 sum A, 2 sum B, 3 mul H, 4 mul A, 5 mul B
    Acc acc[6];
    std::vector<double> wid[3];   // width excess in units of 2^-52 of the exact width: H, A, B
    long wid_below[3] = {0, 0, 0}, wid_path[3] = {0, 0, 0};
    for (long k = 0; k < n; ++k) {
        I4 xs, ys;
        double t;
        make_ops(g, xs, ys, t);
        const u4::Interval xi = of_state(xs), yi = of_state(ys);
        const R4 x = xi.r_, y = yi.r_;
        I4 z[6];
        int path[6] = {0, 0, 0, 0, 0, 0};
        R4 wb;
        double wh, wa;
        int pwa = 0, pwb = 0;
        {
            kairn::upward::Scope scope;
            z[0] = state(xi + yi);
            z[1] = state(u4::Interval(add_A(x, y, path[1])));
            z[2] = state(u4::Interval(add_B(x, y, path[2])));
            z[3] = state(xi * yi);
            z[4] = state(u4::Interval(mul_X<false>(x, y, path[4])));
            z[5] = state(u4::Interval(mul_X<true>(x, y, path[5])));
            wh = u4::width(xi);
            wa = width_A(x, pwa);
            wb = add_B(x, negr(x), pwb);
        }
        const double sc = std::max(head_scale(xs), head_scale(ys));
        for (int i = 0; i < 6; ++i) {
            const Verdict v = judge(i < 3 ? ADD : MUL_BRANCH, res_of(xs), res_of(ys), t, res_of(z[i]), true, &z[i], e);
            put(acc[i], v, i < 3 ? sc : 0, path[i]);
        }
        // The width of x: U + N exactly, against the first limb of each sum.
        if (!is_empty_state(xs) && xs.u.a[0] < kInf && xs.n.a[0] < kInf) {
            Exact W;
            add_q(W, xs.u);
            add_q(W, xs.n);
            const double wv[3] = {wh, wa, d4::lane0(wb.r0)};
            const int wp[3] = {0, pwa, pwb};
            for (int i = 0; i < 3; ++i) {
                wid_path[i] += wp[i] == 3;
                if (!(std::fabs(wv[i]) < kInf)) continue;   // +inf: an upper bound of any finite width
                Exact d = W;
                d.sub(wv[i]);
                const int sg = d.sign();   // W - w: > 0 means the width is below the exact one (unsound)
                if (sg > 0) wid_below[i]++;
                const double Wd = W.value();
                if (Wd > 0) {
                    Exact d2 = d;
                    wid[i].push_back(-d2.value() / Wd / 0x1p-52);
                }
            }
        }
    }
    std::lock_guard<std::mutex> lock(out_mu);
    std::printf("== %s (n=%ld)\n", cls, n);
    const char* names[6] = {"sum H", "sum A", "sum B", "mul H", "mul A", "mul B"};
    for (int i = 0; i < 6; ++i)
        std::printf("  %s: bad %ld noncanon %ld paths fast %ld renorm %ld norm2 %ld trunc2 %ld | u4 rel: %s | u4 of operands: %s\n", names[i], acc[i].bad,
                    acc[i].noncanon, acc[i].path[0], acc[i].path[1], acc[i].path[2], acc[i].path[3], summary(acc[i].rel).c_str(), summary(acc[i].opnd).c_str());
    const char* wn[3] = {"width H", "width A", "width B"};
    for (int i = 0; i < 3; ++i)
        std::printf("  %s: below exact %ld two-limb %ld | in 2^-52 of the width: %s\n", wn[i], wid_below[i], wid_path[i], summary(wid[i]).c_str());
}
}  // namespace

int main(int argc, char** argv) {
    const long n = argc > 1 ? std::atol(argv[1]) : 100000;
    const int threads = argc > 2 ? std::atoi(argv[2]) : 8;
    const std::uint64_t seed = 20261208u;
#include "classes.inc"
    std::vector<std::thread> pool;
    std::atomic<std::size_t> next{0};
    for (int k = 0; k < threads; ++k)
        pool.emplace_back([&]() {
            for (;;) {
                const std::size_t i = next++;
                if (i >= classes.size()) break;
                run(classes[i].name, n, seed + 100 * (i + 1), classes[i].make);
            }
        });
    for (auto& th : pool) th.join();
    return 0;
}
