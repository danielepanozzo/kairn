// The four-limb networks of nets4.hpp on the hardware, binary64 and binary32 (rounding to nearest),
// with the IEEE-like fix-up of the two-limb kernels (add_2_2_full, mul_2_2_full) carried to four
// limbs. EXPERIMENT (experiments/expansion4/README.md). Build with -ffp-contract=off (and -mfma on
// x86-64): the networks' operations are explicit (products are FMAs with a zero addend, rule R1).
//
//   hw4 run                                  read request lines of the oracle's protocol on standard
//                                            input (add_4_4, mul_4_4, mulf_4_4, sqr_4 and their
//                                            _full forms; binary64 or binary32) and complete them
//   hw4 rand  OP FMT STRATUM count seed      random cases judged here, exactly (below); prints the
//                                            statistics and the worst cases as request lines
//   hw4 climb OP FMT iters restarts seed     adversarial search: from random starts, mutations of one
//                                            limb kept when the error ratio does not decrease
//   hw4 lines OP FMT STRATUM count seed      random request lines (for the oracle: run, then check)
//
// OP: add, mul, mulf, sqr. FMT: binary64, binary32. STRATUM: uniform, close, cancel, ties, under,
// over, mixed (all of them in turn).
//
// Exact judging: every value and error is accumulated in a two's complement integer of 72 words of 64
// bits in units of 2^-2300 (every product of two doubles is a whole number of units, each limb's
// significand times the other's added at its weight), so the error |z - v| and |v| are exact; their
// ratio is then computed from the leading 64 bits of each.
#include "nets4.hpp"

#include <algorithm>
#include <bit>
#include <cfloat>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <limits>
#include <random>
#include <sstream>
#include <string>
#include <vector>

template <class T>
struct HwOps {
    T add(T a, T b) const { return a + b; }
    T sub(T a, T b) const { return a - b; }
    T prod(T a, T b) const { return std::fma(a, b, T(0)); }
    T fma(T a, T b, T c) const { return std::fma(a, b, c); }
    T fms(T a, T b, T c) const { return std::fma(a, b, -c); }
    T two() const { return T(2); }
};

enum class Op { add, mul, mulf, sqr };

template <class T>
void core(Op op, const T* x, const T* y, T* z) {
    HwOps<T> o;
    switch (op) {
        case Op::add: e4::add44(o, x, y, z); break;
        case Op::mul: e4::mul44<false>(o, x, y, z); break;
        case Op::mulf: e4::mul44<true>(o, x, y, z); break;
        case Op::sqr: e4::sqr4(o, x, z); break;
    }
}
// The fix-up of the two-limb full kernels: where the core's head is not finite, the leading
// operation's result times +infinity (exact: +-inf, or NaN where it is zero or NaN) and later limbs
// zero (NaN where the head is NaN).
template <class T>
void full(Op op, const T* x, const T* y, T* w) {
    T z[4];
    core(op, x, y, z);
    const T t = op == Op::add ? x[0] + y[0] : std::fma(x[0], op == Op::sqr ? x[0] : y[0], T(0));
    const bool f = std::fabs(z[0]) < std::numeric_limits<T>::infinity();
    const T r0 = t * std::numeric_limits<T>::infinity();
    const T r1 = r0 == r0 ? T(0) : r0;
    w[0] = f ? z[0] : r0;
    for (int i = 1; i < 4; ++i) w[i] = f ? z[i] : r1;
}

#include "exact.hpp"

template <class T>
struct Judge {
    bool normalized_in = true, normalized_out = true, finite = true;
    long double ratio = 0;   // |z - v| / (u^4 |v|)
    long double err = 0, v = 0;
};
template <class T>
bool normalized(const T* z) {
    for (int i = 0; i < 3; ++i)
        if (!(z[i] + z[i + 1] == z[i])) return false;
    return true;
}
template <class T>
Judge<T> judge(Op op, const T* x, const T* y, const T* z) {
    Judge<T> j;
    j.normalized_in = normalized(x) && (op == Op::sqr || normalized(y));
    for (int i = 0; i < 4; ++i) j.finite = j.finite && std::isfinite(z[i]);
    if (!j.finite) return j;
    j.normalized_out = normalized(z);
    Big v, e;
    if (op == Op::add) {
        for (int i = 0; i < 4; ++i) {
            v.add(x[i]);
            v.add(y[i]);
        }
    } else {
        const T* b = op == Op::sqr ? x : y;
        for (int i = 0; i < 4; ++i)
            for (int k = 0; k < 4; ++k) v.add_prod(x[i], b[k]);
    }
    e = v;
    for (int i = 0; i < 4; ++i) e.add(z[i], true);
    j.v = v.mag();
    j.err = e.mag();
    const int P = std::numeric_limits<T>::digits;
    j.ratio = j.v == 0 ? (j.err == 0 ? 0 : INFINITY) : std::ldexp(j.err / j.v, 4 * P);
    return j;
}

// --- generation -------------------------------------------------------------------------------------

struct Rng {
    std::mt19937_64 g;
    explicit Rng(uint64_t s) : g(s) {}
    uint64_t u64() { return g(); }
    int below(int n) { return (int)(g() % (uint64_t)n); }
    bool coin(int a, int b) { return below(b) < a; }
};
template <class T>
T number(Rng& r, int e) {   // a number of exponent e (leading bit 2^e), random significand, sign
    const int P = std::numeric_limits<T>::digits;
    const int qmin = std::numeric_limits<T>::min_exponent - P;   // -1074, -149
    uint64_t m;
    const uint64_t lo = 1ull << (P - 1), hi = (1ull << P) - 1;
    switch (r.below(7)) {
        case 0: m = lo; break;
        case 1: m = hi; break;
        case 2: m = lo + 1; break;
        case 3: m = hi - 1; break;
        case 4: m = lo | (1ull << r.below(P - 1)); break;
        default: m = lo + r.u64() % (hi - lo + 1);
    }
    int q = e - P + 1;
    if (q < qmin) {   // a subnormal: drop the low bits
        m >>= std::min(qmin - q, 63);
        q = qmin;
    }
    T v = std::ldexp((T)m, q);
    return r.coin(1, 2) ? -v : v;
}
template <class T>
int expo(T v) { return std::ilogb(v); }
template <class T>
bool tail(Rng& r, T a, T& t, int gmax) {
    const int P = std::numeric_limits<T>::digits;
    const int qmin = std::numeric_limits<T>::min_exponent - P;
    if (a == 0 || r.coin(1, 16)) {
        t = 0;
        return true;
    }
    for (int tries = 0; tries < 30; ++tries) {
        const int k = r.below(10);
        const int gap = k < 4 ? 0 : k < 8 ? 1 + r.below(3) : r.below(gmax + 1);
        const int e = expo(a) - P - gap;
        if (e < qmin) {
            t = 0;
            return true;
        }
        T v = (gap == 0 && r.coin(1, 3)) ? std::ldexp(T(1), e) * (r.coin(1, 2) ? 1 : -1) : number<T>(r, e);
        if (a + v == a) {
            t = v;
            return true;
        }
    }
    t = 0;
    return true;
}
template <class T>
void expansion(Rng& r, T h, T* x, int gmax) {
    x[0] = h;
    for (int i = 1; i < 4; ++i) {
        if (x[i - 1] == 0) x[i] = 0;
        else tail(r, x[i - 1], x[i], gmax);
    }
}

enum class St { uniform, close, cancel, ties, under, over };
static const char* st_names[] = {"uniform", "close", "cancel", "ties", "under", "over"};

template <class T>
void make_case(Rng& r, Op op, St st, T* x, T* y) {
    const int P = std::numeric_limits<T>::digits;
    const int emax = std::numeric_limits<T>::max_exponent - 1;     // 1023, 127
    const int emin = std::numeric_limits<T>::min_exponent - 1;     // -1022, -126
    const int gmax = 2 * P;
    int ex = r.below(41) - 20, ey = ex - r.below(4 * P + 8);
    if (op != Op::add) ey = r.below(41) - 20;
    switch (st) {
        case St::uniform:
            ex = r.below(81) - 40;
            ey = op == Op::add ? ex - r.below(5 * P) : r.below(81) - 40;
            break;
        case St::close: ey = ex - r.below(3); break;
        case St::cancel: ey = ex; break;
        case St::ties: ey = op == Op::add ? ex - P - r.below(3 * P) : ey; break;
        case St::under:
            if (op == Op::add) {
                ex = emin + r.below(4 * P);
                ey = ex - r.below(2 * P);
            } else {
                // products from below the smallest normal number up past it, at the four levels
                const int target = emin - 2 * P + r.below(6 * P);
                ex = r.below(2 * P) - P + target / 2;
                ey = target - ex;
            }
            break;
        case St::over:
            if (op == Op::add) {
                ex = emax - r.below(4);
                ey = ex - r.below(4);
            } else {
                const int target = emax - r.below(4);
                ex = target / 2 + r.below(9) - 4;
                ey = target - ex;
            }
            break;
    }
    expansion(r, number<T>(r, ex), x, gmax);
    if (op == Op::sqr) {
        for (int i = 0; i < 4; ++i) y[i] = x[i];
        return;
    }
    T y0 = number<T>(r, ey);
    if (st == St::cancel && op == Op::add) {
        // y0 = -x0 up to a few units in the last place; tails cancelling those of x to some depth
        y0 = -x[0];
        const int k = r.below(7) - 3;
        for (int i = 0; i < std::abs(k); ++i) y0 = std::nextafter(y0, k > 0 ? T(INFINITY) : T(-INFINITY));
    }
    expansion(r, y0, y, gmax);
    if (st == St::cancel && op == Op::add) {
        const int depth = 1 + r.below(3);
        for (int i = 1; i <= depth && i < 4; ++i) {
            T t[4] = {y[0], y[1], y[2], y[3]};
            t[i] = -x[i];
            if (r.coin(1, 3) && x[i] != 0) t[i] = std::nextafter(t[i], r.coin(1, 2) ? T(INFINITY) : T(-INFINITY));
            for (int j = i + 1; j < 4; ++j) t[j] = 0;
            if (i + 1 < 4 && t[i] != 0) tail(r, t[i], t[i + 1], gmax);
            if (normalized(t)) std::copy(t, t + 4, y);
            else break;
        }
    }
    if (st == St::ties && op == Op::add) {
        // tails at exactly half an ulp of their predecessor, of either sign, in both operands
        for (T* e : {x, y})
            for (int i = 1; i < 4; ++i) {
                if (e[i - 1] == 0) break;
                const T h = std::ldexp(T(1), expo(e[i - 1]) - P) * (r.coin(1, 2) ? 1 : -1);
                if (e[i - 1] + h == e[i - 1] && r.coin(1, 2)) {
                    e[i] = h;
                    for (int j = i + 1; j < 4; ++j) e[j] = 0;
                    if (i + 1 < 4) tail(r, e[i], e[i + 1], gmax);
                    if (!normalized(e)) {
                        e[i] = 0;
                        for (int j = i + 1; j < 4; ++j) e[j] = 0;
                    }
                }
            }
    }
}

// --- the line protocol ------------------------------------------------------------------------------

template <class T>
std::string hex(T v) {
    if (std::isnan(v)) return "nan";
    if (std::isinf(v)) return v > 0 ? "inf" : "-inf";
    char b[64];
    std::snprintf(b, sizeof b, "%a", (double)v);
    return b;
}
static const char* op_name(Op op, bool isfull) {
    static const char* n[] = {"add_4_4", "mul_4_4", "mulf_4_4", "sqr_4"};
    static const char* f[] = {"add_4_4_full", "mul_4_4_full", "mulf_4_4_full", "sqr_4_full"};
    return isfull ? f[(int)op] : n[(int)op];
}
template <class T>
std::string request(Op op, const char* fmt, const T* x, const T* y, const std::string& tag, bool isfull = false) {
    std::string s = std::string(op_name(op, isfull)) + " " + fmt;
    for (int i = 0; i < 4; ++i) s += " " + hex(x[i]);
    if (op != Op::sqr)
        for (int i = 0; i < 4; ++i) s += " " + hex(y[i]);
    if (!tag.empty()) s += " #" + tag;
    return s;
}

static Op parse_op(const std::string& s) {
    if (s == "add") return Op::add;
    if (s == "mul") return Op::mul;
    if (s == "mulf") return Op::mulf;
    if (s == "sqr") return Op::sqr;
    std::fprintf(stderr, "unknown OP %s\n", s.c_str());
    std::exit(2);
}

template <class T>
T parse(const std::string& t) {
    if (t == "nan") return std::numeric_limits<T>::quiet_NaN();
    if (t == "inf") return std::numeric_limits<T>::infinity();
    if (t == "-inf") return -std::numeric_limits<T>::infinity();
    return (T)std::strtod(t.c_str(), nullptr);
}

template <class T>
int run_line(const std::string& line) {
    std::istringstream is(line);
    std::string name, fmt, tok;
    is >> name >> fmt;
    bool isfull = false;
    std::string base = name;
    if (base.size() > 5 && base.substr(base.size() - 5) == "_full") {
        isfull = true;
        base = base.substr(0, base.size() - 5);
    }
    Op op = base == "add_4_4" ? Op::add : base == "mul_4_4" ? Op::mul : base == "mulf_4_4" ? Op::mulf : Op::sqr;
    std::vector<T> in;
    std::string tag;
    while (is >> tok) {
        if (tok[0] == '#') tag = tok;
        else in.push_back(parse<T>(tok));
    }
    T z[4], y[4] = {0, 0, 0, 0};
    if (op != Op::sqr) std::copy(in.begin() + 4, in.begin() + 8, y);
    if (isfull) full(op, in.data(), y, z);
    else core(op, in.data(), y, z);
    std::printf("%s ->", line.c_str());
    for (int i = 0; i < 4; ++i) std::printf(" %s", hex(z[i]).c_str());
    std::printf("\n");
    return 0;
}

template <class T>
void stats_run(Op op, const char* fmt, const std::string& stratum, long count, uint64_t seed) {
    Rng r(seed);
    long cases = 0, notnorm = 0, nonfinite = 0, invalid = 0, above = 0;
    long double worst = 0;
    std::vector<std::pair<long double, std::string>> top;
    const double pub = op == Op::add ? 8 : 256;
    int si = 0;
    for (long n = 0; n < count; ++n) {
        St st;
        if (stratum == "mixed") st = (St)((si++) % 6);
        else {
            int k = 0;
            while (k < 6 && stratum != st_names[k]) ++k;
            if (k == 6) {
                std::fprintf(stderr, "unknown stratum\n");
                std::exit(2);
            }
            st = (St)k;
        }
        T x[4], y[4], z[4];
        make_case<T>(r, op, st, x, y);
        core(op, x, y, z);
        const Judge<T> j = judge(op, x, y, z);
        if (!j.normalized_in) {
            ++invalid;
            continue;
        }
        ++cases;
        if (!j.finite) {
            ++nonfinite;
            continue;
        }
        if (!j.normalized_out) {
            ++notnorm;
            if (notnorm <= 3) std::printf("NOT NORMALIZED: %s\n", request(op, fmt, x, y, "nn").c_str());
        }
        // judged against u^4 |v| only where no rounding can have been in the subnormal range: |v| at
        // least 2^(4p) times the smallest normal number (the under stratum is reported apart)
        const int P = std::numeric_limits<T>::digits;
        const bool far = j.v >= std::ldexp((long double)std::numeric_limits<T>::min(), 4 * P + 4);
        if (!far) continue;
        if (j.ratio > pub) ++above;
        if (j.ratio > worst) worst = j.ratio;
        if (top.size() < 5 || j.ratio > top.back().first) {
            top.emplace_back(j.ratio, request(op, fmt, x, y, std::string(st_names[(int)st]) + ":" + std::to_string(n)));
            std::sort(top.begin(), top.end(), [](auto& a, auto& b) { return a.first > b.first; });
            if (top.size() > 5) top.pop_back();
        }
    }
    std::printf("op %s format %s stratum %s seed %llu: cases %ld (invalid inputs skipped %ld) not-normalized %ld "
                "non-finite %ld above-published(%g u^4|v|) %ld; max |z - v|/(u^4|v|) = %.5Lg (|v| >= 2^(4p+4) "
                "times the smallest normal)\n",
                op_name(op, false), fmt, stratum.c_str(), (unsigned long long)seed, cases, invalid, notnorm, nonfinite,
                pub, above, worst);
    for (auto& t : top) std::printf("  %.5Lg  %s\n", t.first, t.second.c_str());
}

// the adversarial search
template <class T>
bool mutate(Rng& r, Op op, T* x, T* y) {
    const int P = std::numeric_limits<T>::digits;
    T* e = (op == Op::sqr || r.coin(1, 2)) ? x : y;
    const int i = r.below(4);
    T old[4];
    std::copy(e, e + 4, old);
    switch (r.below(6)) {
        case 0: {   // flip one significand bit
            if (e[i] == 0) break;
            uint64_t m;
            int ex;
            Big::decompose(e[i], m, ex);
            m ^= 1ull << r.below(P - 1);
            if (m == 0) break;
            e[i] = std::copysign(std::ldexp((T)m, ex), e[i]);
            break;
        }
        case 1: e[i] = std::nextafter(e[i], r.coin(1, 2) ? T(INFINITY) : T(-INFINITY)); break;
        case 2: e[i] = -e[i]; break;
        case 3: e[i] = std::ldexp(e[i], r.coin(1, 2) ? 1 : -1); break;
        case 4:
            if (i > 0) tail(r, e[i - 1], e[i], 3);
            break;
        case 5:
            if (op == Op::add && i > 0) {   // cancel the other operand's limb, nearly
                T* f = e == x ? y : x;
                e[i] = -f[i];
                if (r.coin(1, 2)) e[i] = std::nextafter(e[i], r.coin(1, 2) ? T(INFINITY) : T(-INFINITY));
            }
            break;
    }
    if (!std::isfinite(e[i]) || !normalized(e)) {
        std::copy(old, old + 4, e);
        return false;
    }
    if (op == Op::sqr) std::copy(x, x + 4, y);
    return true;
}
template <class T>
void climb(Op op, const char* fmt, long iters, int restarts, uint64_t seed) {
    Rng r(seed);
    long double best_all = 0;
    std::string best_line;
    long notnorm = 0;
    for (int s = 0; s < restarts; ++s) {
        T x[4], y[4], z[4];
        St st = (St)(s % 4);   // uniform, close, cancel, ties (no underflow or overflow here)
        make_case<T>(r, op, st, x, y);
        core(op, x, y, z);
        Judge<T> j = judge(op, x, y, z);
        long double cur = j.normalized_in && j.finite ? j.ratio : 0;
        for (long it = 0; it < iters; ++it) {
            T nx[4], ny[4];
            std::copy(x, x + 4, nx);
            std::copy(y, y + 4, ny);
            if (!mutate(r, op, nx, ny)) continue;
            core(op, nx, ny, z);
            const Judge<T> k = judge(op, nx, ny, z);
            if (!k.finite) continue;
            if (!k.normalized_out) {
                ++notnorm;
                if (notnorm <= 3) std::printf("NOT NORMALIZED: %s\n", request(op, fmt, nx, ny, "climb").c_str());
            }
            const int P = std::numeric_limits<T>::digits;
            if (k.v < std::ldexp((long double)std::numeric_limits<T>::min(), 4 * P + 4)) continue;
            if (k.ratio >= cur) {
                cur = k.ratio;
                std::copy(nx, nx + 4, x);
                std::copy(ny, ny + 4, y);
            }
        }
        if (cur > best_all) {
            best_all = cur;
            best_line = request(op, fmt, x, y, "climb:" + std::to_string(s));
        }
        std::printf("restart %d (%s): %.5Lg\n", s, st_names[(int)st], cur);
    }
    std::printf("op %s format %s: climb best |z - v|/(u^4|v|) = %.5Lg, not-normalized seen %ld\n  %s\n",
                op_name(op, false), fmt, best_all, notnorm, best_line.c_str());
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::fprintf(stderr, "see the comment at the top of hw4.cpp\n");
        return 2;
    }
    const std::string mode = argv[1];
    if (mode == "run") {
        std::string line;
        while (std::getline(std::cin, line)) {
            if (line.empty() || line[0] == '#') {
                std::printf("%s\n", line.c_str());
                continue;
            }
            if (line.find(" binary32 ") != std::string::npos) run_line<float>(line);
            else run_line<double>(line);
        }
        return 0;
    }
    const Op op = parse_op(argv[2]);
    const std::string fmt = argv[3];
    const bool f32 = fmt == "binary32";
    if (mode == "rand") {
        const long count = std::atol(argv[5]);
        const uint64_t seed = std::strtoull(argv[6], nullptr, 10);
        if (f32) stats_run<float>(op, "binary32", argv[4], count, seed);
        else stats_run<double>(op, "binary64", argv[4], count, seed);
    } else if (mode == "climb") {
        const long iters = std::atol(argv[4]);
        const int restarts = std::atoi(argv[5]);
        const uint64_t seed = std::strtoull(argv[6], nullptr, 10);
        if (f32) climb<float>(op, "binary32", iters, restarts, seed);
        else climb<double>(op, "binary64", iters, restarts, seed);
    } else if (mode == "lines") {
        const std::string stratum = argv[4];
        const long count = std::atol(argv[5]);
        Rng r(std::strtoull(argv[6], nullptr, 10));
        const bool isfull = argc > 7 && std::string(argv[7]) == "full";
        int si = 0;
        for (long n = 0; n < count; ++n) {
            St st = stratum == "mixed" ? (St)((si++) % 6) : St::uniform;
            if (stratum != "mixed")
                for (int k = 0; k < 6; ++k)
                    if (stratum == st_names[k]) st = (St)k;
            if (f32) {
                float x[4], y[4];
                make_case<float>(r, op, st, x, y);
                if (!normalized(x) || (op != Op::sqr && !normalized(y))) continue;
                std::printf("%s\n", request(op, "binary32", x, y, std::string(st_names[(int)st]) + ":" + std::to_string(n), isfull).c_str());
            } else {
                double x[4], y[4];
                make_case<double>(r, op, st, x, y);
                if (!normalized(x) || (op != Op::sqr && !normalized(y))) continue;
                std::printf("%s\n", request(op, "binary64", x, y, std::string(st_names[(int)st]) + ":" + std::to_string(n), isfull).c_str());
            }
        }
    }
    return 0;
}
