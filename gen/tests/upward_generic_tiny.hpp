// An emulated IEEE binary format of precision p and maximal exponent emax, both runtime parameters,
// with Flocq's convention (proofs/gen/Upward4Statements.v): emin = 3 - emax - p is the exponent of
// the least subnormal eta = 2^emin, and the largest finite number is Omega = (2^p - 1) 2^(emax - p).
// In gen/kairn_gen/interp.py's notation the format is fp:p:emin:(emax - p). Every datum: +-0,
// subnormals, normals, +-inf and NaN (one NaN: no payload, as interp.py's).
//
// A value is a double holding the number exactly (every number of the small formats here is one; NaN
// and the infinities are the double's). The operations rounded upward (add, sub, mul, fma, fms)
// compute the exact result, or a double and its exact error, with the double's operations rounded to
// nearest (the caller keeps the mode to nearest), then round it upward to the format with IEEE
// overflow: an exact result above Omega is +inf, one below -Omega is -Omega. The sign of an exact zero
// is IEEE 754's under rounding upward (+0 for a cancellation, -0 + -0 = -0, a product's sign the
// product of the signs, a negative result above -eta is -0); NaN for a NaN operand, inf - inf, 0 * inf
// and an infinite product plus the opposite infinity. Comparisons, abs and neg are the double's,
// exact. Checked against interp.py on every pair (and every triple for fma) of small formats by
// experiments/upward-generic/cpp/tiny_crosscheck.cpp and tiny_crosscheck.py. Used by the runner of
// the generic kernels (upward_generic_runner.cpp) and by the experiment's tools (check_tiny.cpp).
//
// Limits: 1 <= p <= 26 (a product of two numbers is a double), and the numbers span at most 52 bits
// (2 emax + p <= 54, so that a sum of two is a double); set_format refuses the rest.
#pragma once

#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

namespace tiny {

struct Format {
    int p = 0, emax = 0, emin = 0;   // emin = 3 - emax - p: the exponent of eta
    double omega = 0, eta = 0;
    int qmax() const { return emax - p; }
    std::string name() const { return "fp:" + std::to_string(p) + ":" + std::to_string(emin) + ":" + std::to_string(qmax()); }
};

inline thread_local Format F;

inline double pow2(int k) {   // 2^k for a normal double
    return std::bit_cast<double>(static_cast<std::uint64_t>(k + 1023) << 52);
}

inline void set_format(int p, int emax) {
    if (p < 1 || p > 26 || emax <= p || 2 * emax + p > 54)
        throw std::runtime_error("tiny::set_format: needs 1 <= p <= 26, p < emax and 2 emax + p <= 54");
    F.p = p;
    F.emax = emax;
    F.emin = 3 - emax - p;
    F.eta = pow2(F.emin);
    F.omega = (std::ldexp(1.0, p) - 1) * pow2(emax - p);
}

inline constexpr double INF = std::numeric_limits<double>::infinity();

// RU(s + e) in the format, for a finite double s and the exact error e of the operation that gave it
// (|e| at most half an ulp of s, or 0); with ov, IEEE overflow, without it the rounding with an
// unbounded exponent (Flocq's round ... Zceil on FLT_exp, ru_real).
template <bool ov>
inline double ru(double s, double e) {
    if (s == 0) return s;   // then e == 0: an exact zero, its sign the operation's
    const int E = static_cast<int>((std::bit_cast<std::uint64_t>(s) >> 52) & 0x7ff) - 1023;   // s is normal
    const int q = E - F.p + 1 > F.emin ? E - F.p + 1 : F.emin;
    const double m = s * pow2(-q);   // exact
    double c = std::ceil(m);
    if (c == m && e > 0) c += 1;
    const double r = c * pow2(q);   // exact; ceil of a negative m above -1 is -0
    if constexpr (ov) {
        if (r > F.omega) return INF;
        if (r < -F.omega) return -F.omega;
    }
    return r;
}

inline double add_ru(double a, double b) {
    const double s = a + b;   // exact for finite operands (the format's numbers span at most 52 bits)
    if (!std::isfinite(s)) return s;   // NaN, inf - inf, an infinite operand
    return ru<true>(s, 0);
}
inline double sub_ru(double a, double b) { return add_ru(a, -b); }
inline double mul_ru(double a, double b) {
    const double s = a * b;   // exact: at most 2p <= 52 bits
    if (!std::isfinite(s)) return s;   // NaN, 0 * inf, an infinite operand
    return ru<true>(s, 0);
}
// RU(a b + c) with one rounding.
inline double fma_ru(double a, double b, double c) {
    if (!(std::isfinite(a) && std::isfinite(b) && std::isfinite(c))) return std::fma(a, b, c);   // IEEE's specials
    const double pr = a * b;   // exact
    const double s = pr + c;
    const double bb = s - pr;
    const double e = (pr - (s - bb)) + (c - bb);   // TwoSum: pr + c = s + e exactly
    return ru<true>(s, e);
}
inline double fms_ru(double a, double b, double c) { return fma_ru(a, b, -c); }

// The next number above x (IEEE nextUp) in the format.
inline double succ(double x) {
    if (x != x) return x;
    if (x == INF) return x;
    if (x == -INF) return -F.omega;
    if (x == 0) return F.eta;
    if (x < 0) {
        // -(pred |x|)
        const double a = -x;
        const int E = static_cast<int>((std::bit_cast<std::uint64_t>(a) >> 52) & 0x7ff) - 1023;
        int q = E - F.p + 1 > F.emin ? E - F.p + 1 : F.emin;
        double m = a * pow2(-q);
        if (m == std::ldexp(1.0, F.p - 1) && q > F.emin) return -((2 * m - 1) * pow2(q - 1));
        return -((m - 1) * pow2(q));
    }
    const int E = static_cast<int>((std::bit_cast<std::uint64_t>(x) >> 52) & 0x7ff) - 1023;
    const int q = E - F.p + 1 > F.emin ? E - F.p + 1 : F.emin;
    const double r = (x * pow2(-q) + 1) * pow2(q);
    return r > F.omega ? INF : r;
}
inline double pred(double x) { return -succ(-x); }

// Whether x is a number of the format (infinities and NaN count).
inline bool member(double x) {
    if (!std::isfinite(x) || x == 0) return true;
    return ru<false>(x, 0) == x && std::fabs(x) <= F.omega;
}

// Every finite number of the format, ascending, -0 and +0 included (-0 first).
inline std::vector<double> finite_values() {
    std::vector<double> pos;
    for (int q = F.emin; q <= F.qmax(); ++q) {
        const long lo = q == F.emin ? 1 : (1L << (F.p - 1));
        for (long m = lo; m < (1L << F.p); ++m) pos.push_back(static_cast<double>(m) * pow2(q));
    }
    std::vector<double> out;
    for (auto it = pos.rbegin(); it != pos.rend(); ++it) out.push_back(-*it);
    out.push_back(-0.0);
    out.push_back(0.0);
    for (double v : pos) out.push_back(v);
    return out;
}

// The scaled integer of a finite number: x / eta (exact).
inline long long units(double x) { return static_cast<long long>(x * pow2(-F.emin)); }

// A limb as interp.py writes it: a C99 hexadecimal literal, inf, -inf or nan.
inline std::string text(double x) {
    if (x != x) return "nan";
    if (x == INF) return "inf";
    if (x == -INF) return "-inf";
    char buf[64];
    std::snprintf(buf, sizeof buf, "%a", x);
    return buf;
}

// The scalar arithmetic of ug::NumbersOps on this format.
struct Arith {
    using S = double;
    // Never inlined: a kernel that flattens its calls (the printed kernels', with GCC from
    // K = KAIRN_UPWARD_FLATTEN_FROM) would otherwise inline the emulation at each of its thousands of
    // operations (GCC 16: the tests' runner at K = 8 in minutes).
    __attribute__((noinline)) static double add(double a, double b) { return add_ru(a, b); }
    __attribute__((noinline)) static double sub(double a, double b) { return sub_ru(a, b); }
    __attribute__((noinline)) static double mul(double a, double b) { return mul_ru(a, b); }
    __attribute__((noinline)) static double fma(double a, double b, double c) { return fma_ru(a, b, c); }
    __attribute__((noinline)) static double fms(double a, double b, double c) { return fms_ru(a, b, c); }
    static double omega() { return F.omega; }
    static void barrier(double&) {}
};

}  // namespace tiny
