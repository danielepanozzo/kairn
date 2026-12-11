// The kernels of the round-up interval of K limbs printed from their description
// (include/kairn/gen/upward_generic.hpp; docs/developer/design/upward-k.md, "Any number of limbs"), at
// K = UG_K limbs, as a runner for test_upward_generic_cxx.py: request lines "KERNEL FORMAT FORM
// limbs..." on standard input, each written back completed with " -> " and the output limbs zu0 zn0
// zu1 zn1 ... (C's %a; "nan" for a NaN). The input limbs are those of x, then of y for a kernel of two
// states, then t, pair by pair (xu0 xn0 xu1 xn1 ...).
//
// KERNEL: add, sub, neg, add_num, mul, mul_num, sqr, mul_special (the functions of Kernels<Ops, K>).
// FORMAT: binary64, binary32, or fp:P:QMIN:QMAX, the emulated format of upward_generic_tiny.hpp of
// precision P and maximal exponent QMAX + P (Flocq's emax). FORM: register (RegOps, binary64; RegOpsF,
// binary32) or numbers (NumbersOps of the hardware arithmetic, or of tiny::Arith). The kernels of the
// hardware formats run under the rounding mode upward, a kairn::upward::Scope around each; the
// emulated arithmetic under rounding to nearest, its rule.
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <optional>
#include <sstream>
#include <string>
#include <vector>

#include "kairn/upward.hpp"
#if UG_K == 4
#include "kairn/upward4.hpp"
#endif
#include "kairn/gen/upward_generic.hpp"
#include "upward_generic_tiny.hpp"

#ifndef UG_K
#error "compile with -DUG_K=K, the number of limbs"
#endif
constexpr int K = UG_K;
namespace ugp = kairn::gen::upward_generic;

static bool two_states(const std::string& k) { return k == "add" || k == "sub" || k == "mul" || k == "mul_special"; }
static bool with_number(const std::string& k) { return k == "add_num" || k == "mul_num"; }

template <class Ops, bool upward>
static bool run(const std::string& kern, const std::vector<double>& in, std::vector<double>& out) {
    using KK = ugp::Kernels<Ops, K>;
    using S = typename Ops::S;
    typename KK::St x{}, y{};
    const std::size_t want = 2 * K + (two_states(kern) ? 2 * K : 0) + (with_number(kern) ? 1 : 0);
    if (in.size() != want) return false;
    for (int i = 0; i < K; ++i) x[i] = Ops::make(static_cast<S>(in[2 * i]), static_cast<S>(in[2 * i + 1]));
    if (two_states(kern))
        for (int i = 0; i < K; ++i) y[i] = Ops::make(static_cast<S>(in[2 * K + 2 * i]), static_cast<S>(in[2 * K + 2 * i + 1]));
    const S t = with_number(kern) ? static_cast<S>(in[2 * K]) : S(0);
    typename KK::St z{};
    {
        std::optional<kairn::upward::Scope> scope;
        if constexpr (upward) scope.emplace();
        if (kern == "add") z = KK::add(x, y);
        else if (kern == "sub") z = KK::sub(x, y);
        else if (kern == "neg") z = KK::neg(x);
        else if (kern == "add_num") z = KK::add_num(x, t);
        else if (kern == "mul") z = KK::mul(x, y);
        else if (kern == "mul_num") z = KK::mul_num(x, t);
        else if (kern == "sqr") z = KK::sqr(x);
        else if (kern == "mul_special") z = KK::mul_special(x, y);
        else return false;
    }
    for (int i = 0; i < K; ++i) {
        out.push_back(static_cast<double>(Ops::upper(z[i])));
        out.push_back(static_cast<double>(Ops::nlower(z[i])));
    }
    return true;
}

#if UG_K == 4
// FORM shipped (binary64, K = 4): the shipped kernels of include/kairn/upward4.hpp in the form the
// build chooses, the same request: the test compares them with the template's, line by line.
static bool shipped(const std::string& kern, const std::vector<double>& in, std::vector<double>& out) {
    namespace sh = kairn::gen::upward;
    using P = sh::pair<double>;
    const std::size_t want = 8 + (two_states(kern) ? 8 : 0) + (with_number(kern) ? 1 : 0);
    if (in.size() != want) return false;
    P x[4], y[4], z[4];
    for (int i = 0; i < 4; ++i) {
        x[i] = sh::pair_make(in[2 * i], in[2 * i + 1]);
        y[i] = two_states(kern) ? sh::pair_make(in[8 + 2 * i], in[8 + 2 * i + 1]) : x[i];
    }
    const double t = with_number(kern) ? in[8] : 0.0;
    {
        kairn::upward::Scope scope;
        if (kern == "add") sh::upward_add_4(x[0], x[1], x[2], x[3], y[0], y[1], y[2], y[3], z[0], z[1], z[2], z[3]);
        else if (kern == "sub") sh::upward_sub_4(x[0], x[1], x[2], x[3], y[0], y[1], y[2], y[3], z[0], z[1], z[2], z[3]);
        else if (kern == "neg") sh::upward_neg_4(x[0], x[1], x[2], x[3], z[0], z[1], z[2], z[3]);
        else if (kern == "add_num") sh::upward_add_num_4(x[0], x[1], x[2], x[3], t, z[0], z[1], z[2], z[3]);
        else if (kern == "mul") sh::upward_mul_4(x[0], x[1], x[2], x[3], y[0], y[1], y[2], y[3], z[0], z[1], z[2], z[3]);
        else if (kern == "mul_num") sh::upward_mul_num_4(x[0], x[1], x[2], x[3], t, z[0], z[1], z[2], z[3]);
        else if (kern == "sqr") sh::upward_sqr_4(x[0], x[1], x[2], x[3], z[0], z[1], z[2], z[3]);
        else if (kern == "mul_special")
            sh::upward_mul_special_4(x[0], x[1], x[2], x[3], y[0], y[1], y[2], y[3], z[0], z[1], z[2], z[3]);
        else return false;
    }
    for (int i = 0; i < 4; ++i) {
        out.push_back(sh::pair_upper(z[i]));
        out.push_back(sh::pair_nlower(z[i]));
    }
    return true;
}
#endif

static std::string limb(double v) {
    if (v != v) return "nan";
    char buf[64];
    std::snprintf(buf, sizeof buf, "%a", v);
    return buf;
}

int main() {
    std::string line, last_tiny;
    while (std::getline(std::cin, line)) {
        if (line.empty()) continue;
        std::istringstream ws(line);
        std::string kern, fmt, form, w;
        ws >> kern >> fmt >> form;
        std::vector<double> in, out;
        while (ws >> w) in.push_back(std::strtod(w.c_str(), nullptr));
        bool ok = false;
        if (fmt == "binary64" && form == "numbers") {
            ok = run<ugp::NumbersOps<ugp::HardArith<double>>, true>(kern, in, out);
        } else if (fmt == "binary64" && form == "register") {
            ok = run<ugp::RegOps, true>(kern, in, out);
#if UG_K == 4
        } else if (fmt == "binary64" && form == "shipped") {
            ok = shipped(kern, in, out);
#endif
        } else if (fmt == "binary32" && form == "register") {
            ok = run<ugp::RegOpsF, true>(kern, in, out);
        } else if (fmt == "binary32" && form == "numbers") {
            ok = run<ugp::NumbersOps<ugp::HardArith<float>>, true>(kern, in, out);
        } else if (fmt.rfind("fp:", 0) == 0 && form == "numbers") {
            int p = 0, qmin = 0, qmax = 0;
            if (std::sscanf(fmt.c_str(), "fp:%d:%d:%d", &p, &qmin, &qmax) == 3 && 3 - (qmax + p) - p == qmin) {
                if (fmt != last_tiny) {
                    tiny::set_format(p, qmax + p);
                    last_tiny = fmt;
                }
                ok = run<ugp::NumbersOps<tiny::Arith>, false>(kern, in, out);
            }
        }
        if (!ok) {
            std::fprintf(stderr, "upward_generic_runner: refused: %s\n", line.c_str());
            return 2;
        }
        std::string s = line + " ->";
        for (double v : out) s += " " + limb(v);
        std::puts(s.c_str());
    }
    return 0;
}
