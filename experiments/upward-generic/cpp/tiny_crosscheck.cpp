// tiny.hpp against gen/kairn_gen/interp.py: prints every operation of the format on every datum (pairs
// for add, sub, mul and the comparisons; triples for fma and fms), one line each, "op a b [c] r";
// tiny_crosscheck.py recomputes each with interp.py and compares.
// Usage: tiny_crosscheck P EMAX [triples: 0 or 1]
#include <cstdio>
#include <cstdlib>
#include <vector>

#include "upward_generic_tiny.hpp"   // gen/tests/ since step G5

int main(int argc, char** argv) {
    if (argc < 3) return 2;
    tiny::set_format(std::atoi(argv[1]), std::atoi(argv[2]));
    const bool triples = argc < 4 || std::atoi(argv[3]) != 0;
    std::vector<double> v = tiny::finite_values();
    v.push_back(tiny::INF);
    v.push_back(-tiny::INF);
    v.push_back(std::numeric_limits<double>::quiet_NaN());
    std::printf("format %s\n", tiny::F.name().c_str());
    for (double a : v) {
        std::printf("member %s %d\n", tiny::text(a).c_str(), tiny::member(a) ? 1 : 0);
        std::printf("succ %s %s\n", tiny::text(a).c_str(), tiny::text(tiny::succ(a)).c_str());
        std::printf("pred %s %s\n", tiny::text(a).c_str(), tiny::text(tiny::pred(a)).c_str());
        for (double b : v) {
            const auto ta = tiny::text(a), tb = tiny::text(b);
            std::printf("add %s %s %s\n", ta.c_str(), tb.c_str(), tiny::text(tiny::add_ru(a, b)).c_str());
            std::printf("sub %s %s %s\n", ta.c_str(), tb.c_str(), tiny::text(tiny::sub_ru(a, b)).c_str());
            std::printf("mul %s %s %s\n", ta.c_str(), tb.c_str(), tiny::text(tiny::mul_ru(a, b)).c_str());
            std::printf("lt %s %s %d\n", ta.c_str(), tb.c_str(), a < b ? 1 : 0);
            std::printf("le %s %s %d\n", ta.c_str(), tb.c_str(), a <= b ? 1 : 0);
            std::printf("eq %s %s %d\n", ta.c_str(), tb.c_str(), a == b ? 1 : 0);
            if (!triples) continue;
            for (double c : v) {
                const auto tc = tiny::text(c);
                std::printf("fma %s %s %s %s\n", ta.c_str(), tb.c_str(), tc.c_str(), tiny::text(tiny::fma_ru(a, b, c)).c_str());
                std::printf("fms %s %s %s %s\n", ta.c_str(), tb.c_str(), tc.c_str(), tiny::text(tiny::fms_ru(a, b, c)).c_str());
            }
        }
    }
    return 0;
}
