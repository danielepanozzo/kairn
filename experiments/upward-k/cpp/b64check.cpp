// The guarded k-limb sum and product in binary64 on the hardware, rounding upward: a second
// implementation for the binary64 cases of py/w1/counterexamples.py (which runs it with --hw).
// The networks are traced from the reference model (py/w1/gen_b64.py, every line one IEEE
// operation); the test and the passes are written here as upk.safe does them. Build (from the
// repository's root; the generated header is not committed):
//   python3 experiments/upward-k/py/w1/gen_b64.py > <dir>/b64_unrolled.hpp
//   c++ -std=c++20 -O2 -ffp-contract=off -frounding-math -I<dir> experiments/upward-k/cpp/b64check.cpp -o <dir>/b64check
// Input lines: "sum k m x_0..x_{k-1} y_0..y_{k-1}" (m = k - 1 or k - 2) or "mul k x.. y..", hex floats.
// Output per line: the network's limbs, "|", the guarded limbs, "|", the path (0 canonical as
// computed; n after n passes; k - 1 the two-limb normalization, k = 3, 4), all hex floats.
#include <cfenv>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <initializer_list>

#include "b64_unrolled.hpp"

#pragma STDC FENV_ACCESS ON

template <int K>
static bool canonical(const double* z) {
    for (int i = 0; i + 1 < K; ++i)
        if (z[i] + z[i + 1] != z[i]) return false;
    return true;
}

template <int K>
static int run(const char* op, int m, const double* x, const double* y, double* z, double* zs) {
    if (std::strcmp(op, "mul") == 0) kup::Net<K>::mul(x, y, z);
    else if (m == K - 1) kup::Net<K>::add(x, y, z);
    else kup::Net<K>::add_m2(x, y, z);
    for (int i = 0; i < K; ++i) zs[i] = z[i];
    if (canonical<K>(zs)) return 0;
    const int passes = K - 2 > 1 ? K - 2 : 1;
    double w[K];
    for (int n = 1; n <= passes; ++n) {
        kup::Net<K>::renorm(zs, zs, w);
        for (int i = 0; i < K; ++i) zs[i] = w[i];
        if (canonical<K>(zs)) return n;
    }
    kup::Net<K>::fallback(zs, zs, w);
    for (int i = 0; i < K; ++i) zs[i] = w[i];
    return passes + 1;
}

int main() {
    if (std::fesetround(FE_UPWARD) != 0) return 2;
    char op[16];
    while (std::scanf("%15s", op) == 1) {
        int k, m = -1;
        if (std::scanf("%d", &k) != 1) return 1;
        if (std::strcmp(op, "sum") == 0 && std::scanf("%d", &m) != 1) return 1;
        double x[4], y[4], z[4], zs[4];
        char tok[64];
        for (double* v : {x, y})
            for (int i = 0; i < k; ++i) {
                if (std::scanf("%63s", tok) != 1) return 1;
                v[i] = std::strtod(tok, nullptr);   // exact for hex floats in any rounding mode
            }
        int path;
        if (k == 2) path = run<2>(op, m, x, y, z, zs);
        else if (k == 3) path = run<3>(op, m, x, y, z, zs);
        else if (k == 4) path = run<4>(op, m, x, y, z, zs);
        else return 1;
        for (int i = 0; i < k; ++i) std::printf("%a ", z[i]);
        std::printf("| ");
        for (int i = 0; i < k; ++i) std::printf("%a ", zs[i]);
        std::printf("| %d\n", path);
    }
    return 0;
}
