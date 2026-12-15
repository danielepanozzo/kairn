// Step E2: for every step of add44 and every ordered pair of live registers (A, B), which relations
// hold on every case: |B| <= |A|, mag B <= mag A, |B| < 2^(v(A)+1) (v the 2-adic valuation; the
// exactness criterion of Fast2Sum proved in rocq/E4Gate5.v, now proofs/theories/Add44Gate5.v, fs_exact_grid), |B| < 2^v(A), A = RN(A+B),
// |B| <= ulp A, |B| <= ulp(A)/2, |B| <= u|A|; and which Fast2Sum gates were inexact.
//   e2rel P N [G [seed]]     (c++ -std=c++20 -O2 -o e2rel e2rel.cpp)
#include "e2net.hpp"

int main(int argc, char** argv) {
    P = argc > 1 ? atoi(argv[1]) : 5;
    long long N = argc > 2 ? atoll(argv[2]) : 1000000;
    G = argc > 3 ? atoi(argv[3]) : 3;
    R.seed(argc > 4 ? atoll(argv[4]) : 1);
    static long long viol[32][8][8][NREL];
    memset(viol, 0, sizeof viol);
    long long fs_inexact[31] = {0}, notnorm = 0, cases = 0;
    bool dead[32][8];
    memset(dead, 0, sizeof dead);
    for (int t = 0; t < 31; ++t) {
        for (int k = 0; k < 8; ++k) dead[t + 1][k] = dead[t][k];
        if (NET[t].k == PL) dead[t + 1][NET[t].j] = true;
    }
    Reg regs[32];
    bool fse[31];
    I dr[4];
    for (long long n = 0; n < N; ++n) {
        I x[4], y[4];
        gen(x, y);
        if (!normalized(x) || !normalized(y)) continue;
        ++cases;
        run(x, y, regs, fse, dr);
        for (int t = 0; t < 31; ++t) fs_inexact[t] += !fse[t];
        I z[4] = {regs[31][0], regs[31][1], regs[31][2], regs[31][3]};
        notnorm += !normalized(z);
        for (int t = 0; t <= 31; ++t)
            for (int a = 0; a < 8; ++a)
                for (int b = 0; b < 8; ++b) {
                    if (a == b || dead[t][a] || dead[t][b]) continue;
                    for (int k = 0; k < NREL; ++k) viol[t][a][b][k] += !rel(k, regs[t][a], regs[t][b]);
                }
    }
    printf("p=%d cases=%lld notnorm=%lld\n", P, cases, notnorm);
    for (int t = 0; t < 31; ++t)
        if (fs_inexact[t]) printf("gate %d (S%d) inexact %lld\n", t, t + 1, fs_inexact[t]);
    const char* nm = "abcdefgh";
    for (int t = 0; t <= 31; ++t) {
        printf("after S%d", t);
        if (t > 0) printf(" [%s %c %c]", NET[t - 1].k == TS ? "TS" : NET[t - 1].k == FS ? "FS" : "PL", nm[NET[t - 1].i], nm[NET[t - 1].j]);
        printf(":\n");
        for (int a = 0; a < 8; ++a)
            for (int b = 0; b < 8; ++b) {
                if (a == b || dead[t][a] || dead[t][b]) continue;
                std::string s;
                for (int k = 0; k < NREL; ++k)
                    if (viol[t][a][b][k] == 0) s += std::string(" ") + RN_[k];
                if (!s.empty()) printf("   (%c,%c):%s\n", nm[a], nm[b], s.c_str());
            }
    }
}
