// Step E2: is the tail of add44 (S24 to S31) a renormalizer of any five numbers a, b, c, d, e with the
// relations seen before S24? mode bit 0: |b| <= ulp(a) (else |b| < 2^v(a)); bit 1: |d| <= ulp(c) (else
// |d| < 2^v(c)); b = RN(b + c) and d = RN(d + e) always; bits 2, 3, 4, 5, 6: further relations, by
// rejection (see the code). Counts the inexact Fast2Sums and the results not normalized.
//   e2chain P N mode seed     (c++ -std=c++20 -O2 -o e2chain e2chain.cpp)
#include "e2net.hpp"
static I rnd_below(I lim_excl) {   // random format number with |t| < lim_excl (lim a power of 2), may be 0
    if (R() % 10 == 0) return 0;
    int E = mag(lim_excl) - 1;  // lim = 2^E
    int e = E - 1 - (int)(R() % (P + 4));
    I t;
    int c = R() % 6;
    if (c == 0) t = pw(e);
    else if (c == 1) t = lim_excl - pw(E - P);   // largest below lim
    else t = make(e, rand_mant(), false);
    if (absI(t) >= lim_excl) t = lim_excl - pw(E - P);
    return (R() % 2) ? -t : t;
}
static I strong_tail(I a) {   // t with a = RN(a + t)
    if (a == 0) return 0;
    for (int k = 0; k < 40; ++k) {
        I t;
        int c = R() % 8;
        if (c == 0) t = ulp(a) / 2;
        else if (c == 1) t = ulp(a) / 4;
        else if (c == 2) t = 0;
        else t = rnd_below(ulp(a));
        if (R() % 2) t = -t;
        if (rn(a + t) == a) return t;
    }
    return 0;
}
static I shew_tail(I a, int mode) {   // |t| < 2^v(a)   (mode 1: |t| <= ulp(a))
    if (a == 0) return 0;
    for (int k = 0; k < 40; ++k) {
        I t = rnd_below(mode ? 2 * ulp(a) : pw(val(a)));
        if (mode ? absI(t) <= ulp(a) : absI(t) < pw(val(a))) return t;
    }
    return 0;
}
int main(int argc, char** argv) {
    P = atoi(argv[1]); long long N = atoll(argv[2]); int mode = atoi(argv[3]); R.seed(atoll(argv[4]));
    long long cases = 0, inex = 0, notn = 0; long long inexg[8] = {0};
    for (long long n = 0; n < N; ++n) {
        I a = make(0, rand_mant(), false);
        if (R() % 4 == 0) a = pw(0);
        if (R() % 4 == 0) a = make(0, ((I)1 << (P-1)) | (I)(R() % 4), false);
        I b = shew_tail(a, mode & 1), c = strong_tail(b), d = shew_tail(c, (mode >> 1) & 1), e = strong_tail(d);
        if (mode & 4) { if (!(rel(R_SHEW, b, d))) continue; }          // b SHEW d
        if (mode & 8) { if (!(rel(R_STRONG, a, c) && rel(R_STRONG, a, d) && rel(R_STRONG, a, e) && rel(R_STRONG, b, e))) continue; }
        if (mode & 16) { if (!(rel(R_SHEW, c, e))) continue; }
        if (mode & 32) { if (!(rel(R_ULP1, b, d))) continue; }
        if (mode & 64) { if (!(absI(b) <= ulp(a) || rn(a + b) == a + b)) continue; }
        I r[5] = {a, b, c, d, e};
        const int g[8][3] = {{FS,0,1},{FS,2,3},{FS,1,2},{PL,3,4},{FS,0,1},{FS,2,3},{FS,1,2},{FS,2,3}};
        bool bad = false;
        for (int t = 0; t < 8; ++t) {
            I A = r[g[t][1]], B = r[g[t][2]], s, ee;
            if (g[t][0] == PL) { r[g[t][1]] = rn(A + B); r[g[t][2]] = 0; continue; }
            fast_two_sum(A, B, s, ee);
            if (s + ee != A + B) { bad = true; inexg[t]++; }
            r[g[t][1]] = s; r[g[t][2]] = ee;
        }
        ++cases; inex += bad;
        if (!bad) notn += !normalized(r);
    }
    printf("p=%d mode=%d cases %lld inexact %lld notnormalized %lld\n", P, mode, cases, inex, notn);
    for (int t = 0; t < 8; ++t) if (inexg[t]) printf("  tail gate %d inexact %lld\n", t, inexg[t]);
}
