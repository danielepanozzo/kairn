// Step E2: under an input invariant W (0: normalized, x_i = RN(x_i + x_(i+1)); 1: |x_(i+1)| <= ulp x_i;
// 4: |x_(i+1)| <= ulp(x_i)/2; 6: |x_(i+1)| < ulp x_i), which exactness condition holds at each
// Fast2Sum gate of add44 (|B| < 2^(v(A)+1), |B| <= |A|, mag B <= mag A, A + B representable), whether
// the result keeps W and the strong invariant, and the largest errors.
//   e2crit P N W seed     (c++ -std=c++20 -O2 -o e2crit e2crit.cpp)
#include "e2net.hpp"
static int WM = 1;
static bool wrel(I A, I B) {
    if (A == 0) return B == 0;
    if (B == 0) return true;
    switch (WM) { case 0: return rn(A + B) == A; case 1: return absI(B) <= ulp(A); case 4: return 2 * absI(B) <= ulp(A); case 6: return absI(B) < ulp(A); }
    return false;
}
static bool wok(const I* z) { for (int i = 0; i < 3; ++i) if (!wrel(z[i], z[i + 1])) return false; return true; }
static I wtail(I a) {
    if (a == 0) return 0;
    for (int tries = 0; tries < 60; ++tries) {
        int c = R() % 12; I t;
        if (c == 0) return 0;
        if (c == 1) t = (WM==6? ulp(a) - pw(mag(a)-2*P) : ulp(a)); else if (c == 2) t = ulp(a) / 2; else if (c == 3) t = ulp(a) - pw(mag(a) - 2 * P - 1);
        else { int gap = R() % (G + 1); int e = mag(a) - P - gap; t = make(e - 1 + (R()%2), rand_mant(), false); if (R()%4==0) t = pw(e - 1); }
        t = rn(t); if (R() % 2) t = -t;
        if (wrel(a, t)) return t;
    }
    return 0;
}
int main(int argc, char** argv) {
    P = atoi(argv[1]); long long N = atoll(argv[2]); WM = atoi(argv[3]); R.seed(atoll(argv[4])); G = 3;
    long long outW=0, outS=0; long double wA=0, wR=0; long long cases=0, crit[31]={0}, ord[31]={0}, sumex[31]={0}, none[31]={0}, inex[31]={0}, magc[31]={0};
    Reg r[32]; bool fse[31]; I dr[4];
    for (long long n = 0; n < N; ++n) {
        I x[4], y[4]; gen(x, y);
        for (I* v : {x, y}) for (int i = 1; i < 4; ++i) if (R() % 2 == 0) { v[i] = wtail(v[i - 1]); for (int j = i + 1; j < 4; ++j) v[j] = wtail(v[j - 1]); break; }
        if (!wok(x) || !wok(y)) continue;
        ++cases; run(x, y, r, fse, dr);
        { I z[4] = {r[31][0], r[31][1], r[31][2], r[31][3]}; outW += !wok(z); outS += !normalized(z);
          I v = x[0]+x[1]+x[2]+x[3]+y[0]+y[1]+y[2]+y[3]; I err = absI(z[0]+z[1]+z[2]+z[3]-v);
          I m2 = absI(x[0])+absI(x[1])+absI(x[2])+absI(x[3])+absI(y[0])+absI(y[1])+absI(y[2])+absI(y[3]);
          if (m2) wA = std::max(wA, std::ldexp((long double)err/(long double)m2, 4*P)); if (v) wR = std::max(wR, std::ldexp((long double)err/(long double)absI(v), 4*P)); }
        for (int t = 0; t < 31; ++t) if (NET[t].k == FS) {
            I A = r[t][NET[t].i], B = r[t][NET[t].j];
            bool c = rel(R_CRIT, A, B), o = rel(R_ORD, A, B) || A == 0, m = rel(R_MAG, A, B), se = rn(A + B) == A + B;
            crit[t] += !c; ord[t] += !o; magc[t] += !m; sumex[t] += (!c && !o && se); none[t] += (!c && !o && !se); inex[t] += !fse[t];
        }
    }
    printf("p=%d W=%d cases %lld outNotW %lld outNotStrong %lld err/u4(sum|limbs|) %.4Lg err/u4|v| %.4Lg\n", P, WM, cases, outW, outS, wA, wR);
    for (int t = 0; t < 31; ++t) if (NET[t].k == FS) printf("  S%-2d notCRIT %lld notORD %lld notMAG %lld (neither, sum exact %lld; neither, sum inexact %lld) inexact %lld\n", t+1, crit[t], ord[t], magc[t], sumex[t], none[t], inex[t]);
}
