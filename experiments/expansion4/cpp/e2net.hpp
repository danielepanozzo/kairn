// Step E2 (README, "Step E2"): the sum network add44 as a register machine on a format of precision P
// without underflow (FLX), rounding to nearest, ties to even, in exact fixed point (__int128 counts of
// 2^U); a random generator of normalized four-limb numbers (ties, boundaries, cancellation at every
// level); candidate relations between two registers. Shared by e2rel.cpp, e2crit.cpp, e2tail.cpp.
// EXPERIMENT: nothing here is shipped.
#pragma once
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <string>
#include <vector>
#include <array>
#include <algorithm>

using I = __int128;
static int P = 5;
static const int U = -112;

static inline I absI(I a) { return a < 0 ? -a : a; }
static inline int msb(I a) {
    const unsigned long long hi = (unsigned long long)(a >> 64), lo = (unsigned long long)a;
    return hi ? 127 - __builtin_clzll(hi) : 63 - __builtin_clzll(lo);
}
static inline int mag(I a) { return msb(absI(a)) + U + 1; }   // 2^(mag-1) <= |a| < 2^mag
static inline int val(I a) { I m = absI(a); int t = 0; while (((m >> t) & 1) == 0) ++t; return t + U; }
static inline I pw(int e) { return (I)1 << (e - U); }
static inline I rn(I x) {
    if (x == 0) return 0;
    const I a = absI(x);
    const int e = msb(a) + U;
    const int q = e - P + 1;
    const int s = q - U;
    if (s <= 0) return x;
    const I m0 = a >> s, rem = a - (m0 << s), half = (I)1 << (s - 1);
    I m = m0;
    if (rem > half || (rem == half && (m0 & 1))) ++m;
    const I r = m << s;
    return x < 0 ? -r : r;
}
static inline I ulp(I a) { return pw(mag(a) - P); }

enum Kind { TS, FS, PL };
struct Gate { Kind k; int i, j; };
static const Gate NET[31] = {
    {TS,0,1},{TS,2,3},{TS,4,5},{TS,6,7},{FS,0,2},{PL,1,7},{TS,3,4},{TS,5,6},{TS,1,6},{FS,2,3},{TS,4,5},
    {FS,0,2},{FS,3,4},{TS,1,3},{FS,2,6},{PL,4,5},{TS,1,2},{TS,3,4},{FS,0,1},{TS,2,3},{PL,4,6},{FS,1,2},
    {TS,3,4},{FS,0,1},{FS,2,3},{FS,1,2},{PL,3,4},{FS,0,1},{FS,2,3},{FS,1,2},{FS,2,3}};

static void two_sum(I a, I b, I& s, I& e) {
    s = rn(a + b);
    I bb = rn(s - a), t0 = rn(s - bb), t1 = rn(a - t0), t2 = rn(b - bb);
    e = rn(t1 + t2);
}
static void fast_two_sum(I a, I b, I& s, I& e) {
    s = rn(a + b);
    I z = rn(s - a);
    e = rn(b - z);
}

typedef std::array<I, 8> Reg;
// regs[t] = registers after t gates (t = 0..31)
static void run(const I* x, const I* y, Reg* regs, bool* fs_exact, I* dropped) {
    Reg r = {x[0], y[0], x[1], y[1], x[2], y[2], x[3], y[3]};
    regs[0] = r;
    int pl = 0;
    for (int t = 0; t < 31; ++t) {
        const Gate& g = NET[t];
        I a = r[g.i], b = r[g.j], s, e;
        fs_exact[t] = true;
        if (g.k == TS) { two_sum(a, b, s, e); r[g.i] = s; r[g.j] = e; }
        else if (g.k == FS) { fast_two_sum(a, b, s, e); r[g.i] = s; r[g.j] = e; fs_exact[t] = (s + e == a + b); }
        else { s = rn(a + b); dropped[pl++] = a + b - s; r[g.i] = s; r[g.j] = 0; }
        regs[t + 1] = r;
    }
}

// --- random normalized expansions ----------------------------------------------------------------
static std::mt19937_64 R(12345);
static int G = 3;
static I rand_mant() { return ((I)1 << (P - 1)) + (I)(R() % (1ull << (P - 1))); }
static I make(int e, I m, bool neg) {   // m * 2^(e - P + 1), 2^e <= |v| < 2^(e+1)
    I v = m * pw(e - P + 1);
    return neg ? -v : v;
}
// a random tail of a (a = RN(a + t)), possibly zero, tie, boundary
static I tail_of(I a) {
    if (a == 0) return 0;
    int c = R() % 16;
    if (c == 0) return 0;
    const int ea = mag(a) - 1;   // 2^ea <= |a|
    for (int tries = 0; tries < 50; ++tries) {
        I t;
        if (c == 1) t = ulp(a) / 2;
        else if (c == 2) t = ulp(a) / 4;
        else if (c == 3) t = ulp(a) / 2 - pw(ea - P - P);
        else {
            int gap = R() % (G + 1);
            int e = ea - P - gap;
            t = make(e, rand_mant(), false);
            if (R() % 4 == 0) t = pw(e);
        }
        if (R() % 2) t = -t;
        if (rn(a + t) == a) return t;
        c = 4 + R() % 12;
    }
    return 0;
}
static void rand_exp(I* x, I head) {
    x[0] = head;
    for (int i = 1; i < 4; ++i) x[i] = tail_of(x[i - 1]);
}
static void gen(I* x, I* y) {
    I h = make(0, rand_mant(), false);
    rand_exp(x, h);
    int mode = R() % 8;
    if (mode <= 1) {   // independent head
        int d = (int)(R() % (2 * P + 4)) - (int)(P + 2);
        if (R() % 3 == 0) d = -(int)(R() % 3);
        I hy = make(d, rand_mant(), R() % 2);
        rand_exp(y, hy);
    } else if (mode <= 4) {   // heads cancel (approximately)
        I k = (I)(R() % 9) - 4;
        int sh = R() % (P + 2);
        I hy = rn(-(x[0] + k * ulp(x[0]) * ((I)1 << 0) / ((I)1 << sh)));
        if (hy == 0) hy = -x[0];
        rand_exp(y, hy);
        if (R() % 2) {   // tails also cancel at some level
            int lv = 1 + R() % 3;
            for (int i = 1; i < 4; ++i) {
                if (i == lv && x[i] != 0) {
                    I c = rn(-(x[i] + ((I)(R() % 5) - 2) * ulp(x[i])));
                    if (rn(y[i - 1] + c) == y[i - 1]) {
                        y[i] = c;
                        for (int j = i + 1; j < 4; ++j) y[j] = tail_of(y[j - 1]);
                    }
                }
            }
        }
    } else if (mode == 5) {   // exact opposite heads
        I hy = -x[0];
        rand_exp(y, hy);
    } else {   // y head equals x head magnitude, random tails; or y head = -x0 and tails cancel x1
        I hy = (R() % 2) ? x[0] : -x[0];
        rand_exp(y, hy);
        if (hy == -x[0] && R() % 2 && x[1] != 0) {
            I c = rn(-(x[1] + ((I)(R() % 5) - 2) * ulp(x[1])));
            if (rn(y[0] + c) == y[0]) { y[1] = c; y[2] = tail_of(c); y[3] = tail_of(y[2]); }
        }
    }
    if (R() % 2) std::swap_ranges(x, x + 4, y);
}

static bool normalized(const I* z) {
    for (int i = 0; i < 3; ++i) if (rn(z[i] + z[i + 1]) != z[i]) return false;
    return true;
}

// --- relations --------------------------------------------------------------------------------------
enum { R_ORD, R_MAG, R_CRIT, R_SHEW, R_STRONG, R_ULP1, R_ULPH, R_SMALL, NREL };
static const char* RN_[NREL] = {"|B|<=|A|", "magB<=magA", "|B|<2^(v(A)+1)", "|B|<2^v(A)", "A=RN(A+B)",
                                "|B|<=ulpA", "|B|<=ulpA/2", "|B|<=u|A|"};
static bool rel(int k, I A, I B) {
    if (A == 0) return k == R_STRONG ? B == 0 : (k == R_ORD || k == R_ULP1 || k == R_ULPH || k == R_SMALL ? B == 0 : true);
    if (B == 0) return true;
    switch (k) {
        case R_ORD: return absI(B) <= absI(A);
        case R_MAG: return mag(B) <= mag(A);
        case R_CRIT: return absI(B) < pw(val(A) + 1);
        case R_SHEW: return absI(B) < pw(val(A));
        case R_STRONG: return rn(A + B) == A;
        case R_ULP1: return absI(B) <= ulp(A);
        case R_ULPH: return 2 * absI(B) <= ulp(A);
        case R_SMALL: return absI(B) <= (absI(A) >> P);   // |B| <= 2^-P |A|, approximate (floor)
    }
    return false;
}

