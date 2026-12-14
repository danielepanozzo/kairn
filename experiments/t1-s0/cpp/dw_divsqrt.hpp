// Probe S0 (experiments only, not part of the library, not verified): double-word division and
// square root of Expansion<double, 2>, rounding to nearest, written from the published listings.
//
//   DWDivFP3  — M. Joldes, J.-M. Muller, V. Popescu, "Tight and rigorous error bounds for basic
//               building blocks of double-word arithmetic", ACM TOMS 44(2), 2017 (JMP17), Algorithm 15:
//               (xh, xl) / y, relative error <= 3u^2 (p >= 4).
//   DWDivDW2  — JMP17 Algorithm 17 (with DWTimesFP1 = Algorithm 7 at its line 2):
//               (xh, xl) / (yh, yl), relative error <= 15u^2 + 56u^3 (p >= 7).
//   DWDivDW3  — JMP17 Algorithm 18 (DWTimesFP3 = Alg. 9, DWPlusFP = Alg. 4, DWTimesDW3 = Alg. 12):
//               relative error <= 9.8u^2 (p >= 13). The three bounds are confirmed by the Coq proofs
//               of J.-M. Muller, L. Rideau, ACM TOMS 48(1), 2022 (MR22), Table 1, in FLX (no underflow).
//   SQRTDWtoDW — V. Lefevre, N. Louvet, J.-M. Muller, J. Picot, L. Rideau, "Accurate calculation of
//               Euclidean norms using double-word arithmetic", ACM TOMS 2023 (LLMPR23), Algorithm 8:
//               relative error <= 25/8 u^2 (p >= 5, no underflow or overflow).
//
// Every operation is written with std::fma where the listing asks for an FMA; the file is compiled with
// -ffp-contract=off so that no other product is fused. Special values (zero divisor, infinities, NaN,
// overflow, underflow) are not handled: the probe measures the finite core only.
#pragma once

#include <cmath>

namespace t1s0::dw {

struct DW {
    double h, l;
};

inline DW two_sum(double a, double b) {
    const double s = a + b;
    const double bb = s - a;
    const double e = (a - (s - bb)) + (b - bb);
    return {s, e};
}
inline DW fast_two_sum(double a, double b) {
    const double s = a + b;
    const double z = s - a;
    return {s, b - z};
}
inline DW two_prod(double a, double b) {
    const double p = a * b;
    return {p, std::fma(a, b, -p)};
}

// JMP17 Algorithm 4, DWPlusFP.
inline DW plus_fp(DW x, double y) {
    const DW s = two_sum(x.h, y);
    const double v = x.l + s.l;
    return fast_two_sum(s.h, v);
}
// JMP17 Algorithm 7, DWTimesFP1.
inline DW times_fp1(DW x, double y) {
    const DW c = two_prod(x.h, y);
    const double c2 = x.l * y;
    const DW t = fast_two_sum(c.h, c2);
    const double t2 = t.l + c.l;
    return fast_two_sum(t.h, t2);
}
// JMP17 Algorithm 9, DWTimesFP3.
inline DW times_fp3(DW x, double y) {
    const DW c = two_prod(x.h, y);
    const double c3 = std::fma(x.l, y, c.l);
    return fast_two_sum(c.h, c3);
}
// JMP17 Algorithm 12, DWTimesDW3 (Kairn's mul_2_2).
inline DW times_dw3(DW x, DW y) {
    const DW c = two_prod(x.h, y.h);
    const double t0 = x.l * y.l;
    const double t1 = std::fma(x.h, y.l, t0);
    const double c2 = std::fma(x.l, y.h, t1);
    const double c3 = c.l + c2;
    return fast_two_sum(c.h, c3);
}

// JMP17 Algorithm 15, DWDivFP3.
inline DW div_fp3(DW x, double y) {
    const double th = x.h / y;
    const DW pi = two_prod(th, y);
    const double dh = x.h - pi.h;   // exact
    const double dt = dh - pi.l;    // exact
    const double d = dt + x.l;
    const double tl = d / y;
    return fast_two_sum(th, tl);
}
// JMP17 Algorithm 17, DWDivDW2.
inline DW div_dw2(DW x, DW y) {
    const double th = x.h / y.h;
    const DW r = times_fp1(y, th);
    const double ph = x.h - r.h;   // exact
    const double dl = x.l - r.l;
    const double d = ph + dl;
    const double tl = d / y.h;
    return fast_two_sum(th, tl);
}
// JMP17 Algorithm 18, DWDivDW3.
inline DW div_dw3(DW x, DW y) {
    const double th = 1.0 / y.h;
    const double rh = std::fma(-y.h, th, 1.0);   // exact
    const double rl = -(y.l * th);
    const DW e = fast_two_sum(rh, rl);
    const DW d = times_fp3(e, th);
    const DW m = plus_fp(d, th);
    return times_dw3(x, m);
}
// LLMPR23 Algorithm 8, SQRTDWtoDW.
inline DW sqrt_dw(DW x) {
    if (x.h == 0) return {0, 0};
    const double sh = std::sqrt(x.h);
    const double r1 = std::fma(-sh, sh, x.h);
    const double r2 = x.l + r1;
    const double sl = r2 / (2 * sh);
    return fast_two_sum(sh, sl);
}

}  // namespace t1s0::dw
