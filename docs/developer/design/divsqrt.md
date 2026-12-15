# Division and square root of two limbs: design

This page is the design of the division and the square root of the two-limb number
`kairn::Expansion<T, 2>`, for `float` and `double`: the algorithms, the kernels, their claims, their
IEEE-like results and the choices made, with their evidence. It is the contract of the generator,
of the oracle and of the proofs for these operations, as [Milestone 1](milestone1.md) is for the
sum and the product. Notation is that of [Numbers](phase0/numbers.md): $p$ the precision,
$u = 2^{-p}$, $\eta = 2^{q_{\min}}$ the smallest positive subnormal number, $\Omega$ the greatest
finite number, $2^{e_{\max}}$ the overflow threshold, RN rounding to nearest even.

## Sources

* **JMP17**: M. Joldes, J.-M. Muller, V. Popescu, "Tight and rigorous error bounds for basic
  building blocks of double-word arithmetic", ACM Transactions on Mathematical Software 44(2),
  2017. Algorithm 15 (DWDivFP3) and Theorem 6.2; Algorithm 17 (DWDivDW2) and Theorem 7.1;
  Algorithm 18 (DWDivDW3) and Theorem 7.3; Algorithm 9 (DWTimesFP3).
* **MR22**: J.-M. Muller, L. Rideau, "Formalization of double-word arithmetic, and comments on
  'Tight and rigorous error bounds for basic building blocks of double-word arithmetic'", ACM
  Transactions on Mathematical Software 48(1), 2022: the formal proofs (in the format without
  underflow) of JMP17's bounds, some improved; MIT license.
* **LLMPR23**: V. Lefèvre, N. Louvet, J.-M. Muller, J. Picot, L. Rideau, "Accurate calculation of
  Euclidean norms using double-word arithmetic", ACM Transactions on Mathematical Software 49(1),
  2023. Algorithm 8 (SQRTDWtoDW), Theorem 3.6 (relative error at most 25/8 u^2 for p >= 5),
  Remarks 3.9 and 3.10 (underflow).

All three analyses are in a format without underflow (FLX). The statements here hold with gradual
underflow (FLT), over all inputs, with explicit absolute terms: that is new to this work.

## The kernels

| Kernel | Operation | Algorithm |
|---|---|---|
| `div_2_2` | x / y | JMP17 Alg. 17 (DWDivDW2) with Alg. 9 (`mul_2_1`) at its line 2 |
| `div_2_1` | x / a | JMP17 Alg. 15 (DWDivFP3) |
| `div_2_1_entry` | x / a, a from the program | guard(a), then `div_2_1` (rule R3) |
| `div_1_2` | a / y | `div_2_2` on (guard(a), 0) |
| `sqrt_2` | sqrt(x), x > 0 | LLMPR23 Alg. 8 (SQRTDWtoDW) |
| `div_2_2_full`, `div_2_1_full`, `div_2_1_full_entry`, `div_1_2_full`, `sqrt_2_full` | the same with IEEE-like results | core, then the fix-up below |

Listings (the generator's IR; `div` and `sqrt` are IEEE 754's correctly rounded operations):

    # div_2_2 (x = x0 x1, y = y0 y1)
    th       = div(x0, y0)
    (rh, rl) = mul_2_1(y0, y1, th)
    ph       = sub(x0, rh)
    dl       = sub(x1, rl)
    d        = add(ph, dl)
    tl       = div(d, y0)
    (z0, z1) = fast_two_sum(th, tl)

    # div_2_1 (x = x0 x1, a)
    th       = div(x0, a)
    (ph, pl) = two_prod(th, a)
    dh       = sub(x0, ph)
    dt       = sub(dh, pl)
    d        = add(dt, x1)
    tl       = div(d, a)
    (z0, z1) = fast_two_sum(th, tl)

    # div_1_2 (a, y = y0 y1)
    ga       = guard(a)
    (z0, z1) = div_2_2(ga, 0, y0, y1)

    # sqrt_2 (x = x0 x1)
    sh       = sqrt(x0)
    e        = fms(sh, sh, x0)          # RN(sh sh - x0), so r = RN(x1 + (x0 - sh^2))
    r        = sub(x1, e)
    h2       = prod(sh, const up(2))    # 2 sh, exact (rule R1: a doubling is a product)
    sl       = div(r, h2)
    (z0, z1) = fast_two_sum(sh, sl)

### Choice: DWDivDW2, not DWDivDW3 (a choice of the work, flagged)

JMP17 gives two divisions by a double-word number. DWDivDW3 (Alg. 18) has the smaller published
bound (9.8 u^2 against 15 u^2 + 56 u^3) but computes the reciprocal 1/y0 first. Measured on the
probe written before this work (binary64, both algorithms as published; the probe is not part of
the repository): worst relative errors observed 5.19 u^2 (DW3) and 6.69 u^2 (DW2); time per
quotient 4.11 against 2.73 ns on an Apple M3 Max (Apple clang 21), 12.0 against 7.23 ns on an AMD
EPYC 7452 (GCC 13). DW2 is chosen: 1.5 to 1.7 times faster;
no reciprocal, hence no spurious overflow of 1/y0 for a subnormal y0 (DW3 returns an infinity or
a NaN there while x/y is finite) and no loss of accuracy when 1/y0 underflows (y0 above
2^(e_max - 2p) or so); its minimum precision is 7 against 14. Its published bound is looser, but
the errors observed are of the same order.

Measured on the library's kernels ([Benchmarks, division and square
root](../results/bench-divsqrt.md)): the worst relative errors observed over 10^6 random operands
per kernel and format are 7.445 u^2 for `div_2_2` and 5.754 u^2 for `div_2_2_full` in binary64
(5.904 and 5.803 in binary32), under half of 15 u^2. In a loop of 512 independent quotients `x / y`
of `double` (the minimum of 31 samples, the median of three runs), 1.52 ns per quotient on the Mac
(Apple M3 Max, Apple clang 21), 7.09 ns on the Linux machine (AMD EPYC 7452) with GCC 13, which
leaves the loop scalar, and 1.82 ns with Clang 18, which vectorizes it; with `Packed<double, 2>`
1.34, 1.92 and 1.85 ns. That is 1.5 to 1.6 times `x * y` on the Mac and 2.1 to 2.4 times on the
Linux machine. The probe's loops were not these, so its times and these are not to be compared
one to one.

### Choice: Algorithm 9 inside DWDivDW2 (a choice of the work, flagged)

JMP17's DWDivDW2 computes r = y th with DWTimesFP1 (Alg. 7) and says that with an FMA DWTimesFP3
(Alg. 9) may be used instead "without changing much the error bound". The kernel uses Alg. 9,
which is the library's proved `mul_2_1`: fewer operations, and its theorem (error at most
2u^2 |y th| + eta, in FLT) is used as it stands by the proof. The bound 15 u^2 + 56 u^3 is
unchanged: JMP17's proof of Theorem 7.1 bounds Alg. 7's relative error (3/2 u^2 + 4 u^3) by 2 u^2
before using it. Observed on 100 000 random binary64 quotients: 6.09 u^2 with Alg. 9, 6.12 u^2 with
Alg. 7. The library's `div_2_2`, with Alg. 9, over 10^6 random binary64 quotients: 7.445 u^2 at
most (the oracle's operands, not the probe's).

### The square root as published

`sqrt_2` is Alg. 8 as published: the division by 2 sh, not LLMPR23 Remark 3.5's variant (divide by
sh, then halve, an extra rounding when the quotient is subnormal). The doubling is written as a
product by the constant 2 (rule R1). `h2` reaches the result only as a divisor, which rule 4 (the
non-finite cone) does not count, since a quotient by an infinity is a zero; the kernel declares
`cone_exempt`: h2 is finite whenever x0 is, because sh is at most sqrt(Omega).

Measured ([Benchmarks, division and square root](../results/bench-divsqrt.md)): over 10^6 random
operands per kernel and format, at most 2.538 u^2 (`sqrt_2`) and 2.674 u^2 (`sqrt_2_full`, binary32);
a search for hard cases reached 3.1249999999993 u^2 in binary64, at x = 0x1.0000000000003p+1022 +
0x1.ffffffffff202p+968, just below 25/8: the published bound is nearly reached. `sqrt(x)` of
`double` in a loop took 0.95 ns on the Mac, 5.10 ns (GCC 13) and 1.27 ns (Clang 18) on the Linux
machine, 0.9 to 1.8 times `x * y`.

## Claims

Real model (`proofs/gen/Statements.v`), for normalized operands:

| Kernel | Requirements | Error bound on \|z0 + z1 - v\| | From p |
|---|---|---|---|
| `div_2_2`, `div_1_2` | y nonzero | (15 + 56u) u^2 \|v\| + eta + 2 eta / \|y0\| | 7 |
| `div_2_1`, `div_2_1_entry` | a nonzero | 3 u^2 \|v\| + eta + 2 eta / \|a\| | 4 |
| `sqrt_2` | x > 0; emin <= 2 - 2p | 25/8 u^2 \|v\| + eta/2 + (1/2) eta / sqrt(x0) | 5 |

with v the exact quotient or square root, and the output normalized. In the generator's words the
absolute terms are `t eta + tden eta / den`: t = 1 and tden = 2 for the quotients, t = 1/2 and
tden = 1/2 for the square root. The relative constants are the published ones, unchanged; the
claims of `gen/kernels/` are authoritative. The proofs are `proofs/theories/Div21.v`, `Div22.v`
and `Sqrt2.v`, in the format with gradual underflow (FLT), from the operations' definitions and
the library's own lemmas: none of the published Rocq text is reused.

**The term tden eta / |den|.** It is genuine, not an artefact of the proofs. Inside each algorithm
the remainder (x0 - th a, x - r, x0 - sh^2) is computed by a product whose error term is lost
when it falls below eta: an absolute error of up to about eta/2, which the last step divides by
the divisor (or by 2 sh). Example in binary64: for x0 = 3 * 2^-1001 the square root's remainder
is off by up to 2^-1075, and the result's relative error reaches about 2^-76 instead of 2^-106. In
relative terms the term is about eta / |x|: it exceeds u^2 |v| only when |x| is below about
2^(q_min + 2p), that is 2^-968 for double and 2^-101 for float; above, the bound is the published
relative one plus t eta.

**The requirement `format roots`** (q_min <= 2 - 2p) makes the square root of every positive
number of the format a normal number. Every IEEE format has it (q_min = 3 - e_max - p, p < e_max);
toy formats may not, and there the square root's claim is not made.

**The vocabulary added** (architecture.md, "Claims"): requirements `nonzero NAME` (the value of
the group is not zero), `positive NAME`, `format roots`; the error entry's optional fields
`tden=EXPR den=LIMB|sqrt(LIMB)`; the value may use `/` and `sqrt( )`; `extends ... lead=div` and
`lead=sqrt`.

## IEEE-like results

| Operation | Operands | Result |
|---|---|---|
| x / y, x / a, a / y | finite, divisor nonzero, quotient in range | the core's (normalized, the bound above) |
| | finite, divisor nonzero, the core overflows | (+-inf, +0), the sign of the exact quotient |
| | x finite nonzero, divisor +-0 | (+-inf, +0), the sign of x0 / y0 in IEEE 754 (the sign of the zero counts) |
| | 0 / 0, inf / inf | (NaN, NaN) |
| | x finite, divisor infinite | (+-0, +0), the IEEE sign of x0 / y0 |
| | x infinite, divisor finite | (+-inf, +0) |
| | a NaN anywhere | (NaN, NaN) |
| sqrt(x) | x > 0 finite | the core's (always finite) |
| | x = +-0 | (+-0, +0): sqrt(-0) = -0 |
| | x < 0, x = -inf | (NaN, NaN) |
| | x = +inf | (+inf, +0) |
| | NaN | (NaN, NaN) |

Fix-up listings (the core's result when its leading limb is finite, else the canonical form of t,
the IEEE operation on the leading limbs):

    # division
    (z0, z1) = div_2_2(x0, x1, y0, y1)
    t  = div(x0, y0)
    az = abs(z0)
    f  = lt(az, const inf)
    r0 = times_inf(t)        # +-inf for a nonzero t, NaN for a NaN or a zero
    tz = eq(t, 0)
    s0 = select(tz, t, r0)   # a zero t (x finite, divisor infinite) stays
    n  = eq(s0, s0)
    s1 = select(n, 0, s0)
    w0 = select(f, z0, s0)
    w1 = select(f, z1, s1)

    # square root: t is +-0, +inf or a NaN whenever the core is not finite
    (z0, z1) = sqrt_2(x0, x1)
    t  = sqrt(x0)
    az = abs(z0)
    f  = lt(az, const inf)
    n  = eq(t, t)
    r1 = select(n, 0, t)
    w0 = select(f, z0, t)
    w1 = select(f, z1, r1)

**No spurious overflow** (the `finite_when` of the full division kernels): with finite operands
and a nonzero divisor, the result is finite whenever |x| <= 2^(e_max - 1) and |x/y| <=
2^(e_max - 1) (for a / y: |a| and |a/y|). The condition on |x| is new compared with the product:
for x0 in the top binade the product y0 th inside `mul_2_1` (or two_prod(th, a)) can round above
Omega while the quotient is finite. The generator's tests found such cases in toy formats: in
`fp:7:-12:1`, `div_2_1_full` on x = (-254, 0x1.f8p-2) and a = 3.1875 returns (-inf, +0) for a
quotient of about -79.5 (119 of 20 000 sampled operands for `div_2_1_full` in `fp:5:-8:1`, 47 and
37 for `div_2_2_full` and `div_1_2_full`); in binary64, x0 = Omega over y = succ(2) stays finite. Above 2^(e_max - 1) the result may thus be an infinity; it is then the infinity of the
sign of the exact quotient (F4). The square root of a finite positive number is always finite.

IEEE-model statements (`proofs/gen/IeeeStatements.v`, proved in `proofs/theories/IeeeDiv21.v`,
`IeeeDiv22.v` and `IeeeSqrt2.v` for the cores, `IeeeDivSqrt.v` for the full kernels, with the
lemmas on IEEE 754's quotient and square root in `IeeeDivSqrtOps.v`): F1 (canonical result) and F3, F4 as for the
product; F2 and F5 take the divisor's nonzero test (the radicand's sign) into the operands' test,
since a finite quotient can come from an infinite divisor and a zero result from a zero radicand:

    F2   finite x0 -> finite y0 -> val y0 <> 0 -> finite w0 -> the core's claims
    F5   ~ (finite x0 /\ finite y0 /\ val y0 <> 0) -> canonical_of_zero t w0 w1

and for the square root `finite x0 -> 0 < val x0 -> finite w0 /\ the core's claims` and
`~ (finite x0 /\ 0 < val x0) -> canonical_of_zero t w0 w1`, where `canonical_of_zero t w0 w1`
(IeeeVocabulary.v) is `canonical_of t w0 w1 \/ (zero t /\ w0 = t /\ w1 = +0)`, and
`canonical_of t w0 w1` is (NaN, NaN) for a NaN t and (t, +0) for an infinite t. So every row of
the table above is claimed as written, the second limb +0 included, except which NaN a NaN is.

Here $2^{e_{\max}}$ is the overflow threshold of the format (Flocq's `emax`: every finite number is
below it, $2^{1024}$ for `double`, $2^{128}$ for `float`), so the conditions of F3 read
$\lvert x\rvert \le 2^{1023}$ and $\lvert x/y\rvert \le 2^{1023}$ in `double`. Like every IEEE-model
statement, these are claims about the formats of the IEEE model ($q_{\min} = 3 - e_{\max} - p$,
[Number formats](../architecture.md#number-formats)); in a toy format of another shape the
oracle counts F3 and the finiteness of a square root without judging them.

## Judging the claims (the oracle)

* A quotient's value is a rational number: judged exactly as every other claim.
* The square root's value and the term eta / sqrt(x0) are irrational. With integers only: the
  claim |Z - s| <= B(s, r), with s = sqrt(X), r = sqrt(x0), B = c u^2 s + t eta + tden eta / r,
  holds if it holds for every s in [s_lo, s_hi] and r in [r_lo, r_hi] (integer square roots at a
  scale fine enough): judge max(|Z - s_lo|, |Z - s_hi|) <= c u^2 s_lo + t eta + tden eta / r_hi;
  if that fails, refine the scale (more bits) until it holds or until s's interval excludes it
  (|Z - s| > B for all s in the interval: a failure). A claim that stays undecided at a large scale
  is reported as such, never passed.
* The requirements restrict the cases: a nonzero divisor, a positive radicand, and formats with
  q_min <= 2 - 2p for the square root.
