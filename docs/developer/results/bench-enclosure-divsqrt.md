# Benchmarks, division and square root of an interval

What the quotient and the square root of an interval of one limb cost (stage S3, version 0.14.0;
[the design](../design/enclosure-divsqrt.md)): `X / Y` and `kairn::sqrt(X)` of `Interval<T, 1>`,
for `double` and `float`, next to the product `X * Y` of the same arrays, the operation whose cost
a reader of the library already knows. Two machines, three compilers, `-O2`, three runs of each
configuration, 2026-12-17. Not measured on the Windows machine. The harness and the commands are in
[`bench/`](https://github.com/danielepanozzo/kairn/tree/main/bench) (its README, "Of an interval of
one limb"); the measurements, one JSON file per run, in
[`results/enclosure-divsqrt/bench/`](https://github.com/danielepanozzo/kairn/tree/main/results/enclosure-divsqrt/bench),
and `bench/s3_report.py` prints the table below from them.

A row is a loop of 512 independent operations over arrays in L1 (`bench/m2.cpp`), timed per
operation: **the kernel** is the generated kernel on the bounds (`interval_div_1`,
`interval_sqrt_1`, `interval_mul_1`), **the operator** the public operation of `Interval<T, 1>`
on the same intervals. The dividends and divisors are the intervals of the product's operands:
around numbers $\pm[1, 2)\,2^k$, $k$ in $[-8, 8]$, with random signs and half-widths about
$2^{-30}$ (`double`) or $2^{-12}$ (`float`) of their centers, so that no divisor contains 0 and the
sign of each bound, which chooses the bounds that are divided, is random; the radicands are
intervals around numbers in $[2^{-1/4}, 2^{1/4}]$. Every function was checked against its
reference on the same arrays before it was timed (58 functions per run, none failed). A time is the
minimum over 31 samples of about 4 ms; a cell is the median over the three runs, and the ratio in
parentheses that of each run's time to the product's of the same run, type and variant, its median
over the runs.

## In short

- **A quotient costs about one product, a square root less than half of one**, in the form a
  program calls (the operator; the kernel is the same within 1% but where noted below). `X / Y` of
  `double` took 0.9 times `X * Y` on the Mac (5.6 against 6.1 ns), 1.5 times with GCC 13 on the
  Linux machine (15.1 against 9.9) and 0.5 times with Clang 18 (8.7 against 16.8); `sqrt(X)` 0.4,
  0.7 and 0.4 times (2.3, 6.4 and 6.0 ns).
- **The quotient is cheap next to the product because the product is not**: `X * Y` computes the
  four products of the bounds, each rounded down and up (`mul_dir_1`), and their least and
  greatest; the quotient divides only the two pairs of bounds that the signs choose, with a
  remainder (an FMA) for each, and a few comparisons. Its special cases (a divisor containing 0,
  an empty operand) are chosen by selects after tests of the operands.
- **`float`**: with GCC 13 a quotient of `float` costs as much as one of `double` (14.8 ns) while
  the product halves (4.9), so the ratio is 3.0; on the Mac `float` and `double` cost about the
  same. With Clang 18 the loop of the kernel on arrays of bounds took 3.7 ns for the quotient and
  2.0 for the root, against 10.8 and 6.1 for the operator: probably (*inferred*, not looked at in
  the machine code) Clang vectorizes the loop of the kernel of `float`, and not the loop over
  `Interval<float, 1>`.
- **Not measured**: the division of the round-up interval, which this stage did not build. The
  probe written before the stage put the straightforward residual division of two limbs at 19 to
  29 times its product ([the design](../design/enclosure-divsqrt.md#what-is-left)).

## The times

Nanoseconds per operation, and in parentheses the ratio to `X * Y` of the same column, type and
variant.

| Operation | `T` | Variant | M3, Apple clang 21 | Zen 2, Clang 18 | Zen 2, GCC 13 |
|---|---|---|---|---|---|
| `X * Y` | `double` | the kernel | 6.17 | 16.83 | 9.85 |
| `X / Y` | `double` | the kernel | 5.61 (0.9) | 8.80 (0.5) | 15.07 (1.5) |
| `sqrt(X)` | `double` | the kernel | 2.31 (0.4) | 5.99 (0.4) | 6.44 (0.7) |
| `X * Y` | `double` | the operator | 6.08 | 16.83 | 9.87 |
| `X / Y` | `double` | the operator | 5.62 (0.9) | 8.73 (0.5) | 15.06 (1.5) |
| `sqrt(X)` | `double` | the operator | 2.31 (0.4) | 5.99 (0.4) | 6.44 (0.7) |
| `X * Y` | `float` | the kernel | 6.18 | 15.92 | 4.90 |
| `X / Y` | `float` | the kernel | 6.52 (1.1) | 3.70 (0.2) | 14.76 (3.0) |
| `sqrt(X)` | `float` | the kernel | 2.15 (0.3) | 2.01 (0.1) | 5.83 (1.2) |
| `X * Y` | `float` | the operator | 6.08 | 16.03 | 4.90 |
| `X / Y` | `float` | the operator | 6.56 (1.1) | 10.77 (0.7) | 14.77 (3.0) |
| `sqrt(X)` | `float` | the operator | 2.15 (0.4) | 6.12 (0.4) | 5.83 (1.2) |

## How it was measured

| Machine | Compilers and flags | Load |
|---|---|---|
| the Mac (Apple M3 Max) | Apple clang 21, `-O2 -ffp-contract=off`, NEON | load average (1 min) 2.6 to 3.1 at the starts and the ends of the runs, none of this work's other runs during the timing; not pinned (macOS has no affinity) |
| the Linux machine (AMD EPYC 7452, 2 x 32 cores) | GCC 13.3 and Clang 18.1, `-O2 -ffp-contract=off -mfma` | shared with other users: load average 25.4 to 26.1 (`uptime`, 1 min) at the starts and the ends of the runs; each run pinned to one logical CPU whose SMT sibling was idle (`taskset -c 24`, `mpstat` before and after) |

Each run's spread (the median over the functions of the median over the minimum of its samples)
was 0.3 to 0.8%. The command of each run is in the README of `bench/`; `--filter
m2/tp/interval_,m2f/tp/interval_` times the loops of `bench/m2.cpp` whose names start with
`interval_`, the rows of this page among them. The Mac's runs are of commit `941aec41`, the Linux
machine's of `a02d24ea`: the kernels and the operators are the same in both.
