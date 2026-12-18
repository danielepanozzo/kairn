# Benchmarks, division and square root of an interval

What the quotient and the square root of the enclosures cost (stage S3;
[the design](../design/enclosure-divsqrt.md)): of an interval of one limb (version 0.14.0, the
first sections), of the intervals and balls of one and two limbs and of the round-up intervals of
one and two limbs (version 0.15.0, [below](#two-limbs-and-the-balls-version-0150)). Version 0.14.0: `X / Y` and `kairn::sqrt(X)` of `Interval<T, 1>`,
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
- **The round-up intervals** (version 0.15.0, [below](#the-round-up-intervals-version-0150)):
  their quotient is 14 to 33 times their product, the two writes of the control register costing
  more than the quotient itself.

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
`interval_`, the rows of this page among them. The runs are of version 0.14.0 (two trees of its
development whose headers and harness are those of 0.14.0; each JSON file names the version).

## Two limbs and the balls (version 0.15.0)

`X / Y` and `sqrt(X)` of `Interval<T, 2>` (kernels `interval_div_2`, `interval_sqrt_2`: the
two-limb quotient or root widened by its proved error) and of `Ball<T, 1>` and `Ball<T, 2>` (the
interval's operation between the conversions), each next to the product of the same type, the
operator of each type on the arrays of `bench/m2.cpp` (512 operations; dividends, divisors and
radicands as above, with bounds of two limbs of half-widths about $2^{-80}$ (`double`) or $2^{-40}$
(`float`) of their centers, and balls of radii of that size). The one-limb rows are measured again
in the same runs. Every function was checked against its reference before it was timed (32 per
run, none failed): the kernel of the interval on the bounds, and for a ball the composition of
the three kernels.

| Type | Operation | `T` | M3, Apple clang 21 | Zen 2, Clang 18 | Zen 2, GCC 13 |
|---|---|---|---|---|---|
| `Interval<T, 1>` | `X * Y` | `double` | 6.09 | 16.99 | 9.89 |
| `Interval<T, 1>` | `X / Y` | `double` | 5.67 (0.9) | 8.80 (0.5) | 15.10 (1.5) |
| `Interval<T, 1>` | `sqrt(X)` | `double` | 2.31 (0.4) | 6.04 (0.4) | 6.45 (0.7) |
| `Interval<T, 2>` | `X * Y` | `double` | 29.51 | 73.81 | 78.38 |
| `Interval<T, 2>` | `X / Y` | `double` | 14.46 (0.5) | 39.58 (0.5) | 47.66 (0.6) |
| `Interval<T, 2>` | `sqrt(X)` | `double` | 7.70 (0.3) | 26.56 (0.4) | 28.95 (0.4) |
| `Ball<T, 1>` | `X * Y` | `double` | 1.02 | 1.65 | 1.77 |
| `Ball<T, 1>` | `X / Y` | `double` | 14.67 (14.3) | 28.56 (17.3) | 29.57 (16.7) |
| `Ball<T, 1>` | `sqrt(X)` | `double` | 9.51 (9.3) | 27.24 (16.5) | 23.66 (13.3) |
| `Ball<T, 2>` | `X * Y` | `double` | 1.57 | 2.37 | 3.76 |
| `Ball<T, 2>` | `X / Y` | `double` | 77.05 (49.0) | 110.30 (46.3) | 132.50 (35.3) |
| `Ball<T, 2>` | `sqrt(X)` | `double` | 45.92 (29.2) | 95.33 (40.1) | 94.93 (25.3) |
| `Interval<T, 1>` | `X * Y` | `float` | 6.32 | 16.12 | 4.92 |
| `Interval<T, 1>` | `X / Y` | `float` | 6.11 (1.0) | 10.88 (0.7) | 14.84 (3.0) |
| `Interval<T, 1>` | `sqrt(X)` | `float` | 2.17 (0.3) | 6.18 (0.4) | 5.85 (1.2) |
| `Interval<T, 2>` | `X * Y` | `float` | 29.73 | 78.52 | 74.38 |
| `Interval<T, 2>` | `X / Y` | `float` | 14.00 (0.5) | 40.10 (0.5) | 40.01 (0.5) |
| `Interval<T, 2>` | `sqrt(X)` | `float` | 7.24 (0.2) | 24.03 (0.3) | 23.92 (0.3) |
| `Ball<T, 1>` | `X * Y` | `float` | 0.98 | 2.38 | 1.01 |
| `Ball<T, 1>` | `X / Y` | `float` | 16.82 (16.9) | 27.30 (11.5) | 28.11 (27.9) |
| `Ball<T, 1>` | `sqrt(X)` | `float` | 8.89 (8.7) | 24.08 (10.1) | 20.33 (20.2) |
| `Ball<T, 2>` | `X * Y` | `float` | 1.56 | 3.86 | 4.00 |
| `Ball<T, 2>` | `X / Y` | `float` | 74.79 (47.6) | 110.50 (28.6) | 122.80 (30.7) |
| `Ball<T, 2>` | `sqrt(X)` | `float` | 47.19 (30.1) | 89.33 (23.2) | 91.42 (22.9) |

- **A quotient of two limbs costs half a product of two limbs, a root 0.2 to 0.4 of one**: the
  interval's product of two limbs computes four directed two-limb products and their least and
  greatest, the quotient two two-limb quotients and two radii.
- **A ball's quotient or root costs 2 to 6.5 times the interval's**, the two conversions of each
  operand and of the result around it; against the ball's product, a few multiplications, it is
  9 to 49 times. So `Interval<T, 2>` does not go through the ball (a choice of the work, in the
  decisions log).

## The round-up intervals (version 0.15.0)

`x / y` and `sqrt(x)` of `kairn::upward::Interval<T>` and `Interval<double, 2>`, next to their
product `x * y`, inside one `Scope` (`bench/up_type.cpp`, `bench/x2_type.cpp`; the operands of the
default type's rows above, positive radicands, divisors away from 0). Each quotient converts its
operands to the default type, computes the default type's quotient to nearest inside a scope of
its own that sets the control register's mode to nearest, and converts back (the owner's decision
"Straightforward, then measure"; [the design](../design/enclosure-divsqrt.md#the-compositions)).
Checked before it was timed (10 functions per run, none failed): one limb equal to the default
kernels bit for bit, two limbs equal to the reference computed on the same operands through
volatile reads and containing the exact quotients and roots of the bounds (exact arithmetic).

| Type | Operation | `T` | M3, Apple clang 21 | Zen 2, Clang 18 | Zen 2, GCC 13 |
|---|---|---|---|---|---|
| `upward::Interval<T>` | `x * y` | `double` | 1.22 | 2.00 | 2.00 |
| `upward::Interval<T>` | `x / y` | `double` | 40.01 (32.7) | 32.76 (16.3) | 29.38 (14.7) |
| `upward::Interval<T>` | `sqrt(x)` | `double` | 33.22 (27.2) | 27.13 (13.5) | 24.83 (12.4) |
| `upward::Interval<T>` | `x * y` | `float` | 1.22 | 2.00 | 2.01 |
| `upward::Interval<T>` | `x / y` | `float` | 40.11 (32.8) | 32.45 (16.2) | 28.85 (14.4) |
| `upward::Interval<T>` | `sqrt(x)` | `float` | 32.39 (26.5) | 67.54 (29.6) | 24.79 (12.3) |
| `upward::Interval<T, 2>` | `x * y` | `double` | 2.04 | 3.39 | 2.98 |
| `upward::Interval<T, 2>` | `x / y` | `double` | 64.58 (31.4) | 48.21 (14.4) | 57.82 (19.4) |
| `upward::Interval<T, 2>` | `sqrt(x)` | `double` | 53.23 (25.7) | 35.55 (10.4) | 37.37 (12.5) |

- **The quotient costs 14 to 33 times the product**, the root 10 to 30 times. The product of the
  round-up type is a few instructions in a register; the quotient adds the default type's
  quotient (5 to 15 ns, above) and two writes of the control register, which cost more than the
  quotient on every machine: on the Mac about 34 ns per operation beyond the default quotient,
  on the Linux machine 14 to 24 ns.
- **`sqrt` of `float` with Clang 18 is bimodal across processes**: in 15 runs of the program on
  the Linux machine, 6 took about 27 ns per root and 9 about 68 ns, the same binary on the same
  pinned CPU; the table's median (67.5) is of the slow mode. Not investigated; the other rows of
  the same runs do not move.
- **What a faster division would need**: a kernel of its own computed under the mode upward, with
  IR operations of a division and a root rounded upward; the owner chose not to write one for now
  ([the design](../design/enclosure-divsqrt.md#what-is-left)).

### How it was measured (version 0.15.0)

As for version 0.14.0 above, `-O2`, 31 samples of about 4 ms, three runs of each configuration,
2026-12-17, with `-DKAIRN_BENCH_UPWARD2=ON` for the round-up program. The runs are in
[`results/enclosure-divsqrt/bench2/`](https://github.com/danielepanozzo/kairn/tree/main/results/enclosure-divsqrt/bench2)
(`kairn-bench-m2-O2`) and
[`results/enclosure-divsqrt/upward/`](https://github.com/danielepanozzo/kairn/tree/main/results/enclosure-divsqrt/upward)
(`kairn-bench-up-O2`), each naming version 0.15.0; `bench/s3_report.py --two` and `--upward` print
the two tables above from them.

| Machine | Load |
|---|---|
| the Mac | load average (1 min) 4.1 to 5.4 at the starts of the runs, 18.3 at the end of the third, other programs running on the machine; the absolute times of the second and third runs are about 12% above the first's, the ratios, taken within each run, are not |
| the Linux machine | load average 19.1 to 22.9 at the starts and the ends of the runs; pinned to logical CPU 24, its SMT sibling idle before and after (`mpstat`) |

Each run's spread (the median over the functions of the median over the minimum of its samples)
was 0.3 to 1.9% on the Linux machine, 0.9 to 4.0% on the Mac.
