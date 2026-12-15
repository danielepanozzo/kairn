# Benchmarks, division and square root

What the division, the reciprocal and the square root of two limbs cost
([the design](../design/divsqrt.md), [the concept page](../../concepts/expansions.md#division-and-square-root)):
`x / y`, `x / a`, `a / y`, `kairn::recip(y)` and `kairn::sqrt(x)` of `Expansion<T, 2>` and of
`Packed<T, 2>`, for `double` and `float`, next to `x + y`, `x * y` and `x * a` on the same arrays,
and next to one division and one square root of `T`; and how large their errors were found to be.
Two machines, three compilers, `-O2`, three runs of each configuration; 2026-12-15 (UTC), at commit
`1e4bf6c7`, the tree of the public operations with the rows of the harness. Not measured on the
Windows machine. The harness and the commands are in
[`bench/`](https://github.com/danielepanozzo/kairn/tree/main/bench) (its README, "Division and square
root"); the measurements, one JSON file per run, in
[`results/divsqrt/bench/`](https://github.com/danielepanozzo/kairn/tree/main/results/divsqrt/bench),
and `bench/divsqrt_report.py` prints the tables below from them.

A **loop** is a loop of 512 independent operations over arrays in L1, in structure-of-arrays form
(one array per limb), timed per element: **scalar** is the operator of `Expansion<T, 2>` on numbers
read through raw pointers (the variant `op` of `bench/m2_soa.cpp`), which the compiler may
vectorize; **`Packed`** is the operator of `Packed<T, 2>`, $W$ elements per operation (2 `double`
or 4 `float` with NEON on the Mac, 4 or 8 with AVX2 on the Linux machine). The operand `a` is a
number of `T` near 1; `x` and `y` are random normalized numbers $\pm[1, 2)\,2^k$, $k$ in
$[-8, 8]$; the square root takes $\lvert x\rvert$. Every function was checked, byte for byte, against
the generated full kernel on the same arrays before it was timed (110 functions per run, none
failed). A time is the minimum over 31 samples of about 4 ms; a cell of the first tables is the
median over the three runs; a ratio is taken within one run. The file of these loops,
`bench/m2_soa.cpp`, is compiled as packed code, its scalar loops with it, as a client's translation
unit that uses `Packed` is: on the Linux machine with `-mavx2 -mfma`.

## In short

- **A quotient costs about one and a half to two and a half products.** `x / y` took 1.5 to 1.6
  times as long as `x * y` on the Mac and 1.9 to 2.4 times on the Linux machine, in every form and
  for both limb types; `a / y` about the same, `recip(y)` a little less; `x / a`, whose divisor is
  a limb, 1.1 to 1.3 times on the Mac and 1.5 to 1.7 on the Linux machine.
- **A square root costs about a product**: 0.9 to 1.0 times `x * y` on the Mac, 1.2 to 1.8 on the
  Linux machine.
- **In absolute terms**, for `double`: `x / y` 1.52 ns per quotient on the Mac in scalar code
  (1.34 with `Packed`), on the Linux machine 7.09 ns with GCC 13, which leaves the loop scalar, and
  1.82 ns with Clang 18, which vectorizes it (1.92 and 1.85 with `Packed`); `sqrt(x)` 0.95 ns on the
  Mac, 5.10 and 1.27 ns on the Linux machine. A `float` element costs about as much as a `double`
  one where the loop stays scalar, and about half where it is vectorized (by `Packed`, which holds
  twice as many, or by Clang).
- **Next to `T`**: one division of `double` took 0.13 ns per element on the Mac and 0.38 (Clang)
  to 1.50 ns (GCC) on the Linux machine; one `std::sqrt` 0.26 ns on the Mac and 2.6 ns on the
  Linux machine with either compiler, there more than the square root of two limbs with Clang
  (1.27 ns). Probably (*inferred*, not looked at in the machine code) because `std::sqrt` of the
  C library may set `errno` on Linux, which keeps its loop scalar, while the kernel's square root
  is IEEE 754's operation, which Clang vectorizes.
- **The errors** ([below](#the-errors)): over random operands, the quotients by two limbs stayed
  under half of their bound ($7.445u^2$ against $15u^2$), the quotient by a limb came to
  $2.85u^2$ against $3u^2$, and a search found the square root's bound nearly reached.

## The errors

Measured in the oracle's step of this work, not again here: for each kernel and format, $10^6$
random operands run through the generator's interpreter and each result judged exactly by the
oracle. The figure is the largest $\lvert z - v\rvert / (u^2\lvert v\rvert)$, $v$ the exact
quotient or square root, over the cases where the terms in $\eta$ of the bound are below $2^{-p}$ of
$u^2\lvert v\rvert$ (so that the relative error is what is measured); the claimed constant is that
of the bound proved.

| Kernel | Public forms | Claimed | `binary64` | `binary32` |
|---|---|---|---|---|
| [`div_2_2`](../../reference/div_2_2.md) | `finite::div(x, y)` | $15 + 56u$ | 7.445 | 5.904 |
| [`div_2_2_full`](../../reference/div_2_2_full.md) | `x / y`, `x /= y` | $15 + 56u$ | 5.754 | 5.803 |
| [`div_1_2`](../../reference/div_1_2.md) | `finite::div(a, y)`, `finite::recip(y)` | $15 + 56u$ | 4.906 | 4.776 |
| [`div_1_2_full`](../../reference/div_1_2_full.md) | `a / y`, `recip(y)` | $15 + 56u$ | 4.731 | 4.568 |
| [`div_2_1`](../../reference/div_2_1.md) | none (a building block) | 3 | 2.784 | 2.840 |
| [`div_2_1_entry`](../../reference/div_2_1_entry.md) | `finite::div(x, a)` | 3 | 2.848 | 2.667 |
| [`div_2_1_full`](../../reference/div_2_1_full.md) | none (a building block) | 3 | 2.804 | 2.627 |
| [`div_2_1_full_entry`](../../reference/div_2_1_full_entry.md) | `x / a`, `x /= a` | 3 | 2.820 | 2.732 |
| [`sqrt_2`](../../reference/sqrt_2.md) | `finite::sqrt(x)` | $\frac{25}{8}$ | 2.538 | 2.445 |
| [`sqrt_2_full`](../../reference/sqrt_2_full.md) | `sqrt(x)` | $\frac{25}{8}$ | 2.424 | 2.674 |

The core and the full kernel of an operation compute the same values on finite operands; their
figures differ because each had its own random operands. A search for hard cases reached
$3.1249999999993u^2$ for the square root in `binary64`, at
$x = \texttt{0x1.0000000000003p+1022} + \texttt{0x1.ffffffffff202p+968}$, within the bound
$\frac{25}{8} = 3.125$: the published constant cannot be lowered much. The probe written before
the work had found $6.69u^2$ for DWDivDW2 (as published, with Algorithm 7) and $6.09u^2$ with
Algorithm 9 over $10^5$ random `binary64` quotients
([Division and square root](../design/divsqrt.md#choice-dwdivdw2-not-dwdivdw3-a-choice-of-the-work-flagged)).

## Each configuration

Times in nanoseconds per element; `a + b`, `a * b`, `a / b` and `sqrt(a)` of `T` are the plain
operations on the leading limbs, `std::sqrt` for the last.

### the Mac (Apple M3 Max), Apple clang, `-O2`

3 runs; `Apple clang 21.0.0 (clang-2100.4.1.1) -O3 -DNDEBUG -O2 -ffp-contract=off`; packed backend neon (2 lanes of `double`, 4 of `float`); load average (1 min) 2.7 to 2.9 at the starts and the ends of the runs.

| Operation | `double`, scalar | `double`, `Packed` | `float`, scalar | `float`, `Packed` |
|---|---|---|---|---|
| `x + y` | 1.71 | 1.22 | 1.71 | 0.62 |
| `x * y` | 0.95 | 0.85 | 0.95 | 0.42 |
| `x * a` | 0.69 | 0.74 | 0.69 | 0.37 |
| `x / y` | 1.52 | 1.34 | 1.50 | 0.66 |
| `x / a` | 1.09 | 1.09 | 1.10 | 0.53 |
| `a / y` | 1.45 | 1.37 | 1.43 | 0.65 |
| `recip(y)` | 1.36 | 1.23 | 1.34 | 0.60 |
| `sqrt(x)` | 0.95 | 0.79 | 0.90 | 0.39 |
| `a + b` of `T` | 0.10 |  | 0.05 |  |
| `a * b` of `T` | 0.10 |  | 0.05 |  |
| `a / b` of `T` | 0.13 |  | 0.07 |  |
| `sqrt(a)` of `T` | 0.26 |  | 0.13 |  |

### the Linux machine (AMD EPYC 7452), GCC 13, `-O2`

3 runs; `GCC 13.3.0 -O3 -DNDEBUG -O2 -ffp-contract=off -mfma (packed code also -mavx2 -mfma)`; packed backend avx2 (4 lanes of `double`, 8 of `float`); load average (1 min) 31.3 to 36.4 at the starts and the ends of the runs.

| Operation | `double`, scalar | `double`, `Packed` | `float`, scalar | `float`, `Packed` |
|---|---|---|---|---|
| `x + y` | 5.38 | 1.35 | 5.38 | 0.67 |
| `x * y` | 2.92 | 0.92 | 2.77 | 0.46 |
| `x * a` | 2.41 | 0.77 | 2.24 | 0.38 |
| `x / y` | 7.09 | 1.92 | 6.41 | 0.88 |
| `x / a` | 4.93 | 1.54 | 4.63 | 0.70 |
| `a / y` | 7.12 | 2.03 | 6.43 | 0.94 |
| `recip(y)` | 6.83 | 1.89 | 6.17 | 0.87 |
| `sqrt(x)` | 5.10 | 1.28 | 3.92 | 0.55 |
| `a + b` of `T` | 0.32 |  | 0.32 |  |
| `a * b` of `T` | 0.32 |  | 0.32 |  |
| `a / b` of `T` | 1.50 |  | 1.05 |  |
| `sqrt(a)` of `T` | 2.56 |  | 1.65 |  |

### the Linux machine (AMD EPYC 7452), Clang 18, `-O2`

3 runs; `Clang 18.1.3 (1ubuntu1) -O3 -DNDEBUG -O2 -ffp-contract=off -mfma (packed code also -mavx2 -mfma)`; packed backend avx2 (4 lanes of `double`, 8 of `float`); load average (1 min) 30.9 to 35.2 at the starts and the ends of the runs.

| Operation | `double`, scalar | `double`, `Packed` | `float`, scalar | `float`, `Packed` |
|---|---|---|---|---|
| `x + y` | 1.31 | 1.32 | 0.66 | 0.66 |
| `x * y` | 0.83 | 0.83 | 0.41 | 0.41 |
| `x * a` | 0.68 | 0.69 | 0.34 | 0.34 |
| `x / y` | 1.82 | 1.85 | 0.84 | 0.85 |
| `x / a` | 1.43 | 1.45 | 0.65 | 0.66 |
| `a / y` | 1.88 | 1.88 | 0.87 | 0.87 |
| `recip(y)` | 1.78 | 1.81 | 0.82 | 0.83 |
| `sqrt(x)` | 1.27 | 1.27 | 0.48 | 0.48 |
| `a + b` of `T` | 0.12 |  | 0.06 |  |
| `a * b` of `T` | 0.12 |  | 0.06 |  |
| `a / b` of `T` | 0.38 |  | 0.13 |  |
| `sqrt(a)` of `T` | 2.61 |  | 1.65 |  |

### In units of `x * y`

The time of each loop over the time of the loop of `x * y` of the same run and the same form (scalar or `Packed`), the lowest and the highest over the runs of `-O2` (one value where they agree).

| Operation | Mac, scalar | Mac, `Packed` | GCC 13, scalar | GCC 13, `Packed` | Clang 18, scalar | Clang 18, `Packed` |
|---|---|---|---|---|---|---|
| `x / y`, `double` | 1.6 | 1.6 | 2.4 | 2.1 | 2.2 | 2.2 |
| `x / a`, `double` | 1.1 | 1.3 | 1.7 | 1.7 | 1.7 | 1.7 |
| `a / y`, `double` | 1.5 | 1.6 | 2.4 | 2.2 | 2.3 | 2.3 |
| `recip(y)`, `double` | 1.4 | 1.5 | 2.3 | 2.1 | 2.2 | 2.2 |
| `sqrt(x)`, `double` | 1.0 | 0.9 | 1.7 to 1.8 | 1.4 | 1.5 | 1.5 |
| `x / y`, `float` | 1.6 | 1.5 to 1.6 | 2.3 | 1.9 | 2.0 | 2.1 |
| `x / a`, `float` | 1.1 | 1.2 to 1.3 | 1.7 | 1.5 | 1.6 | 1.6 |
| `a / y`, `float` | 1.5 | 1.5 | 2.3 | 2.1 | 2.1 | 2.1 |
| `recip(y)`, `float` | 1.4 | 1.4 | 2.2 | 1.9 | 2.0 | 2.0 |
| `sqrt(x)`, `float` | 0.9 | 0.9 | 1.4 | 1.2 | 1.2 | 1.2 |

## How it was measured

| Machine | Compilers and flags | Load |
|---|---|---|
| the Mac (Apple M3 Max) | Apple clang 21, `-O2 -ffp-contract=off`, NEON | shared with this work's other runs, none running during the timing; not pinned (macOS has no affinity) |
| the Linux machine (AMD EPYC 7452, 2 x 32 cores) | GCC 13.3 and Clang 18.1, `-O2 -ffp-contract=off -mfma`, and `-mavx2` for the files of `Packed` | shared with other users: load average 30.9 to 37.4 (`uptime`, 1 min) at the starts and the ends of the runs; each run pinned to one logical CPU (`taskset -c 5`) |

The command of each run is in the README of `bench/`; `--filter m2v/tp/,m2vf/tp/` times the loops
in L1 of `m2_soa.cpp` for `double` and `float`, the rows of this page among them.
