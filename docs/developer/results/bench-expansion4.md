# Benchmarks, the experimental four-limb number

What the experimental `kairn::Expansion<T, 4>` of `<kairn/experimental/expansion4.hpp>` costs
(**EXPERIMENTAL**; when these were measured no bound of it was proved, and since the owner's decisions of 2026-12-15 its sum and difference are, its product and square not; [the concept page](../../concepts/experimental.md)),
next to `Expansion<T, 2>` and next to the prototype of the probe that chose its networks
(`experiments/expansion4/cpp/rn4.hpp`: the same networks and the same fix-up, written by hand and
inlined by force). Two machines, three compilers, `-O2` and `-O3`, three runs of each
configuration; 2026-12-10, on the tree of step E1 (the header's code as committed). The harness is
`bench/e4.cpp` (its [README](https://github.com/danielepanozzo/kairn/tree/main/bench), "The
experimental four-limb number"); the outputs, one text file per run as the program prints it, are in
[`results/expansion4/bench/`](https://github.com/danielepanozzo/kairn/tree/main/results/expansion4/bench),
and `bench/e4_report.py` prints the tables below from them.

The loops are the probe's: each operation in a loop of 512 independent operations over arrays
(**throughput**); a chain of 512 dependent operations (**latency**: a running sum, a running product
by factors near 1, repeated squares of 1); a Horner evaluation of degree 8 (8 products and 8 sums);
a 3x3 determinant (9 products, 5 sums or differences). The operands are random normalized numbers
of four limbs, heads in $[2^{-4}, 2^4)$ of either sign; the two-limb operands are their first two
limbs. A time is the minimum over 300 samples of a loop; a ratio is of two minima of one run; a
cell is the median over the three runs.

## In short

- **Four limbs against two**: 3.3 to 6.0 times the time of two limbs in the dependent chains and in
  Horner's rule on Zen 2 (to 8.8 on the M3, whose two-limb Horner is fast), 6.5 to 16 times in the
  loops of independent sums and products that the compilers leave scalar, and up to 55 times where a
  compiler vectorizes the two-limb loop and not the four-limb one (Clang, the determinants and the
  `float` loops). About 30 to 55 ns per operation in a chain on either machine, 13 to 35 ns per
  operation in a loop that stays scalar.
- **Against the probe's prototype**: 0.71 to 1.18 times its time wherever both are scalar code;
  on the M3 0.79 to 0.98, faster in every loop. The library's number pays nothing for being a
  type with operators rather than functions on arrays, and needs no inlining by force.
- **Vectorization decides the outliers** (*inferred*, from the runs without the vectorizers). GCC 13
  at `-O3` vectorizes the prototype's loops of sums and of squares and not the type's (1.9 to 3.7
  times the prototype's time); Clang 18 vectorizes the type's loop of `double` squares and the
  prototype's of `float` squares, and its loops of two limbs. Without the compilers'
  vectorizers ([below](#without-the-vectorizers)) every ratio to the prototype is 0.78 to 1.06.
- **`float` against `double`**: the same time, within the noise, wherever the code is scalar; a
  four-limb `float` gives 96 bits, fewer than two limbs of `double` (106), at four to five times
  the cost in a chain: `float` limbs are for a machine or a format that has nothing wider.

## The ratios

The lowest and the highest, over the six configurations, of each loop's median ratio.

| Loop | 4 / 2 limbs, `double` | 4 / 2 limbs, `float` | 4 limbs / probe, `double` | 4 limbs / probe, `float` |
|---|---|---|---|---|
| add  throughput | 6.51 to 11.37 | 6.47 to 21.88 | 0.93 to 1.96 | 0.95 to 3.71 |
| mul  throughput | 12.35 to 16.26 | 12.95 to 31.40 | 0.92 to 1.05 | 0.93 to 1.10 |
| sqr  throughput | 5.15 to 11.39 | 3.69 to 27.10 | 0.81 to 1.87 | 0.90 to 3.59 |
| add  latency | 3.35 to 4.59 | 3.29 to 4.34 | 0.78 to 1.05 | 0.79 to 1.00 |
| mul  latency | 3.97 to 5.98 | 3.94 to 5.58 | 0.71 to 1.12 | 0.76 to 1.06 |
| sqr  latency | 3.62 to 5.50 | 3.56 to 5.23 | 0.96 to 1.13 | 0.96 to 1.07 |
| Horner deg 8 (16 ops) | 3.84 to 8.84 | 3.94 to 8.40 | 0.94 to 1.18 | 0.89 to 1.18 |
| det 3x3 (14 ops) | 8.83 to 31.98 | 8.79 to 54.89 | 0.88 to 1.01 | 0.88 to 1.01 |

## Each configuration

Times in nanoseconds per operation (Horner: per evaluation; det: per determinant).

### linux-clang-O2

3 runs; `Clang 18.1.3 -O3 -DNDEBUG -O2 -ffp-contract=off -mfma`; load average (1 min) 64.9 to 82.5 at the starts and the ends of the runs.

| Loop | `double`: 4 limbs, ns | / probe | / 2 limbs | `float`: 4 limbs, ns | / probe | / 2 limbs |
|---|---|---|---|---|---|---|
| add  throughput | 32.6 | 0.97 | 11.37 | 32.0 | 0.96 | 21.64 |
| mul  throughput | 33.9 | 1.01 | 16.26 | 33.5 | 1.00 | 31.40 |
| sqr  throughput | 8.4 | 0.81 | 6.13 | 26.4 | 3.59 | 27.10 |
| add  latency | 39.1 | 0.78 | 3.69 | 46.4 | 0.91 | 4.33 |
| mul  latency | 39.3 | 0.76 | 4.56 | 48.2 | 0.93 | 5.51 |
| sqr  latency | 32.3 | 1.00 | 3.78 | 35.2 | 1.07 | 4.05 |
| Horner deg 8 (16 ops) | 617.4 | 0.99 | 4.42 | 733.0 | 1.18 | 5.21 |
| det 3x3 (14 ops) | 507.3 | 0.96 | 31.65 | 524.3 | 1.01 | 54.89 |

### linux-clang-O3

3 runs; `Clang 18.1.3 -O3 -DNDEBUG -O3 -ffp-contract=off -mfma`; load average (1 min) 73.1 to 80.6 at the starts and the ends of the runs.

| Loop | `double`: 4 limbs, ns | / probe | / 2 limbs | `float`: 4 limbs, ns | / probe | / 2 limbs |
|---|---|---|---|---|---|---|
| add  throughput | 33.4 | 0.99 | 11.28 | 33.0 | 0.97 | 21.88 |
| mul  throughput | 34.6 | 1.04 | 14.29 | 34.1 | 1.01 | 30.70 |
| sqr  throughput | 8.8 | 0.81 | 5.15 | 26.9 | 3.57 | 27.10 |
| add  latency | 41.0 | 0.83 | 3.71 | 47.3 | 0.97 | 4.34 |
| mul  latency | 40.8 | 0.80 | 4.48 | 48.9 | 0.98 | 5.58 |
| sqr  latency | 33.8 | 0.99 | 3.77 | 35.5 | 1.07 | 4.00 |
| Horner deg 8 (16 ops) | 601.6 | 1.01 | 4.18 | 619.0 | 1.05 | 4.32 |
| det 3x3 (14 ops) | 516.2 | 0.96 | 31.98 | 531.6 | 0.99 | 54.01 |

### linux-gcc-O2

3 runs; `GNU 13.3.0 -O3 -DNDEBUG -O2 -ffp-contract=off -mfma`; load average (1 min) 64.6 to 84.5 at the starts and the ends of the runs.

| Loop | `double`: 4 limbs, ns | / probe | / 2 limbs | `float`: 4 limbs, ns | / probe | / 2 limbs |
|---|---|---|---|---|---|---|
| add  throughput | 32.3 | 1.04 | 6.70 | 34.8 | 1.08 | 7.06 |
| mul  throughput | 32.8 | 1.05 | 12.92 | 33.1 | 1.10 | 14.38 |
| sqr  throughput | 29.3 | 1.00 | 11.39 | 28.6 | 1.04 | 12.48 |
| add  latency | 50.6 | 1.05 | 4.59 | 46.9 | 0.99 | 4.15 |
| mul  latency | 53.3 | 1.12 | 5.98 | 49.6 | 1.06 | 5.40 |
| sqr  latency | 50.5 | 1.13 | 5.50 | 47.8 | 1.06 | 5.23 |
| Horner deg 8 (16 ops) | 772.8 | 1.18 | 5.24 | 689.6 | 1.05 | 4.87 |
| det 3x3 (14 ops) | 554.5 | 1.01 | 9.36 | 470.0 | 0.94 | 8.79 |

### linux-gcc-O3

3 runs; `GNU 13.3.0 -O3 -DNDEBUG -O3 -ffp-contract=off -mfma`; load average (1 min) 64.6 to 84.5 at the starts and the ends of the runs.

| Loop | `double`: 4 limbs, ns | / probe | / 2 limbs | `float`: 4 limbs, ns | / probe | / 2 limbs |
|---|---|---|---|---|---|---|
| add  throughput | 30.9 | 1.96 | 6.51 | 31.7 | 3.71 | 6.47 |
| mul  throughput | 30.7 | 0.99 | 12.35 | 30.6 | 1.00 | 12.95 |
| sqr  throughput | 26.9 | 1.87 | 10.45 | 26.1 | 3.59 | 11.16 |
| add  latency | 37.2 | 1.00 | 3.35 | 37.8 | 1.00 | 3.29 |
| mul  latency | 35.7 | 0.71 | 3.97 | 35.9 | 0.76 | 3.94 |
| sqr  latency | 33.9 | 1.00 | 3.62 | 32.9 | 0.98 | 3.56 |
| Horner deg 8 (16 ops) | 568.5 | 0.95 | 3.84 | 578.0 | 0.93 | 3.94 |
| det 3x3 (14 ops) | 499.6 | 1.01 | 8.83 | 497.8 | 1.01 | 8.87 |

### mac-appleclang-O2

3 runs; `AppleClang 21.0.0.21000401 -O3 -DNDEBUG -O2 -ffp-contract=off`; load average (1 min) 19.1 to 19.8 at the starts and the ends of the runs.

| Loop | `double`: 4 limbs, ns | / probe | / 2 limbs | `float`: 4 limbs, ns | / probe | / 2 limbs |
|---|---|---|---|---|---|---|
| add  throughput | 14.2 | 0.94 | 7.57 | 14.1 | 0.95 | 7.53 |
| mul  throughput | 13.1 | 0.92 | 13.37 | 12.9 | 0.93 | 13.20 |
| sqr  throughput | 7.3 | 0.91 | 8.13 | 3.6 | 0.90 | 3.98 |
| add  latency | 39.4 | 0.84 | 3.84 | 39.3 | 0.79 | 3.87 |
| mul  latency | 39.3 | 0.83 | 4.98 | 39.2 | 0.80 | 5.13 |
| sqr  latency | 31.4 | 0.96 | 3.98 | 31.4 | 0.96 | 4.10 |
| Horner deg 8 (16 ops) | 593.8 | 0.94 | 8.84 | 592.6 | 0.89 | 8.40 |
| det 3x3 (14 ops) | 264.2 | 0.88 | 11.23 | 263.4 | 0.88 | 11.20 |

### mac-appleclang-O3

3 runs; `AppleClang 21.0.0.21000401 -O3 -DNDEBUG -O3 -ffp-contract=off`; load average (1 min) 19.1 to 19.8 at the starts and the ends of the runs.

| Loop | `double`: 4 limbs, ns | / probe | / 2 limbs | `float`: 4 limbs, ns | / probe | / 2 limbs |
|---|---|---|---|---|---|---|
| add  throughput | 14.2 | 0.93 | 7.18 | 15.1 | 0.95 | 7.14 |
| mul  throughput | 14.1 | 0.92 | 13.28 | 13.8 | 0.94 | 14.20 |
| sqr  throughput | 7.9 | 0.97 | 8.22 | 3.7 | 0.98 | 3.69 |
| add  latency | 42.2 | 0.93 | 4.12 | 39.4 | 0.82 | 3.87 |
| mul  latency | 39.3 | 0.83 | 4.93 | 39.3 | 0.83 | 4.75 |
| sqr  latency | 31.5 | 0.97 | 3.95 | 31.4 | 0.97 | 4.06 |
| Horner deg 8 (16 ops) | 535.2 | 1.02 | 7.48 | 534.6 | 1.02 | 7.58 |
| det 3x3 (14 ops) | 265.4 | 0.88 | 11.27 | 263.7 | 0.88 | 11.21 |

## Without the vectorizers

One run of each of GCC 13 and Clang 18 at `-O3` on Zen 2, built by hand with `-fno-tree-vectorize`
(GCC) or `-fno-vectorize -fno-slp-vectorize` (Clang), pinned as the other runs, in
`results/expansion4/bench/novec/`. Four limbs over the prototype, in every loop and for both types:
0.80 to 1.01 with GCC, 0.78 to 1.06 with Clang (the loops of independent sums and products 0.98 to
1.04, of squares 0.90 to 0.92; the chains 0.78 to 1.06; Horner 0.94 to 1.04; the determinant 0.96
to 1.01). The two-limb loops are then scalar too, and four limbs take 6.6 to 15.5 times their time
in the loops of independent operations, 3.3 to 5.6 in the chains and Horner's rule. *Measured*: the times;
*inferred*: that the outliers of [The ratios](#the-ratios) are the vectorizers' choices, from their
disappearing here (the machine code was not read).

## How it was measured

| Machine | Configurations | Conditions |
|---|---|---|
| M3: macOS 26.6 arm64, Apple M3 Max (12 performance, 4 efficiency cores) | Apple clang 21, `-O2` and `-O3` | shared with the builds and tests of other authors: the 1-minute load average was 19.1 to 19.8 at the starts and the ends of the runs (recorded in each file); no affinity; three runs per configuration, one after the other |
| Zen 2: Linux x86-64 (Ubuntu 24.04), AMD EPYC 7452, 2 x 32 cores | GCC 13.3 and Clang 18.1, `-O2` and `-O3`, `-mfma` | shared, load average 64 to 85; each run pinned (`taskset`) to the CPU of logical CPUs 4 to 7, 12 to 15, 20 to 23 and 28 to 31 whose usage and its SMT sibling's (CPU + 64) were the lowest over the 2 s before it; those usages, 0.5% to 64%, are in `linux-placement.txt`: the machine had no idle core, and a sibling's work slows a run |

- **Flags**: those of the other harnesses, `-ffp-contract=off`, `NDEBUG` (so `KAIRN_CHECKS` is 0),
  hardware FMA as `kairn::fma` gives it; recorded in each file.
- **Checks**: none beyond the program's checksum; the tests of the type are its exact checks
  ([Testing](../testing.md#the-experimental-header)).
- **Statistic**: the minimum over 300 samples of a loop of 512 operations, after 5 samples
  discarded and a second of work; the medians are printed beside the minima in each file.
- **Measured**: the times. **Inferred**: the explanations.

## Not measured

- MSVC: the header compiles and its tests pass with MSVC 19.52 ([Testing](../testing.md#the-experimental-header)),
  but it was not timed.
- Functions on arrays and packed kernels of four limbs: they do not exist yet.
- A quiet machine: both machines were shared, the M3 at a load average of about 19; the minima of
  300 samples are robust to most of it, and the three runs of a configuration agree within a few
  percent, but these are not the conditions of the [Milestone 2 benchmarks](bench-milestone2.md).
