# The round-up interval of K limbs in C++: a template, checked (step K1, C++ side)

A probe, not part of the library. `upward_generic.hpp` writes the networks and kernels of the
description `gen/kairn_gen/upward_k.py` once, for any number of limbs K >= 2 fixed at compile time,
over a policy of operations on a pair of lanes; the programs here check it against an exact oracle
(the four conclusions of the proofs' statements) on emulated tiny formats and on binary64 and
binary32, against the description's own evaluation, against the shipped kernels of two and four
limbs, and measure its speed, compile time and code size.

Machines: an Apple M3 Max (Apple clang 21; arm64, NEON) and an AMD EPYC 7452 (GCC 13 and Clang 18;
x86-64 with AVX2 and FMA, no AVX-512; a shared machine: every run there on at most 32 threads, and
its timings are noisier than the Mac's).

Summary: the template agrees bit for bit with the description at K = 2..8 and with the shipped
kernels of four limbs; it passes the exact oracle on every tiny-format and binary64 and binary32
run at K = 2..8 but for the products at precision 1 from four limbs (precision 2 passes at every
K); the questions these runs answer, with their conclusions, are in `../README.md`, sections 3 to 5.

## Files

| File | What it is |
| --- | --- |
| `upward_generic.hpp` | The template: `ug::Kernels<O, K>` (add, sub, neg, add_num, mul, mul_special, mul_num, sqr) over `ug::Net<O>` (two_sum ... lexmax), for a policy `O`: `RegOps` (one register of two doubles: SSE2 with FMA on x86-64, NEON on arm64) or `NumbersOps<A>` (two numbers, `A` = `HardArith<double>`, `HardArith<float>` or the emulated `tiny::Arith`). |
| `tiny.hpp` (`gen/tests/upward_generic_tiny.hpp` since step G5) | An emulated IEEE binary format, precision p and maximal exponent emax set at run time (Flocq's convention: emin = 3 - emax - p the exponent of eta, Omega = (2^p - 1) 2^(emax - p)): rounding upward with IEEE overflow, signed zeros, NaN, comparisons. |
| `tiny_crosscheck.cpp`, `tiny_crosscheck.py`, `run_crosscheck.sh` | `tiny.hpp` against `gen/kairn_gen/interp.py` on every datum, pair (add, sub, mul, lt, le, eq) and triple (fma, fms) of small formats. |
| `check_tiny.cpp`, `run_tiny.sh` | The template on tiny formats at K = 2..8 against an exact oracle: exhaustive over every canonical state of the smallest formats, random in classes otherwise. |
| `crosscheck_python.py`, `run_pycheck.sh` | The template against the description's own evaluation (`upward_k.Eval` on `interp.Machine`), bit for bit, at K = 2..8. |
| `check_b64.cpp`, `run_b64.sh` | The template in binary64 and binary32 on the hardware (rounding upward) at K = 2..8 against an exact oracle; against the shipped kernels of K = 4 (`kairn/upward4.hpp`) and K = 2 (`kairn/upward2.hpp`). |
| `opcount.py` | The sizes of the description's networks at K = 2..8 (statements and rounded operations), folded and unfolded add_num and mul_num. |
| `codesize.cpp`, `codesize.py`, `run_codesize.sh` | Compile time and code size per K, and whether a loop is left in a kernel (cycles of the control-flow graph of the disassembly). |
| `contraction.cpp`, `contraction.py` (`tests/objcode/upward_k_unit.cpp`, `upward_k.py` since step G5, without `--prototype`) | The printed template's kernels (step G4b; or the prototype's, `--prototype`) under the object-code rule of the shipped kernels: no contraction (the same fused multiply-adds, multiplications, additions and subtractions under `-ffp-contract=on` and `fast` as under `off`), at -O0 to -O3. |
| `bench.cpp` | Throughput and latency of the template at K = 3, 4, 6, 8 against the shipped kernels of four limbs. |
| `build.sh` | Builds the programs. |

The logs of every run below are in `../results/`.

## Build and run

From the repository root (BIN a build directory; on x86-64 `build.sh` adds `-mavx2 -mfma`):

```sh
sh experiments/upward-generic/cpp/build.sh BIN c++                  # or g++, clang++ [--gcc-install-dir=...]
sh experiments/upward-generic/cpp/run_crosscheck.sh BIN             # tiny.hpp against interp.py
sh experiments/upward-generic/cpp/run_tiny.sh BIN 32 exhaustive     # also: random, precision
sh experiments/upward-generic/cpp/run_pycheck.sh BIN 200            # the template against upward_k.py
sh experiments/upward-generic/cpp/run_b64.sh BIN 32 2000000
sh experiments/upward-generic/cpp/run_codesize.sh BIN/cs c++
python3 experiments/upward-generic/cpp/opcount.py
BIN/bench
```

The template printed from the description (step G4, `../GENERATOR.md`): `build.sh` also builds
`check_tiny_printed`, `check_b64_printed` and `bench_printed`, the same programs with the printed
template judged (and timed) in place of the prototype, each result compared with the prototype's
bit for bit (`run_tiny.sh BIN 32 random check_tiny_printed`; `run_codesize.sh OUT c++ -DUG_PRINTED`).
Since step G5 the printed template is the shipped `include/kairn/gen/upward_generic.hpp`.
`check_b64_printed` also runs binary32 in the register form (`ugp::RegOpsF`, step G4b), which the
prototype does not have. The object-code rule on the printed template: `python3
tests/objcode/upward_k.py --cxx c++ --workdir OUT [--variant none]` (before step G5
`contraction.py`, which also had `--prototype`); the compile time of one policy:
`tests/objcode/upward_k_unit.cpp` with `-DUG_ONLY=1..4` (its head says how).

Single runs: `check_tiny count|exhaustive|random|dump K P EMAX [N] [--threads T] [--seed S]
[--kernels add,mul,...] [--zeros plus] [--empties some]`; `check_b64 N [--threads T] [--seed S]
[--k 2345678] [--type double|float|both]`.

## The template

The networks and kernels are transcribed operation for operation from `upward_k.py` (the same
operations, operand order and statement order; K a template parameter where the module has its
constant K). Two departures, both stated in the header:

- add_num and mul_num compute with actual +0 limbs, x + (t, +0, ..., +0) and P times
  (|t|, +0, ..., +0), where the module folds the operations with its symbolic zero at trace time;
  the selects for a t that is not finite are the module's. These are the networks the Rocq model is
  about. They agree with the folded ones (the shipped kernels at K = 4) in value and state; in bits
  they agreed in every case run here.
- The selects whose mask is one scalar test (the guard's "both lanes pass", the product's case
  table, the slow paths) are branches, as the shipped kernels print them: the same values, the work
  not selected skipped. The guard is the test of both lanes, then a cold function (`guard_cold`,
  never inlined) with the per-lane renormalizations and selects; the special path of the products is
  the cold `mul_special_cold`.

min_nl and max_nl are those of each shipped form: `_mm_min_pd`/`_mm_max_pd` (SSE2), FMINNM/FMAXNM
(NEON), `a < b ? a : b` and `a > b ? a : b` (two numbers, hardware or emulated). Barriers (an empty
asm statement on a register) as the shipped kernels: on the inputs (the first one the pin), the
outputs, every sign change feeding a rounded operation and every product feeding a sum (rule U8).
The hardware kernels are compiled with `-frounding-math -ffp-contract=off` and run under the
rounding mode upward.

### Unrolling

A first version wrote the loops over limbs as `for` loops with compile-time bounds and
`#pragma GCC unroll 128`. Apple clang left loops in the products: at K = 4, `mul` kept 3 loops,
calls to memcpy and 122 stack accesses (the shipped `mul`: 0 loops, 52), `mul_num` and `sqr` one
loop each; at K = 6, `mul` 21 loops. The cause: the lengths of the product's lists (the carries of
each level) were counters, constant only after the unrolling the compiler declined; the arrays then
live in memory and are copied. In that version the K = 4 template's `mul` took 1.83 times the
shipped kernel's time per operation and `mul_num` 2.65 times (Mac, throughput).

The version here expands every loop at compile time: `each<B, E>(f)` calls `f(i)` for each i with i
a compile-time constant (a template recursion, the lambdas forced inline), and every list length is
a constant expression (`add_ncar`, `mul_ncar`, `mul_cap`, `errs_before`). No loop is left to the
compiler. With Apple clang 21 (`results/codesize_mac_clang.log`) no kernel and no cold function
has a loop at K = 3..8, and the stack accesses of `mul` at K = 4 are 40 (the shipped `mul`: 52).
With GCC 13 (`results/codesize_linux_gcc.log`) `mul` and the cold function of `mul_num` showed
one cycle of their control-flow graph at every K, and the shipped four-limb `mul` two: not loops.
`codesize.py` read two kinds of instructions wrongly: the call of the stack protector's failure
(Ubuntu's GCC protects the stack by default), which does not return, taken as falling through into
the block placed after it, which branches back; and a jump to GCC's cold section (`F.cold`), whose
target an object file leaves unresolved, taken as a jump to the next instruction. Since step G4b it
reads both targets from the relocations (`objdump -dr`), and no kernel, the template's (the
prototype's and the printed one's) or the shipped, has a cycle with GCC 13.

## Results

Logs: `../results/`. "Mac" the Apple M3 Max, "Linux" the AMD EPYC 7452.

### tiny.hpp against interp.py
Every datum, pair and triple of fp:1:-3:4, fp:2:-3:2, fp:3:-6:3, fp:1:-1:2 and every pair of
fp:4:-8:3: 21231, 65441, 1557101, 5447 and 267759 operations, 0 mismatches (Mac and Linux).

### The template against the description (run_pycheck.sh 200, Mac)
K = 2..8 on fp:1:-2:3, fp:2:-4:3, fp:3:-8:5, fp:4:-10:5, fp:5:-18:11: 35 runs of 1600 cases (200 per
kernel), 0 mismatches. add_num and mul_num: bit for bit with the module's kernels with C0 for ZERO,
and against the folded kernels 0 differences in value or state (and 0 in bits) in 7000 cases each.

### binary64 and binary32 (check_b64)
Mac (NEON; 200000 cases per kernel, K, type and form) and Linux (SSE2 with FMA; 2000000): 0 failures
at K = 2..8 in binary64 (register and two-number forms) and binary32 (two-number form). Shipped
K = 4 (register form on each machine, and the two-number form): 0 differences in bits for every
kernel, add_num and mul_num included. Shipped K = 2: add and sub differ in 27% of the cases
(539253 of 2000000), add_num in 14%, the generic result always tighter, never looser; neg, mul,
mul_num, sqr, mul_special identical. The reason: at K = 2 the generic sum keeps the error of e + t
(two_sum_nonpos, carried to the last level) where upward_add_2 rounds c = RU(e + t).

### Tiny formats (check_tiny, Linux, 32 threads)
Exhaustive (`tiny_exhaustive_linux.log`): every canonical state (zeros of every sign and every
empty state; the largest formats with +0 later limbs), every pair, every number t. K = 3
on seven formats up to fp:3:-4:1 (32.3 billion cases), K = 4 on six formats up to fp:2:-3:2 (33.3
billion), K = 5 on four formats up to fp:2:-2:1 (5.2 billion): 0 failed, but at K = 4 on fp:1:-3:4
(precision 1): mul 1029939 of 6747636736 pairs (I1 910392, I2 10577, I3 1029939), sqr 225 of 82144.
Smallest: sqr of x = U (0, 0, 0, 0) N (2, -1/2, -1/4, -1/8) gives U (nan, 0, 0, 0). In the
description's own evaluation the error terms, each rounded up at p = 1, reach Omega = 16, the
renormalization's RU(4 + 16) overflows to +inf and inf - inf gives the NaN. K = 3 passes every
format at p = 1.

Random (`tiny_random_linux.log`): K = 3..8 on fp:2:-5:4, fp:3:-10:7, fp:5:-18:11, fp:8:-25:12 and
fp:11:-29:10, 20 million cases per kernel: 30 runs of 160 million cases, 0 failed.

Precision (`tiny_precision_linux.log`): mul, sqr, mul_num and mul_special at K = 3..8, p = 1..6, two
maximal exponents each, 10 million cases per kernel: 0 failed but at p = 1 and emax 20 from K = 5
(mul 137125 to 267547, sqr 496298 to 815353 of 10 million; every failure a NaN bound). The smallest
precision without a failure found: 1 at K = 3, 2 at K = 4..8 (K = 4 fails at p = 1 in the
exhaustive run).

### Network sizes (opcount.py)
Statements (rounded operations), K = 2..8: add_k 30 (23), 75 (49), 129 (83), 198 (126), 282 (178),
381 (239), 495 (309); mul_k 9 (9), 40 (33), 113 (85), 257 (179), 482 (323), 803 (526), 1235 (797).
The +0 limbs (unfolded minus folded): add_num 6 (4), 17 (11), 33 (21), 54 (34), 80 (50), 111 (69),
147 (91); mul_num 2 (2), 14 (12), 47 (38), 121 (90), 251 (177), 452 (308), 739 (492).

### Speed (bench.cpp), ns per operation, ratio to the shipped kernel of four limbs

Mac, Apple clang, throughput / latency:

| | add | mul | sqr | add_num | mul_num |
| --- | --- | --- | --- | --- | --- |
| shipped K=4 | 14.25 / 24.83 | 14.41 / 34.54 | 21.30 / 43.98 | 12.58 / 21.26 | 10.05 / 22.26 |
| K=3 | 0.55 / 0.71 | 0.63 / 0.54 | 0.41 / 0.52 | 0.64 / 0.82 | 0.59 / 0.71 |
| K=4 | 1.00 / 0.95 | 1.45 / 1.05 | 1.03 / 1.00 | 1.18 / 1.10 | 1.56 / 1.56 |
| K=6 | 2.17 / 1.63 | 5.52 / 2.48 | 3.78 / 2.07 | 2.43 / 1.86 | 7.42 / 3.79 |
| K=8 | 3.97 / 2.33 | 14.86 / 6.25 | 10.46 / 4.83 | 4.41 / 2.70 | 20.20 / 9.15 |

Linux, GCC 13 (a loaded shared machine), throughput / latency:

| | add | mul | sqr | add_num | mul_num |
| --- | --- | --- | --- | --- | --- |
| shipped K=4 | 27.16 / 27.74 | 40.38 / 43.07 | 45.14 / 49.36 | 24.34 / 24.11 | 23.76 / 23.09 |
| K=3 | 0.56 / 0.67 | 0.29 / 0.47 | 0.31 / 0.51 | 0.68 / 0.77 | 0.46 / 0.89 |
| K=4 | 1.00 / 1.02 | 0.98 / 1.00 | 0.97 / 1.02 | 1.20 / 1.21 | 1.60 / 1.89 |
| K=6 | 2.00 / 1.93 | 3.27 / 2.99 | 3.09 / 2.83 | 2.29 / 2.27 | 5.30 / 5.44 |
| K=8 | 3.37 / 3.32 | 8.83 / 8.20 | 7.95 / 6.98 | 3.79 / 3.77 | 14.31 / 14.88 |

Linux, Clang 18 (`bench_linux_clang.log`), throughput ratios at K = 3, 4, 6, 8: add 0.59, 1.01,
2.30, 3.61; mul 0.38, 1.06, 3.77, 10.42; sqr 0.33, 1.02, 3.56, 8.72; add_num 0.67, 1.14, 2.27,
3.68; mul_num 0.50, 1.98, 5.88, 15.04. A second GCC run after the tests (`bench_linux_gcc_again.log`)
is within 4% of the first. add_num and mul_num pay for the +0 limbs (the unfolded networks); the
K = 4 mul on the Mac computes P and Q by selects on the case flags where the shipped kernel has one
branch per case, each with its own copy of the network.

### Compile time and code size (run_codesize.sh)
Compile time of the seven kernels at one K: Apple clang 0.28 s (K = 3) to 0.76 s (K = 8); Clang 18
0.96 s to 3.13 s; GCC 13 1.25 s to 8.09 s (K = 4 with the shipped kernels too). Size of mul, the
largest: Apple clang 1860 bytes (K = 3), 3272 (K = 4; shipped 5520), 5912, 10048, 16924, 26756
(K = 8); Clang 18 x86-64 2214, 3672 (shipped 6433), 6962, 12193, 20143, 30382; GCC 13 x86-64 1753,
3651 (shipped 9040), 7475, 13842, 22594, 33986 bytes. Clang 18 leaves no loop at any K
(`codesize_linux_clang.log`).

Building `check_tiny` (K = 2..8 over the emulated format, everything forced inline, in one unit)
with Clang 18 had not finished after 14 minutes on the EPYC and was stopped; GCC 13 built it.

### Notes
Arrays (packed forms): the policy carries over to a form of W intervals per register, but the
selects that are branches here (the case table of the products, add_num's test of t, the guard's
both-lanes test) would become the module's selects, with the scalar kernel as the fallback where
the guard fails for an element, as the shipped functions on arrays do. Float: binary32 is checked
in the two-number form only; a register form for float is not written.
