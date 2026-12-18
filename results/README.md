# Stored results

Summaries of brute-force runs and benchmark measurements, by milestone, as written by the tools
that produced them. The pages under `docs/developer/results/` are written from these files, and so
is the section Measured of each kernel's reference page (`docs/tools/reference.py`). Nothing here
is an input of the library, of the generator, or of the proofs.

- `milestone1/brute/`: summaries of brute-force runs (`tests/brute/brute.py collect`), one file
  per machine; `supplementary/`, runs of a few kernels, at the commit of the others or a later
  one.
- `milestone1/bench/`: benchmark measurements.
- `milestone1/mutants/`: what the tests catch of the faults that `tests/kernel_mutants.py` plants
  in the generated scalar kernels, and the analysis of those that nothing caught (its `README.md`).
- `milestone1/costs/`: the costs of Milestone 1, which `docs/developer/results/costs-milestone1.md`
  reports: compile times (`compile/`), the check of the environment (`checks/`), MSVC's stack
  cookie (`gs/`) and the times of the quick tier in CI (`ci/`).
- `milestone2/brute/`: the summaries of the brute-force runs of Milestone 2, as for Milestone 1,
  with `supplementary/`; `emulated/` (the
  exhaustive tier on emulated formats) and `lengths/` (`tests/brute/lengths.py`), which the
  reference pages do not show.
- `milestone2/bench/`: benchmark measurements of Milestone 2, one JSON file per run of a harness
  of `bench/`, named by what was measured, the machine, the compiler and the optimization level;
  `bench/m2_report.py` prints the tables of `docs/developer/results/bench-milestone2.md` from them.
- `milestone2/costs/`: compile times and run times of the operations of `Ball` in each setting of
  `KAIRN_ENCLOSURE_CODE` (`bench/enclosure_costs.py`), which
  `docs/developer/results/costs-milestone2.md` reports.
- `milestone2/search/`: the adversarial search after the runs (`oracle/kairn-oracle search`), per
  kernel and format the best line of every quantity with its value, one file per run: from the
  strata alone, and with every seed through the interpreter and through a compiled runner;
  `docs/developer/results/brute-milestone2.md` reports it ("The adversarial search").
- `upward/exhaustive.json`: the kernels of the round-up interval on every case of the formats of
  their statements of precision 1 to 4, through the generator's interpreter in each form of
  `max_nl`, judged by the oracle (`tests/brute/upward.py collect`): the commands, the commits, and per
  kernel, format and form the cases and the oracle's counts of each class of its claim
  (docs/developer/testing.md, "The round-up interval").
- `upward/mutants.json`: the faults that `tests/kernel_mutants.py --upward` plants in the two-number
  form of the round-up interval's kernels, a line per mutant with what caught it (each tier's
  cross-checks, the comparison with the interpreter), from the run of
  docs/developer/testing.md, "The round-up interval".
- `upward/bench/`: benchmark measurements of the round-up interval (`<kairn/upward.hpp>`), one JSON
  file per run of `kairn-bench-up` made by `bench/up_run.py` (`main-`, `checks-...-cK-`, `msvc-`, named
  by the machine, the compiler and the optimization level), and the record of every attempt, kept or
  set aside (`attempts-*.json`); `bench/up_report.py` prints the tables of
  `docs/developer/results/bench-upward.md` from them. `4710839b/`, the runs of the first version of
  that page, whose program loaded the pointers of its arrays again in its loops; `unord/` and
  `placement/`, the summaries of two programs run alternately on one machine (the old and the new test
  of an empty operand on arm64; the program of `4710839b/` and that of these runs on Zen 2), which
  the page's section "What changed" reports.
- `upward2/bench/`: benchmark measurements of the round-up interval of two limbs
  (`<kairn/upward2.hpp>`), one JSON file per run of `kairn-bench-up` built with
  `KAIRN_BENCH_UPWARD2`, made by `bench/up_run.py` with the item `upward2` (`upward2-`, named by the
  machine, the compiler and the optimization level), and the record of every attempt
  (`attempts-*-upward2.json`); `bench/x2_report.py` prints the tables of the section "Two limbs" of
  `docs/developer/results/bench-upward.md` from them.
- `upward4/bench/`: the speed gate of the round-up interval of four limbs (`<kairn/upward4.hpp>`,
  step G6 of `docs/developer/design/upward-k.md`), taken before the experimental four-limb header was
  removed: one JSON file per run of `kairn-bench-up-LEVEL --reps 31 --filter x4/,x4a/,x4g/,x4ga/`
  built with `KAIRN_BENCH_UPWARD2` and `KAIRN_BENCH_UPWARD4` at commit `01555f8a` (`gate-`, named by the
  machine, the compiler, the optimization level and the run), three runs per configuration. Each
  file has, on the same operands, the type (`x4/.../native`, `x4a/.../native`), the generated kernels
  called directly (`x4g/.../gen`, `x4ga/.../gen`) and the experimental header (`x4g/.../hdr`,
  `x4ga/.../hdr`); the gate's ratio of an entry is the type's median over the header's within a run,
  and the median of the three runs. `bench/x4_gen.cpp`, which timed the header, went with it.
- `upward-float/bench/`: the round-up intervals of two and four limbs in `float` against `double`
  (version 0.8.0): one JSON file per run of `kairn-bench-up-LEVEL` built with `KAIRN_BENCH_UPWARD2`
  and `KAIRN_BENCH_UPWARD4`, made by `bench/up_run.py` with the item `float` (`float-`, named by the
  machine, the compiler, the optimization level and the run), three runs per configuration, and the
  record of every attempt (`attempts-*-float.json`). Each file has, on the same operands, the types
  of `bench/xf_type.cpp` (`xf2`, `xd2`, `xf4`, `xd4`, and their functions on arrays `xf2a`, `xd2a`,
  `xf4a`, `xd4a`); `bench/xf_report.py` prints the tables of the section "Float limbs" of
  `docs/developer/results/bench-upward.md` from them.
- `expansion4/bench/`: benchmark measurements of the experimental `Expansion<T, 4>`
  (`kairn/experimental/expansion4.hpp`, EXPERIMENTAL, NOT VERIFIED), one text file per run of
  `kairn-bench-e4-LEVEL` (`bench/e4.cpp`), as the program prints it, named by the machine, the
  compiler, the optimization level and the run; `docs/developer/results/bench-expansion4.md` gives
  their tables.
- `upward-k/bench/`: the round-up interval of any number of limbs (`<kairn/upward_k.hpp>`) against
  the types of two and four limbs: one JSON file per run of `kairn-bench-up-LEVEL` built with
  `KAIRN_BENCH_UPWARD2`, `KAIRN_BENCH_UPWARD4` and `KAIRN_BENCH_UPWARD_K`, made by `bench/up_run.py`
  with the item `k` (`k-`, named by the machine, the compiler, the optimization level and the run),
  three runs per configuration, and the record of every attempt (`attempts-*-k.json`). Each file has,
  on the same operands, `Interval<double, K>` and `Interval<float, K>` for `K` = 2 to 8 (`xd2` to
  `xd8`, `xf2` to `xf8`; 2 and 4 the shipped types of `bench/xf_type.cpp`, the others the generic
  kernels of `bench/xk_type.cpp`) and their functions on arrays (`xd2a` ...); `bench/xk_report.py`
  prints the tables of the section "Any number of limbs" of `docs/developer/results/bench-upward.md`
  from them.
- `divsqrt/bench/`: benchmark measurements of the division, the reciprocal and the square root of
  two limbs, one JSON file per run of `kairn-bench-m2-O2 --filter m2v/tp/,m2vf/tp/` (`bench/m2_soa.cpp`,
  its rows `div22`, `div21`, `div12`, `recip2`, `sqrt2`, `div11`, `sqrt11` next to `add22` and
  `mul22`), named by the machine, the compiler, the optimization level and the run, three runs per
  configuration; `bench/divsqrt_report.py` prints the tables of
  `docs/developer/results/bench-divsqrt.md` from them.
- `enclosure-divsqrt/bench/`: benchmark measurements of the division and the square root of an
  interval of one limb (stage S3), one JSON file per run of `kairn-bench-m2-O2 --filter
  m2/tp/interval_,m2f/tp/interval_` (`bench/m2.cpp`, its rows `interval_div_1` and
  `interval_sqrt_1` next to `interval_mul_1`), named by the machine, the compiler, the optimization
  level and the run, three runs per configuration; `bench/s3_report.py` prints the table of
  `docs/developer/results/bench-enclosure-divsqrt.md` from them. Version 0.14.0.
- `enclosure-divsqrt/bench2/` and `enclosure-divsqrt/upward/`: the same of version 0.15.0, for the
  intervals and balls of one and two limbs (`kairn-bench-m2-O2`) and for the round-up intervals of
  one and two limbs (`kairn-bench-up-O2` with `KAIRN_BENCH_UPWARD2=ON`), next to the products of
  each type; `bench/s3_report.py --two` and `--upward` print their tables.
- `brute-code.json`: for every commit that a summary under `*/brute/` names as the code of its
  runs, the SHA-256 of the code and of the claims of every kernel and loop at that commit, written
  from the repository's history by `docs/tools/brute_code.py`. A kernel's reference page shows the
  stored runs of every campaign whose fingerprint at the run's commit is that of the kernel's code
  now, and no other, and marks those whose claims were not the claims now. After storing the
  summary of a run of a new commit, run
  `python3 docs/tools/brute_code.py` and commit what it writes: `docs/tools/reference.py` refuses a
  summary whose commit the file does not have.
