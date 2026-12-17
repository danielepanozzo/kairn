#!/usr/bin/env python3
"""s3_report.py: the table of the division and the square root of an interval of one limb (stage S3)
in docs/developer/results/bench-enclosure-divsqrt.md, from the stored runs of the M2 harness.

    python3 bench/s3_report.py results/enclosure-divsqrt/bench

Each file is one run of kairn-bench-m2-O2 with --filter m2/tp/interval_,m2f/tp/interval_
(bench/README.md, "Of an interval of one limb"). A cell is the median over the runs of a
configuration (machine and compiler) of each run's minimum over its samples, in nanoseconds per
operation; a ratio is taken within one run, against X * Y of the same limb type and variant, and
its median over the runs is printed. Python 3 standard library only.
"""
import glob
import json
import os
import statistics
import sys

ROWS = [("interval_mul_1", "X * Y"), ("interval_div_1", "X / Y"), ("interval_sqrt_1", "sqrt(X)")]
BACKENDS = [("m2", "double"), ("m2f", "float")]
VARIANTS = [("kairn", "the kernel"), ("op", "the operator")]


def configuration(d, path):
    """The column of a run: the processor and the compiler with its major version, as the run
    recorded them (an Apple M3 Max with Apple clang 21: "M3, Apple clang 21")."""
    cpu = d["machine"]["cpu"]
    cpu = "M3" if "M3" in cpu else "Zen 2" if "EPYC 7452" in cpu else cpu
    words = d["compiler"].split(" (")[0].split()
    return "%s, %s %s" % (cpu, " ".join(words[:-1]), words[-1].split(".")[0])


def main(argv):
    if len(argv) != 2:
        sys.exit(__doc__.strip().split("\n\n")[1].strip())
    runs = {}
    for path in sorted(glob.glob(os.path.join(argv[1], "*.json"))):
        with open(path, encoding="utf-8") as f:
            d = json.load(f)
        times = {r["name"]: r["ns_min"] for r in d["results"]}
        runs.setdefault(configuration(d, path), []).append(times)
    configs = sorted(runs)
    head = "| Operation | `T` | Variant | " + " | ".join(configs) + " |"
    print(head)
    print("|" + "---|" * (3 + len(configs)))
    for backend, t in BACKENDS:
        for variant, vname in VARIANTS:
            for kernel, op in ROWS:
                name = "%s/tp/%s/%s" % (backend, kernel, variant)
                cells = []
                for c in configs:
                    ns = [r[name] for r in runs[c] if name in r]
                    ratio = [r[name] / r["%s/tp/interval_mul_1/%s" % (backend, variant)] for r in runs[c]
                             if name in r and "%s/tp/interval_mul_1/%s" % (backend, variant) in r]
                    if not ns:
                        cells.append("")
                    elif kernel == "interval_mul_1":
                        cells.append("%.2f" % statistics.median(ns))
                    else:
                        cells.append("%.2f (%.1f)" % (statistics.median(ns), statistics.median(ratio)))
                print("| `%s` | `%s` | %s | %s |" % (op, t, vname, " | ".join(cells)))
    print()
    print("%d runs: %s" % (sum(len(v) for v in runs.values()),
                           "; ".join("%s, %d" % (c, len(runs[c])) for c in configs)))


if __name__ == "__main__":
    main(sys.argv)
