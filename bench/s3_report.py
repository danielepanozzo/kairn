#!/usr/bin/env python3
"""s3_report.py: the tables of the division and the square root of the enclosures (stage S3) in
docs/developer/results/bench-enclosure-divsqrt.md, from the stored runs of the M2 harness.

    python3 bench/s3_report.py results/enclosure-divsqrt/bench
    python3 bench/s3_report.py --two results/enclosure-divsqrt/bench2
    python3 bench/s3_report.py --upward results/enclosure-divsqrt/upward

The first form: each file is one run of kairn-bench-m2-O2 with --filter m2/tp/interval_,m2f/tp/interval_
(version 0.14.0, one limb; bench/README.md, "Of an interval of one limb"). --two: runs of
kairn-bench-m2-O2 of version 0.15.0 with the products, quotients and roots of the intervals and balls
of one and two limbs. --upward: runs of kairn-bench-up-O2 (built with KAIRN_BENCH_UPWARD2=ON) of
version 0.15.0 with the products, quotients and roots of the round-up intervals of one and two limbs.
A cell is the median over the runs of a configuration (machine and compiler) of each run's minimum
over its samples, in nanoseconds per operation; a ratio is taken within one run, against the product
of the same type (and variant), and its median over the runs is printed. Python 3 standard library
only.
"""
import glob
import json
import os
import statistics
import sys

# One limb, version 0.14.0: (kernel, operation), each against interval_mul_1.
ROWS = [("interval_mul_1", "X * Y"), ("interval_div_1", "X / Y"), ("interval_sqrt_1", "sqrt(X)")]
BACKENDS = [("m2", "double"), ("m2f", "float")]
VARIANTS = [("kairn", "the kernel"), ("op", "the operator")]

# --two, version 0.15.0: (type, kernel, operation, the product it is compared with).
TWO = []
for _t, _k in (("Interval<T, 1>", "interval_%s_1"), ("Interval<T, 2>", "interval_%s_2"),
               ("Ball<T, 1>", "ball_%s_1"), ("Ball<T, 2>", "ball_%s_2")):
    for _op, _name in (("mul", "X * Y"), ("div", "X / Y"), ("sqrt", "sqrt(X)")):
        TWO.append((_t, _k % _op, _name, _k % "mul"))

# --upward, version 0.15.0: (backend, T, type, kernel, operation, the product).
UPWARD = []
for _b, _t, _ty, _k in (("upw", "double", "Interval<T>", "interval_%s_1"),
                        ("upwf", "float", "Interval<T>", "interval_%s_1"),
                        ("x2", "double", "Interval<T, 2>", "interval_%s_2")):
    for _op, _name in (("mul", "x * y"), ("div", "x / y"), ("sqrt", "sqrt(x)")):
        UPWARD.append((_b, _t, _ty, _k % _op, _name, _k % "mul"))


def configuration(d, path):
    """The column of a run: the processor and the compiler with its major version, as the run
    recorded them (an Apple M3 Max with Apple clang 21: "M3, Apple clang 21")."""
    cpu = d["machine"]["cpu"]
    cpu = "M3" if "M3" in cpu else "Zen 2" if "EPYC 7452" in cpu else cpu
    words = d["compiler"].split(" (")[0].split()
    return "%s, %s %s" % (cpu, " ".join(words[:-1]), words[-1].split(".")[0])


def load(directory):
    runs = {}
    for path in sorted(glob.glob(os.path.join(directory, "*.json"))):
        with open(path, encoding="utf-8") as f:
            d = json.load(f)
        times = {r["name"]: r["ns_min"] for r in d["results"]}
        runs.setdefault(configuration(d, path), []).append(times)
    return runs


def cell(runs, name, product):
    """The median time of NAME and the median of its ratio to PRODUCT within each run."""
    ns = [r[name] for r in runs if name in r]
    if not ns:
        return ""
    if name == product:
        return "%.2f" % statistics.median(ns)
    ratio = [r[name] / r[product] for r in runs if name in r and product in r]
    return "%.2f (%.1f)" % (statistics.median(ns), statistics.median(ratio))


def footer(runs, configs):
    print()
    print("%d runs: %s" % (sum(len(v) for v in runs.values()),
                           "; ".join("%s, %d" % (c, len(runs[c])) for c in configs)))


def one_limb(directory):
    runs = load(directory)
    configs = sorted(runs)
    print("| Operation | `T` | Variant | " + " | ".join(configs) + " |")
    print("|" + "---|" * (3 + len(configs)))
    for backend, t in BACKENDS:
        for variant, vname in VARIANTS:
            for kernel, op in ROWS:
                name = "%s/tp/%s/%s" % (backend, kernel, variant)
                product = "%s/tp/interval_mul_1/%s" % (backend, variant)
                cells = [cell(runs[c], name, product) for c in configs]
                print("| `%s` | `%s` | %s | %s |" % (op, t, vname, " | ".join(cells)))
    footer(runs, configs)


def two_limbs(directory):
    runs = load(directory)
    configs = sorted(runs)
    print("| Type | Operation | `T` | " + " | ".join(configs) + " |")
    print("|" + "---|" * (3 + len(configs)))
    for backend, t in BACKENDS:
        for ty, kernel, op, mul in TWO:
            name = "%s/tp/%s/op" % (backend, kernel)
            product = "%s/tp/%s/op" % (backend, mul)
            cells = [cell(runs[c], name, product) for c in configs]
            print("| `%s` | `%s` | `%s` | %s |" % (ty, op, t, " | ".join(cells)))
    footer(runs, configs)


def upward(directory):
    runs = load(directory)
    configs = sorted(runs)
    print("| Type | Operation | `T` | " + " | ".join(configs) + " |")
    print("|" + "---|" * (3 + len(configs)))
    for backend, t, ty, kernel, op, mul in UPWARD:
        name = "%s/tp/%s/native" % (backend, kernel)
        product = "%s/tp/%s/native" % (backend, mul)
        cells = [cell(runs[c], name, product) for c in configs]
        print("| `upward::%s` | `%s` | `%s` | %s |" % (ty, op, t, " | ".join(cells)))
    footer(runs, configs)


def main(argv):
    usage = __doc__.strip().split("\n\n")[1].strip()
    if len(argv) == 2 and not argv[1].startswith("--"):
        one_limb(argv[1])
    elif len(argv) == 3 and argv[1] == "--two":
        two_limbs(argv[2])
    elif len(argv) == 3 and argv[1] == "--upward":
        upward(argv[2])
    else:
        sys.exit(usage)


if __name__ == "__main__":
    main(sys.argv)
