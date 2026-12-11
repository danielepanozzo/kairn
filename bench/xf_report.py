#!/usr/bin/env python3
"""xf_report.py: the tables of the section "Float limbs" of docs/developer/results/bench-upward.md,
from the stored runs of the round-up intervals of two and four limbs in float and in double.

    python3 bench/xf_report.py results/upward-float/bench [--section NAME]
    python3 bench/xf_report.py results/upward-float/bench --fill docs/developer/results/bench-upward.md

Reads the runs of kairn-bench-up built with KAIRN_BENCH_UPWARD2 and KAIRN_BENCH_UPWARD4 that
bench/up_run.py wrote with the item float (float-MACHINE-COMPILER-LEVEL-rN.json, and
attempts-MACHINE-COMPILER-LEVEL-float.json): the backends of bench/xf_type.cpp, xf2 and xd2
(Interval<float, 2> and Interval<double, 2>), xf4 and xd4, and their functions on arrays xf2a, xd2a,
xf4a, xd4a. A ratio is float's time over double's for the same entry and number of limbs, the
medians of the two functions within one run, and a cell the median of the runs' ratios of a
configuration; a time is the median over the runs of a function's median, the lowest and highest of
-O2 and -O3. With --fill, the text between the lines <!-- BEGIN xf_report SECTION --> and
<!-- END xf_report SECTION --> of the page is replaced by the tables of SECTION. Standard library only.
"""
import argparse
import contextlib
import glob
import io
import json
import os
import re
import statistics
import sys

CONFIGS = [('mac', 'appleclang', 'O2', 'M3, Apple clang 21, `-O2`'), ('mac', 'appleclang', 'O3', '`-O3`'),
           ('linux', 'gcc', 'O2', 'AMD EPYC, GCC 13, `-O2`'), ('linux', 'gcc', 'O3', '`-O3`'),
           ('linux', 'clang', 'O2', 'AMD EPYC, Clang 18, `-O2`'), ('linux', 'clang', 'O3', '`-O3`')]
MACHINES = [('mac', 'appleclang', 'M3, Apple clang 21'), ('linux', 'gcc', 'AMD EPYC, GCC 13'),
            ('linux', 'clang', 'AMD EPYC, Clang 18')]
NAME = re.compile(r'^float-(?P<machine>mac|linux)-(?P<compiler>[a-z0-9]+)-(?P<level>O[23])-r(?P<run>\d+)$')
ENTRIES = [('tp/add/native', 'sum, loop (`tp/add`)'), ('tp/sub/native', 'difference, loop (`tp/sub`)'),
           ('tp/mul/native', 'product, loop (`tp/mul`)'),
           ('tp/mulpos/native', 'product of positive operands (`tp/mulpos`)'),
           ('tp/mulzero/native', 'product of operands that contain zero (`tp/mulzero`)'),
           ('tp/mulrand/native', 'product, random signs (`tp/mulrand`)'), ('tp/sqr/native', 'square (`tp/sqr`)'),
           ('tp/sqrrand/native', 'square, random signs (`tp/sqrrand`)'), ('sum/add/native', 'sum, chain (`sum/add`)'),
           ('prod/mul/native', 'product, chain (`prod/mul`)'),
           ('prod/mulrand/native', 'product, chain of random signs (`prod/mulrand`)'),
           ('tp/det3pt/native', '3 by 3 determinant on points (`tp/det3pt`)'),
           ('tp/horner_pt/native', 'Horner of degree 8 on points (`tp/horner_pt`)'),
           ('tp/horner_i/native', 'Horner of degree 8 on intervals (`tp/horner_i`)')]
ARRAYS = [('tp/add/native', 'sum on arrays (`arrays/add`)'), ('tp/sub/native', 'difference on arrays (`arrays/sub`)'),
          ('tp/mul/native', 'product on arrays (`arrays/mul`)'),
          ('tp/add/loop', 'sum, loop of the operator over the arrays (`arrays/add/loop`)'),
          ('tp/sub/loop', 'difference, loop of the operator (`arrays/sub/loop`)'),
          ('tp/mul/loop', 'product, loop of the operator (`arrays/mul/loop`)')]
MARK = re.compile(r'^<!-- (BEGIN|END) xf_report (\w+) -->$')


def load(directory):
    """{(machine, compiler, level): [{name: ns_median}, ...]} and the runs' records."""
    runs, records = {}, {}
    for path in sorted(glob.glob(os.path.join(directory, 'float-*.json'))):
        m = NAME.match(os.path.basename(path)[:-5])
        if not m:
            continue
        with open(path) as f:
            d = json.load(f)
        key = (m.group('machine'), m.group('compiler'), m.group('level'))
        runs.setdefault(key, []).append({r['name']: r['ns_median'] for r in d['results']})
        records.setdefault(key, []).append(d)
    return runs, records


def ratio(runs, key, f, d):
    values = [r[f] / r[d] for r in runs.get(key, []) if f in r and d in r and r[d] > 0]
    return statistics.median(values) if values else None


def num(x):
    if x >= 100:
        return '%.0f' % x
    if x >= 10:
        return '%.1f' % x
    return '%.2f' % x


def span(values):
    if not values:
        return '-'
    lo, hi = num(min(values)), num(max(values))
    return lo if lo == hi else '%s-%s' % (lo, hi)


def ratio_table(runs, limbs):
    configs = [c for c in CONFIGS if (c[0], c[1], c[2]) in runs]
    print('| Entry | ' + ' | '.join(c[3] for c in configs) + ' |')
    print('|---' * (len(configs) + 1) + '|')
    for backend, entries in (('x%%s%d' % limbs, ENTRIES), ('x%%s%da' % limbs, ARRAYS)):
        for entry, label in entries:
            f, d = '%s/%s' % (backend % 'f', entry), '%s/%s' % (backend % 'd', entry)
            cells = []
            for c in configs:
                r = ratio(runs, c[:3], f, d)
                cells.append('-' if r is None else '%.3f' % r)
            print('| %s | %s |' % (label, ' | '.join(cells)))


def times_table(runs, limbs):
    machines = [m for m in MACHINES if any((m[0], m[1], lv) in runs for lv in ('O2', 'O3'))]
    print('| Entry | ' + ' | '.join('%s: `float` | `double`' % m[2] for m in machines) + ' |')
    print('|---' * (2 * len(machines) + 1) + '|')
    for backend, entries in (('x%%s%d' % limbs, ENTRIES), ('x%%s%da' % limbs, ARRAYS)):
        for entry, label in entries:
            cells = []
            for m in machines:
                for fmt in ('f', 'd'):
                    name = '%s/%s' % (backend % fmt, entry)
                    meds = []
                    for lv in ('O2', 'O3'):
                        vals = [r[name] for r in runs.get((m[0], m[1], lv), []) if name in r]
                        if vals:
                            meds.append(statistics.median(vals))
                    cells.append(span(meds))
            m = re.search(r'`[^`]+`', label)
            short = m.group(0) if m else label
            print('| %s | %s |' % (short, ' | '.join(cells)))


def runs_table(runs, records, directory):
    print('| Configuration | Kept runs | Attempts | Load average at the start (1, 5, 15 min) | Spread at the median function | Functions checked, failed |')
    print('|---|---|---|---|---|---|')
    for c in CONFIGS:
        key = c[:3]
        if key not in records:
            continue
        name = '%s-%s-%s' % key
        attempts = 0
        path = os.path.join(directory, 'attempts-%s-float.json' % name)
        if os.path.exists(path):
            with open(path) as f:
                attempts = len(json.load(f))
        loads = ['(%s)' % ', '.join('%.0f' % v for v in d['load_average']['start']) for d in records[key]]
        spreads = [d.get('run_conditions', {}).get('spread', 0) for d in records[key]]
        checked = sorted({(d['checks']['compared'], d['checks']['failed']) for d in records[key]})
        print('| %s | %d | %d | %s | %s | %s |' % (name, len(records[key]), attempts, ' '.join(loads),
                                                    span(spreads), '; '.join('%d, %d' % x for x in checked)))


SECTIONS = {
    'ratios2': lambda runs, records, directory: ratio_table(runs, 2),
    'ratios4': lambda runs, records, directory: ratio_table(runs, 4),
    'times2': lambda runs, records, directory: times_table(runs, 2),
    'times4': lambda runs, records, directory: times_table(runs, 4),
    'runs': runs_table,
}


def section_text(runs, records, directory, name):
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        SECTIONS[name](runs, records, directory)
    return out.getvalue()


def fill(runs, records, directory, page):
    with open(page) as f:
        lines = f.read().split('\n')
    out, inside, done = [], None, set()
    for line in lines:
        m = MARK.match(line)
        if m and m.group(1) == 'BEGIN':
            inside = m.group(2)
            out.append(line)
            out.append('')
            out.extend(section_text(runs, records, directory, inside).rstrip('\n').split('\n'))
            out.append('')
            done.add(inside)
        elif m and m.group(1) == 'END':
            inside = None
            out.append(line)
        elif inside is None:
            out.append(line)
    with open(page, 'w') as f:
        f.write('\n'.join(out))
    missing = sorted(set(SECTIONS) - done)
    if missing:
        print('xf_report.py: no markers for %s' % ', '.join(missing), file=sys.stderr)
        return 1
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('directory')
    ap.add_argument('--section', choices=sorted(SECTIONS))
    ap.add_argument('--fill', metavar='PAGE')
    args = ap.parse_args()
    runs, records = load(args.directory)
    if not runs:
        print('xf_report.py: no runs in %s' % args.directory, file=sys.stderr)
        return 1
    if args.fill:
        return fill(runs, records, args.directory, args.fill)
    for name in ([args.section] if args.section else sorted(SECTIONS)):
        print('## %s\n' % name)
        print(section_text(runs, records, args.directory, name))
    return 0


if __name__ == '__main__':
    sys.exit(main())
