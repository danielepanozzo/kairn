#!/usr/bin/env python3
"""xk_report.py: the tables of the section "Any number of limbs" of docs/developer/results/bench-upward.md,
from the stored runs of the round-up interval of K limbs against the shipped types of two and four limbs.

    python3 bench/xk_report.py results/upward-k/bench [--section NAME]
    python3 bench/xk_report.py results/upward-k/bench --fill docs/developer/results/bench-upward.md

Reads the runs of kairn-bench-up built with KAIRN_BENCH_UPWARD2, KAIRN_BENCH_UPWARD4 and
KAIRN_BENCH_UPWARD_K that bench/up_run.py wrote with the item k (k-MACHINE-COMPILER-LEVEL-rN.json, and
attempts-MACHINE-COMPILER-LEVEL-k.json): the backends xd2 to xd8 and xf2 to xf8 (Interval<double, K> and
Interval<float, K>: K = 2 and K = 4 the shipped types of bench/xf_type.cpp, the others the generic
kernels of bench/xk_type.cpp) and their functions on arrays xd2a ... xf8a. A cell is the median over
the runs of a function's median time, in nanoseconds, for one configuration (one machine, one
compiler, one level); the last column is the three-limb type's time over the shipped four-limb
type's. With --fill, the text between the lines <!-- BEGIN xk_report SECTION --> and
<!-- END xk_report SECTION --> of the page is replaced by the tables of SECTION. Standard library only.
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

CONFIGS = [('mac', 'appleclang', 'O2', 'Apple M3 Max, Apple clang 21, `-O2`'),
           ('linux', 'gcc', 'O2', 'AMD EPYC 7452, GCC 13, `-O2`'),
           ('linux', 'clang', 'O2', 'AMD EPYC 7452, Clang 18, `-O2`')]
NAME = re.compile(r'^k-(?P<machine>mac|linux)-(?P<compiler>[a-z0-9]+)-(?P<level>O[23])-r(?P<run>\d+)$')
LIMBS = [2, 3, 4, 5, 6, 7, 8]
ENTRIES = [('tp/add/native', '`tp/add`'), ('tp/sub/native', '`tp/sub`'), ('tp/mul/native', '`tp/mul`'),
           ('tp/mulzero/native', '`tp/mulzero`'), ('tp/mulrand/native', '`tp/mulrand`'),
           ('tp/sqr/native', '`tp/sqr`'), ('sum/add/native', '`sum/add`'), ('prod/mul/native', '`prod/mul`'),
           ('tp/det3pt/native', '`tp/det3pt`'), ('tp/horner_i/native', '`tp/horner_i`')]
ARRAYS = [('tp/add/native', '`arrays/add`'), ('tp/mul/native', '`arrays/mul`'),
          ('tp/add/loop', '`arrays/add/loop`'), ('tp/mul/loop', '`arrays/mul/loop`')]
MARK = re.compile(r'^<!-- (BEGIN|END) xk_report (\w+) -->$')


def load(directory):
    """{(machine, compiler, level): [{name: ns_median}, ...]} and the runs' records."""
    runs, records = {}, {}
    for path in sorted(glob.glob(os.path.join(directory, 'k-*.json'))):
        m = NAME.match(os.path.basename(path)[:-5])
        if not m:
            continue
        with open(path) as f:
            d = json.load(f)
        key = (m.group('machine'), m.group('compiler'), m.group('level'))
        runs.setdefault(key, []).append({r['name']: r['ns_median'] for r in d['results']})
        records.setdefault(key, []).append(d)
    return runs, records


def num(x):
    if x >= 100:
        return '%.0f' % x
    if x >= 10:
        return '%.1f' % x
    return '%.2f' % x


def median_of(runs, key, name):
    vals = [r[name] for r in runs.get(key, []) if name in r]
    return statistics.median(vals) if vals else None


def times_table(runs, fmt):
    for c in CONFIGS:
        key = c[:3]
        if key not in runs:
            continue
        print('%s:\n' % c[3])
        print('| Entry | ' + ' | '.join('K = %d%s' % (k, ' (shipped)' if k in (2, 4) else '') for k in LIMBS)
              + ' | K = 3 over K = 4 |')
        print('|---' * (len(LIMBS) + 2) + '|')
        for suffix, entries in (('', ENTRIES), ('a', ARRAYS)):
            for entry, label in entries:
                cells, t = [], {}
                for k in LIMBS:
                    t[k] = median_of(runs, key, 'x%s%d%s/%s' % (fmt, k, suffix, entry))
                    cells.append('-' if t[k] is None else num(t[k]))
                r = '-' if not t.get(3) or not t.get(4) else '%.2f' % (t[3] / t[4])
                print('| %s | %s | %s |' % (label, ' | '.join(cells), r))
        print()


def runs_table(runs, records, directory):
    print('| Configuration | Kept runs | Attempts | Load average at the start (1, 5, 15 min) '
          '| Kept runs: spread at the median function; the SMT sibling\'s busiest sample '
          '| Functions checked, failed |')
    print('|---|---|---|---|---|---|')
    for c in CONFIGS:
        key = c[:3]
        if key not in records:
            continue
        name = '%s-%s-%s' % key
        attempts = 0
        path = os.path.join(directory, 'attempts-%s-k.json' % name)
        if os.path.exists(path):
            with open(path) as f:
                attempts = len(json.load(f))
        loads = ['(%s)' % ', '.join('%.0f' % v for v in d['load_average']['start']) for d in records[key]]
        conditions = []
        for d in records[key]:
            rc = d.get('run_conditions', {})
            cell = '%.3f' % rc['spread'] if 'spread' in rc else '-'
            if rc.get('sibling_busy_max') is not None:
                cell += '; %.0f%%' % (100 * rc['sibling_busy_max'])
            conditions.append(cell)
        checked = sorted({(d['checks']['compared'], d['checks']['failed']) for d in records[key]})
        print('| %s | %d | %d | %s | %s | %s |' % (name, len(records[key]), attempts, ' '.join(loads),
                                                  ', '.join(conditions),
                                                  '; '.join('%d, %d' % x for x in checked)))


SECTIONS = {
    'double': lambda runs, records, directory: times_table(runs, 'd'),
    'float': lambda runs, records, directory: times_table(runs, 'f'),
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
        print('xk_report.py: no markers for %s' % ', '.join(missing), file=sys.stderr)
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
        print('xk_report.py: no runs in %s' % args.directory, file=sys.stderr)
        return 1
    if args.fill:
        return fill(runs, records, args.directory, args.fill)
    for name in ([args.section] if args.section else sorted(SECTIONS)):
        print('## %s\n' % name)
        print(section_text(runs, records, args.directory, name))
    return 0


if __name__ == '__main__':
    sys.exit(main())
