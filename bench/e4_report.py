#!/usr/bin/env python3
"""e4_report.py: the tables of docs/developer/results/bench-expansion4.md from the runs of
kairn-bench-e4 (bench/e4.cpp) stored in results/expansion4/bench/.

  python3 bench/e4_report.py results/expansion4/bench            print the tables (Markdown)

A run is a file MACHINE-COMPILER-LEVEL-rN.txt, the program's output as printed. For each
configuration (MACHINE-COMPILER-LEVEL), loop and type: the median over its runs of the minimum time
of Expansion<T, 4>, and the medians over the runs of the ratios of the minima within a run (four
limbs over the probe's prototype, four limbs over two limbs). The summary gives, per loop and type,
the lowest and the highest of those medians over the configurations.
"""
import os
import re
import statistics
import sys

ROW = re.compile(r'^(\S.*?)\s+([0-9.]+) /\s+([0-9.]+)\s+([0-9.]+) /\s+([0-9.]+)\s+([0-9.]+) /\s+([0-9.]+)'
                 r'\s+([0-9.]+)\s+([0-9.]+)\s*$')
NAME = re.compile(r'^(?P<config>.+)-r(?P<run>\d+)\.txt$')


def parse(path):
    """{type: {loop: (min4, min_probe, min2)}} and the header lines of one run."""
    out, current, head = {}, None, {}
    with open(path) as f:
        for line in f:
            line = line.rstrip('\n')
            if line.startswith('compiler and flags:'):
                head['flags'] = line.split(':', 1)[1].strip()
            elif line.startswith('load average (1 min) before:'):
                head['load_before'] = float(line.split(':', 1)[1])
            elif line.startswith('load average (1 min) after:'):
                head['load_after'] = float(line.split(':', 1)[1])
            elif line.startswith('binary64:') or line.startswith('binary32:'):
                current = line.split(':', 1)[0]
                out[current] = {}
            else:
                m = ROW.match(line)
                if m and current:
                    out[current][m.group(1).strip()] = (float(m.group(2)), float(m.group(4)), float(m.group(6)))
    return out, head


def load(directory):
    configs = {}
    for name in sorted(os.listdir(directory)):
        m = NAME.match(name)
        if not m:
            continue
        configs.setdefault(m.group('config'), []).append(parse(os.path.join(directory, name)))
    if not configs:
        sys.exit('e4_report.py: no run in %s' % directory)
    return configs


def summarize(runs):
    """{type: {loop: (median min4, median 4/probe, median 4/2)}}, loops in the program's order."""
    out = {}
    first = runs[0][0]
    for t in first:
        out[t] = {}
        for loop in first[t]:
            vals = [r[0][t][loop] for r in runs]
            out[t][loop] = (statistics.median(v[0] for v in vals),
                            statistics.median(v[0] / v[1] for v in vals),
                            statistics.median(v[0] / v[2] for v in vals))
    return out


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    configs = load(sys.argv[1])
    summaries = {c: summarize(r) for c, r in configs.items()}
    types = ['binary64', 'binary32']
    loops = list(next(iter(summaries.values()))['binary64'])

    print('### In short\n')
    print('The lowest and the highest, over the %d configurations, of the median ratio of each loop.\n'
          % len(configs))
    print('| Loop | 4 / 2 limbs, `double` | 4 / 2 limbs, `float` | 4 limbs / probe, `double` | '
          '4 limbs / probe, `float` |')
    print('|---|---|---|---|---|')
    for loop in loops:
        cells = []
        for k in (2, 1):
            for t in types:
                v = [s[t][loop][k] for s in summaries.values()]
                cells.append('%.2f to %.2f' % (min(v), max(v)))
        print('| %s | %s |' % (loop, ' | '.join(cells)))

    for c, runs in configs.items():
        s = summaries[c]
        heads = [h for _, h in runs]
        loads = [h.get(k) for h in heads for k in ('load_before', 'load_after') if h.get(k) is not None]
        print('\n### %s\n' % c)
        print('%d runs; `%s`; load average (1 min) %.1f to %.1f at the starts and the ends of the runs.\n'
              % (len(runs), heads[0].get('flags', '?'), min(loads), max(loads)))
        print('| Loop | `double`: 4 limbs, ns | / probe | / 2 limbs | `float`: 4 limbs, ns | / probe | / 2 limbs |')
        print('|---|---|---|---|---|---|---|')
        for loop in loops:
            cells = []
            for t in types:
                ns, rp, r2 = s[t][loop]
                cells += ['%.1f' % ns, '%.2f' % rp, '%.2f' % r2]
            print('| %s | %s |' % (loop, ' | '.join(cells)))


if __name__ == '__main__':
    main()
