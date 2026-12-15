#!/usr/bin/env python3
"""divsqrt_report.py: the tables of docs/developer/results/bench-divsqrt.md, from the stored runs.

    python3 bench/divsqrt_report.py results/divsqrt/bench

Reads every MACHINE-COMPILER-LEVEL-rN.json written by kairn-bench-m2 with the filter of the page
(bench/README.md, "Division and square root") and prints, for each configuration, the time per
element of each loop (the median over the runs of each run's minimum), then the times of the
quotients and the square root in units of x * y of the same run (the lowest and the highest over
the runs, one value where they agree to the digit shown). Standard library only.
"""
import argparse
import glob
import json
import os
import re
import statistics
import sys

NAME = re.compile(r'^(?P<machine>mac|linux)-(?P<compiler>[a-z0-9]+)-(?P<level>O[23])-r(?P<run>\d+)$')
CONFIGS = [('mac', 'appleclang', 'the Mac (Apple M3 Max), Apple clang'),
           ('linux', 'gcc', 'the Linux machine (AMD EPYC 7452), GCC 13'),
           ('linux', 'clang', 'the Linux machine (AMD EPYC 7452), Clang 18')]
# (row heading, kernel, scalar variant, packed variant or None)
ROWS = [('`x + y`', 'add22', 'op', 'packed'),
        ('`x * y`', 'mul22', 'op', 'packed'),
        ('`x * a`', 'mul21', 'op', 'packed'),
        ('`x / y`', 'div22', 'op', 'packed'),
        ('`x / a`', 'div21', 'op', 'packed'),
        ('`a / y`', 'div12', 'op', 'packed'),
        ('`recip(y)`', 'recip2', 'op', 'packed'),
        ('`sqrt(x)`', 'sqrt2', 'op', 'packed'),
        ('`a + b` of `T`', 'add11', 'plain', None),
        ('`a * b` of `T`', 'mul11', 'plain', None),
        ('`a / b` of `T`', 'div11', 'kairn', None),
        ('`sqrt(a)` of `T`', 'sqrt11', 'kairn', None)]
RATIOS = ['div22', 'div21', 'div12', 'recip2', 'sqrt2']
HEAD = {'div22': '`x / y`', 'div21': '`x / a`', 'div12': '`a / y`', 'recip2': '`recip(y)`', 'sqrt2': '`sqrt(x)`'}


def load(directory):
    configs = {}
    for path in sorted(glob.glob(os.path.join(directory, '*.json'))):
        m = NAME.match(os.path.basename(path)[:-len('.json')])
        if not m:
            continue
        d = json.load(open(path))
        d['ns'] = {r['name']: r['ns_min'] for r in d['results']}
        configs.setdefault((m.group('machine'), m.group('compiler'), m.group('level')), []).append(d)
    return configs


def name(backend, kernel, variant):
    return '%s/tp/%s/%s' % (backend, kernel, variant)


def median_ns(runs, n):
    values = [r['ns'][n] for r in runs if n in r['ns']]
    return statistics.median(values) if values else None


def fmt(v):
    return '' if v is None else '%.2f' % v


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('directory')
    args = ap.parse_args()
    configs = load(args.directory)
    if not configs:
        sys.exit('no runs in %s' % args.directory)
    for machine, compiler, heading in CONFIGS:
        for level in ('O2', 'O3'):
            runs = configs.get((machine, compiler, level))
            if not runs:
                continue
            loads = [x for r in runs for x in (r['load_average']['start'][0], r['load_average']['end'][0])]
            lanes = {b: next((x['lanes'] for x in runs[0]['results'] if x['name'].startswith(b + '/tp/') and
                              x['name'].endswith('/packed')), 0) for b in ('m2v', 'm2vf')}
            print('### %s, `-%s`\n' % (heading, level))
            print('%d runs; `%s %s`; packed backend %s (%d lanes of `double`, %d of `float`); load average '
                  '(1 min) %.1f to %.1f at the starts and the ends of the runs.\n'
                  % (len(runs), runs[0]['compiler'], runs[0]['flags'], runs[0]['packed_backend'], lanes['m2v'],
                     lanes['m2vf'], min(loads), max(loads)))
            print('| Operation | `double`, scalar | `double`, `Packed` | `float`, scalar | `float`, `Packed` |')
            print('|---|---|---|---|---|')
            for head, kernel, sv, pv in ROWS:
                cells = []
                for b in ('m2v', 'm2vf'):
                    cells.append(fmt(median_ns(runs, name(b, kernel, sv))))
                    cells.append(fmt(median_ns(runs, name(b, kernel, pv))) if pv else '')
                print('| %s | %s |' % (head, ' | '.join(cells)))
            print()
    print('### In units of `x * y`\n')
    print('The time of each loop over the time of the loop of `x * y` of the same run and the same form '
          '(scalar or `Packed`), the lowest and the highest over the runs of `-O2` (one value where '
          'they agree).\n')
    cols = [(m, c, h) for m, c, h in CONFIGS if configs.get((m, c, 'O2'))]
    print('| Operation | ' + ' | '.join('%s, %s' % (h.split(', ')[-1] if m == 'linux' else 'Mac', form)
                                      for m, c, h in cols for form in ('scalar', '`Packed`')) + ' |')
    print('|---|' + '---|' * (2 * len(cols)))
    for b, t in (('m2v', '`double`'), ('m2vf', '`float`')):
        for kernel in RATIOS:
            cells = []
            for m, c, h in cols:
                runs = configs[(m, c, 'O2')]
                for v in ('op', 'packed'):
                    rs = [r['ns'][name(b, kernel, v)] / r['ns'][name(b, 'mul22', v)] for r in runs]
                    lo, hi = '%.1f' % min(rs), '%.1f' % max(rs)
                    cells.append(lo if lo == hi else '%s to %s' % (lo, hi))
            print('| %s, %s | %s |' % (HEAD[kernel], t, ' | '.join(cells)))
    print()


if __name__ == '__main__':
    main()
