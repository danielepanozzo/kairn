#!/usr/bin/env python3
"""x2_report.py: the tables of the section "Two limbs" of docs/developer/results/bench-upward.md, from
the stored runs of the round-up interval of two limbs.

    python3 bench/x2_report.py results/upward2/bench [--section NAME]
    python3 bench/x2_report.py results/upward2/bench --fill docs/developer/results/bench-upward.md

Reads the runs of kairn-bench-up built with KAIRN_BENCH_UPWARD2 that bench/up_run.py wrote with the
item upward2 (upward2-MACHINE-COMPILER-LEVEL-rN.json, and attempts-MACHINE-COMPILER-LEVEL-upward2.json).
A time is the minimum over a function's samples, as on the rest of the page, or, in the section
header, the median over them where the figures it is put beside are medians; a ratio is taken
within one run; a cell is the lowest and highest value over the runs of a configuration, -O2 and -O3
together. The figures of the removed experimental two-limb header (HEADER, HEADER_GATE) are those
recorded before it was removed, in experiments/upward2/README.md ("What was measured") and in
docs/developer/design/upward-multi.md ("Measured (step M5)"); nothing here times that header. With
--fill, the text between the lines <!-- BEGIN x2_report SECTION --> and <!-- END x2_report SECTION -->
of the page is replaced by the tables of SECTION. Standard library only.
"""
import argparse
import glob
import io
import json
import os
import re
import sys
import contextlib

COLUMNS = [('mac', 'appleclang', 'M3, Apple clang 21'), ('mac', 'gcc16', 'M3, GCC 16'),
           ('linux', 'gcc', 'Zen 2, GCC 13'), ('linux', 'clang', 'Zen 2, Clang 18')]
NAME = re.compile(r'^upward2-(?P<machine>mac|linux)-(?P<compiler>[a-z0-9]+)-(?P<level>O[23])-r(?P<run>\d+)$')
MARK = re.compile(r'^<!-- (BEGIN|END) x2_report (\w+) -->$')

# The rows of the section types: (what, [(type, function)]), every function of one row timing the same
# computation: the round-up interval of one limb (on the operands of Milestone 2 for the loops and
# chains, on the two-limb benchmark's points for the determinant and Horner), of two limbs, and the
# default intervals (and the ball) of two and one limbs.
TYPES = [
    ('sum, loop', [('one limb', 'upw/tp/interval_add_1/native'), ('two limbs', 'x2/tp/interval_add_2/native'),
                   ('`Interval<double, 2>`', 'm2/tp/interval_add_2/op'),
                   ('`Interval<double, 1>`', 'm2/tp/interval_add_1/op')]),
    ('difference, loop', [('one limb', 'upw/tp/interval_sub_1/native'), ('two limbs', 'x2/tp/interval_sub_2/native'),
                          ('`Interval<double, 2>`', 'm2/tp/interval_sub_2/op'),
                          ('`Interval<double, 1>`', 'm2/tp/interval_sub_1/op')]),
    ('product, loop', [('one limb', 'upw/tp/interval_mul_1/native'), ('two limbs', 'x2/tp/interval_mul_2/native'),
                       ('`Interval<double, 2>`', 'm2/tp/interval_mul_2/op'),
                       ('`Interval<double, 1>`', 'm2/tp/interval_mul_1/op')]),
    ('product of positive operands, loop', [('two limbs', 'x2/tp/interval_mul_2pos/native'),
                                            ('`Interval<double, 2>`', 'x2d/tp/interval_mul_2pos/i2'),
                                            ('`Ball<double, 2>`', 'x2d/tp/interval_mul_2pos/b2')]),
    ('product of operands that contain zero, loop', [('two limbs', 'x2/tp/interval_mul_2zero/native'),
                                                     ('`Interval<double, 2>`', 'x2d/tp/interval_mul_2zero/i2'),
                                                     ('`Ball<double, 2>`', 'x2d/tp/interval_mul_2zero/b2')]),
    ('sum, chain', [('one limb', 'upw/sum/interval_add_1/native'), ('two limbs', 'x2/sum/interval_add_2/native'),
                    ('`Interval<double, 1>`', 'm2/sum/interval_add_1/op')]),
    ('product, chain', [('one limb', 'upw/prod/interval_mul_1/native'), ('two limbs', 'x2/prod/interval_mul_2/native'),
                        ('`Interval<double, 1>`', 'm2/prod/interval_mul_1/op')]),
    ('3 by 3 determinant on points', [('one limb', 'x2u/tp/det3pt/u1'), ('two limbs', 'x2/tp/det3pt/native'),
                                      ('`Interval<double, 2>`', 'x2d/tp/det3pt/i2'),
                                      ('`Ball<double, 2>`', 'x2d/tp/det3pt/b2')]),
    ('Horner of degree 8 on points', [('one limb', 'x2u/tp/horner_pt/u1'), ('two limbs', 'x2/tp/horner_pt/native'),
                                      ('`Interval<double, 2>`', 'x2d/tp/horner_pt/i2'),
                                      ('`Ball<double, 2>`', 'x2d/tp/horner_pt/b2')]),
    ('sum on arrays, per element', [('one limb', 'upwa/tp/interval_add_1/op'),
                                    ('two limbs', 'x2a/tp/interval_add_2/native'),
                                    ('`Interval<double, 2>`, packed', 'x2k/tp/interval_add_2/packed')]),
    ('product on arrays, per element', [('one limb', 'upwa/tp/interval_mul_1/op'),
                                        ('two limbs', 'x2a/tp/interval_mul_2/native'),
                                        ('`Interval<double, 2>`, packed', 'x2k/tp/interval_mul_2/packed')]),
]

# The section products: the two-limb products on operands of one sign, containing zero and of random
# signs, the square, the product on arrays and the operator's loop, beside the product's loop.
PRODUCTS = [('`x * y`, the benchmark\'s operands', 'x2/tp/interval_mul_2/native'),
            ('`x * y`, positive operands', 'x2/tp/interval_mul_2pos/native'),
            ('`x * y`, operands that contain zero', 'x2/tp/interval_mul_2zero/native'),
            ('`x * y`, random signs (16384 a call)', 'x2/tp/interval_mul_2rand/native'),
            ('`x * y`, chain of random signs', 'x2/prod/interval_mul_2rand/native'),
            ('`sqr(x)`', 'x2/tp/sqr_2/native'),
            ('`mul(z, x, y)` on arrays, per element', 'x2a/tp/interval_mul_2/native')]

# The removed experimental header, as recorded before its removal (experiments/upward2/README.md, "What
# was measured (2026-11-27)"): the lowest and highest minimum time in ns over six runs (-O2 and -O3),
# per column of COLUMNS, and the function of these runs that times the same computation.
HEADER = [
    ('sum, loop', 'x2/tp/interval_add_2/native', [(2.07, 2.22), (2.23, 2.24), (5.15, 5.34), (5.15, 5.25)]),
    ('product, loop', 'x2/tp/interval_mul_2/native', [(1.84, 1.94), (2.17, 2.19), (3.86, 3.90), (4.12, 4.18)]),
    ('3 by 3 determinant on points', 'x2/tp/det3pt/native', [(51.7, 51.8), (56.5, 58.6), (146, 149), (155, 155)]),
    ('Horner of degree 8 on points', 'x2/tp/horner_pt/native', [(77.3, 77.4), (77.0, 78.9), (143, 144), (161, 162)]),
]
# The cells of the gate of step M5 that the generated kernels missed (the design page, "Measured
# (step M5)"): column, level, the entry, the header's time (ns, the median over the runs of the median
# of the repetitions), the ratio generated over header, and the function of these runs that times the
# same computation (None: no function of the library type times it any more).
HEADER_GATE = [
    (0, 'O2', 'tp/interval_mul_2', 1.85, 1.069, 'x2/tp/interval_mul_2/native'),
    (0, 'O2', 'tp/interval_mul_2rand', 2.18, 1.133, 'x2/tp/interval_mul_2rand/native'),
    (0, 'O3', 'tp/interval_mul_2rand', 1.89, 1.108, 'x2/tp/interval_mul_2rand/native'),
    (0, 'O3', 'tp/make_2', 0.79, 1.068, None),
    (1, 'O2', 'tp/from_upward1_2', 0.42, 1.108, None),
    (1, 'O3', 'tp/interval_mul_2pos', 1.47, 1.158, 'x2/tp/interval_mul_2pos/native'),
    (2, 'O2', 'tp/add_num_2', 7.68, 1.058, None),
    (2, 'O2', 'tp/positive_2', 1.11, 1.270, None),
    (2, 'O3', 'tp/positive_2', 1.02, 1.091, None),
    (2, 'O2', 'tp/zero_2', 1.79, 1.071, None),
    (3, 'O2', 'tp/make_2', 2.54, 1.678, None),
    (3, 'O3', 'tp/make_2', 2.51, 1.051, None),
]


def load(directory):
    """{(machine, compiler, level): [run, ...]}, each run with its times by name: ns (minimum) and
    med (median over the samples)."""
    out = {}
    for path in sorted(glob.glob(os.path.join(directory, '*.json'))):
        m = NAME.match(os.path.basename(path)[:-len('.json')])
        if not m:
            continue
        with open(path) as f:
            d = json.load(f)
        d['ns'] = {r['name']: r['ns_min'] for r in d['results']}
        d['med'] = {r['name']: r['ns_median'] for r in d['results']}
        d['path'] = os.path.basename(path)
        out.setdefault((m.group('machine'), m.group('compiler'), m.group('level')), []).append(d)
    return out


def num(x):
    return ('%.3g' % x) if x < 100 else '%.0f' % x


def span(values, f=num):
    lo, hi = min(values), max(values)
    return f(lo) if f(lo) == f(hi) else '%s-%s' % (f(lo), f(hi))


def runs_of(items, machine, compiler, levels=('O2', 'O3')):
    return [r for lv in levels for r in items.get((machine, compiler, lv), [])]


def times(items, fn, key='ns'):
    """One cell per column: the lowest and highest time of fn over the runs, -O2 and -O3 together."""
    cells = []
    for machine, compiler, _ in COLUMNS:
        v = [r[key][fn] for r in runs_of(items, machine, compiler) if fn in r[key]]
        cells.append(span(v) if v else 'not run')
    return cells


def ratio(items, fn, ref):
    """One cell per column: fn over ref within each run, the lowest and highest."""
    cells = []
    for machine, compiler, _ in COLUMNS:
        v = [r['ns'][fn] / r['ns'][ref] for r in runs_of(items, machine, compiler)
             if fn in r['ns'] and ref in r['ns'] and r['ns'][ref] > 0]
        cells.append(span(v, lambda x: '%.2f' % x) if v else 'not run')
    return cells


def header_row():
    return '| | %s |\n|---|%s' % (' | '.join(c for _, _, c in COLUMNS), '---|' * len(COLUMNS))


def types_table(items):
    print('Times in ns, per operation (loops), per step (chains), per evaluation (the determinant, Horner) or '
          'per element (arrays):')
    print()
    print(header_row())
    for what, fns in TYPES:
        for who, fn in fns:
            print('| %s: %s | %s |' % (what, who, ' | '.join(times(items, fn))))
    print()
    print('The two-limb type over the default `Interval<double, 2>`, within each run (a ratio below 1: faster), '
          'and over the one-limb type:')
    print()
    print(header_row())
    for what, fns in TYPES:
        d = dict(fns)
        two = d['two limbs']
        for who in ('`Interval<double, 2>`', '`Interval<double, 2>`, packed', '`Ball<double, 2>`', 'one limb'):
            if who in d:
                print('| %s: over %s | %s |' % (what, who, ' | '.join(ratio(items, two, d[who]))))


def products_table(items):
    print(header_row())
    for what, fn in PRODUCTS:
        print('| %s (ns) | %s |' % (what, ' | '.join(times(items, fn))))
    print('| `sqr(x)` over `x * y` | %s |' % ' | '.join(
        ratio(items, 'x2/tp/sqr_2/native', 'x2/tp/interval_mul_2/native')))
    print('| `mul(z, x, y)` on arrays over `x * y` in a loop | %s |' % ' | '.join(
        ratio(items, 'x2a/tp/interval_mul_2/native', 'x2/tp/interval_mul_2/native')))
    print('| `add(z, x, y)` on arrays over `x + y` in a loop | %s |' % ' | '.join(
        ratio(items, 'x2a/tp/interval_add_2/native', 'x2/tp/interval_add_2/native')))


def header_tables(items):
    print('The header as recorded on 2026-11-27 (ns, the minimum time, the lowest and highest over six runs, '
          '`-O2` and `-O3`), the type in these runs (the same statistic), and the lowest time of the type over '
          'the lowest of the header (above 1: the type is slower):')
    print()
    print(header_row())
    for what, fn, recorded in HEADER:
        print('| %s: the header, recorded | %s |' % (what, ' | '.join(span(list(c)) for c in recorded)))
        print('| %s: the type, these runs | %s |' % (what, ' | '.join(times(items, fn))))
        cells = []
        for (machine, compiler, _), (lo, hi) in zip(COLUMNS, recorded):
            v = [r['ns'][fn] for r in runs_of(items, machine, compiler) if fn in r['ns']]
            cells.append('%.3f' % (min(v) / lo) if v else 'not run')
        print('| %s: the type over the header, lowest times | %s |' % (what, ' | '.join(cells)))
    print()
    print('The cells of the gate of step M5 that the generated kernels missed, as the design page records them '
          '(the header\'s time, the median over the runs of the median of the repetitions, and the ratio of the '
          'generated kernel\'s), and the type\'s time in these runs where a function of this benchmark times the '
          'same loop (the median of the samples, the lowest and highest over the runs of the level) with its ratio '
          'to the header\'s recorded time:')
    print()
    print('| Configuration | Level | Entry | The header (ns) | Generated over header, step M5 | '
          'The type, these runs (ns) | Over the header |')
    print('|---|---|---|---|---|---|---|')
    for col, level, entry, hdr, rat, fn in HEADER_GATE:
        machine, compiler, label = COLUMNS[col]
        now, over = 'not timed', ''
        if fn is not None:
            v = [r['med'][fn] for r in runs_of(items, machine, compiler, (level,)) if fn in r['med']]
            if v:
                now, over = span(v), span([x / hdr for x in v], lambda x: '%.2f' % x)
        print('| %s | `-%s` | `%s` | %s | %.3f | %s | %s |' % (label, level, entry,
                                                              num(hdr), rat, now, over))


def runs_table(items):
    print('| Configuration | Runs | Spread within the run (median function) | CPU, its sibling: busiest 5 s '
          '| Load average (1 min) at start, end | Date, commit |')
    print('|---|---:|---|---|---|---|')
    for (machine, compiler, level), runs in sorted(items.items()):
        spreads = [r['run_conditions']['spread'] for r in runs]
        cpus = []
        for r in runs:
            c = r['run_conditions']
            cpus.append('not pinned' if c.get('cpu') is None else '%d, %d: %.0f%%' % (
                c['cpu'], c['sibling'], 100 * c.get('sibling_busy_max', 0)))
        loads = ['%.1f, %.1f' % (r['load_average']['start'][0], r['load_average']['end'][0]) for r in runs]
        print('| %s-%s-%s | %d | %s | %s | %s | %s, `%s` |' % (
            machine, compiler, level, len(runs), span(spreads, lambda x: '%.3f' % x),
            '; '.join(sorted(set(cpus))), '; '.join(loads), runs[0]['date'], runs[0]['commit']))


def attempts_table(directory):
    print('| Configuration | Runs made | Kept | Set aside |')
    print('|---|---:|---:|---|')
    for path in sorted(glob.glob(os.path.join(directory, 'attempts-*-upward2.json'))):
        with open(path) as f:
            att = json.load(f)
        name = os.path.basename(path)[len('attempts-'):-len('-upward2.json')]
        kept = [a for a in att if a['reason'] == 'kept']
        aside = [a['reason'] for a in att if a['reason'] != 'kept']
        print('| %s | %d | %d | %s |' % (name, len(att), len(kept), '; '.join(aside) if aside else 'none'))


def checks_table(items):
    print('| Configuration | Functions timed | Checked before timing, failed (each run) |')
    print('|---|---:|---|')
    for (machine, compiler, level), runs in sorted(items.items()):
        n = {len(r['results']) for r in runs}
        checked = sorted({(r['checks']['compared'], r['checks']['failed']) for r in runs})
        print('| %s-%s-%s | %s | %s |' % (machine, compiler, level, ', '.join(map(str, sorted(n))),
                                         '; '.join('%d, %d' % c for c in checked)))


SECTIONS = {'types': types_table, 'products': products_table, 'header': header_tables, 'runs': runs_table,
            'checks': checks_table}


def section_text(items, directory, name):
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        if name == 'attempts':
            attempts_table(directory)
        elif name in SECTIONS:
            SECTIONS[name](items)
        else:
            raise SystemExit('unknown section %s' % name)
    return out.getvalue().strip('\n')


def fill(items, directory, page):
    with open(page) as f:
        lines = f.read().split('\n')
    out, inside = [], None
    for line in lines:
        m = MARK.match(line)
        if m and m.group(1) == 'BEGIN':
            out += [line, '', section_text(items, directory, m.group(2)), '']
            inside = m.group(2)
        elif m and m.group(1) == 'END':
            inside = None
            out.append(line)
        elif inside is None:
            out.append(line)
    with open(page, 'w') as f:
        f.write('\n'.join(out))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('directory')
    ap.add_argument('--section', choices=sorted(SECTIONS) + ['attempts'])
    ap.add_argument('--fill', metavar='PAGE')
    args = ap.parse_args()
    items = load(args.directory)
    if args.fill:
        fill(items, args.directory, args.fill)
        return 0
    for name in ([args.section] if args.section else sorted(SECTIONS) + ['attempts']):
        print('\n### %s\n' % name)
        print(section_text(items, args.directory, name))
    return 0


if __name__ == '__main__':
    sys.exit(main())
