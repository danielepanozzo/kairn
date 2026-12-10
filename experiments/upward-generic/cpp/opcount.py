"""The sizes of the networks of gen/kairn_gen/upward_k.py at K = 2..8 (the module's constant K set from
here, in memory), counted on its own Trace: the statements of each network and kernel, and among them
the rounded operations (add_ru, sub_ru, mul_ru, fma_ru, fms_ru). A pair statement (two lanes) counts
once. The kernels' counts are of their whole listings (the guard's fallback included, which the C++
form prints as a cold function).

add_num and mul_num twice: as the module folds them (ZERO, the shipped kernels at K = 4) and with
actual +0 limbs (C0: the template of upward_generic.hpp, the Rocq model's networks); the difference is
the work of the zero limbs.

Usage (from the repository root): python3 experiments/upward-generic/cpp/opcount.py
"""
import os
import re
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'gen'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from kairn_gen import upward_k as uk  # noqa: E402

ROUNDED = {'add_ru', 'sub_ru', 'mul_ru', 'fma_ru', 'fms_ru'}
OP = re.compile(r'=\s*([a-z_0-9]+)\(')


def count(fn):
    o = uk.Trace()
    fn(o)
    n = r = 0
    for t in o.lines:
        if t[0] != 'stmt':
            continue
        n += 1
        m = OP.search(t[1])
        if m and m.group(1) in ROUNDED:
            r += 1
    return n, r


def main():
    traced_call = uk._special_call   # the module's: one call statement in a Trace
    import crosscheck_python as cp   # its out_names and the C0 kernels (its _special_call evaluates)
    uk._special_call = traced_call
    rows = []
    for k in range(2, 9):
        uk.K = k
        uk.out_names = cp.out_names
        nets = {
            'add_k': lambda o: uk.add_k(o, o.state('x'), o.state('y')),
            'mul_k': lambda o: uk.mul_k(o, o.state('x'), o.state('y')),
            'add': uk.kernel_add,
            'mul': uk.kernel_mul,
            'sqr': uk.kernel_sqr,
            'add_num folded': uk.kernel_add_num,
            'add_num +0': cp.kernel_add_num_c0,
            'mul_num folded': uk.kernel_mul_num,
            'mul_num +0': cp.kernel_mul_num_c0,
        }
        rows.append((k, {name: count(fn) for name, fn in nets.items()}))
    names = list(rows[0][1].keys())
    print('statements (rounded operations) per network or kernel listing, by K')
    print(f'{"":16s}' + ''.join(f'{"K=" + str(k):>14s}' for k, _ in rows))
    for name in names:
        print(f'{name:16s}' + ''.join(f'{f"{c[name][0]} ({c[name][1]})":>14s}' for _, c in rows))
    print('the work of the +0 limbs (unfolded minus folded), statements (rounded)')
    for base in ('add_num', 'mul_num'):
        cells = []
        for _, c in rows:
            u, f = c[base + ' +0'], c[base + ' folded']
            cells.append(f'{u[0] - f[0]} ({u[1] - f[1]})')
        print(f'{base:16s}' + ''.join(f'{s:>14s}' for s in cells))


if __name__ == '__main__':
    main()
