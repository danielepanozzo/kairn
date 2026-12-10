"""The template of upward_generic.hpp against the description itself: reads the lines of
`check_tiny dump K P EMAX N` (stdin: the inputs of random canonical cases and the template's outputs)
and evaluates each kernel with the module's own networks, gen/kairn_gen/upward_k.py's Eval on
interp.Machine (min_nl and max_nl in the form 'sel', le0 'cmp': those of the two-number form), with
the module's constant K set to the dump's K (from here: gen/ is not edited).

At K != 4 three names of the module are bound to four limbs at import, and are replaced here, in
memory, for the run: out_names (its default k), _special_call (its call reads the four-limb
upward_mul_special_4's description) and nothing else; the kernels are the module's.

add_num and mul_num: the template computes with actual +0 limbs (x + (t, +0, ..., +0), P times
(|t|, +0, ..., +0)); the module folds the operations with a zero at trace time (ZERO). Both are
compared: bit for bit with the module's kernel with C0 (the constant +0) for ZERO (kernel_add_num_c0
and kernel_mul_num_c0 below: the module's kernel_add_num and kernel_mul_num, that one change), and by
value and state with the module's folded kernel (the same state kind, each bound the same extended
value; NaN = NaN).

Usage (from the repository root):
  check_tiny dump K P EMAX N | python3 experiments/upward-generic/cpp/crosscheck_python.py
"""
import os
import sys
from fractions import Fraction

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'gen'))

from kairn_gen import interp  # noqa: E402
from kairn_gen import upward_k as uk  # noqa: E402

NUM, INF, NAN = interp.NUM, interp.INF, interp.NAN


def out_names(k=None, z='z'):
    return [(f'{z}u{i}', f'{z}n{i}') for i in range(uk.K if k is None else k)]


def special_call(o, x, y):
    """upward_mul_special on x and y (K pairs, or constants): the module's kernel_mul_special on a
    state of K limbs, evaluated in place of the call of the four-limb description."""
    def lanes(p):
        return (p.lane(0), p.lane(1)) if isinstance(p, uk.Pair) else (p, p)
    vals = {}
    for nm, st in (('x', x), ('y', y)):
        for i, p in enumerate(st):
            a, b = lanes(p)
            vals[f'{nm}u{i}'], vals[f'{nm}n{i}'] = o._val(a, 0), o._val(b, 0)
    sub = uk.Eval(o.m, o.f, vals.items())
    outs = uk.kernel_mul_special(sub)
    return [uk.Pair(sub._val(p, 0), sub._val(p, 1)) for p in outs]


uk.out_names = out_names
uk._special_call = special_call


def kernel_add_num_c0(o):
    """upward_k.kernel_add_num with C0 (+0) for ZERO: y = ((t, -t), (+0, +0), ...)."""
    x = o.state('x')
    t = o.scalar('t')
    tt = o.neg_lane(t, 1)
    s0, z = uk.add_k_heads(o, x, [tt] + [uk.C0] * (uk.K - 1))
    g = uk.guard(o, z, both=True)
    zs = uk._specials_sum(o, s0, g, None)
    ta = o.abs(t)
    ft = o.lt(ta, uk.CINF)
    nf = o.not_(ft)
    wh = o.add(x[0], uk.CINF)
    d = uk.out_names()
    return [o.sel(nf, wh, zs[0], dst=d[0])] + [o.sel(nf, uk.C0, v, dst=d[i + 1]) for i, v in enumerate(zs[1:])]


def kernel_mul_num_c0(o):
    """upward_k.kernel_mul_num with C0 (+0) for ZERO: Q = ((|t|, |t|), (+0, +0), ...)."""
    x = o.state('x')
    t = o.scalar('t')
    tneg = o.lt(t, uk.C0, dst='tneg')
    P = [o.sel(tneg, xi.swap(), xi) for xi in x]
    ta = o.abs(t, dst='ta')
    ft = o.lt(ta, uk.CINF, dst='ft')
    tz = o.eq(t, uk.C0, dst='tz')
    nt = o.neg(t, dst='nt')
    mt = o.sel(tz, uk.C0, nt, dst='mt')
    tu = o.sel(ft, t, uk.CINF, dst='tu')
    tn = o.sel(ft, mt, uk.CINF, dst='tn')
    fbig, f = uk._product(o, P, [ta] + [uk.C0] * (uk.K - 1), 'f')
    ok = o.not_(fbig, dst='ok')
    s = uk._special_call(o, x, [uk.Pair(tu.v, tn.v)] + [uk.C0] * (uk.K - 1))
    return [o.sel(ok, a, b, dst=d) for a, b, d in zip(f, s, uk.out_names())]


KERNELS = {'add': uk.kernel_add, 'sub': uk.kernel_sub, 'neg': uk.kernel_neg, 'mul': uk.kernel_mul,
           'sqr': uk.kernel_sqr, 'mul_special': uk.kernel_mul_special,
           'add_num': kernel_add_num_c0, 'mul_num': kernel_mul_num_c0}
FOLDED = {'add_num': uk.kernel_add_num, 'mul_num': uk.kernel_mul_num}
BINARY = ('add', 'sub', 'mul', 'mul_special')


def exact(v):
    return Fraction(v[2]) * Fraction(2) ** v[3] * (-1 if v[1] else 1)


def summary(z, k):
    """(kind, upper, negated lower): the state as extended values (NaN heads: 'nan')."""
    def bound(limbs):
        h = limbs[0]
        if h[0] == NAN:
            return 'nan'
        if h[0] == INF:
            return '-inf' if h[1] else 'inf'
        return sum((exact(v) for v in limbs), Fraction(0))
    u = [z[2 * i] for i in range(k)]
    n = [z[2 * i + 1] for i in range(k)]
    return bound(u), bound(n)


def evaluate(fn, m, f, inputs):
    o = uk.Eval(m, f, inputs.items())
    return uk.flatten(o, fn(o))


def main():
    m = interp.Machine({}, max_form='sel', min_form='sel', sign_form='cmp', same_form='cmp')
    f = None
    k = None
    counts = {}
    bad = 0
    for line in sys.stdin:
        w = line.split()
        if w[0] == 'format':
            f = interp.parse_format(w[1])
            k = int(w[2])
            uk.K = k
            continue
        name = w[0]
        arrow = w.index('->')
        ins = [interp.parse_limb(t) for t in w[1:arrow]]
        outs = [interp.parse_limb(t) for t in w[arrow + 1:]]
        inputs = {}
        pos = 0
        for nm in ('x', 'y') if name in BINARY else ('x',):
            for i in range(k):
                inputs[f'{nm}u{i}'], inputs[f'{nm}n{i}'] = ins[pos], ins[pos + 1]
                pos += 2
        if name in ('add_num', 'mul_num'):
            inputs['t'] = ins[pos]
            pos += 1
        assert pos == len(ins), line
        want = evaluate(KERNELS[name], m, f, inputs)
        c = counts.setdefault(name, [0, 0, 0, 0])   # cases, bit mismatches, folded: value mismatches, bit differences
        c[0] += 1
        if [interp.format_limb(v) for v in want] != [interp.format_limb(v) for v in outs]:
            c[1] += 1
            bad += 1
            if bad <= 10:
                print(f'MISMATCH K={k} {f.name} {line.strip()}\n  the module gives {" ".join(interp.format_limb(v) for v in want)}')
        if name in FOLDED:
            folded = evaluate(FOLDED[name], m, f, inputs)
            if summary(folded, k) != summary(outs, k):
                c[2] += 1
                bad += 1
                if bad <= 10:
                    print(f'FOLDED VALUE MISMATCH K={k} {f.name} {line.strip()}\n  folded {" ".join(interp.format_limb(v) for v in folded)}')
            if [interp.format_limb(v) for v in folded] != [interp.format_limb(v) for v in outs]:
                c[3] += 1
    parts = []
    for name, (n, b, fv, fb) in counts.items():
        s = f'{name} {n} cases {b} bit mismatches'
        if name in FOLDED:
            s += f' (folded module: {fv} value/state mismatches, {fb} differ in bits)'
        parts.append(s)
    print(f'K={k} {f.name}: ' + '; '.join(parts))
    print(f'K={k} {f.name}: {sum(c[0] for c in counts.values())} cases, {bad} mismatches')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
