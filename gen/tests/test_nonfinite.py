"""The non-finite layer judged on the operands of small formats, non-finite operands included.

A reading of docs/developer/design/milestone1.md written for this test: "IEEE-like results" (the
canonical values, statements F1 to F5 of the full kernels, the kernels that need no fix-up), "Values
that enter from the program" (the constructors) and "Ball kernels" (the special states of a ball,
statements B1 to B4), with the meanings of architecture.md, "Claims of the non-finite layer". The
interpreter is the runner; the judge shares with it only the expression parser, and, for the
claims of a core that F2 refers to, the real-model judge of test_statements.py.

The formats have the shape of Flocq's IEEE formats, q_min + q_max = 3 - 2p, as milestone1.md asks
of the toy formats that test IEEE-model statements. Every case with a non-finite operand is
judged against a sample of the other operand (every one when they are few), and finite operands
exhaustively when they are few, otherwise on a sample of which half has leading limbs in the top
two binades, where overflow happens. The full kernels of a quotient or a square root are judged
on formats that meet format roots too (ROOT_FORMATS), by the variant of F1 to F5 of milestone1.md
(judge_quotient_or_root), the divisor's zeros among the special operands.

What fails is not hidden by changing a statement: KNOWN pins the (kernel, statement) pairs that
fail, with their first cases, so that a change shows (see the report printed by the test).
"""
import itertools
import math
import random
import re
import sys
import unittest
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F

import common
import test_statements as ts
from kairn_gen import expr, interp, ir

# (p, qmin, qmax) with qmin + qmax = 3 - 2p: largest numbers 6, 14, 15, 31 (and 63).
FORMATS = [(2, -2, 1), (3, -4, 1), (4, -5, 0), (5, -7, 0)] + ([(6, -9, 0)] if common.FULL else [])
# The formats of the same shape in which 2p < e_max (qmax > p), for the kernels that require format
# wide (the integer roundings of two limbs: architecture.md, "Claims of the exact operations").
WIDE_FORMATS = [(2, -5, 4), (3, -7, 4), (4, -10, 5)] + ([(5, -13, 6)] if common.FULL else [])
# The exact operations (their value has a rounding to an integer, a minimum or a maximum) are judged
# in the formats of FORMATS with qmax >= 1 and in WIDE_FORMATS: every IEEE-model statement assumes
# prec < emax (Prec_lt_emax), with emax = qmax + p, and FORMATS has formats with qmax = 0, outside
# every statement, where the roundings of one limb, which add 2^(p-1) to an operand below it, round
# a sum to 2^p, beyond the largest number 2^p - 1.
EXACT_FORMATS = [f for f in FORMATS if f[2] >= 1] + WIDE_FORMATS


def formats(k):
    """The formats a kernel is judged in, before its minimum precision and its requirements."""
    if ('format', 'wide') in k.requires:
        return WIDE_FORMATS
    if k.value and expr.uses_any(expr.parse(k.value), expr.INTEGERS + expr.EXTREMES):
        return EXACT_FORMATS
    # The roundings of an interval of one limb to an integer (encloses_interval floor(x) ...) round
    # each bound with the rounding of a number of one limb, and so take its formats.
    if any(isinstance(e, dict) and isinstance(e.get('set'), str)
           and re.search(r'\b(?:floor|ceil|trunc|round_even|round_away)\(', e['set']) for e in k.ensures):
        return EXACT_FORMATS
    return FORMATS


# For the full kernels of a quotient or a square root, besides: their minimum precisions are 4 to
# 7, and the square root requires format roots, emin <= 2 - 2p, which in this shape is qmax >= 1
# (Flocq's emax at least prec + 1, which every binary_float has): largest numbers 62, 126, 254 (and
# 510).
ROOT_FORMATS = [(5, -8, 1), (6, -10, 1), (7, -12, 1)] + ([(8, -14, 1)] if common.FULL else [])


def formats_of(k, ks):
    """The formats a kernel is judged on: those of formats(k), with ROOT_FORMATS for a kernel that
    divides or takes a square root, from its minimum precision on and meeting its requirements
    `format` (ts.meets)."""
    divides = any(p.op in ('div', 'sqrt') for p in ir.prims(k, ks))
    return [f for f in formats(k) + (ROOT_FORMATS if divides else [])
            if not (k.min_precision and f[0] < k.min_precision)
            and all(ts.meets(f, r[1]) for r in k.requires if r[0] == 'format')]
LIMIT = common.size(12000, 250000)        # finite cases per kernel and format, at most
PARTNERS = common.size(400, 6000)         # finite partners of each non-finite operand, at most

NUM, INF, NAN = interp.NUM, interp.INF, interp.NAN
NaN = interp.NaN
ZERO, NZERO = interp.canon(False, 0, 0), interp.canon(True, 0, 0)
PINF, NINF = (INF, False), (INF, True)


def finite(v):
    return v[0] == NUM


def fr(v):
    """A finite interpreter value as a Fraction."""
    return (-1 if v[1] else 1) * F(v[2]) * F(2) ** v[3]


def make(x, neg=None):
    """A Fraction as an interpreter value; a zero gets the sign `neg`."""
    if x == 0:
        return NZERO if neg else ZERO
    n = x < 0
    x = abs(x)
    return interp.canon(n, x.numerator, 0) if x.denominator == 1 else \
        interp.canon(n, x.numerator, -(x.denominator.bit_length() - 1))


def show(v):
    return interp.format_limb(v)


class Fmt(ts.Format):
    """A toy format, with its finite values (both zeros) as interpreter values."""

    def __init__(self, p, qmin, qmax):
        super().__init__(p, qmin, qmax)
        self.f = interp.Format(self.name, p, qmin, qmax)
        self.values = [make(x, neg) for x in self.line for neg in ((False, True) if x == 0 else (None,))]
        self.threshold = F(2) ** (qmax + p)

    def ieee_round(self, x, mode):
        """x rounded in the format with overflow: a result beyond the largest number is the
        infinity of that sign (architecture.md, "Number formats"), except toward zero: rounded down,
        a value above the largest number is that number, and rounded up, a value below the most
        negative one is that one (milestone2.md, "Notation and vocabulary")."""
        if mode == 'down' and x > self.top:
            return make(self.top)
        if mode == 'up' and x < -self.top:
            return make(-self.top)
        r = self.round(x, mode)
        if abs(r) > self.top:
            return PINF if r > 0 else NINF
        return make(r, neg=x < 0)

    def normalized(self, limbs):
        """Finite limbs of the format, each the rounding of itself plus the next."""
        if not all(finite(v) for v in limbs):
            return False
        xs = [fr(v) for v in limbs]
        return all(x in self.members for x in xs) and \
            all(xs[i] == self.round(xs[i] + xs[i + 1], 'nearest') for i in range(len(xs) - 1))

    def canonical(self, limbs):
        """milestone1.md: finite and normalized, or (inf, 0) of either sign with a zero of either
        sign after it, or every limb a NaN. A one-limb value is any value."""
        if len(limbs) == 1:
            return True
        if all(v[0] == NAN for v in limbs):
            return True
        if limbs[0][0] == INF:
            return all(finite(v) and v[2] == 0 for v in limbs[1:])
        return self.normalized(limbs)

    def pairs(self):
        """Every normalized pair, zeros of both signs: x1 within half a gap of x0 (the ranges
        of test_statements.Space), kept when x0 is the rounding of the sum."""
        if not hasattr(self, '_pairs'):
            space = ts.Space(self, ir.Group('x', ('x0', 'x1')), {'normalized'})
            self._pairs = [(make(x0, n0), make(x1, n1)) for x0, lo, hi in space.ranges
                           for x1 in self.line[lo:hi] for n0 in ((False, True) if x0 == 0 else (None,))
                           for n1 in ((False, True) if x1 == 0 else (None,))
                           if self.round(x0 + x1, 'nearest') == x0]
        return self._pairs


# ---------------------------------------------------------------------------------------------
# Operands: each a tuple of limbs (a ball is its center limbs then its radius), finite or special.

def powers_of_two(fmt):
    return [v for v in fmt.values if finite(v) and not v[1] and v[2] == 1]


class Operand:
    """The values of one operand of a kernel: `finite` ones and `special` (non-finite) ones, and
    the input groups it fills."""

    def __init__(self, groups, finite_values, special):
        self.groups, self.finite, self.special = groups, finite_values, special

    def top(self, fmt):
        """The finite values whose leading limb is in the top two binades (a mask: both values)."""
        return [v for v in self.finite if not isinstance(v[0], bool) and finite(v[0]) and
                abs(fr(v[0])) >= fmt.top / 4] or self.finite


def bound_values(fmt, n):
    """The values of a bound of n limbs, finite then infinite: every value of the format (both
    zeros) or every normalized pair, and the infinities ((+-inf, 0) for two limbs)."""
    if n == 1:
        return [(v,) for v in fmt.values], [(PINF,), (NINF,)]
    return list(fmt.pairs()), [(PINF, ZERO), (NINF, ZERO)]


def bound_value(limbs):
    """The value of a bound: a Fraction, PINF or NINF."""
    return limbs[0] if limbs[0][0] == INF else sum(fr(v) for v in limbs)


def interval_operand(fmt, groups, seed):
    """The intervals of one operand (milestone2.md, "Values of an interval"): bounded nonempty
    intervals (every one when they are few, otherwise a sample), and, as the special values, the
    empty set and a sample of the unbounded intervals, the whole line among them."""
    n = len(groups[0].limbs)
    fin, inf = bound_values(fmt, n)
    rng = random.Random(f'{seed}:{fmt.name}:{groups[0].name}:interval')
    key = [bound_value(b) for b in fin]
    if len(fin) ** 2 <= 2 * LIMIT:
        bounded = [a + b for i, a in enumerate(fin) for j, b in enumerate(fin) if key[i] <= key[j]]
    else:
        bounded = []
        while len(bounded) < LIMIT:
            i, j = rng.randrange(len(fin)), rng.randrange(len(fin))
            bounded.append(fin[i] + fin[j] if key[i] <= key[j] else fin[j] + fin[i])
    # Unbounded: (-inf, h) and (l, +inf) for a spread of finite bounds, and the whole line.
    spread = sorted(fin, key=bound_value)
    picks = [spread[i * (len(spread) - 1) // 10] for i in range(11)]
    picks += [b for b in fin if bound_value(b) == 0][:2]
    special = [inf[0] + inf[1]] + [inf[1] + h for h in picks] + [l + inf[0] for l in picks] + [inf[1] + inf[0]]
    return bounded, special


def operands(k, fmt):
    req = {}
    for r in k.requires:
        req.setdefault(r[1], []).append(r)
    radii = {r[2]: r[1] for r in k.requires if r[0] == 'ball'}
    uppers = {r[2]: r[1] for r in k.requires if r[0] == 'interval'}
    groups = {g.name: g for g in k.inputs}
    # The divisor of a full kernel of a quotient: its zeros are judged with every other operand,
    # as its non-finite values are (F5 of a quotient).
    divisor = k.inputs[1].name if any(e['kind'] == 'extends' and e['lead'] == 'div' for e in k.ensures) else None
    out = []
    nonneg_finite = [v for v in fmt.values if not v[1] or v[2] == 0]
    for g in k.inputs:
        if g.name in radii or g.name in uppers:
            continue
        kinds = {r[0] for r in req.get(g.name, [])}
        if g.kind == ir.MASK:              # the mask of the state of a fold of maxima: both values
            out.append(Operand([g], [(True,), (False,)], []))
            continue
        if 'interval' in kinds:
            upper = groups[[r[2] for r in req[g.name] if r[0] == 'interval'][0]]
            bounded, special = interval_operand(fmt, [g, upper], k.name)
            out.append(Operand([g, upper], bounded, special))
            continue
        if 'not_nan' in kinds and len(g.limbs) == 2:      # canonical and not NaN (stage B1, mul_ext_2_2)
            out.append(Operand([g], fmt.pairs(), [(PINF, ZERO), (PINF, NZERO), (NINF, ZERO), (NINF, NZERO)]))
            continue
        if 'not_nan' in kinds:
            out.append(Operand([g], [(v,) for v in fmt.values], [(PINF,), (NINF,)]))
            continue
        if 'ball' in kinds:
            radius = [r[2] for r in req[g.name] if r[0] == 'ball'][0]
            centers = fmt.pairs() if len(g.limbs) == 2 else [(v,) for v in fmt.values]
            fin = [c + (r,) for c in centers for r in nonneg_finite]
            zeros = [(ZERO, ZERO), (NZERO, NZERO)] if len(g.limbs) == 2 else [(ZERO,), (NZERO,)]
            special = [z + (PINF,) for z in zeros] + [(NaN,) * (len(g.limbs) + 1)]
            out.append(Operand([g, groups[radius]], fin, special))
        elif len(g.limbs) == 2:
            special = [(PINF, ZERO), (PINF, NZERO), (NINF, ZERO), (NINF, NZERO), (NaN, NaN)]
            if g.name == divisor:           # zeros, which a sample of the pairs can miss
                special += [(ZERO, ZERO), (ZERO, NZERO), (NZERO, ZERO), (NZERO, NZERO)]
            out.append(Operand([g], fmt.pairs(), special))
        elif 'power_of_two' in kinds:
            out.append(Operand([g], [(v,) for v in powers_of_two(fmt)], []))
        elif 'nonneg' in kinds:
            out.append(Operand([g], [(v,) for v in nonneg_finite], [(PINF,), (NaN,)]))
        else:
            special = [(PINF,), (NINF,), (NaN,)] + ([(ZERO,), (NZERO,)] if g.name == divisor else [])
            out.append(Operand([g], [(v,) for v in fmt.values], special))
    return out


def cases(k, fmt, seed):
    """Tuples of operand values (one entry per Operand), as described in the module's comment."""
    ops = operands(k, fmt)
    rng = random.Random(f'{seed}:{fmt.name}:{k.name}')
    out = []
    # Every combination with a non-finite operand, against a sample of the finite values of the
    # other operand when they are many.
    for i, op in enumerate(ops):
        for s in op.special:
            others = []
            for j, o in enumerate(ops):
                if j < i:
                    others.append(o.finite)                     # specials of earlier ones are done
                elif j > i:
                    others.append(o.finite + o.special)
            combos = list(itertools.product(*others)) if others else [()]
            if len(combos) > PARTNERS:
                combos = rng.sample(combos, PARTNERS)
            # And every combination with the later operands non-finite too, which a sample can miss:
            # the hull of two empty intervals is the empty set only there (stage B1).
            later = [o.special if j > i else o.finite[:1] for j, o in enumerate(ops) if j != i]
            seen_combos = set(combos)
            combos += [c for c in itertools.product(*later) if c not in seen_combos] if others else []
            for c in combos:
                out.append(c[:i] + (s,) + c[i:])
    # The finite cases.
    total = 1
    for op in ops:
        total *= len(op.finite)
    if total <= LIMIT:
        out += list(itertools.product(*(op.finite for op in ops)))
    else:
        tops = [op.top(fmt) for op in ops]
        for n in range(LIMIT):
            out.append(tuple(rng.choice(top if n % 2 else op.finite) for op, top in zip(ops, tops)))
    return ops, out


# ---------------------------------------------------------------------------------------------
# Values of operands and expressions, over the extended reals.

def group_value(limbs):
    """The value of a group of limbs: a Fraction, PINF, NINF or NaN. With a canonical operand a
    non-finite group is (inf, 0) or all NaN."""
    if any(v[0] == NAN for v in limbs):
        return NaN
    if any(v[0] == INF for v in limbs):
        signs = {v[1] for v in limbs if v[0] == INF}
        return NaN if len(signs) > 1 else (PINF if signs == {False} else NINF)
    return sum(fr(v) for v in limbs)


def ieee(op, a, b):
    """The operation of T on two values (Fractions or PINF, NINF, NaN), exactly where an operand is
    not finite: IEEE 754's rules for infinities and NaN. Finite results are returned exact."""
    if NaN in (a, b):
        return NaN
    if op == 'sub':
        b = b if b == NaN else (NINF if b == PINF else PINF if b == NINF else -b)
        op = 'add'
    if op == 'add':
        if a in (PINF, NINF) and b in (PINF, NINF):
            return a if a == b else NaN
        if a in (PINF, NINF):
            return a
        if b in (PINF, NINF):
            return b
        return a + b
    infs = [x for x in (a, b) if x in (PINF, NINF)]
    if infs:
        other = [x for x in (a, b) if x not in (PINF, NINF)]
        if other and other[0] == 0:
            return NaN              # 0 inf; a zero of either sign
        negative = sum(1 for x in (a, b) if x == NINF or (x not in (PINF, NINF) and x < 0)) % 2
        return NINF if negative else PINF
    return a * b


# ---------------------------------------------------------------------------------------------
# The judge. Each function returns the names of the statements that fail on one case.

def opok(k, e, ins):
    """The operands' test of the statements of a quotient or a square root (milestone1.md,
    "IEEE-like results", the variant of F1 to F5): the leading limb of every operand finite, and
    that of the divisor not zero; for a square root, the leading limb of the operand finite and
    positive."""
    leads = [ins[g.name][0] for g in k.inputs]
    if e['lead'] == 'sqrt':
        return finite(leads[0]) and fr(leads[0]) > 0
    return finite(leads[0]) and finite(leads[1]) and fr(leads[1]) != 0


def special_result(op, a, b=None):
    """t of F5 for a quotient or a square root, outside the operands' test: IEEE 754's result on
    the leading limbs, an interpreter value (NaN, an infinity, or a zero with its sign), written
    here from the standard's rules, not with the interpreter's operations."""
    if op == 'sqrt':
        if a[0] == NAN:
            return NaN
        if a[0] == INF:
            return NaN if a[1] else PINF
        if a[2] == 0:
            return NZERO if a[1] else ZERO       # the square root of a zero is that zero
        if a[1]:
            return NaN
        raise AssertionError('the square root of a positive number is not special')
    if NAN in (a[0], b[0]):
        return NaN
    neg = a[1] != b[1]
    if a[0] == INF:
        return NaN if b[0] == INF else (INF, neg)
    if b[0] == INF:
        return NZERO if neg else ZERO
    if b[2] == 0:
        return NaN if a[2] == 0 else (INF, neg)
    raise AssertionError('a finite quotient by a nonzero divisor is not special')


def positive_zero(v):
    return finite(v) and v[2] == 0 and not v[1]


def judge_quotient_or_root(k, ks, fmt, e, ins, outs):
    """The variant of F1 to F5 for a quotient (lead=div) and a square root (lead=sqrt),
    milestone1.md, "IEEE-like results": the operands' test (opok) takes in that the divisor is not
    zero (that the radicand is positive), F2 assumes it, F5 says canonical_of_zero (a number over
    an infinity is a zero, the square root of a zero is that zero, each followed by +0), and a
    square root has no F3 and no F4."""
    core = ks[e['core']]
    w = outs[e['of']]
    bad = []
    if not fmt.canonical(w):
        bad.append('F1')
    root = e['lead'] == 'sqrt'
    if opok(k, e, ins):
        all_finite = all(finite(v) for g in k.inputs for v in ins[g.name])
        if root or finite(w[0]):
            if not (all_finite and all(finite(v) for v in w)):
                bad.append('F2 (finite)')
            else:
                exact = {g.name: sum(fr(v) for v in ins[g.name]) for g in k.inputs}
                # The limbs by the core's names (den=y0, den=sqrt(x0)), group by group.
                limbs = {n: fr(v) for cg, g in zip(core.inputs, k.inputs) for n, v in zip(cg.limbs, ins[g.name])}
                exact = {cg.name: exact[g.name] for cg, g in zip(core.inputs, k.inputs)}
                mapped = {core.outputs[0].name: [fr(v) for v in w]}
                for c in core.ensures:
                    if not ts.holds(c, core, fmt, exact, mapped, limbs):
                        bad.append(f'F2 ({c["kind"]})')
        if not root and all_finite:
            exact = {g.name: sum(fr(v) for v in ins[g.name]) for g in k.inputs}
            value = expr.evaluate(expr.parse(k.value), exact)
            conditions = bool(e['finite_when']) and all(
                abs(expr.evaluate(expr.parse(c['abs_le']), exact)) <= fmt.threshold * F(2) ** c['exp']
                for c in e['finite_when'])
            if conditions and not finite(w[0]):
                bad.append('F3')
            if not finite(w[0]) and not (w[0] == (INF, value < 0) and positive_zero(w[1])):
                bad.append('F4')
    else:
        t = special_result(e['lead'], *[ins[g.name][0] for g in k.inputs])
        if t == NaN:
            ok = all(v[0] == NAN for v in w)
        elif t[0] == INF:
            ok = w[0] == t and positive_zero(w[1])
        else:                           # a zero: itself, its sign kept, then +0
            ok = finite(w[0]) and w[0][2] == 0 and w[0][1] == t[1] and positive_zero(w[1])
        if not ok:
            bad.append('F5')
    return bad


def judge_extends(k, ks, fmt, e, ins, outs, values):
    """F1 to F5 of milestone1.md, "IEEE-like results"."""
    if e['lead'] in ('div', 'sqrt'):
        return judge_quotient_or_root(k, ks, fmt, e, ins, outs)
    core = ks[e['core']]
    w = outs[e['of']]
    bad = []
    all_finite = all(finite(v) for g in k.inputs for v in ins[g.name])
    if not fmt.canonical(w):
        bad.append('F1')
    if finite(w[0]):
        if not all_finite:
            bad.append('F2 (operands)')
        else:
            exact = {g.name: sum(fr(v) for v in ins[g.name]) for g in k.inputs}
            mapped = {core.outputs[0].name: [fr(v) if finite(v) else None for v in w]}
            for c in core.ensures:
                if not ts.holds(c, core, fmt, exact, mapped):
                    bad.append(f'F2 ({c["kind"]})')
    if all_finite:
        exact = {g.name: sum(fr(v) for v in ins[g.name]) for g in k.inputs}
        value = expr.evaluate(expr.parse(k.value), exact)
        # F3 claims something only when a condition is proved: an empty finite_when means "none
        # yet" (milestone1.md), not "always finite".
        conditions = bool(e['finite_when']) and all(
            abs(expr.evaluate(expr.parse(c['abs_le']), exact)) <= fmt.threshold * F(2) ** c['exp']
            for c in e['finite_when'])
        if conditions and not finite(w[0]):
            bad.append('F3')
        if not finite(w[0]):
            want = [PINF if value > 0 else NINF, ZERO]
            if value == 0 or w[0] != want[0] or not (finite(w[1]) and w[1][2] == 0):
                bad.append('F4')
    else:
        leads = [group_value(ins[g.name][:1]) for g in k.inputs]
        if len(leads) == 1:
            leads = leads * 2           # a square (sqr_2_full): lead mul of its one operand, twice
        t = ieee(e['lead'], *leads)
        if t == NaN:
            ok = all(v[0] == NAN for v in w)
        elif t in (PINF, NINF):
            ok = w[0] == t and finite(w[1]) and w[1][2] == 0
        else:
            ok = False                  # a non-finite operand with a finite t: not foreseen
        if not ok:
            bad.append('F5')
    return bad


def ball_state(fmt, center, radius):
    """'finite', 'line', 'empty' for a canonical ball, None otherwise (milestone1.md)."""
    limbs = list(center) + [radius]
    if all(v[0] == NAN for v in limbs):
        return 'empty'
    if radius == PINF and all(finite(v) and v[2] == 0 for v in center):
        return 'line'
    if finite(radius) and (not radius[1] or radius[2] == 0) and all(finite(v) for v in center):
        if len(center) == 1 or fmt.normalized(list(center)):
            return 'finite'
    return None


def judge_ball(k, ks, fmt, e, ins, outs, values):
    """B1 to B4 of milestone1.md, "Ball kernels", with containment (B3)."""
    bad = []
    state = ball_state(fmt, outs[e['center']], outs[e['radius']][0])
    balls = {b: ball_state(fmt, ins[cr['center']], ins[cr['radius']][0]) for b, cr in e['balls'].items()}
    taken = {x for cr in e['balls'].values() for x in (cr['center'], cr['radius'])}
    scalars = [ins[g.name] for g in k.inputs if g.name not in taken]
    if state is None:
        bad.append('B1')
    if (state == 'empty') != ('empty' in balls.values()):
        bad.append('B2')
    every_finite = all(s == 'finite' for s in balls.values()) and all(finite(v) for s in scalars for v in s)
    if state == 'finite':
        if not every_finite:
            bad.append('B3 (operands)')
        else:
            exact = {g.name: sum(fr(v) for v in ins[g.name]) for g in k.inputs}
            limbs = {expr.limb_key(g.name, i): fr(v) for g in k.inputs for i, v in enumerate(ins[g.name])}
            got = {e['center']: [fr(v) for v in outs[e['center']]], e['radius']: [fr(outs[e['radius']][0])]}
            containment = {x: y for x, y in e.items() if x != 'exact_when'}
            if not ts.holds(containment, k, fmt, exact, got):
                bad.append('B3 (containment)')
            elif 'exact_when' in e and not ts.holds(e, k, fmt, exact, got, limbs):
                bad.append('E (exact)')
    # B4 claims something only when the kernel has conditions (the eight full kernels; not
    # ball_neg_k): finite operands under every condition give a finite ball.
    if every_finite and state != 'finite' and e['finite_when']:
        exact = {g.name: sum(fr(v) for v in ins[g.name]) for g in k.inputs}
        if all(abs(expr.evaluate(expr.parse(c['abs_le']), exact)) <= fmt.threshold * F(2) ** c['exp']
               for c in e['finite_when']):
            bad.append('B4')
    return bad


def judge_represents(k, ks, fmt, e, ins, outs, values):
    """The output is canonical and is `value` exactly. `value` is an input (a constructor) or an
    expression over the inputs (neg_2: -x, abs_2: abs(x)), read over extended values."""
    out = outs[e['of']]
    vals = {g.name: group_value(ins[g.name]) for g in k.inputs if g.kind == ir.LIMB}
    value = extended(k.value, vals)
    if not fmt.canonical(out):
        return ['represents (canonical)']
    if value == NaN:
        ok = all(v[0] == NAN for v in out)
    elif value in (PINF, NINF):
        ok = out[0] == value and finite(out[1]) and out[1][2] == 0
    else:
        ok = all(finite(v) for v in out) and sum(fr(v) for v in out) == value
    return [] if ok else ['represents']


# ---------------------------------------------------------------------------------------------
# Intervals (Milestone 2): milestone2.md, "Interval kernels", with the meanings of architecture.md,
# "Claims of Milestone 2". Extended values are Fractions, PINF and NINF.

def xle(a, b):
    """a <= b over extended values that are not NaN."""
    return not less(b, a)


def xneg(a):
    return NINF if a == PINF else PINF if a == NINF else -a


def interval_state(fmt, lo, hi):
    """'empty', 'bounded' or 'unbounded' for a canonical interval with bounds lo and hi (lists of
    limbs), None for a value that is not canonical."""
    n = len(lo)
    if lo[0] == PINF and hi[0] == NINF and all(finite(v) and v[2] == 0 for v in lo[1:] + hi[1:]):
        return 'empty'
    for b in (lo, hi):
        if b[0][0] == NAN or (n == 2 and not fmt.canonical(b)) or (b[0][0] == INF and n == 2 and b[1][2] != 0):
            return None
    a, z = bound_value(lo), bound_value(hi)
    if not xle(a, z) or a == PINF or z == NINF:
        return None
    return 'bounded' if finite(lo[0]) and finite(hi[0]) else 'unbounded'


def xproduct0(a, b):
    """The product of two bounds with 0 * infinity = 0 (the rule of interval arithmetic)."""
    if a == 0 or b == 0:
        return F(0)
    if a in (PINF, NINF) or b in (PINF, NINF):
        neg = (a == NINF or (a not in (PINF, NINF) and a < 0)) != (b == NINF or (b not in (PINF, NINF) and b < 0))
        return NINF if neg else PINF
    return a * b


def xsum(a, b):
    if a in (PINF, NINF):
        return a
    if b in (PINF, NINF):
        return b
    return a + b


def exact_range(tree, env):
    """The bounds (lower, upper) of the exact range of an expression over intervals, each name
    occurring once, env mapping a name to its bounds (extended, nonempty): the sum and the
    difference of bounds, the opposite exchanged, and the least and greatest of the four products
    of bounds with 0 * infinity = 0 (Rectangle.v)."""
    kind = tree[0]
    if kind == 'name':
        return env[tree[1]]
    if kind == 'neg':
        a, b = exact_range(tree[1], env)
        return xneg(b), xneg(a)
    # Stage S1: a function of a name (architecture.md, "Claims of the interval kernels of stage S1").
    # The absolute value: the least and the greatest distance to 0; a rounding to an integer is
    # nondecreasing, so the image of [a, b] is from the rounding of a to that of b; min and max of
    # two names, of the bounds; the square of a name, of the absolute value.
    if kind == 'abs':
        a, b = exact_range(tree[1], env)
        if xle(F(0), a):
            return a, b
        if xle(b, F(0)):
            return xneg(b), xneg(a)
        return F(0), max(xneg(a), b, key=_rank)
    if kind in expr.INTEGERS:
        a, b = exact_range(tree[1], env)
        return tuple(x if x in (PINF, NINF) else F(expr.rounding(kind, x)) for x in (a, b))
    if kind == 'mul' and tree[1] == tree[2]:
        a, b = exact_range(('abs', tree[1]), env)
        return xproduct0(a, a), xproduct0(b, b)
    (a, b), (c, d) = exact_range(tree[1], env), exact_range(tree[2], env)
    if kind == 'add':
        return xsum(a, c), xsum(b, d)
    if kind == 'sub':
        return xsum(a, xneg(d)), xsum(b, xneg(c))
    if kind in expr.EXTREMES:
        pick = min if kind == 'min' else max
        return pick(a, c, key=_rank), pick(b, d, key=_rank)
    if kind == 'mul':
        ps = [xproduct0(x, y) for x in (a, b) for y in (c, d)]
        lo = ps[0]
        hi = ps[0]
        for p in ps[1:]:
            lo = p if less(p, lo) else lo
            hi = p if less(hi, p) else hi
        return lo, hi
    raise AssertionError(kind)


def xquotient0(a, b):
    """The quotient of a bound by a bound of a divisor not zero, a finite number by an infinity 0
    (the limit); an infinity by an infinity is never asked (quotient_range)."""
    if b in (PINF, NINF):
        return F(0)
    if a in (PINF, NINF):
        return NINF if (a == NINF) != (b < 0) else PINF
    return a / b


def quotient_range(x, y):
    """The bounds (lower, upper) of the closure of {s / t : s in X, t in Y, t not 0}, the range of
    IEEE 1788's division over its domain (stage S3, architecture.md, "Claims of the division and the
    square root of an interval"), for nonempty X = [a, b] and Y = [c, d] of extended bounds; None
    when it is empty (Y = [0, 0]). Written from the definition, case by case: a divisor away from 0
    gives the least and the greatest quotient of bounds (an infinity by an infinity left out: the
    other quotients give the same hull); a divisor [0, d] or [c, 0] a half-line by the sign of X; 0
    inside Y, or X across 0 with 0 in Y, the whole line."""
    (a, b), (c, d) = x, y
    if c == 0 and d == 0:
        return None
    if a == 0 and b == 0:
        return F(0), F(0)
    if less(F(0), c) or less(d, F(0)):
        qs = [xquotient0(s, t) for s in (a, b) for t in (c, d) if not (s in (PINF, NINF) and t in (PINF, NINF))]
        return min(qs, key=_rank), max(qs, key=_rank)
    if (less(c, F(0)) and less(F(0), d)) or (less(a, F(0)) and less(F(0), b)):
        return NINF, PINF
    if c == 0:                          # the divisors (0, d]
        return (xquotient0(a, d), PINF) if xle(F(0), a) else (NINF, xquotient0(b, d))
    return (NINF, xquotient0(a, c)) if xle(F(0), a) else (xquotient0(b, c), PINF)    # [c, 0)


def sqrt_down(fmt, v):
    """The largest number of the format at most sqrt(v), for a Fraction v >= 0 (no overflow: the
    root of a number of the format is below the largest), decided by exact squares."""
    k = 2 * (fmt.p - fmt.qmin) + 8
    r = fmt.round(F(math.isqrt(math.floor(v * 4 ** k)), 2 ** k), 'down')
    while fmt.succ(r) * fmt.succ(r) <= v:
        r = fmt.succ(r)
    while r * r > v:
        r = fmt.pred(r)
    return r


def sqrt_up(fmt, v):
    """The smallest number of the format at least sqrt(v), for a Fraction v >= 0."""
    r = sqrt_down(fmt, v)
    return r if r * r == v else fmt.succ(r)


def judge_interval_divsqrt(fmt, e, ins, outs, tree):
    """I1 to I5 of the quotient X/Y and the square root sqrt(X) of intervals (stage S3): the exact
    range is over the domain of the function (Y without 0; X from 0 on) and may be empty for
    operands that are not (I2); contained (I3); within one step of the directed roundings of its
    bounds, and exactly them when each finite bound of the dividend is 0 or at least T = 2^(2p) eta in
    magnitude (dividend_large), or each finite bound of the radicand at most 0 or at least T
    (radicand_large) (I4); bounded exactly when the range is not empty, the operands bounded, and
    every member at most the limit of bounded_when in magnitude (I5). The bounds of a square root
    are compared by their squares, exactly. For two limbs (tight=outward, stage S3), I4 is the
    distance of the claim instead, rel |v| + abs from each bound v of the range, under the same
    condition and for a bounded result, an infinite bound of the range being that of Z; and I5
    holds when every condition of bounded_when does, one of which may bound the members of the
    dividend."""
    zl, zu = outs[e['lower']], outs[e['upper']]
    state = interval_state(fmt, zl, zu)
    if state is None:
        return ['I1']
    ops = {x: interval_state(fmt, ins[b['lower']], ins[b['upper']]) for x, b in e['intervals'].items()}
    if 'empty' in ops.values():
        return [] if state == 'empty' else ['I2']
    env = {x: (bound_value(ins[b['lower']]), bound_value(ins[b['upper']])) for x, b in e['intervals'].items()}
    big = F(2) ** (2 * fmt.p) * fmt.eta
    # The limits of bounded_when on the range, and on the members of an operand (the dividend).
    limits = [fmt.top if c.get('omega') else fmt.threshold * F(2) ** c['exp'] for c in e['bounded_when']
              if c['abs_le'] not in e['intervals']]
    on_operand = [(c['abs_le'], fmt.top if c.get('omega') else fmt.threshold * F(2) ** c['exp'])
                  for c in e['bounded_when'] if c['abs_le'] in e['intervals']]
    operands_within = all(v not in (PINF, NINF) and abs(v) <= m for x, m in on_operand for v in env[x])
    t = e['tight']
    if tree[0] == 'div':
        rng = quotient_range(env[tree[1][1]], env[tree[2][1]])
        if rng is None:
            return [] if state == 'empty' else ['I2']
        lo, hi = rng
        exact = all(v in (PINF, NINF) or v == 0 or abs(v) >= big for v in env[tree[1][1]])
        rd, ru = directed(fmt, lo, 'down'), directed(fmt, hi, 'up')
        holds_lo, holds_hi = (lambda w: xle(w, lo)), (lambda w: xle(hi, w))
        within = (lo not in (PINF, NINF) and hi not in (PINF, NINF) and
                  all(max(abs(lo), abs(hi)) <= m for m in limits) and operands_within)
        # The distance of the claim from a finite bound v of the range.
        if t['kind'] == 'outward':
            rel, absolute = ts.claim_constant(t['rel'], fmt), ts.claim_constant(t['abs'], fmt)
            near_lo = lambda w: lo - w <= rel * abs(lo) + absolute
            near_hi = lambda w: w - hi <= rel * abs(hi) + absolute
    else:
        a, b = env[tree[1][1]]
        if less(b, F(0)):
            return [] if state == 'empty' else ['I2']
        exact = all(v in (PINF, NINF) or v <= 0 or v >= big for v in (a, b))
        r0 = F(0) if xle(a, F(0)) else a
        rd, ru = sqrt_down(fmt, r0), (PINF if b == PINF else sqrt_up(fmt, b))
        holds_lo = lambda w: w == NINF or w <= 0 or w * w <= r0
        holds_hi = lambda w: w == PINF or (b != PINF and w >= 0 and w * w >= b)
        within = b != PINF and all(b <= m * m for m in limits) and operands_within
        lo, hi = (NINF if r0 == NINF else F(0) if r0 == 0 else None), (PINF if b == PINF else None)
        if t['kind'] == 'outward':
            # sqrt(r0) - w <= rel sqrt(r0) + abs and w - sqrt(b) <= rel sqrt(b) + abs, by squares.
            rel, absolute = ts.claim_constant(t['rel'], fmt), ts.claim_constant(t['abs'], fmt)
            near_lo = lambda w: w + absolute >= 0 and r0 <= ((w + absolute) / (1 - rel)) ** 2
            near_hi = lambda w: w - absolute <= 0 or (w - absolute) ** 2 <= b * (1 + rel) ** 2
    if state == 'empty':
        return ['I2', 'I3']
    w0, w1 = bound_value(zl), bound_value(zu)
    bad = []
    if not (holds_lo(w0) and holds_hi(w1)):
        bad.append('I3')
    if t['kind'] == 'outward':
        if lo == NINF and w0 != NINF or hi == PINF and w1 != PINF:
            bad.append('I4 (infinite)')
        if exact and state == 'bounded' and all(s == 'bounded' for s in ops.values()) and \
                not (near_lo(w0) and near_hi(w1)):
            bad.append('I4 (outward)')
    else:
        if exact and (w0 != rd or w1 != ru):
            bad.append('I4 (rounded)')
        if not (xle(stepped(fmt, rd, True, 1), w0) and xle(w0, rd) and xle(ru, w1) and
                xle(w1, stepped(fmt, ru, False, 1))):
            bad.append('I4 (steps)')
    if all(s == 'bounded' for s in ops.values()):
        if within and state != 'bounded':
            bad.append('I5')
        if e.get('bounded_exactly') and state == 'bounded' and not within:
            bad.append('I5 (exactly)')
    return bad


def stepped(fmt, x, below, steps):
    """x stepped `steps` times down (or up) in the format with overflow, as an extended value."""
    for _ in range(steps):
        if x in (PINF, NINF):
            if (x == PINF) == below:
                x = fmt.top if x == PINF else -fmt.top
            continue
        y = fmt.pred(x) if below else fmt.succ(x)
        x = y if abs(y) <= fmt.top else (NINF if below else PINF)
    return x


def directed(fmt, x, mode):
    """x rounded down or up in the format with overflow, as an extended value."""
    if x in (PINF, NINF):
        return x
    r = fmt.ieee_round(x, mode)
    return r if r in (PINF, NINF) else fr(r)


def judge_interval(k, ks, fmt, e, ins, outs, values):
    """I1 to I5 of milestone2.md, "What is stated of an interval kernel", for canonical operands."""
    tree = expr.parse(e['set'])
    if tree[0] in ('div', 'sqrt'):
        return judge_interval_divsqrt(fmt, e, ins, outs, tree)
    zl, zu = outs[e['lower']], outs[e['upper']]
    state = interval_state(fmt, zl, zu)
    names = list(e['intervals'])
    ops = {x: interval_state(fmt, ins[b['lower']], ins[b['upper']]) for x, b in e['intervals'].items()}
    bad = []
    if state is None:
        return ['I1']
    if (state == 'empty') != ('empty' in ops.values()):
        bad.append('I2')
    if 'empty' in ops.values():
        return bad
    env = {x: (bound_value(ins[b['lower']]), bound_value(ins[b['upper']])) for x, b in e['intervals'].items()}
    lo, hi = exact_range(expr.parse(e['set']), env)
    if state == 'empty':
        return bad + ['I3']
    a, z = bound_value(zl), bound_value(zu)
    if not (xle(a, lo) and xle(hi, z)):
        bad.append('I3')
    t = e['tight']
    if t['kind'] == 'exact' and (a != lo or z != hi):
        bad.append('I4 (exact)')
    elif t['kind'] == 'rounded':
        rd, ru = directed(fmt, lo, 'down'), directed(fmt, hi, 'up')
        steps = t.get('steps', 0)
        # Exactly the directed roundings: always without a condition, and under the condition
        # (each product of a bound of x and one of y, both finite, zero or at least P) with one.
        exact = not steps
        if t.get('when') == 'product_large':
            tree = expr.parse(e['set'])
            xs, ys = (env[x[1]] for x in tree[1:])
            exact = all(p in (PINF, NINF) or q in (PINF, NINF) or ts.product_large(fmt, p * q) for p in xs for q in ys)
        if exact and (a != rd or z != ru):
            bad.append('I4 (rounded)')
        if steps and not (xle(stepped(fmt, rd, True, steps), a) and xle(a, rd) and
                          xle(ru, z) and xle(z, stepped(fmt, ru, False, steps))):
            bad.append('I4 (steps)')
    elif t['kind'] == 'outward':
        if lo == NINF and a != NINF or hi == PINF and z != PINF:
            bad.append('I4 (infinite)')
        if all(s == 'bounded' for s in ops.values()):
            exact_env = {g.name: group_value(ins[g.name]) for g in k.inputs}
            for side, v, w in (('lower', lo, a), ('upper', hi, z)):
                conds = t.get('exact_when', {}).get(side)
                if conds and ts.exact_conditions(e, fmt, exact_env, {}, conds) and w != v:
                    bad.append(f'I4 (exact {side})')
            if state == 'bounded':
                rel, absolute = ts.claim_constant(t['rel'], fmt), ts.claim_constant(t['abs'], fmt)
                if lo - a > rel * abs(lo) + absolute or z - hi > rel * abs(hi) + absolute:
                    bad.append('I4 (outward)')
    if e.get('zero_factor'):
        # Stage B1 (interval_mul_2): a nonempty operand [0, 0] gives [0, 0].
        if any(env[x] == (0, 0) for x in names) and (a, z) != (0, 0):
            bad.append('I6 (zero factor)')
    if e['bounded_when'] and all(s == 'bounded' for s in ops.values()):
        within = all(max(abs(lo), abs(hi)) <= (fmt.top if c.get('omega') else fmt.threshold * F(2) ** c['exp'])
                     for c in e['bounded_when'])
        if within and state != 'bounded':
            bad.append('I5')
        if e.get('bounded_exactly') and state == 'bounded' and not within:
            bad.append('I5 (exactly)')
    return bad


def judge_interval_set(k, ks, fmt, e, ins, outs, values):
    """The hull (union) or the intersection of two intervals (stage B1): canonical; empty exactly
    when both operands are (union) or when no real number is a member of both (intersection);
    otherwise the bounds of the set."""
    zl, zu = outs[e['lower']], outs[e['upper']]
    state = interval_state(fmt, zl, zu)
    if state is None:
        return ['interval_set (canonical)']
    bounds = [(bound_value(ins[b['lower']]), bound_value(ins[b['upper']])) for b in e['intervals'].values()]
    nonempty = [b for b, x in zip(bounds, e['intervals'].values())
                if interval_state(fmt, ins[x['lower']], ins[x['upper']]) != 'empty']
    if e['set'] == 'union':
        if not nonempty:
            return [] if state == 'empty' else ['interval_set (empty)']
        lo = min((b[0] for b in nonempty), key=_rank)
        hi = max((b[1] for b in nonempty), key=_rank)
    else:
        lo = max((b[0] for b in bounds), key=_rank) if len(nonempty) == len(bounds) else PINF
        hi = min((b[1] for b in bounds), key=_rank) if len(nonempty) == len(bounds) else NINF
        if lo == PINF or hi == NINF or less(hi, lo):
            return [] if state == 'empty' else ['interval_set (empty)']
    if state == 'empty':
        return ['interval_set (empty)']
    return [] if (bound_value(zl), bound_value(zu)) == (lo, hi) else ['interval_set (bounds)']


def _rank(x):
    """A key that orders extended values that are not NaN."""
    return (-1, 0) if x == NINF else (1, 0) if x == PINF else (0, x)


def judge_ball_of_interval(k, ks, fmt, e, ins, outs, values):
    """A ball made from an interval (stage B1): the special values of IEEE 1788's mid and rad, or of
    a canonical ball, for an interval that is not bounded; for a bounded one a finite center within
    the bounds and within rel |mid| + abs of the midpoint, a finite radius with which it contains
    the interval, and with smallest_radius RU of the larger distance to a bound. With ieee1788 a
    center of two limbs, a number given back as a number, is canonical for every canonical operand
    (stage B2: two NaNs for the empty set)."""
    lo, hi = ins[e['from']['lower']], ins[e['from']['upper']]
    c, r = outs[e['center']], outs[e['radius']][0]
    state = interval_state(fmt, lo, hi)
    if e['special'] == 'ieee1788' and len(c) == 2 and not fmt.canonical(c):
        return ['ball_of_interval (canonical center)']
    a, z = bound_value(lo), bound_value(hi)
    within = all(abs(bound_value(ins[cond['abs_le']])) <= fmt.threshold * F(2) ** cond['exp']
                 for cond in e.get('finite_when', [])) if state == 'bounded' else True
    if 'finite_when' in e and state == 'bounded' and not within:
        # Stage B2: outside the conditions the radius may be +inf; the ball still contains the interval.
        ball = ball_state(fmt, c, r)
        if e['special'] == 'ball':
            if ball == 'line':
                return []
            if ball != 'finite':
                return ['ball_of_interval (canonical)']
        elif not all(finite(v) for v in c):
            return ['ball_of_interval (finite)']
        m = sum(fr(v) for v in c)
        if e['special'] == 'ieee1788':
            # The center as without the field: between the bounds, near the midpoint.
            mid = (a + z) / 2
            rel, absolute = ts.claim_constant(e['rel'], fmt), ts.claim_constant(e['abs'], fmt)
            if not (a <= m <= z) or abs(m - mid) > rel * abs(mid) + absolute:
                return ['ball_of_interval (center)']
        if r == PINF:
            return []
        rad = fr(r) if finite(r) else None
        if rad is None or max(m - a, z - m) > rad:
            return ['ball_of_interval (containment)']
        return []
    if e['special'] == 'ball':
        ball = ball_state(fmt, c, r)
        want = {'empty': 'empty', 'unbounded': 'line', 'bounded': 'finite'}[state]
        if ball != want:
            return [f'ball_of_interval ({want} expected)']
    elif state == 'empty':
        return [] if all(v[0] == NAN for v in list(c) + [r]) else ['ball_of_interval (empty)']
    elif state == 'unbounded':
        want = F(0) if (a, z) == (NINF, PINF) else (fmt.top if z == PINF else -fmt.top)
        ok = all(finite(v) for v in c) and sum(fr(v) for v in c) == want and r == PINF
        return [] if ok else ['ball_of_interval (unbounded)']
    if state != 'bounded':
        return []
    if not (all(finite(v) for v in c) and finite(r)):
        return ['ball_of_interval (finite)']
    m, rad = sum(fr(v) for v in c), fr(r)
    mid = (a + z) / 2
    rel, absolute = ts.claim_constant(e['rel'], fmt), ts.claim_constant(e['abs'], fmt)
    if not (a <= m <= z) or abs(m - mid) > rel * abs(mid) + absolute:
        return ['ball_of_interval (center)']
    if max(m - a, z - m) > rad:
        return ['ball_of_interval (containment)']
    if e.get('smallest_radius') and rad != fmt.round(max(m - a, z - m), 'up'):
        return ['ball_of_interval (smallest radius)']
    return []


def judge_interval_of_ball(k, ks, fmt, e, ins, outs, values):
    """An interval that encloses a ball (stage B1): canonical; empty exactly when a ball operand
    is; containing every value of the set; and with tight=rounded the bounds of the set rounded
    down and up in the format with overflow."""
    zl, zu = outs[e['lower']], outs[e['upper']]
    state = interval_state(fmt, zl, zu)
    if state is None:
        return ['interval_of_ball (canonical)']
    states = {b: ball_state(fmt, ins[cr['center']], ins[cr['radius']][0]) for b, cr in e['balls'].items()}
    if 'empty' in states.values():
        return [] if state == 'empty' else ['interval_of_ball (empty)']
    if state == 'empty':
        return ['interval_of_ball (empty)']
    env = {}
    for b, cr in e['balls'].items():
        if states[b] == 'line':
            env[b] = (NINF, PINF)
        else:
            cv, rv = sum(fr(v) for v in ins[cr['center']]), fr(ins[cr['radius']][0])
            env[b] = (cv - rv, cv + rv)
    lo, hi = exact_range(expr.parse(e['set']), env)
    a, z = bound_value(zl), bound_value(zu)
    if not (xle(a, lo) and xle(hi, z)):
        return ['interval_of_ball (containment)']
    if e['tight']['kind'] == 'outward':
        # Stage B2 (ball_to_interval_2): for a finite ball and a bounded result, each bound within
        # rel |v| + abs of the bound v of the set, exact under its condition; bounded under the
        # conditions of bounded_when; an infinite bound of the set is that infinity (containment).
        bad = []
        finite_balls = all(s == 'finite' for s in states.values())
        t = e['tight']
        if finite_balls:
            exact_env = {g.name: group_value(ins[g.name]) for g in k.inputs}
            for side, v, w in (('lower', lo, a), ('upper', hi, z)):
                conds = t.get('exact_when', {}).get(side)
                if conds and ts.exact_conditions(e, fmt, exact_env, {}, conds) and w != v:
                    bad.append(f'interval_of_ball (exact {side})')
            if state == 'bounded':
                rel, absolute = ts.claim_constant(t['rel'], fmt), ts.claim_constant(t['abs'], fmt)
                if lo - a > rel * abs(lo) + absolute or z - hi > rel * abs(hi) + absolute:
                    bad.append('interval_of_ball (outward)')
            for c in e.get('bounded_when', []):
                if max(abs(lo), abs(hi)) <= fmt.threshold * F(2) ** c['exp'] and state != 'bounded':
                    bad.append('interval_of_ball (bounded)')
        return bad
    rd, ru = directed(fmt, lo, 'down'), directed(fmt, hi, 'up')
    steps = e['tight'].get('steps', 0)
    if not (xle(stepped(fmt, rd, True, steps), a) and xle(a, rd) and xle(ru, z) and xle(z, stepped(fmt, ru, False, steps))):
        return ['interval_of_ball (rounded)']
    return []


def judge_splits(k, ks, fmt, e, ins, outs, values):
    """Two intervals that together are the operand (stage B1): both canonical; both empty for the
    empty set; otherwise both nonempty, from the operand's lower bound to a point and from that
    point to its upper bound."""
    lo, hi = ins[e['from']['lower']], ins[e['from']['upper']]
    (al, au), (bl, bu) = ((outs[q['lower']], outs[q['upper']]) for q in e['parts'])
    sa, sb = interval_state(fmt, al, au), interval_state(fmt, bl, bu)
    if sa is None or sb is None:
        return ['splits (canonical)']
    if interval_state(fmt, lo, hi) == 'empty':
        return [] if sa == sb == 'empty' else ['splits (empty)']
    if 'empty' in (sa, sb):
        return ['splits (empty part)']
    ok = (bound_value(al) == bound_value(lo) and bound_value(bu) == bound_value(hi) and
          bound_value(au) == bound_value(bl))
    return [] if ok else ['splits (cover)']


def _set_of(fmt, e, ins, name):
    """A set of a certain or trit entry as ('empty', None, None) or (state, lo, hi), lo and hi
    extended values, the members the reals between them: an interval's bounds (state 'bounded',
    'unbounded' or 'line' for the whole line), a ball's c - r and c + r ('finite') or the whole
    line ('line')."""
    if 'balls' in e:
        cr = e['balls'][name]
        state = ball_state(fmt, ins[cr['center']], ins[cr['radius']][0])
        if state == 'empty':
            return 'empty', None, None
        if state == 'line':
            return 'line', NINF, PINF
        c, r = sum(fr(v) for v in ins[cr['center']]), fr(ins[cr['radius']][0])
        return 'finite', c - r, c + r
    b = e['intervals'][name]
    lo, hi = ins[b['lower']], ins[b['upper']]
    state = interval_state(fmt, lo, hi)
    if state == 'empty':
        return 'empty', None, None
    a, z = bound_value(lo), bound_value(hi)
    return ('line' if (a, z) == (NINF, PINF) else state), a, z


def _member(s, x):
    """Whether the real x is a member of the set s of _set_of."""
    return s[0] != 'empty' and xle(s[1], x) and xle(x, s[2])


def set_relation(fmt, e, ins, negated=False):
    """The relation of a certain or trit entry, read on the sets (a reading of milestone2.md, "One
    enclosure interface", of its own): for lt, le and eq, every set nonempty and the relation of
    every choice of members (with `negated`, its failure for every choice), read on the closed sets
    by their least and greatest members; member, the point a finite number in the set (negated: not
    so); subset, equal, interior, disjoint, empty and entire, of the sets of reals."""
    rel, args = e['rel'], e['args']
    sets = {x: _set_of(fmt, e, ins, x) for x in e.get('intervals', e.get('balls', {}))}
    if rel == 'member':
        t = ins[args[0]]
        inside = all(finite(v) for v in t) and _member(sets[args[1]], sum(fr(v) for v in t))
        return not inside if negated else inside
    if rel in ('lt', 'le', 'eq'):
        point = ('finite', F(0), F(0))
        a, b = (point if x == '0' else sets[x] for x in args)
        if 'empty' in (a[0], b[0]):
            return False
        # The members are the reals between the bounds; an infinite bound is no member, so the least
        # (greatest) member does not exist there, and no choice relation of all pairs holds.
        if not negated:
            if rel == 'lt':
                return a[2] not in (PINF, NINF) and b[1] not in (PINF, NINF) and a[2] < b[1]
            if rel == 'le':
                return a[2] not in (PINF, NINF) and b[1] not in (PINF, NINF) and a[2] <= b[1]
            return a[1] == a[2] == b[1] == b[2] and a[1] not in (PINF, NINF)
        if rel == 'lt':                 # x >= y for every pair: the least of a at least the greatest of b
            return a[1] not in (PINF, NINF) and b[2] not in (PINF, NINF) and a[1] >= b[2]
        if rel == 'le':                 # x > y for every pair
            return a[1] not in (PINF, NINF) and b[2] not in (PINF, NINF) and a[1] > b[2]
        return less(a[2], b[1]) or less(b[2], a[1])      # x != y for every pair: disjoint closed sets
    x = sets[args[0]]
    if rel == 'empty':
        return x[0] == 'empty'
    if rel == 'entire':
        return x[0] == 'line'
    # Stage S1: a set of one member; a nonempty bounded set.
    if rel == 'singleton':
        return x[0] != 'empty' and x[1] == x[2]
    if rel == 'common':
        return x[0] != 'empty' and PINF not in x[1:] and NINF not in x[1:]
    y = sets[args[1]]
    # Stage S1, the orders of IEEE 1788 read on the definitions: less, every member of x at most one
    # of y and every member of y at least one of x (both empty, vacuously; one empty, not so), on the
    # closed sets the bounds in order; strict_less with < (a bound at an infinity of its side has
    # members beyond every real); precedes and strict_precedes, every pair in order.
    if rel in ('less', 'strict_less'):
        if 'empty' in (x[0], y[0]):
            return x[0] == y[0]
        if rel == 'less':
            return xle(x[1], y[1]) and xle(x[2], y[2])
        return (less(x[1], y[1]) or x[1] == y[1] == NINF) and (less(x[2], y[2]) or x[2] == y[2] == PINF)
    if rel in ('precedes', 'strict_precedes'):
        if 'empty' in (x[0], y[0]):
            return True
        return xle(x[2], y[1]) if rel == 'precedes' else less(x[2], y[1])
    if rel == 'subset':
        return x[0] == 'empty' or (y[0] != 'empty' and xle(y[1], x[1]) and xle(x[2], y[2]))
    if rel == 'equal':
        return (x[0] == 'empty') == (y[0] == 'empty') and (x[0] == 'empty' or (x[1], x[2]) == (y[1], y[2]))
    if rel == 'disjoint':
        return 'empty' in (x[0], y[0]) or less(x[2], y[1]) or less(y[2], x[1])
    if rel == 'interior':
        # Every member of x has a neighborhood in y: y's interior is the open interval between its
        # bounds; a lower bound -inf of x needs one of y, a finite one a bound of y below it.
        if x[0] == 'empty':
            return True
        if y[0] == 'empty':
            return False
        low = y[1] == NINF or (x[1] != NINF and less(y[1], x[1]))
        high = y[2] == PINF or (x[2] != PINF and less(x[2], y[2]))
        return low and high
    raise AssertionError(rel)


def judge_set_predicate(k, ks, fmt, e, ins, outs, values):
    """certain and trit (the predicates and comparisons of the enclosure interface): the masks are
    right when true, never both true; exactly the relation when an operand is not finite (a set that
    is empty or the whole line, a point that is not a finite number), always with exact, and for
    finite operands under the conditions of exact_when."""
    holds = set_relation(fmt, e, ins)
    if e['kind'] == 'certain':
        masks = [(outs[e['of']][0], holds)]
    else:
        masks = [(outs[e['yes']][0], holds), (outs[e['no']][0], set_relation(fmt, e, ins, negated=True))]
    bad = []
    if any(m and not want for m, want in masks):
        bad.append(f'{e["kind"]} (wrong)')
    if e['kind'] == 'trit' and masks[0][0] and masks[1][0]:
        bad.append('trit (both)')
    sets = {x: _set_of(fmt, e, ins, x)[0] for x in e.get('intervals', e.get('balls', {}))}
    special = any(s in ('empty', 'line') for s in sets.values())
    if e['rel'] == 'member' and not all(finite(v) for v in ins[e['args'][0]]):
        special = True
    exact = e.get('exact') or special
    if not exact and 'exact_when' in e:
        env = {g.name: group_value(ins[g.name]) for g in k.inputs if g.kind == ir.LIMB}
        exact = all(abs(extended(c['abs_le'], env)) <= fmt.top for c in e['exact_when'])
    if exact and any(m != want for m, want in masks):
        bad.append(f'{e["kind"]} (not exact)')
    return bad


def _ball_bounds(fmt, center, radius):
    """A canonical ball as (state, lo, hi): its least and greatest members, extended values for the
    whole line, None for the empty set."""
    state = ball_state(fmt, center, radius[0])
    if state == 'empty':
        return state, None, None
    if state == 'line':
        return state, NINF, PINF
    c, r = sum(fr(v) for v in center), fr(radius[0])
    return state, c - r, c + r


def judge_ball_set(k, ks, fmt, e, ins, outs, values):
    """A ball that contains the union or the intersection of two balls (stage B2): canonical; every
    member of the set a member; for the union empty exactly when both operands are, an empty X gives
    Y as it is, and an empty Y gives X as it is when X is not empty; for the intersection an empty
    operand gives the empty set, the whole line X gives Y as it is, and the whole line Y gives X as
    it is when X is not the whole line. "As it is": the same limbs, the sign of a zero included;
    the interpreter has one NaN, as the line protocol prints one, so a NaN matches a NaN."""
    c, r = outs[e['center']], outs[e['radius']]
    z = _ball_bounds(fmt, c, r) if ball_state(fmt, c, r[0]) is not None else None
    if z is None:
        return ['ball_set (canonical)']
    (x, bx), (y, by) = e['balls'].items()
    X = _ball_bounds(fmt, ins[bx['center']], ins[bx['radius']])
    Y = _ball_bounds(fmt, ins[by['center']], ins[by['radius']])

    def same(b):
        return list(c) + list(r) == list(ins[b['center']]) + list(ins[b['radius']])
    bad = []
    union = e['set'] == 'union'
    if union:
        if (z[0] == 'empty') != (X[0] == 'empty' and Y[0] == 'empty'):
            bad.append('ball_set (empty)')
        if X[0] == 'empty' and not same(by):
            bad.append('ball_set (the other operand)')
        if Y[0] == 'empty' and X[0] != 'empty' and not same(bx):
            bad.append('ball_set (the other operand)')
        for s in (X, Y):
            if s[0] != 'empty' and (z[0] == 'empty' or not (xle(z[1], s[1]) and xle(s[2], z[2]))):
                bad.append('ball_set (containment)')
    else:
        if (X[0] == 'empty' or Y[0] == 'empty') and z[0] != 'empty':
            bad.append('ball_set (empty)')
        if X[0] == 'line' and not same(by):
            bad.append('ball_set (the other operand)')
        if Y[0] == 'line' and X[0] != 'line' and not same(bx):
            bad.append('ball_set (the other operand)')
        if 'empty' not in (X[0], Y[0]):
            lo, hi = max((X[1], Y[1]), key=_rank), min((X[2], Y[2]), key=_rank)
            if xle(lo, hi) and (z[0] == 'empty' or not (xle(z[1], lo) and xle(hi, z[2]))):
                bad.append('ball_set (containment)')
    return bad


def judge_ball_splits(k, ks, fmt, e, ins, outs, values):
    """Two balls that cover the halves of a ball (stage B2): both canonical; the empty set and the
    whole line twice; for a finite ball (c, r) the first contains [c - r, c], the second [c, c + r]."""
    parts = [(outs[p['center']], outs[p['radius']]) for p in e['parts']]
    if any(ball_state(fmt, c, r[0]) is None for c, r in parts):
        return ['ball_splits (canonical)']
    a, b = (_ball_bounds(fmt, c, r) for c, r in parts)
    x = _ball_bounds(fmt, ins[e['from']['center']], ins[e['from']['radius']])
    if x[0] in ('empty', 'line'):
        return [] if a[0] == b[0] == x[0] else ['ball_splits (special)']
    c = sum(fr(v) for v in ins[e['from']['center']])
    bad = []
    for part, (lo, hi) in ((a, (x[1], c)), (b, (c, x[2]))):
        if part[0] == 'empty' or not (xle(part[1], lo) and xle(hi, part[2])):
            bad.append('ball_splits (cover)')
    return bad


def same_infinity(lo, hi):
    """Both given bounds are the same infinity, [+inf, +inf] or [-inf, -inf] (of one limb, or the
    leading limbs of two)."""
    return lo[0] == hi[0] and lo[0] in (PINF, NINF)


def judge_makes_interval(k, ks, fmt, e, ins, outs, values):
    """The constructor of an interval: canonical; the whole line when a bound is a NaN or both are
    the same infinity (decided on 2026-11-20); otherwise the empty set when the bounds are reversed;
    otherwise the interval of the bounds given."""
    lo, hi = ins[e['from']['lower']], ins[e['from']['upper']]      # of one limb, or two (stage B1)
    zl, zu = outs[e['lower']], outs[e['upper']]
    state = interval_state(fmt, zl, zu)
    if state is None:
        return ['makes_interval (canonical)']
    if NAN in (lo[0][0], hi[0][0]) or same_infinity(lo, hi):
        ok = zl[0] == NINF and zu[0] == PINF and all(finite(v) and v[2] == 0 for v in zl[1:] + zu[1:])
    elif not xle(bound_value(lo), bound_value(hi)):
        ok = state == 'empty'                # reversed bounds: lo > hi
    else:
        ok = state != 'empty' and bound_value(zl) == bound_value(lo) and bound_value(zu) == bound_value(hi)
    return [] if ok else ['makes_interval']


def judge_ball_from_interval(k, ks, fmt, e, ins, outs):
    """A ball from the bounds of an interval of two values of T (milestone2.md, "A ball from an
    interval of two T")."""
    lo, hi = ins[e['from']['lower']][0], ins[e['from']['upper']][0]
    oc, orad = outs[e['center']], outs[e['radius']][0]
    state = ball_state(fmt, oc, orad)
    if state is None:
        return ['makes_ball (canonical)']
    if NAN in (lo[0], hi[0]) or same_infinity([lo], [hi]):
        want = 'line'                   # the same infinity twice too (decided on 2026-11-20)
    elif not xle(bound_value([lo]), bound_value([hi])):
        want = 'empty'                  # reversed bounds: lo > hi
    else:
        want = 'finite' if finite(lo) and finite(hi) else 'line'
    if state != want:
        return [f'makes_ball ({want} expected)']
    if want != 'finite':
        return []
    c, r, a, b = sum(fr(v) for v in oc), fr(orad), fr(lo), fr(hi)
    if not (abs(a - c) <= r and abs(b - c) <= r):
        return ['makes_ball (containment)']
    halves = all(fr(ins[x['half_in_format']][0]) / 2 in fmt.members for x in e.get('midpoint_when', []))
    if e.get('midpoint_when') and halves and (c != (a + b) / 2 or r != fmt.round((b - a) / 2, 'up')):
        return ['makes_ball (midpoint)']
    if 'rel' in e:
        # Stage B2 (ball_from_interval_1): the center near the midpoint, and the smallest radius.
        mid = (a + b) / 2
        rel, absolute = ts.claim_constant(e['rel'], fmt), ts.claim_constant(e['abs'], fmt)
        if not (a <= c <= b) or abs(c - mid) > rel * abs(mid) + absolute:
            return ['makes_ball (center)']
        if e.get('smallest_radius') and r != fmt.round(max(c - a, b - c), 'up'):
            return ['makes_ball (smallest radius)']
    return []


def judge_set_bound(k, ks, fmt, e, ins, outs, values):
    """A bound of a set over balls as a number of T: +inf below (-inf above) for the empty set, on
    its side of the bound of the set otherwise, and with tight=rounded the directed rounding of it."""
    out = outs[e['of']][0]
    below = e['side'] == 'below'
    states = {b: ball_state(fmt, ins[cr['center']], ins[cr['radius']][0]) for b, cr in e['balls'].items()}
    if out[0] == NAN:
        return ['set_bound (NaN)']
    if 'empty' in states.values():
        return [] if out == (PINF if below else NINF) else ['set_bound (empty)']
    env = {}
    for b, cr in e['balls'].items():
        if states[b] == 'line':
            env[b] = (NINF, PINF)
        else:
            c, r = sum(fr(v) for v in ins[cr['center']]), fr(ins[cr['radius']][0])
            env[b] = (c - r, c + r)
    lo, hi = exact_range(expr.parse(e['set']), env)
    v = lo if below else hi
    t = out if out in (PINF, NINF) else fr(out)
    if not (xle(t, v) if below else xle(v, t)):
        return ['set_bound (side)']
    tight = e.get('tight')
    if tight is not None:
        r = directed(fmt, v, 'down' if below else 'up')
        steps = tight.get('steps', 0)
        limit = stepped(fmt, r, below, steps)
        if not (xle(limit, t) and xle(t, r) if below else xle(r, t) and xle(t, limit)):
            return ['set_bound (rounded)']
    return []


def judge_makes_ball(k, ks, fmt, e, ins, outs, values):
    if 'lower' in e['from']:
        return judge_ball_from_interval(k, ks, fmt, e, ins, outs)
    center, radius = ins[e['from']['center']], ins[e['from']['radius']][0]
    oc, orad = outs[e['center']], outs[e['radius']][0]
    state = ball_state(fmt, oc, orad)
    if state is None:
        return ['makes_ball (canonical)']
    if radius == NINF or (finite(radius) and radius[1] and radius[2] != 0):
        want = 'empty'                  # a negative radius, -inf included
    elif radius[0] == NAN or not all(finite(v) for v in center) or radius == PINF:
        want = 'line'                   # a NaN radius too (decided on 2026-11-20)
    else:
        want = 'finite'
    if state != want:
        return [f'makes_ball ({want} expected)']
    if want == 'finite' and (sum(fr(v) for v in oc) != sum(fr(v) for v in center) or fr(orad) != fr(radius)
                             or [fr(v) for v in oc] != [fr(v) for v in center]):
        return ['makes_ball (not the given ball)']
    return []


def judge_no_fix_up(k, ks, fmt, e, ins, outs, values):
    """The kernels that need no fix-up, in the extended domain (milestone1.md, the table of
    "Kernels that need no fix-up"; architecture.md, the meanings of the extended domain)."""
    kind = e['kind']
    vals = {g.name: group_value(ins[g.name]) for g in k.inputs if g.kind == ir.LIMB}
    all_finite = all(finite(v) for g in k.inputs if g.kind == ir.LIMB for v in ins[g.name])
    if e.get('zero_factor'):
        # A zero operand gives zero (Milestone 2, mul_dir_1: 0 times infinity is 0); otherwise the
        # entry is read as without the field.
        a, b = (vals[x[1]] for x in expr.parse(k.value)[1:])
        if a == 0 or b == 0:
            return [] if all(finite(t) and t[2] == 0 for t in outs[e['of']]) else [f'{kind} (zero factor)']
    if kind in ('normalized', 'error'):
        out = outs[e['of']]
        if not fmt.canonical(out):
            return [f'{kind} (canonical)']
        if all_finite and all(finite(v) for v in out):
            exact = {n: v for n, v in vals.items()}
            if not ts.holds(e, k, fmt, exact, {e['of']: [fr(v) for v in out]}):
                return [kind]
        # Which non-finite value comes out is said by represents (neg_2, abs_2), judged apart.
        return []
    if kind == 'predicate':
        a, b = (extended(x, vals) for x in e['args'])
        if NaN in (a, b):
            want = False
        else:
            want = {'lt': less(a, b), 'le': less(a, b) or a == b, 'eq': a == b}[e['rel']]
        return [] if outs[e['of']][0] == want else ['predicate']
    if kind == 'rounded':
        x = extended(k.value, vals)
        t = outs[e['of']][0]
        if x == NaN:
            ok = t[0] == NAN
        elif x in (PINF, NINF):
            ok = t == x
        elif e.get('when') == 'product_large' and not ts.product_large(fmt, x):
            ok = True                   # no claim on finite operands outside the condition
        else:
            want = fmt.ieee_round(x, e['mode'])
            ok = t == want if not finite(want) else (finite(t) and fr(t) == fr(want))
        return [] if ok else ['rounded']
    if kind == 'neighbor':
        # milestone2.md, the table of "next_up and next_down on every input".
        x, t, up = vals[k.value], outs[e['of']][0], e['side'] == 'up'
        if x == NaN:
            ok = t[0] == NAN
        elif x == (PINF if up else NINF):
            ok = t == x
        elif x in (PINF, NINF):
            ok = finite(t) and fr(t) == (fmt.top if x == PINF else -fmt.top)
        else:
            want = fmt.succ(x) if up else fmt.pred(x)
            ok = (t == (PINF if up else NINF)) if abs(want) > fmt.top else (finite(t) and fr(t) == want)
        return [] if ok else ['neighbor']
    if kind == 'bound':
        x, t, below = extended(k.value, vals), outs[e['of']][0], e['side'] == 'below'
        if not all_finite:              # the value of IEEE 754
            ok = (t[0] == NAN) if x == NaN else (t == x) if x in (PINF, NINF) else \
                (finite(t) and fr(t) == x)
            return [] if ok else ['bound (non-finite operand)']
        # The directed rounding in the format with overflow, then `steps` steps beyond it, as
        # extended reals: a step beyond the largest number is the infinity.
        limit = fmt.ieee_round(x, 'down' if below else 'up')
        for _ in range(e['steps']):
            if finite(limit):
                y = fmt.pred(fr(limit)) if below else fmt.succ(fr(limit))
                limit = make(y) if abs(y) <= fmt.top else (NINF if below else PINF)
        if t[0] == NAN:
            return ['bound']
        rank = {NINF: -1, PINF: 1}

        def le(a, b):           # a <= b over extended values (a Fraction for a finite one)
            ra, rb = rank.get(a, 0), rank.get(b, 0)
            return ra < rb or (ra == rb and (ra != 0 or a <= b))
        tv = t if t in (PINF, NINF) else fr(t)
        lv = limit if limit in (PINF, NINF) else fr(limit)
        ok = le(lv, tv) and le(tv, x) if below else le(x, tv) and le(tv, lv)
        return [] if ok else ['bound']
    if kind == 'outward':
        # Stage B1 (mul_ext_2_2): not a NaN; an infinite operand gives the value of IEEE 754; finite
        # operands an output on its side of the value, within rel |value| + abs when it is finite.
        out = outs[e['of']]
        if out[0][0] == NAN:
            return ['outward (NaN)']
        got = group_value(out)
        if not all_finite:
            return [] if got == extended(k.value, vals) else ['outward (non-finite operand)']
        v = extended(k.value, vals)
        below = e['side'] == 'below'
        if not (xle(got, v) if below else xle(v, got)):
            return ['outward (side)']
        if got in (PINF, NINF):
            return []
        rel, absolute = ts.claim_constant(e['rel'], fmt), ts.claim_constant(e['abs'], fmt)
        if abs(got - v) > rel * abs(v) + absolute:
            return ['outward (bound)']
        return []
    if kind == 'upper':
        a, b = (vals[g.name] for g in k.inputs)
        x = ieee('add' if '+' in k.value else 'mul', a, b)
        r = outs[e['of']][0]
        if (r[0] == NAN) != (x == NaN):
            return ['upper (NaN)']
        if x == NaN:
            return []
        if x == PINF:
            return [] if r == PINF else ['upper']
        if r == PINF:
            return []                   # not below; gaps applies to finite outputs only
        if not finite(r) or fr(r) < x:
            return ['upper']
        gaps = expr.evaluate(expr.parse(e['gaps']), {})
        return [] if fr(r) - x <= gaps * (fr(r) - fmt.pred(fr(r))) else ['upper (gaps)']
    raise AssertionError(kind)


def less(a, b):
    rank = {NINF: -1, PINF: 1}
    ra, rb = rank.get(a, 0), rank.get(b, 0)
    if ra or rb:
        return ra < rb
    return a < b


def extended(text, vals):
    """An expression of a claim over extended values: names, abs, unary minus and one binary
    operation, which is all the kernels that need no fix-up use; and the functions of the exact
    operations, the roundings to an integer (an infinity and a NaN as they are) and IEEE 754's
    minimum and maximum (a NaN when an operand is one)."""
    tree = expr.parse(text)

    def ev(t):
        if t[0] == 'name':
            return vals[t[1]]
        if t[0] == 'neg':
            x = ev(t[1])
            return NaN if x == NaN else NINF if x == PINF else PINF if x == NINF else -x
        if t[0] == 'abs':
            x = ev(t[1])
            return NaN if x == NaN else PINF if x in (PINF, NINF) else abs(x)
        if t[0] in expr.INTEGERS:
            x = ev(t[1])
            return x if x == NaN or x in (PINF, NINF) else F(expr.rounding(t[0], x))
        if t[0] in expr.EXTREMES:
            a, b = ev(t[1]), ev(t[2])
            if NaN in (a, b):
                return NaN
            return (a if less(a, b) else b) if t[0] == 'min' else (b if less(a, b) else a)
        return ieee(t[0], ev(t[1]), ev(t[2]))
    return ev(tree)


def judge_finite_or_nan(k, ks, fmt, e, ins, outs, values):
    """The finish of a fold (milestone2.md, "When something is not finite"): the flag is true
    exactly when limb 0 of the value is finite; the output is then the value, limb for limb, and
    otherwise every limb of it is a NaN."""
    src, out, flag = ins[k.value], outs[e['of']], outs[e['flag']][0]
    # The finish of a fold of maxima: the value stepped up (steps), and a NaN when the mask (if) is
    # false.
    for _ in range(e.get('steps', 0)):
        src = [interp.succ(fmt.f, v) for v in src]
    # The finish of a constructor of a BallVector (nonneg): the value is also not negative (a zero of
    # either sign is not).
    sign = not e.get('nonneg') or (finite(src[0]) and not (src[0][1] and src[0][2]))
    # The finish of the product of two BallVectors (if_all): every mask true.
    gate = all(ins[n][0] for n in e.get('if_all', [])) and (ins[e['if']][0] if 'if' in e else True)
    if flag != (finite(src[0]) and gate and sign):
        return ['finite_or_nan (flag)']
    if flag:
        return [] if out == src else ['finite_or_nan (not the value)']
    return [] if all(v[0] == NAN for v in out) else ['finite_or_nan (not NaN)']


def number_value(function, lo, hi):
    """The width, magnitude or mignitude of a nonempty interval with bounds lo and hi (extended
    values): hi - lo, the greatest and the least absolute value of a member (0 when 0 is one)."""
    if function == 'width':
        return PINF if NINF == lo or PINF == hi else hi - lo
    mag = max(xneg(lo), hi, key=_rank)
    if function == 'magnitude':
        return mag
    if xle(lo, F(0)) and xle(F(0), hi):
        return F(0)
    return lo if less(F(0), lo) else xneg(hi)       # 0 is no member: the bound nearer to it


def judge_interval_number(k, ks, fmt, e, ins, outs, values):
    """A number of an interval (stage S1): NaN for the empty set; otherwise the number v of the
    nonempty interval (exact: the value, an output of two limbs canonical too; rounded: the
    rounding up of the width and the magnitude, down of the mignitude; outward: at least v, and
    where v is finite and at most 2^(emax + finite), finite and at most the rounding up of
    v + rel v + abs)."""
    (b,) = e['intervals'].values()
    state = interval_state(fmt, ins[b['lower']], ins[b['upper']])
    out = outs[e['of']]
    if state == 'empty':
        return [] if out[0][0] == NAN else ['interval_number (empty)']
    v = number_value(e['function'], bound_value(ins[b['lower']]), bound_value(ins[b['upper']]))
    got = group_value(out)
    t = e['tight']
    if t['kind'] == 'exact':
        return [] if fmt.canonical(out) and got == v else ['interval_number (exact)']
    if t['kind'] == 'rounded':
        want = directed(fmt, v, 'down' if e['function'] == 'mignitude' else 'up')
        return [] if got == want else ['interval_number (rounded)']
    if got is NaN or not xle(v, got):
        return ['interval_number (outward)']
    if v not in (PINF, NINF) and v <= fmt.threshold * F(2) ** t['finite']:
        rel, absolute = ts.claim_constant(t['rel'], fmt), ts.claim_constant(t['abs'], fmt)
        if got in (PINF, NINF) or not xle(got, directed(fmt, v + rel * v + absolute, 'up')):
            return ['interval_number (outward distance)']
    return []


def judge_interval_cancel(k, ks, fmt, e, ins, outs, values):
    """The cancellative subtraction of IEEE 1788 (stage S1), read on the statement: canonical; the
    empty set when x is empty and y empty or bounded; the whole line when x is nonempty and y
    empty, when an operand is nonempty and unbounded, and for bounded operands when no t has
    t + y in x; otherwise the directed roundings of xl - yl and xu - yu."""
    state = interval_state(fmt, outs[e['lower']], outs[e['upper']])
    if state is None:
        return ['interval_cancel (canonical)']
    (bx, by) = e['intervals'].values()
    sx = interval_state(fmt, ins[bx['lower']], ins[bx['upper']])
    sy = interval_state(fmt, ins[by['lower']], ins[by['upper']])
    z = (bound_value(outs[e['lower']]), bound_value(outs[e['upper']])) if state != 'empty' else None
    if sx == 'empty' and sy != 'unbounded':
        return [] if state == 'empty' else ['interval_cancel (empty)']
    if sy == 'empty' or 'unbounded' in (sx, sy):
        return [] if z == (NINF, PINF) else ['interval_cancel (whole line)']
    xl, xu = bound_value(ins[bx['lower']]), bound_value(ins[bx['upper']])
    yl, yu = bound_value(ins[by['lower']]), bound_value(ins[by['upper']])
    if xl - yl > xu - yu:
        return [] if z == (NINF, PINF) else ['interval_cancel (whole line)']
    want = (directed(fmt, xl - yl, 'down'), directed(fmt, xu - yu, 'up'))
    return [] if z == want else ['interval_cancel (bounds)']


JUDGES = {'extends': judge_extends, 'encloses': judge_ball, 'represents': judge_represents,
          'makes_ball': judge_makes_ball, 'finite_or_nan': judge_finite_or_nan,
          'encloses_interval': judge_interval,
          'makes_interval': judge_makes_interval, 'set_bound': judge_set_bound,
          'interval_set': judge_interval_set, 'ball_of_interval': judge_ball_of_interval,
          'interval_of_ball': judge_interval_of_ball, 'splits': judge_splits,
          'certain': judge_set_predicate, 'trit': judge_set_predicate,
          'ball_set': judge_ball_set, 'ball_splits': judge_ball_splits,
          'interval_number': judge_interval_number, 'interval_cancel': judge_interval_cancel}


def judge(job):
    name, (p, qmin, qmax), seed = job
    ks = common.kernels()
    k = ks[name]
    fmt = Fmt(p, qmin, qmax)
    m = interp.Machine(ks)
    ops, all_cases = cases(k, fmt, seed)
    failures = {}
    seen = set()
    count = 0
    for case in all_cases:
        values = []
        ins = {}
        for op, v in zip(ops, case):
            i = 0
            for g in op.groups:
                ins[g.name] = list(v[i:i + len(g.limbs)])
                i += len(g.limbs)
        values = [x for g in k.inputs for x in ins[g.name]]
        got = m.run(name, fmt.f, values)
        it = iter(got)
        outs = {g.name: [next(it) for _ in g.limbs] for g in k.outputs}
        bad = []
        for e in k.ensures:
            judge_one = JUDGES.get(e['kind'], judge_no_fix_up)
            bad += judge_one(k, ks, fmt, e, ins, outs, values)
            seen.add(situation(k, fmt, e, values, outs))
        count += 1
        for statement in bad:
            failures.setdefault(statement, []).append(
                (' '.join(interp.format_mask(v) if isinstance(v, bool) else show(v) for v in values),
                 ' '.join(interp.format_mask(v) if isinstance(v, bool) else show(v) for v in got)))
    return name, fmt.name, count, {s: (len(v), v[:3]) for s, v in failures.items()}, seen


def situation(k, fmt, e, values, outs):
    """What a case exercised, so that the test can tell that every situation of the statements
    was reached: for a full kernel, a non-finite operand, an overflow on finite operands or a finite
    result; for a ball, the state of the result; for the others, whether an operand was finite."""
    operands_finite = all(isinstance(v, bool) or finite(v) for v in values)
    if e['kind'] == 'extends' and e['lead'] in ('div', 'sqrt'):
        # A quotient: also a zero divisor; a square root: a zero or negative operand. A square root
        # never overflows.
        it = iter(values)
        ins = {g.name: [next(it) for _ in g.limbs] for g in k.inputs}
        if not operands_finite:
            return 'non-finite operand'
        if not opok(k, e, ins):
            return 'zero or negative operand' if e['lead'] == 'sqrt' else 'zero divisor'
        return 'finite' if finite(outs[e['of']][0]) else 'overflow'
    if e['kind'] == 'extends':
        if not operands_finite:
            return 'non-finite operand'
        return 'finite' if finite(outs[e['of']][0]) else 'overflow'
    if e['kind'] in ('encloses', 'makes_ball', 'ball_set'):
        state = ball_state(fmt, outs[e['center']], outs[e['radius']][0])
        return f'{state} from {"finite" if operands_finite else "non-finite"} operands'
    if e['kind'] == 'ball_splits':
        it = iter(values)
        ins = {g.name: [next(it) for _ in g.limbs] for g in k.inputs}
        return f'{ball_state(fmt, ins[e["from"]["center"]], ins[e["from"]["radius"]][0])} operand'
    if e['kind'] in ('encloses_interval', 'makes_interval', 'interval_set', 'interval_of_ball', 'interval_cancel'):
        return f'{interval_state(fmt, outs[e["lower"]], outs[e["upper"]])} result'
    if e['kind'] in ('ball_of_interval', 'splits'):
        lo, hi = e['from']['lower'], e['from']['upper']
        it = iter(values)
        ins = {g.name: [next(it) for _ in g.limbs] for g in k.inputs}
        return f'{interval_state(fmt, ins[lo], ins[hi])} operand'
    return 'finite operands' if operands_finite else 'non-finite operand'


def run_all(names, seed):
    ks = common.kernels()
    jobs = [(n, f, seed) for n in names for f in formats_of(ks[n], ks)]
    with ProcessPoolExecutor(max_workers=common.workers()) as ex:
        return list(ex.map(judge, jobs))


# The (kernel, statement) pairs that fail somewhere in the enumeration, as findings to report: the
# statements of milestone1.md are targets, and a failing one is a question for the design, not
# something to fix here. Empty when every target holds on every case tried.
KNOWN = set()


class NonFinite(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ks = common.kernels()
        cls.names = [n for n, k in cls.ks.items() if k.extended]
        cls.results = run_all(cls.names, 'nonfinite')

    def test_every_kernel_of_the_extended_domain_is_judged(self):
        judged = {name for name, _, count, _, _ in self.results if count}
        self.assertEqual(judged, set(self.names))
        # Full kernels, full Ball kernels, constructors, and the kernels that need no fix-up
        # (ball_neg_k among them): 39 of Milestone 1, and 15 of wave 1 of Milestone 2 (the steps,
        # the directed sums and products, five entry forms, the full scalings by a power of two),
        # and 13 of wave 2: the interval kernels, mul_dir_1, the bounds of a ball as numbers of T,
        # the ball from an interval and the narrowing of a ball; and 13 of stage B1; and the two
        # finishes of the folds, and the two of the folds of maxima; and the copy and the finish of the
        # constructors of a BallVector, bv_center_2 and bv_make_finish; and the finish of the product of two
        # BallVectors, bv_conv_finish; and of stage B2, the 26 predicates and comparisons of an
        # interval and the 16 of a ball, the hull, the intersection and the split of a ball (4), the
        # conversions of two limbs and the ball from an interval of one limb (5), the hull and the
        # intersection of two limbs (2); and the entry forms of the products of the extended domain,
        # which guard the factors first (rule R3, the factors of a fused operation): mul_down_entry,
        # mul_up_entry, mul_2_1_full_entry and ball_scale_2_full_entry (4); and the step of the
        # constructor of two limbs that guards each limb, bv_center_entry_2 (1); and the constructors of
        # a ball and of an interval of two limbs that guard each limb of the center or of the bounds,
        # ball_make_2_entry and interval_make_2_entry (2). And the exact operations of one and two
        # limbs: the roundings to an integer, the minimum and the maximum (14). And S1's square of two
        # limbs, sqr_2_full (1). And the interval kernels of stage S1 (37). And of stage S2 the full
        # kernels of the quotients and of the square root of two limbs, div_2_2_full, div_2_1_full,
        # div_2_1_full_entry, div_1_2_full and sqrt_2_full (5). And of stage S3 the quotient and the
        # square root of an interval of one limb, interval_div_1 and interval_sqrt_1 (2), and of two
        # limbs, interval_div_2 and interval_sqrt_2 (2).
        self.assertEqual(len(self.names),
                         54 + 13 + 13 + 4 + 2 + 1 + 26 + 16 + 4 + 5 + 2 + 4 + 1 + 2 + 14 + 1 + 37 + 5 + 2 + 2)

    def test_every_situation_is_reached(self):
        """The cases reach what the statements are about: every full kernel overflows on finite
        operands (F4), gets non-finite operands (F5) and finite results (F2); every full Ball
        kernel returns each of the three states, the whole line also from finite balls (but
        ball_neg_k, which keeps a finite ball finite); the
        constructors of balls make each state."""
        seen = {}
        for name, _, _, _, s in self.results:
            seen.setdefault(name, set()).update(s)
        for name in self.names:
            k = self.ks[name]
            kinds = {e['kind'] for e in k.ensures}
            if 'extends' in kinds and k.ensures[0]['lead'] == 'sqrt':
                want = {'finite', 'non-finite operand', 'zero or negative operand'}
            elif 'extends' in kinds and k.ensures[0]['lead'] == 'div':
                want = {'finite', 'overflow', 'non-finite operand', 'zero divisor'}
            elif 'extends' in kinds:
                want = {'finite', 'overflow', 'non-finite operand'}
            elif 'encloses' in kinds:
                want = {'finite from finite operands', 'line from non-finite operands', 'empty from non-finite operands'}
                if not k.real_model:
                    want.add('line from finite operands')      # ball_neg_k keeps a finite ball finite
            elif 'makes_ball' in kinds:
                want = {'finite from finite operands', 'empty from finite operands',
                        'line from non-finite operands', 'empty from non-finite operands'}
            elif kinds & {'encloses_interval', 'makes_interval', 'interval_set', 'interval_of_ball', 'interval_cancel'}:
                # The interval kernels and their constructor return each of the three states (and
                # the cancellative subtraction of stage S1).
                want = {'empty result', 'bounded result', 'unbounded result'}
            elif kinds & {'ball_of_interval', 'splits'}:
                # They are given intervals in each of the three states.
                want = {'empty operand', 'bounded operand', 'unbounded operand'}
            elif 'ball_set' in kinds:
                # The hull and the intersection of balls (stage B2) return each of the three states,
                # the whole line and the empty set from operands that are, and a finite ball from
                # finite ones; the intersection also the empty set from finite ones.
                want = {'finite from finite operands', 'line from non-finite operands', 'empty from non-finite operands'}
                if k.ensures[0]['set'] == 'intersection':
                    want.add('empty from finite operands')
            elif 'ball_splits' in kinds:
                want = {'finite operand', 'line operand', 'empty operand'}
            else:
                want = {'finite operands', 'non-finite operand'}
            self.assertLessEqual(want, seen[name], name)

    def test_the_targets(self):
        """F1 to F5, B1 to B4, the constructors, and the extended domain of the kernels that need
        no fix-up. Failures are printed with their first cases and compared with KNOWN."""
        found = {}
        for name, fmt, count, failures, _ in self.results:
            for statement, (n, first) in failures.items():
                found.setdefault((name, statement), []).append((fmt, n, count, first))
        if found:
            print('\n  non-finite layer: statements of milestone1.md that fail', file=sys.stderr)
            for (name, statement), where in sorted(found.items()):
                for fmt, n, count, first in where:
                    print(f'  {name} {statement} on {fmt}: {n} of {count} cases, e.g.', file=sys.stderr)
                    for request, got in first:
                        print(f'      {name} {fmt} {request} -> {got}', file=sys.stderr)
        self.assertEqual(set(found), KNOWN)

    def test_the_judge(self):
        """The judge itself, on chosen results that must pass and fail."""
        ks = self.ks
        fmt = Fmt(3, -4, 1)
        one, two = make(F(1)), make(F(2))
        x = {'x': [one, ZERO], 'y': [one, ZERO]}
        e = ks['add_2_2_full'].ensures[0]
        self.assertEqual(judge_extends(ks['add_2_2_full'], ks, fmt, e, x, {'w': [two, ZERO]}, None), [])
        self.assertIn('F2 (error)', judge_extends(ks['add_2_2_full'], ks, fmt, e, x,
                                                  {'w': [make(F(5, 2)), ZERO]}, None))
        self.assertIn('F1', judge_extends(ks['add_2_2_full'], ks, fmt, e, x, {'w': [PINF, one]}, None))
        self.assertEqual(judge_extends(ks['add_2_2_full'], ks, fmt, e, {'x': [PINF, ZERO], 'y': [NINF, NZERO]},
                                       {'w': [NaN, NaN]}, None), [])
        self.assertIn('F5', judge_extends(ks['add_2_2_full'], ks, fmt, e, {'x': [PINF, ZERO], 'y': [NINF, NZERO]},
                                          {'w': [PINF, ZERO]}, None))
        big = {'x': [make(F(14)), ZERO], 'y': [make(F(14)), ZERO]}
        self.assertEqual(judge_extends(ks['add_2_2_full'], ks, fmt, e, big, {'w': [PINF, NZERO]}, None), [])
        self.assertIn('F4', judge_extends(ks['add_2_2_full'], ks, fmt, e, big, {'w': [NINF, ZERO]}, None))
        small = {'x': [make(F(2)), ZERO], 'y': [make(F(2)), ZERO]}       # within a quarter of 16
        self.assertIn('F3', judge_extends(ks['add_2_2_full'], ks, fmt, e, small, {'w': [PINF, ZERO]}, None))
        # No condition proved: F3 claims nothing (an empty list is not "always finite").
        ef = dict(ks['add_fast_2_2_full'].ensures[0], finite_when=[])
        self.assertEqual(judge_extends(ks['add_fast_2_2_full'], ks, fmt, ef, small, {'w': [PINF, ZERO]}, None), [])
        # A quotient and a square root (stage S2): the variant of F1 to F5, in fp:7:-12:1 (largest
        # number 254, and 2^emax = 256).
        f7 = Fmt(7, -12, 1)
        dk, sk = ks['div_2_1_full'], ks['sqrt_2_full']
        de, se = dk.ensures[0], sk.ensures[0]
        three, four, m1 = make(F(3)), make(F(4)), make(F(-1))

        def quotient(x, a, w):
            return judge_extends(dk, ks, f7, de, {'x': x, 'a': [a]}, {'w': w}, None)

        def root(x, w):
            return judge_extends(sk, ks, f7, se, {'x': x}, {'w': w}, None)

        self.assertEqual(quotient([three, ZERO], one, [three, ZERO]), [])
        self.assertIn('F2 (error)', quotient([three, ZERO], one, [two, ZERO]))
        self.assertIn('F1', quotient([three, ZERO], one, [three, one]))
        # A number over an infinity: the zero of the quotient's sign, then +0.
        self.assertEqual(quotient([one, ZERO], PINF, [ZERO, ZERO]), [])
        self.assertEqual(quotient([m1, ZERO], PINF, [NZERO, ZERO]), [])
        self.assertEqual(quotient([m1, ZERO], PINF, [ZERO, ZERO]), ['F5'])        # the sign lost
        self.assertEqual(quotient([m1, ZERO], PINF, [NZERO, NZERO]), ['F5'])      # not +0 after it
        # Over a zero: the infinity of the quotient's sign; 0/0 and a NaN operand, NaN.
        self.assertEqual(quotient([one, ZERO], NZERO, [NINF, ZERO]), [])
        self.assertEqual(quotient([one, ZERO], NZERO, [PINF, ZERO]), ['F5'])
        self.assertEqual(quotient([ZERO, ZERO], ZERO, [NaN, NaN]), [])
        self.assertEqual(quotient([one, ZERO], NaN, [NaN, NaN]), [])
        self.assertEqual(quotient([PINF, ZERO], m1, [NINF, ZERO]), [])
        self.assertEqual(quotient([PINF, ZERO], NINF, [NaN, NaN]), [])
        # An overflow on finite operands: the infinity of the quotient's sign (F4), and none
        # where the conditions hold (F3: |x| and |x/a| within 2^(emax - 1) = 128).
        self.assertEqual(quotient([make(F(254)), ZERO], make(F(1, 2)), [PINF, ZERO]), [])
        self.assertEqual(quotient([make(F(254)), ZERO], make(F(-1, 2)), [PINF, ZERO]), ['F4'])
        self.assertEqual(quotient([two, ZERO], one, [PINF, ZERO]), ['F3'])
        # The square root: finite on a finite positive operand, never an overflow (no F3, F4).
        self.assertEqual(root([four, ZERO], [two, ZERO]), [])
        self.assertIn('F2 (error)', root([four, ZERO], [three, ZERO]))
        self.assertEqual(root([four, ZERO], [PINF, ZERO]), ['F2 (finite)'])
        self.assertEqual(root([NZERO, ZERO], [NZERO, ZERO]), [])                 # the zero itself
        self.assertEqual(root([NZERO, ZERO], [ZERO, ZERO]), ['F5'])
        self.assertEqual(root([make(F(-4)), ZERO], [NaN, NaN]), [])
        self.assertEqual(root([PINF, ZERO], [PINF, ZERO]), [])
        self.assertEqual(root([NINF, ZERO], [PINF, ZERO]), ['F5'])
        self.assertEqual(root([NaN, NaN], [NaN, NaN]), [])
        self.assertEqual(ieee('mul', F(0), NINF), NaN)
        self.assertEqual(ieee('sub', NINF, F(-3)), NINF)
        self.assertEqual(ieee('mul', F(-1, 2), PINF), NINF)
        b = ks['ball_add_1_full'].ensures[0]
        ins = {'cx': [one], 'rx': [ZERO], 'cy': [one], 'ry': [make(F(1, 2))]}
        self.assertEqual(judge_ball(ks['ball_add_1_full'], ks, fmt, b, ins, {'cw': [two], 'rw': [make(F(1, 2))]}, None), [])
        self.assertIn('B3 (containment)', judge_ball(ks['ball_add_1_full'], ks, fmt, b, ins,
                                                     {'cw': [two], 'rw': [make(F(1, 4))]}, None))
        self.assertIn('B2', judge_ball(ks['ball_add_1_full'], ks, fmt, b, ins, {'cw': [NaN], 'rw': [NaN]}, None))
        # The whole line on finite operands: a failure of B4 where the condition holds (here
        # |1 + 1| + 0 + 1/2 is within a quarter of 16), accepted beyond it, and accepted
        # everywhere by a claim without conditions (an empty list is not "always finite").
        whole = {'cw': [ZERO], 'rw': [PINF]}
        self.assertEqual(judge_ball(ks['ball_add_1_full'], ks, fmt, b, ins, whole, None), ['B4'])
        far = {'cx': [make(F(3))], 'rx': [one], 'cy': [one], 'ry': [make(F(1, 2))]}     # 5.5 > 4
        self.assertEqual(judge_ball(ks['ball_add_1_full'], ks, fmt, b, far, whole, None), [])
        edge = {'cx': [make(F(3))], 'rx': [ZERO], 'cy': [make(F(1, 2))], 'ry': [make(F(1, 2))]}   # exactly 4
        self.assertEqual(judge_ball(ks['ball_add_1_full'], ks, fmt, b, edge, whole, None), ['B4'])
        bf = dict(b, finite_when=[])
        self.assertEqual(judge_ball(ks['ball_add_1_full'], ks, fmt, bf, ins, whole, None), [])
        self.assertIn('B1', judge_ball(ks['ball_add_1_full'], ks, fmt, b, ins, {'cw': [one], 'rw': [PINF]}, None))
        empty = dict(ins, rx=[NaN], cx=[NaN])
        self.assertEqual(judge_ball(ks['ball_add_1_full'], ks, fmt, b, empty, {'cw': [NaN], 'rw': [NaN]}, None), [])
        self.assertIn('B2', judge_ball(ks['ball_add_1_full'], ks, fmt, b, empty, {'cw': [ZERO], 'rw': [PINF]}, None))
        mb = ks['ball_make_1'].ensures[0]
        self.assertEqual(judge_makes_ball(ks['ball_make_1'], ks, fmt, mb, {'c': [one], 'r': [NZERO]},
                                          {'cw': [one], 'rw': [ZERO]}, None), [])
        self.assertEqual(judge_makes_ball(ks['ball_make_1'], ks, fmt, mb, {'c': [one], 'r': [make(F(-1))]},
                                          {'cw': [ZERO], 'rw': [PINF]}, None), ['makes_ball (empty expected)'])
        self.assertEqual(judge_makes_ball(ks['ball_make_1'], ks, fmt, mb, {'c': [PINF], 'r': [NINF]},
                                          {'cw': [NaN], 'rw': [NaN]}, None), [])
        # Intervals (Milestone 2): [1, 1] + [1, 1] is [2, 2], exactly the rounded range.
        ia = ks['interval_add_1']
        ie = ia.ensures[0]
        x = {'xl': [one], 'xu': [one], 'yl': [one], 'yu': [one]}
        self.assertEqual(judge_interval(ia, ks, fmt, ie, x, {'zl': [two], 'zu': [two]}, None), [])
        self.assertEqual(judge_interval(ia, ks, fmt, ie, x, {'zl': [one], 'zu': [two]}, None), ['I4 (rounded)'])
        self.assertIn('I3', judge_interval(ia, ks, fmt, ie, x, {'zl': [make(F(5, 2))], 'zu': [make(F(3))]}, None))
        self.assertEqual(judge_interval(ia, ks, fmt, ie, x, {'zl': [two], 'zu': [one]}, None), ['I1'])
        empty = {'zl': [PINF], 'zu': [NINF]}
        self.assertIn('I2', judge_interval(ia, ks, fmt, ie, x, empty, None))
        self.assertEqual(judge_interval(ia, ks, fmt, ie, dict(x, xl=[PINF], xu=[NINF]), empty, None), [])
        # [-inf, 1] + [1, +inf] is the whole line; bounded operands whose sum is beyond the largest
        # number (14) give an unbounded result, and within it a bounded one (I5, exactly).
        whole = {'zl': [NINF], 'zu': [PINF]}
        self.assertEqual(judge_interval(ia, ks, fmt, ie, dict(x, xl=[NINF], yu=[PINF]), whole, None), [])
        big = {'xl': [make(F(12))], 'xu': [make(F(12))], 'yl': [make(F(12))], 'yu': [make(F(12))]}
        self.assertEqual(judge_interval(ia, ks, fmt, ie, big, {'zl': [make(F(14))], 'zu': [PINF]}, None), [])
        self.assertEqual(judge_interval(ia, ks, fmt, ie, x, {'zl': [two], 'zu': [PINF]}, None),
                         ['I4 (rounded)', 'I5'])
        # The product: one step beyond the rounding is accepted below P, not at it.
        im = ks['interval_mul_1']
        small = {'xl': [make(F(5, 4))], 'xu': [make(F(5, 4))], 'yl': [make(F(5, 4))], 'yu': [make(F(5, 4))]}
        self.assertEqual(judge_interval(im, ks, fmt, im.ensures[0], small,         # 25/16, below P = 2
                                        {'zl': [make(F(5, 4))], 'zu': [make(F(7, 4))]}, None), [])
        large = {'xl': [make(F(3, 2))], 'xu': [make(F(3, 2))], 'yl': [make(F(3, 2))], 'yu': [make(F(3, 2))]}
        self.assertEqual(judge_interval(im, ks, fmt, im.ensures[0], large,          # 9/4, at least P
                                        {'zl': [make(F(7, 4))], 'zu': [make(F(5, 2))]}, None), ['I4 (rounded)'])
        self.assertEqual(judge_interval(im, ks, fmt, im.ensures[0], large,
                                        {'zl': [two], 'zu': [make(F(5, 2))]}, None), [])
        mk = ks['interval_make_1']
        self.assertEqual(judge_makes_interval(mk, ks, fmt, mk.ensures[0], {'lo': [NaN], 'hi': [one]}, whole, None), [])
        self.assertEqual(judge_makes_interval(mk, ks, fmt, mk.ensures[0], {'lo': [two], 'hi': [one]}, whole, None),
                         ['makes_interval'])
        # The same infinity twice is the whole line (decided on 2026-11-20); +inf above a finite bound
        # and [+inf, -inf] are reversed bounds, the empty set.
        self.assertEqual(judge_makes_interval(mk, ks, fmt, mk.ensures[0], {'lo': [PINF], 'hi': [PINF]}, whole, None), [])
        self.assertEqual(judge_makes_interval(mk, ks, fmt, mk.ensures[0], {'lo': [NINF], 'hi': [NINF]}, empty, None),
                         ['makes_interval'])
        self.assertEqual(judge_makes_interval(mk, ks, fmt, mk.ensures[0], {'lo': [PINF], 'hi': [one]}, empty, None), [])
        self.assertEqual(judge_makes_interval(mk, ks, fmt, mk.ensures[0], {'lo': [PINF], 'hi': [NINF]}, whole, None),
                         ['makes_interval'])
        # A ball made from an interval (makes_ball with a lower and an upper bound: the claim of
        # ball_from_interval_2).
        fb = ks['ball_from_interval_2'].ensures[0]
        self.assertEqual(fb, {'kind': 'makes_ball', 'center': 'cw', 'radius': 'rw', 'from': {'lower': 'lo', 'upper': 'hi'},
                              'midpoint_when': [{'half_in_format': 'lo'}, {'half_in_format': 'hi'}]})
        lohi = {'lo': [one], 'hi': [two]}
        self.assertEqual(judge_makes_ball(None, ks, fmt, fb, lohi, {'cw': [make(F(3, 2)), ZERO], 'rw': [make(F(1, 2))]},
                                          None), [])
        self.assertEqual(judge_makes_ball(None, ks, fmt, fb, lohi, {'cw': [make(F(3, 2)), ZERO], 'rw': [one]}, None),
                         ['makes_ball (midpoint)'])
        self.assertEqual(judge_makes_ball(None, ks, fmt, fb, lohi, {'cw': [one, one], 'rw': [make(F(1, 2))]}, None),
                         ['makes_ball (canonical)'])
        self.assertEqual(judge_makes_ball(None, ks, fmt, fb, lohi, {'cw': [one, ZERO], 'rw': [make(F(1, 2))]}, None),
                         ['makes_ball (containment)'])
        self.assertEqual(judge_makes_ball(None, ks, fmt, fb, {'lo': [NaN], 'hi': [two]}, {'cw': [ZERO, ZERO], 'rw': [PINF]},
                                          None), [])
        self.assertEqual(judge_makes_ball(None, ks, fmt, fb, {'lo': [two], 'hi': [one]}, {'cw': [NaN, NaN], 'rw': [NaN]},
                                          None), [])
        self.assertEqual(judge_makes_ball(None, ks, fmt, fb, {'lo': [NINF], 'hi': [NINF]}, {'cw': [ZERO, ZERO], 'rw': [PINF]},
                                          None), [])
        self.assertEqual(judge_makes_ball(None, ks, fmt, fb, {'lo': [PINF], 'hi': [PINF]}, {'cw': [NaN, NaN], 'rw': [NaN]},
                                          None), ['makes_ball (line expected)'])
        lb = ks['ball_lower_as_1']
        self.assertEqual(judge_set_bound(lb, ks, fmt, lb.ensures[0], {'c': [two], 'r': [one]}, {'l': [one]}, None), [])
        self.assertEqual(judge_set_bound(lb, ks, fmt, lb.ensures[0], {'c': [NaN], 'r': [NaN]}, {'l': [PINF]}, None), [])
        self.assertEqual(judge_set_bound(lb, ks, fmt, lb.ensures[0], {'c': [two], 'r': [one]}, {'l': [make(F(7, 8))]},
                                         None), ['set_bound (rounded)'])
        # Stage B1: the hull and the intersection, the midpoint and radius, a ball from an interval, an
        # interval from a ball, the split, the zero of a product of intervals, mul_ext_2_2.
        hull, inter = ks['interval_hull_1'], ks['interval_intersection_1']
        xy = {'xl': [one], 'xu': [two], 'yl': [make(F(3))], 'yu': [make(F(4))]}
        self.assertEqual(judge_interval_set(hull, ks, fmt, hull.ensures[0], xy, {'zl': [one], 'zu': [make(F(4))]}, None), [])
        self.assertEqual(judge_interval_set(hull, ks, fmt, hull.ensures[0], xy, {'zl': [one], 'zu': [two]}, None),
                         ['interval_set (bounds)'])
        self.assertEqual(judge_interval_set(inter, ks, fmt, inter.ensures[0], xy, {'zl': [PINF], 'zu': [NINF]}, None), [])
        self.assertEqual(judge_interval_set(inter, ks, fmt, inter.ensures[0], dict(xy, yl=[two]),
                                            {'zl': [PINF], 'zu': [NINF]}, None), ['interval_set (empty)'])
        self.assertEqual(judge_interval_set(inter, ks, fmt, inter.ensures[0], dict(xy, yl=[two]),
                                            {'zl': [two], 'zu': [two]}, None), [])
        empty_x = dict(xy, xl=[PINF], xu=[NINF])
        self.assertEqual(judge_interval_set(hull, ks, fmt, hull.ensures[0], empty_x,
                                            {'zl': [make(F(3))], 'zu': [make(F(4))]}, None), [])
        mr, tb = ks['interval_mid_rad_1'], ks['interval_to_ball_1']
        half = {'xl': [NINF], 'xu': [one]}
        self.assertEqual(judge_ball_of_interval(mr, ks, fmt, mr.ensures[0], half, {'m': [make(-fmt.top)], 'r': [PINF]},
                                                None), [])
        self.assertEqual(judge_ball_of_interval(tb, ks, fmt, tb.ensures[0], half, {'c': [ZERO], 'r': [PINF]}, None), [])
        self.assertEqual(judge_ball_of_interval(tb, ks, fmt, tb.ensures[0], half, {'c': [make(-fmt.top)], 'r': [PINF]},
                                                None), ['ball_of_interval (line expected)'])
        onetwo = {'xl': [one], 'xu': [two]}
        self.assertEqual(judge_ball_of_interval(mr, ks, fmt, mr.ensures[0], onetwo, {'m': [make(F(3, 2))],
                                                                                    'r': [make(F(1, 2))]}, None), [])
        self.assertEqual(judge_ball_of_interval(mr, ks, fmt, mr.ensures[0], onetwo, {'m': [make(F(3, 2))], 'r': [one]},
                                                None), ['ball_of_interval (smallest radius)'])
        bt = ks['ball_to_interval_1']
        self.assertEqual(judge_interval_of_ball(bt, ks, fmt, bt.ensures[0], {'c': [two], 'r': [one]},
                                                {'zl': [one], 'zu': [make(F(3))]}, None), [])
        self.assertEqual(judge_interval_of_ball(bt, ks, fmt, bt.ensures[0], {'c': [two], 'r': [one]},
                                                {'zl': [ZERO], 'zu': [make(F(3))]}, None), ['interval_of_ball (rounded)'])
        self.assertEqual(judge_interval_of_ball(bt, ks, fmt, bt.ensures[0], {'c': [ZERO], 'r': [PINF]},
                                                {'zl': [NINF], 'zu': [PINF]}, None), [])
        sp = ks['interval_split_1']
        self.assertEqual(judge_splits(sp, ks, fmt, sp.ensures[0], onetwo, {'al': [one], 'au': [make(F(3, 2))],
                                                                         'bl': [make(F(3, 2))], 'bu': [two]}, None), [])
        self.assertEqual(judge_splits(sp, ks, fmt, sp.ensures[0], onetwo, {'al': [one], 'au': [make(F(3, 2))],
                                                                         'bl': [make(F(7, 4))], 'bu': [two]}, None),
                         ['splits (cover)'])
        im2 = ks['interval_mul_2']
        zero2 = {'xl': [ZERO, ZERO], 'xu': [ZERO, ZERO], 'yl': [one, ZERO], 'yu': [PINF, ZERO]}
        self.assertEqual(judge_interval(im2, ks, fmt, im2.ensures[0], zero2, {'zl': [ZERO, ZERO], 'zu': [ZERO, ZERO]},
                                        None), [])
        self.assertIn('I6 (zero factor)', judge_interval(im2, ks, fmt, im2.ensures[0], zero2,
                                                         {'zl': [make(F(-1, 8)), ZERO], 'zu': [ZERO, ZERO]}, None))
        me = ks['mul_ext_2_2']
        ext = {'x': [two, ZERO], 'y': [NINF, ZERO]}
        self.assertEqual(judge_no_fix_up(me, ks, fmt, me.ensures[2], ext, {'l': [NINF, ZERO], 'h': [NINF, ZERO]}, None), [])
        self.assertEqual(judge_no_fix_up(me, ks, fmt, me.ensures[2], ext, {'l': [PINF, ZERO], 'h': [NINF, ZERO]}, None),
                         ['outward (non-finite operand)'])
        ext = {'x': [ZERO, ZERO], 'y': [NINF, ZERO]}
        self.assertEqual(judge_no_fix_up(me, ks, fmt, me.ensures[3], ext, {'l': [ZERO, ZERO], 'h': [ZERO, ZERO]}, None), [])
        ext = {'x': [two, ZERO], 'y': [two, ZERO]}
        self.assertEqual(judge_no_fix_up(me, ks, fmt, me.ensures[2], ext, {'l': [make(F(5)), ZERO], 'h': [PINF, ZERO]},
                                         None), ['outward (side)'])
        self.assertEqual(judge_no_fix_up(me, ks, fmt, me.ensures[3], ext, {'l': [NINF, ZERO], 'h': [PINF, ZERO]}, None), [])
        mk2 = ks['interval_make_2']
        self.assertEqual(judge_makes_interval(mk2, ks, fmt, mk2.ensures[0], {'lo': [NaN, NaN], 'hi': [one, ZERO]},
                                              {'zl': [NINF, ZERO], 'zu': [PINF, ZERO]}, None), [])
        self.assertEqual(judge_makes_interval(mk2, ks, fmt, mk2.ensures[0], {'lo': [two, ZERO], 'hi': [one, ZERO]},
                                              {'zl': [NINF, ZERO], 'zu': [PINF, ZERO]}, None), ['makes_interval'])
        self.assertEqual(judge_makes_interval(mk2, ks, fmt, mk2.ensures[0], {'lo': [PINF, ZERO], 'hi': [PINF, NZERO]},
                                              {'zl': [NINF, ZERO], 'zu': [PINF, ZERO]}, None), [])
        self.assertEqual(judge_makes_interval(mk2, ks, fmt, mk2.ensures[0], {'lo': [NINF, ZERO], 'hi': [NINF, ZERO]},
                                              {'zl': [PINF, ZERO], 'zu': [NINF, ZERO]}, None), ['makes_interval'])
        rep = ks['make_2'].ensures[0]
        self.assertEqual(judge_represents(ks['make_2'], ks, fmt, rep, {'a': [NINF]}, {'x': [NINF, ZERO]}, None), [])
        self.assertEqual(judge_represents(ks['make_2'], ks, fmt, rep, {'a': [NINF]}, {'x': [NINF, NaN]}, None),
                         ['represents (canonical)'])
        # Stage B2: the predicates and three-valued comparisons of an interval.
        less, sub, inner = ks['interval_less_1'], ks['interval_subset_1'], ks['interval_rel_interior_1']
        lt = less.ensures[0]
        apart = {'xl': [one], 'xu': [two], 'yl': [make(F(3))], 'yu': [make(F(4))]}
        self.assertEqual(judge_set_predicate(less, ks, fmt, lt, apart, {'yes': [True], 'no': [False]}, None), [])
        self.assertEqual(judge_set_predicate(less, ks, fmt, lt, apart, {'yes': [False], 'no': [False]}, None),
                         ['trit (not exact)'])
        self.assertEqual(judge_set_predicate(less, ks, fmt, lt, apart, {'yes': [True], 'no': [True]}, None),
                         ['trit (wrong)', 'trit (both)', 'trit (not exact)'])
        touch = dict(apart, yl=[two])          # [1, 2] and [2, 4]: 2 < 2 fails, 1 < 4 holds: unknown
        self.assertEqual(judge_set_predicate(less, ks, fmt, lt, touch, {'yes': [False], 'no': [False]}, None), [])
        self.assertEqual(judge_set_predicate(less, ks, fmt, lt, touch, {'yes': [True], 'no': [False]}, None),
                         ['trit (wrong)', 'trit (not exact)'])
        empty_y = dict(apart, yl=[PINF], yu=[NINF])
        self.assertEqual(judge_set_predicate(less, ks, fmt, lt, empty_y, {'yes': [False], 'no': [False]}, None), [])
        self.assertEqual(judge_set_predicate(sub, ks, fmt, sub.ensures[0], empty_y, {'m': [False]}, None), [])
        self.assertEqual(judge_set_predicate(sub, ks, fmt, sub.ensures[0], dict(apart, xl=[PINF], xu=[NINF]),
                                             {'m': [False]}, None), ['certain (not exact)'])
        # The interior with infinite bounds: [-inf, 1] is interior to [-inf, 2], and not to [0, 2].
        down = {'xl': [NINF], 'xu': [one], 'yl': [NINF], 'yu': [two]}
        self.assertEqual(judge_set_predicate(inner, ks, fmt, inner.ensures[0], down, {'m': [True]}, None), [])
        self.assertEqual(judge_set_predicate(inner, ks, fmt, inner.ensures[0], dict(down, yl=[ZERO]), {'m': [True]},
                                             None), ['certain (wrong)', 'certain (not exact)'])
        cont = ks['interval_contains_1']
        self.assertEqual(judge_set_predicate(cont, ks, fmt, cont.ensures[0], {'xl': [one], 'xu': [PINF], 't': [PINF]},
                                             {'m': [True]}, None), ['certain (wrong)', 'certain (not exact)'])
        # Of a ball: the certain membership of two limbs, the hull, the intersection and the split.
        cp = ks['ball_contains_point_2']
        empty_ball = {'c': [NaN, NaN], 'r': [NaN], 't': [one, ZERO]}
        self.assertEqual(judge_set_predicate(cp, ks, fmt, cp.ensures[0], empty_ball, {'yes': [False], 'no': [True]},
                                             None), [])
        self.assertEqual(judge_set_predicate(cp, ks, fmt, cp.ensures[0], empty_ball, {'yes': [False], 'no': [False]},
                                             None), ['trit (not exact)'])
        near = {'c': [one, ZERO], 'r': [one], 't': [two, ZERO]}          # |t - c| = r: a member
        self.assertEqual(judge_set_predicate(cp, ks, fmt, cp.ensures[0], near, {'yes': [False], 'no': [False]},
                                             None), [])                   # certain: no answer is allowed
        self.assertEqual(judge_set_predicate(cp, ks, fmt, cp.ensures[0], near, {'yes': [False], 'no': [True]},
                                             None), ['trit (wrong)'])
        bh, bi, bs = ks['ball_hull_1'], ks['ball_intersection_1'], ks['ball_split_1']
        xy = {'cx': [one], 'rx': [ZERO], 'cy': [make(F(3))], 'ry': [one]}
        self.assertEqual(judge_ball_set(bh, ks, fmt, bh.ensures[0], xy, {'cz': [two], 'rz': [two]}, None), [])
        self.assertEqual(judge_ball_set(bh, ks, fmt, bh.ensures[0], xy, {'cz': [two], 'rz': [one]}, None),
                         ['ball_set (containment)'])
        self.assertEqual(judge_ball_set(bh, ks, fmt, bh.ensures[0], dict(xy, cx=[NaN], rx=[NaN]),
                                        {'cz': [two], 'rz': [two]}, None), ['ball_set (the other operand)'])
        self.assertEqual(judge_ball_set(bi, ks, fmt, bi.ensures[0], xy, {'cz': [NaN], 'rz': [NaN]}, None), [])
        self.assertEqual(judge_ball_set(bi, ks, fmt, bi.ensures[0], dict(xy, cx=[two]), {'cz': [NaN], 'rz': [NaN]},
                                        None), ['ball_set (containment)'])
        self.assertEqual(judge_ball_set(bi, ks, fmt, bi.ensures[0], dict(xy, cx=[ZERO], rx=[PINF]),
                                        {'cz': [make(F(3))], 'rz': [one]}, None), [])
        # "As it is" is the limbs themselves: the sign of a zero counts (a NaN matches a NaN, the
        # interpreter and the line protocol having one). When both operands are special the
        # result is Y, and the clause that gives X holds only when X is not special: the hull of
        # two empty balls (the NaNs of the listing may differ in sign, which only the formal model
        # sees), the intersection of the whole lines of centers +0 and -0. Each with one limb and
        # with two; the result that returns X instead is refused.
        bh2, bi2 = ks['ball_hull_2'], ks['ball_intersection_2']
        for h, i, n in ((bh, bi, 1), (bh2, bi2, 2)):
            def ball(cx, rx, cy, ry):
                return {'cx': [cx] * n, 'rx': [rx], 'cy': [cy] * n, 'ry': [ry]}

            def out(c, r):
                return {'cz': [c] * n, 'rz': [r]}
            self.assertEqual(judge_ball_set(h, ks, fmt, h.ensures[0], ball(NaN, NaN, NaN, NaN), out(NaN, NaN), None), [])
            line_line = ball(ZERO, PINF, NZERO, PINF)
            self.assertEqual(judge_ball_set(i, ks, fmt, i.ensures[0], line_line, out(NZERO, PINF), None), [])
            self.assertEqual(judge_ball_set(i, ks, fmt, i.ensures[0], line_line, out(ZERO, PINF), None),
                             ['ball_set (the other operand)'])
            # One operand empty and the other the whole line: the hull is the whole line as it is,
            # the intersection the empty set as it is, whichever comes first.
            for args, want in (((NaN, NaN, NZERO, PINF), (NZERO, PINF)), ((NZERO, PINF, NaN, NaN), (NZERO, PINF))):
                self.assertEqual(judge_ball_set(h, ks, fmt, h.ensures[0], ball(*args), out(*want), None), [])
                self.assertEqual(judge_ball_set(h, ks, fmt, h.ensures[0], ball(*args), out(ZERO, PINF), None),
                                 ['ball_set (the other operand)'])
                self.assertEqual(judge_ball_set(i, ks, fmt, i.ensures[0], ball(*args), out(NaN, NaN), None), [])
            self.assertEqual(judge_ball_set(i, ks, fmt, i.ensures[0], ball(ZERO, PINF, NaN, NaN), out(ZERO, PINF),
                                            None), ['ball_set (empty)', 'ball_set (the other operand)'])
            # The whole line and a finite ball of center -0: that ball, its zero as it is.
            self.assertEqual(judge_ball_set(i, ks, fmt, i.ensures[0], ball(ZERO, PINF, NZERO, one), out(NZERO, one),
                                            None), [])
            self.assertEqual(judge_ball_set(i, ks, fmt, i.ensures[0], ball(ZERO, PINF, NZERO, one), out(ZERO, one),
                                            None), ['ball_set (the other operand)'])
        x = {'c': [two], 'r': [one]}
        self.assertEqual(judge_ball_splits(bs, ks, fmt, bs.ensures[0], x, {'ca': [make(F(3, 2))], 'ra': [make(F(1, 2))],
                                                                        'cb': [make(F(5, 2))], 'rb': [make(F(1, 2))]},
                                           None), [])
        self.assertEqual(judge_ball_splits(bs, ks, fmt, bs.ensures[0], x, {'ca': [make(F(3, 2))], 'ra': [make(F(1, 4))],
                                                                        'cb': [make(F(5, 2))], 'rb': [make(F(1, 2))]},
                                           None), ['ball_splits (cover)'])
        self.assertEqual(judge_ball_splits(bs, ks, fmt, bs.ensures[0], {'c': [ZERO], 'r': [PINF]},
                                           {'ca': [ZERO], 'ra': [PINF], 'cb': [NaN], 'rb': [NaN]}, None),
                         ['ball_splits (special)'])
        # The conversions of two limbs and the ball from an interval of one limb.
        bt2, fi1, mr2 = ks['ball_to_interval_2'], ks['ball_from_interval_1'], ks['interval_mid_rad_2']
        cr = {'c': [two, ZERO], 'r': [one]}
        self.assertEqual(judge_interval_of_ball(bt2, ks, fmt, bt2.ensures[0], cr,
                                                {'zl': [one, ZERO], 'zu': [make(F(3)), ZERO]}, None), [])
        self.assertEqual(judge_interval_of_ball(bt2, ks, fmt, bt2.ensures[0], cr,
                                                {'zl': [make(F(-2)), ZERO], 'zu': [make(F(3)), ZERO]}, None),
                         ['interval_of_ball (outward)'])
        self.assertEqual(judge_interval_of_ball(bt2, ks, fmt, bt2.ensures[0], {'c': [one, ZERO], 'r': [one]},
                                                {'zl': [make(F(-1, 16)), ZERO], 'zu': [two, ZERO]}, None),
                         ['interval_of_ball (exact lower)'])
        self.assertEqual(judge_makes_ball(fi1, ks, fmt, fi1.ensures[0], {'lo': [one], 'hi': [two]},
                                          {'cw': [make(F(3, 2))], 'rw': [make(F(1, 2))]}, None), [])
        self.assertEqual(judge_makes_ball(fi1, ks, fmt, fi1.ensures[0], {'lo': [one], 'hi': [two]},
                                          {'cw': [make(F(3, 2))], 'rw': [one]}, None), ['makes_ball (smallest radius)'])
        top = {'xl': [make(-fmt.top), ZERO], 'xu': [make(fmt.top), ZERO]}       # beyond 2^(emax-1): r may be +inf
        self.assertEqual(judge_ball_of_interval(mr2, ks, fmt, mr2.ensures[0], top, {'m': [ZERO, ZERO], 'r': [PINF]},
                                                None), [])
        self.assertEqual(judge_ball_of_interval(mr2, ks, fmt, mr2.ensures[0], {'xl': [one, ZERO], 'xu': [two, ZERO]},
                                                {'m': [make(F(3, 2)), ZERO], 'r': [PINF]}, None),
                         ['ball_of_interval (finite)'])
        # The midpoint of two limbs is canonical: (1, 1/2) has the value 3/2 but is not normalized;
        # the empty set gives two NaNs, which are canonical, and a half-line (Omega, 0).
        self.assertEqual(judge_ball_of_interval(mr2, ks, fmt, mr2.ensures[0], {'xl': [one, ZERO], 'xu': [two, ZERO]},
                                                {'m': [one, make(F(1, 2))], 'r': [make(F(1, 2))]}, None),
                         ['ball_of_interval (canonical center)'])
        self.assertEqual(judge_ball_of_interval(mr2, ks, fmt, mr2.ensures[0], {'xl': [one, ZERO], 'xu': [two, ZERO]},
                                                {'m': [make(F(3, 2)), ZERO], 'r': [make(F(1, 2))]}, None), [])
        self.assertEqual(judge_ball_of_interval(mr2, ks, fmt, mr2.ensures[0], {'xl': [PINF, ZERO], 'xu': [NINF, ZERO]},
                                                {'m': [NaN, NaN], 'r': [NaN]}, None), [])
        self.assertEqual(judge_ball_of_interval(mr2, ks, fmt, mr2.ensures[0], {'xl': [one, ZERO], 'xu': [PINF, ZERO]},
                                                {'m': [make(fmt.top), ZERO], 'r': [PINF]}, None), [])
        self.assertEqual(judge_ball_of_interval(mr2, ks, fmt, mr2.ensures[0], {'xl': [one, ZERO], 'xu': [PINF, ZERO]},
                                                {'m': [make(fmt.top), NaN], 'r': [PINF]}, None),
                         ['ball_of_interval (canonical center)'])
        # The finish of the product of two BallVectors (finite_or_nan with if_all): a finite radius
        # gives the flag true only when both masks are true.
        cf = ks['bv_conv_finish']
        ce = cf.ensures[0]
        self.assertEqual(ce.get('if_all'), ['okc', 'okg'])
        both = {'rz': [one], 'okc': [True], 'okg': [True]}
        self.assertEqual(judge_finite_or_nan(cf, ks, fmt, ce, both, {'r': [one], 'flag': [True]}, None), [])
        self.assertEqual(judge_finite_or_nan(cf, ks, fmt, ce, both, {'r': [NaN], 'flag': [False]}, None),
                         ['finite_or_nan (flag)'])
        for okc, okg in ((False, True), (True, False), (False, False)):
            masks = {'rz': [one], 'okc': [okc], 'okg': [okg]}
            self.assertEqual(judge_finite_or_nan(cf, ks, fmt, ce, masks, {'r': [NaN], 'flag': [False]}, None), [])
            self.assertEqual(judge_finite_or_nan(cf, ks, fmt, ce, masks, {'r': [one], 'flag': [True]}, None),
                             ['finite_or_nan (flag)'])
        self.assertEqual(judge_finite_or_nan(cf, ks, fmt, ce, dict(both, rz=[PINF]), {'r': [NaN], 'flag': [False]},
                                             None), [])
        self.assertEqual(fmt.ieee_round(F(15), 'nearest'), PINF)           # 15 is a tie between 14 and 16
        self.assertEqual(fmt.ieee_round(F(29, 2), 'down'), make(F(14)))
        self.assertEqual(fmt.ieee_round(F(-29, 2), 'down'), NINF)
        self.assertTrue(fmt.canonical([PINF, NZERO]) and fmt.canonical([NaN, NaN]))
        self.assertFalse(fmt.canonical([PINF, one]) or fmt.canonical([one, NaN]) or fmt.canonical([one, one]))


class JudgeOfStageS1(unittest.TestCase):
    """The judges of stage S1 on entries written here: a class of its own, which needs none of
    NonFinite's runs."""

    def test_the_judge_of_stage_s1(self):
        """The judges of stage S1 (architecture.md, "Claims of the interval kernels of stage S1"), on
        entries written here and chosen results that must pass and fail."""
        fmt = Fmt(3, -4, 1)                     # largest number 14, 2^emax = 16
        m = {F(v): make(F(v)) for v in (-14, -6, -4, -3, -2, -1, 0, 1, 2, 3, 4, 6, 10, 12, 14)}
        m.update({F(-5, 2): make(F(-5, 2)), F(5, 2): make(F(5, 2)), F(1, 2): make(F(1, 2))})
        X = {'x': {'lower': 'xl', 'upper': 'xu'}}
        XY = dict(X, y={'lower': 'yl', 'upper': 'yu'})

        def iv(lo, hi, names=('xl', 'xu')):
            return {names[0]: [m.get(lo, lo)], names[1]: [m.get(hi, hi)]}
        EMPTY = (PINF, NINF)
        # A function of a set: floor of [-5/2, 5/2] is [-3, 2]; abs of [-3, 2] is [0, 3]; the square
        # of [-2, 1] is [0, 4], not the [-2, 4] of the four products; min of [-1, 2] and [0, 1] is [-1, 1].
        for text, ins, lo, hi, wrong in (('floor(x)', iv(F(-5, 2), F(5, 2)), -3, 2, (-2, 2)),
                                         ('round_even(x)', iv(F(-5, 2), F(5, 2)), -2, 2, (-3, 3)),
                                         ('round_away(x)', iv(F(-5, 2), F(5, 2)), -3, 3, (-2, 2)),
                                         ('abs(x)', iv(F(-3), F(2)), 0, 3, (2, 3)),
                                         ('x*x', iv(F(-2), F(1)), 0, 4, (-2, 4)),
                                         ('min(x,y)', dict(iv(F(-1), F(2)), **iv(F(0), F(1), ('yl', 'yu'))), -1, 1,
                                          (-1, 2))):
            e = {'kind': 'encloses_interval', 'lower': 'zl', 'upper': 'zu', 'set': text,
                 'intervals': XY if ',y' in text else X, 'tight': {'kind': 'exact'}, 'bounded_when': []}
            self.assertEqual(judge_interval(None, None, fmt, e, ins, {'zl': [m[F(lo)]], 'zu': [m[F(hi)]]}, None), [],
                             text)
            bad = judge_interval(None, None, fmt, e, ins, {'zl': [m[F(wrong[0])]], 'zu': [m[F(wrong[1])]]}, None)
            self.assertIn('I4 (exact)', bad, text)
            self.assertEqual('I3' in bad, not (wrong[0] <= lo and hi <= wrong[1]), text)
        # Unbounded: floor of [-inf, 5/2] is [-inf, 2]; abs of [-inf, -1] is [1, +inf].
        e = {'kind': 'encloses_interval', 'lower': 'zl', 'upper': 'zu', 'set': 'abs(x)', 'intervals': X,
             'tight': {'kind': 'exact'}, 'bounded_when': []}
        self.assertEqual(judge_interval(None, None, fmt, e, iv(NINF, F(-1)), {'zl': [m[F(1)]], 'zu': [PINF]}, None), [])
        # The square rounded under product_large, of the four products of the bounds of x: [-3, 2]
        # gives [0, 9], rounded [0, 10] (three bits); 12 is a step away, allowed only where a
        # product is small.
        e = dict(e, set='x*x', tight={'kind': 'rounded', 'when': 'product_large', 'steps': 1})
        self.assertEqual(judge_interval(None, None, fmt, e, iv(F(-3), F(2)), {'zl': [m[F(0)]], 'zu': [m[F(10)]]},
                                        None), [])
        self.assertEqual(judge_interval(None, None, fmt, e, iv(F(-3), F(2)), {'zl': [m[F(0)]], 'zu': [m[F(12)]]},
                                        None), ['I4 (rounded)'])
        # The relations of certain.
        for rel, a, b, want in (('less', (-1, 2), (0, 3), True), ('less', (-1, 3), (0, 2), False),
                                ('strict_less', (-1, 2), (0, 3), True), ('strict_less', (-1, 3), (-1, 4), False),
                                ('strict_less', (NINF, 2), (NINF, 3), True), ('strict_less', (1, PINF), (2, PINF), True),
                                ('precedes', (-1, 2), (2, 3), True), ('strict_precedes', (-1, 2), (2, 3), False),
                                ('strict_precedes', (-1, 1), (2, 3), True), ('precedes', EMPTY, (2, 3), True),
                                ('less', EMPTY, (2, 3), False), ('less', EMPTY, EMPTY, True),
                                ('precedes', (1, PINF), (2, 3), False), ('singleton', (2, 2), None, True),
                                ('singleton', (2, 3), None, False), ('singleton', EMPTY, None, False),
                                ('common', (2, 3), None, True), ('common', (2, PINF), None, False),
                                ('common', EMPTY, None, False)):
            ins = iv(*(F(v) if type(v) is int else v for v in a))
            e = {'kind': 'certain', 'of': 'c', 'rel': rel, 'args': ['x'], 'intervals': X, 'exact': True}
            if b is not None:
                ins.update(iv(*(F(v) if type(v) is int else v for v in b), names=('yl', 'yu')))
                e.update(args=['x', 'y'], intervals=XY)
            self.assertEqual(set_relation(fmt, e, ins), want, (rel, a, b))
            self.assertEqual(judge_set_predicate(None, None, fmt, e, ins, {'c': [want]}, None), [], (rel, a, b))
            self.assertTrue(judge_set_predicate(None, None, fmt, e, ins, {'c': [not want]}, None), (rel, a, b))
        # interval_number: the width of [-1, 12] is 13, rounded up 14; the magnitude of [-3, 2] is 3,
        # the mignitude 0; of [-inf, -2] +inf and 2; NaN for the empty set.
        for function, a, tight, right, wrong in (('width', (-1, 12), 'rounded', F(14), F(12)),
                                                 ('width', (-1, 12), 'exact', None, F(14)),
                                                 ('magnitude', (-3, 2), 'exact', F(3), F(2)),
                                                 ('mignitude', (-3, 2), 'exact', F(0), F(2)),
                                                 ('mignitude', (NINF, -2), 'rounded', F(2), F(3)),
                                                 ('magnitude', (NINF, -2), 'rounded', PINF, F(14)),
                                                 ('width', EMPTY, 'exact', NaN, F(0))):
            e = {'kind': 'interval_number', 'of': 'w', 'function': function, 'intervals': X,
                 'tight': {'kind': tight}}
            ins = iv(*(F(v) if type(v) is int else v for v in a))
            show_ = (lambda v: v if v in (PINF, NINF) or v is NaN else m[v])
            if right is not None:
                self.assertEqual(judge_interval_number(None, None, fmt, e, ins, {'w': [show_(right)]}, None), [],
                                 (function, a))
            self.assertTrue(judge_interval_number(None, None, fmt, e, ins, {'w': [show_(wrong)]}, None), (function, a))
        # Outward, finite=-1: the width of [-1, 6] is 7, claimed within rel u = 1/8 and abs 1 below
        # 2^(4 - 1) = 8: at most RU(7 + 7/8 + 1) = 10 (three bits); beyond 8, any bound above.
        e = {'kind': 'interval_number', 'of': 'w', 'function': 'width', 'intervals': X,
             'tight': {'kind': 'outward', 'rel': 'u', 'abs': '1', 'finite': -1}}
        for got, want in ((m[F(10)], []), (m[F(12)], ['interval_number (outward distance)']),
                          (m[F(6)], ['interval_number (outward)']), (PINF, ['interval_number (outward distance)'])):
            self.assertEqual(judge_interval_number(None, None, fmt, e, iv(F(-1), F(6)), {'w': [got]}, None), want)
        self.assertEqual(judge_interval_number(None, None, fmt, e, iv(F(-1), F(12)), {'w': [PINF]}, None), [])
        # interval_cancel: [-1, 6] - [0, 2] is [-1, 4]; with a wider subtrahend, the whole line;
        # [-1, 14] - [-14, -2] is [13, 16], rounded [12, +inf] (16 overflows); an empty minuend and a
        # bounded subtrahend, the empty set; an empty subtrahend or an unbounded operand, the whole line.
        e = {'kind': 'interval_cancel', 'lower': 'zl', 'upper': 'zu', 'intervals': XY, 'tight': {'kind': 'rounded'}}
        for a, b, right, wrong in (((-1, 6), (0, 2), (F(-1), F(4)), (F(-1), F(6))),
                                   ((-1, 2), (0, 6), (NINF, PINF), (F(-1), F(-4))),
                                   ((-1, 14), (-14, -2), (F(12), PINF), (F(14), PINF)),
                                   (EMPTY, (0, 2), EMPTY, (NINF, PINF)),
                                   ((-1, 2), EMPTY, (NINF, PINF), EMPTY),
                                   (EMPTY, (0, PINF), (NINF, PINF), EMPTY),
                                   ((-1, PINF), (0, 2), (NINF, PINF), (F(-1), PINF))):
            ins = iv(*(F(v) if type(v) is int else v for v in a))
            ins.update(iv(*(F(v) if type(v) is int else v for v in b), names=('yl', 'yu')))

            def z(pair):
                return {'zl': [m.get(pair[0], pair[0])], 'zu': [m.get(pair[1], pair[1])]}
            self.assertEqual(judge_interval_cancel(None, None, fmt, e, ins, z(right), None), [], (a, b))
            self.assertTrue(judge_interval_cancel(None, None, fmt, e, ins, z(wrong), None), (a, b))


if __name__ == '__main__':
    unittest.main()


class JudgeOfStageS3(unittest.TestCase):
    """The judge of the quotient and the square root of intervals (stage S3) on chosen operands and
    results that must pass and fail: a class of its own, which needs none of NonFinite's runs."""

    def test_the_judge_of_stage_s3(self):
        fmt = Fmt(2, -4, 3)                     # the quick tier's format: T = 1, largest number 24
        ks = common.kernels()
        div, root = ks['interval_div_1'].ensures[0], ks['interval_sqrt_1'].ensures[0]

        def v(x):
            return x if x in (PINF, NINF) else make(F(x))

        def judge(e, x, y, z):
            ins = {'xl': [v(x[0])], 'xu': [v(x[1])]}
            if y is not None:
                ins.update(yl=[v(y[0])], yu=[v(y[1])])
            return judge_interval(None, None, fmt, e, ins, {'zl': [v(z[0])], 'zu': [v(z[1])]}, None)
        EMPTY = (PINF, NINF)
        for x, y, good, bad, why in (
                # [1, 3] / [2, 4] is [1/4, 3/2], numbers of the format, dividend at least T: exactly.
                ((1, 3), (2, 4), (F(1, 4), F(3, 2)), (F(1, 4), 2), 'I4 (rounded)'),
                ((1, 3), (2, 4), (F(1, 4), F(3, 2)), (F(1, 2), F(3, 2)), 'I3'),
                # A divisor [0, d]: a half-line by the sign of the dividend; across 0: the whole line.
                ((1, 2), (0, 4), (F(1, 4), PINF), (F(1, 4), 24), 'I3'),
                ((-2, -1), (0, 4), (NINF, F(-1, 4)), (NINF, F(-1, 2)), 'I3'),
                ((1, 2), (-4, 0), (NINF, F(-1, 4)), (NINF, F(-1, 2)), 'I3'),
                ((-1, 2), (0, 1), (NINF, PINF), (-24, PINF), 'I3'),
                ((0, 0), (-1, 1), (0, 0), (NINF, PINF), 'I4 (rounded)'),
                # By [0, 0]: no member of the domain, the empty set.
                ((1, 2), (0, 0), EMPTY, (0, 0), 'I2'),
                # Below T: [1/2, 1/2] / [1, 1] may be a step wider, not two.
                ((F(1, 2), F(1, 2)), (1, 1), (F(3, 8), F(1, 2)), (F(1, 4), F(1, 2)), 'I4 (steps)'),
                # Bounded operands, range within the largest number: bounded.
                ((1, 2), (1, 2), (F(1, 2), 2), (F(1, 2), PINF), 'I5')):
            self.assertEqual(judge(div, x, y, good), [], (x, y, good))
            self.assertIn(why, judge(div, x, y, bad), (x, y, bad))
        # [1, 24] / [1/16, 1] reaches 384: unbounded, and bounded would not contain it.
        self.assertEqual(judge(div, (1, 24), (F(1, 16), 1), (1, PINF)), [])
        self.assertIn('I3', judge(div, (1, 24), (F(1, 16), 1), (1, 24)))
        for x, good, bad, why in (
                # sqrt([2, 4]) is [1.414..., 2]: rounded [1, 2], compared by squares.
                ((2, 4), (1, 2), (F(3, 2), 2), 'I3'),
                ((2, 4), (1, 2), (F(3, 4), 2), 'I4 (rounded)'),
                ((-1, 4), (0, 2), (F(-1, 4), 2), 'I4 (rounded)'),
                ((-2, -1), EMPTY, (0, 0), 'I2'),
                ((0, PINF), (0, PINF), (0, 24), 'I3'),
                ((4, 4), (2, 2), (2, PINF), 'I5')):
            self.assertEqual(judge(root, x, None, good), [], (x, good))
            self.assertIn(why, judge(root, x, None, bad), (x, bad))
