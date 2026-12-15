"""The four-limb round-up interval in the generator (docs/developer/design/upward-k.md, step G3 of
"Work breakdown"): its 27 kernel descriptions (21, and the six exact operations of stage S1),
written by gen/kairn_gen/upward_k.py from the generic networks at k = 4, their rules, claims
(gen/claims_upward4.json, stage 1) and Rocq files, and every kernel run through the interpreter and
judged by the oracle in exact arithmetic. The kernels of
upward_k.IEEE_THEOREMS, all 27, have their IEEE-model statement proved (stage 1 of the design page;
upward_mul_4 and upward_sqr_4 from precision 4; proofs/gen/Upward4Audit.v checks the theorems). The kernels
require the rounding mode upward set by kairn::upward::Scope and the options of docs/concepts/upward.md;
this file runs the generator and its interpreter, which need neither.

What is checked here:

- Descriptions: the family, its statuses, no `assumes:` line and no operation whose statement would
  need one (same, lt0: the lexicographic maximum is written with IEEE comparisons), the listings
  fresh (what upward_k.listings() writes), the Rocq files and the claims the oracle reads.
- Networks: each listing, run by the interpreter, gives the outputs of the module's own networks
  (upward_k.evaluate) in every machine form; the sums and products are, lane by lane, those of the
  design's probe (experiments/upward-k/py: upk.add_k with m = 3, mulfix.mul_kv with the repaired
  network, each followed by upk.safe with two passes) on operands in range (the probe has no
  overflow and no signed zero: the limbs are compared as exact values).
- The invariant: the last pair of every renormalization and of the fallback is an upper pair, which
  the guard's test (k - 2 pairs) relies on; the product's lexicographic maximum takes candidates
  that have passed the guard and the clamp.
- Oracle (`kairn-oracle check --claims gen/claims_upward4.json`): every case on formats of
  precision 1 (the signs of the zero later limbs reduced where said), samples drawn from every
  canonical state (the empty set in each of its forms, unbounded bounds, heads +-Omega, near
  overflow, later limbs of every magnitude) on the formats of precision 3 to 8 and binary64, and the
  special operands two by two, in every machine form of the operations a kernel computes.
- The width bound, measured and printed, not claimed (stage 2 claims it): the distance of each bound of
  the sums' and products' results beyond the exact range, relative to the result's bound and to the
  operands' magnitudes, the families of deep cancellation among the operands on purpose.

The quick suite runs the smaller sizes; --full (and $KAIRN_GEN_UPWARD4_SAMPLES) the larger runs, which
are runs of the Linux machine.
"""
import itertools
import json
import math
import os
import random
import re
import subprocess
import sys
import tempfile
import unittest
import zlib
from bisect import bisect_left, bisect_right
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction

import common
import test_upward as U1
import test_upward2 as U2
from kairn_gen import build, claims, interp, ir, rules, upward, upward2, upward4, upward_k

K = 4
NAMES = sorted(f'upward_{n}_4' for n in (
    'add', 'sub', 'neg', 'mul', 'mul_special', 'add_num', 'mul_num', 'sqr', 'make', 'from_interval',
    'from_upward1', 'to_upward1', 'from_upward2', 'to_upward2', 'width', 'radius', 'bounds', 'empty',
    'positive', 'negative', 'zero',
    # Stage S1: the exact operations of stage S1 on four limbs (upward-multi.md, "The exact
    # operations of stage S1"), selections and lexicographic comparisons of the bounds.
    'abs', 'min', 'max', 'rel_less', 'rel_strict_less', 'common'))
CLAIMS = os.path.join(common.GEN, 'claims_upward4.json')
PROBE = os.path.join(common.ROOT, 'experiments', 'upward-k', 'py')
INF, NUM, NAN = interp.INF, interp.NUM, interp.NAN
NaN = interp.NaN
PZERO, MZERO = (NUM, False, 0, 0), (NUM, True, 0, 0)
num = U2.num
exact = U1.exact
SUMS = ('upward_add_4', 'upward_sub_4', 'upward_add_num_4')
PRODUCTS = ('upward_mul_4', 'upward_mul_num_4', 'upward_sqr_4')
# The kernels claimed from a minimum precision, upward_k.MIN_PRODUCT (decision 22): the products of
# two later limbs make them fail at precision 1 (BelowMinimum).
BELOW = ('upward_mul_4', 'upward_sqr_4')


def family():
    return common.kernels().upward4


def is_zero(v):
    return v[0] == NUM and v[2] == 0


def value(limbs):
    """The value of a bound of a nonempty state: an exact Fraction, or math.inf for +inf."""
    if limbs[0][0] == INF:
        return math.inf
    return sum((exact(v) for v in limbs), Fraction(0))


def upper_expansion(g, limbs):
    """Every limb finite and every adjacent pair an upper pair (z_i = RU(z_i + z_(i+1)) in the format
    g, with no overflow in sight)."""
    if any(v[0] != NUM for v in limbs):
        return False
    return all(interp.eq(interp.add_ru(g, a, b), a) for a, b in zip(limbs, limbs[1:]))


# ---------------------------------------------------------------------------------------------
# The descriptions

class Descriptions(unittest.TestCase):
    def test_the_family(self):
        ks = common.kernels()
        self.assertEqual(sorted(family()), NAMES)
        self.assertEqual(sorted(upward_k.KERNELS), NAMES)
        for name, k in family().items():
            self.assertTrue(k.upward4 and k.multi, name)
            # proved exactly the kernels of upward_k.IEEE_THEOREMS, each with its theorem
            theorem = upward_k.IEEE_THEOREMS.get(name)
            status = 'proved' if theorem else 'unverified'
            self.assertEqual((k.status, k.ieee_status), (status, status), name)
            self.assertEqual(k.ieee_theorem, tuple(theorem.split()) if theorem else None, name)
            self.assertEqual(k.assumes, (), name)
            # the products of two intervals from upward_k.MIN_PRODUCT on (decision 22: BelowMinimum)
            self.assertEqual(k.min_precision, upward_k.MIN_PRODUCT if name in BELOW else 1, name)
            # The lexicographic maximum is written with IEEE comparisons: no operation whose
            # statement would need an assumption of its own (upward-multi.md, decisions 10 and 11).
            ops = {p.op for p in ir.prims(k, ks.upward4)}
            self.assertFalse(ops & {'same', 'lt0'}, name)
        # no four-limb kernel among the others, nor among the one- and two-limb families
        for other in (ks, ks.upward, ks.upward2):
            self.assertFalse(set(other) & set(NAMES))

    def test_the_listings_are_fresh(self):
        written = upward_k.listings()
        self.assertEqual(sorted(os.path.basename(p)[:-len('.kernel')] for p in written), NAMES)
        for path, text in written.items():
            with open(os.path.join(common.ROOT, path), encoding='utf-8') as f:
                self.assertEqual(f.read(), text, path)
            head = ' '.join(ln[2:] for ln in text[:text.index('\nkernel:')].split('\n'))
            name = os.path.basename(path)[:-len('.kernel')]
            self.assertIn('Proved in the IEEE model' if name in upward_k.IEEE_THEOREMS else 'UNVERIFIED', head, path)
            self.assertIn(upward.MARK, head, path)
            self.assertIn('Generated by gen/kairn_gen/upward_k.py', head, path)

    def test_the_rules_accept_the_family(self):
        self.assertEqual([str(e) for e in rules.check_all(common.kernels())], [])

    def test_the_rules_apply_to_the_family(self):
        # A changed listing is refused: an operation rounded to nearest; a claim of the sum without its
        # I5' (bounded_only_when), or with an I5' of another set. (Which tightness a claim states is
        # the oracle's to judge, not the rules'.)
        ks = common.kernels()
        cases = (('upward_neg_4', 'zu0 = copy(xn0)', 'zu0 = add(xn0, xn1)'),
                 ('upward_add_4', ' bounded_only_when=abs_le(x+y,omega)', ''),
                 ('upward_add_4', 'bounded_only_when=abs_le(x+y,omega)', 'bounded_only_when=abs_le(x*y,omega)'))
        for name, old, new in cases:
            text = upward_k.listing(name)
            self.assertIn(old, text)
            try:
                k = ir.parse_kernel(text.replace(old, new, 1), name + '.kernel')
            except ir.DescriptionError:
                continue
            every = ir.ordered(dict(ks), ks.folds, ks.upward, ks.upward2, dict(ks.upward4, **{name: k}))
            self.assertNotEqual(rules.check_all(every), [], (name, new))


class ClaimsAndRocq(unittest.TestCase):
    def test_the_document(self):
        ks = common.kernels()
        doc = json.loads(claims.claims_upward4(ks))
        self.assertEqual([k['name'] for k in doc['kernels']], list(ks.upward4))
        with open(CLAIMS, encoding='utf-8') as f:
            self.assertEqual(json.load(f), doc)
        for k in doc['kernels']:
            status = 'proved' if k['name'] in upward_k.IEEE_THEOREMS else 'unverified'
            self.assertEqual((k['status'], k['ieee_status']), (status, status), k['name'])
            self.assertEqual('ieee_theorem' in k, k['name'] in upward_k.IEEE_THEOREMS, k['name'])
        add = next(k for k in doc['kernels'] if k['name'] == 'upward_add_4')
        self.assertEqual(add['requires'], ['upward(xu0, xu1, xu2, xu3, xn0, xn1, xn2, xn3)',
                                           'upward(yu0, yu1, yu2, yu3, yn0, yn1, yn2, yn3)'])
        self.assertEqual(add['ensures'][0]['tight'], {'kind': 'none'})
        self.assertNotIn('upward_add_4', claims.claims(ks))
        self.assertNotIn('upward_add_4', claims.claims_upward2(ks))

    def test_the_oracle_reads_every_claim(self):
        sys.path.insert(0, os.path.join(common.ROOT, 'oracle'))
        from kairn_oracle.claims import load_claims
        c = load_claims(CLAIMS)
        self.assertEqual(c.broken, {})
        self.assertEqual(sorted(c.kernels), NAMES)

    def test_the_rocq_files(self):
        ks = common.kernels()
        files = build.outputs(ks)
        for path in ('proofs/gen/Upward4Model.v', 'proofs/gen/Upward4Statements.v', 'proofs/gen/Upward4Audit.v',
                     'gen/claims_upward4.json'):
            self.assertIn(path, files)
        # the audit checks exactly the theorems of upward_k.IEEE_THEOREMS
        audit = upward4.audit(ks)
        for name in NAMES:
            line = f'Definition {name}_audit : {name}_spec := {name}_correct.'
            self.assertEqual(line in audit, name in upward_k.IEEE_THEOREMS, name)
            # and the theorem at binary64 and at binary32, the formats of double and float (the
            # product's and the square's premise 4 <= prec discharged by computation)
            m = family()[name].min_precision or 1
            for fmt, prec, emax in upward2.FORMATS:
                head = f'Definition {name}_{fmt} := '
                self.assertEqual(head in audit, name in upward_k.IEEE_THEOREMS, (name, fmt))
                if head in audit:
                    inst = audit[audit.index(head):].split('.\n')[0]
                    self.assertIn(f'{name}_correct {prec}%Z {emax}%Z eq_refl eq_refl', inst, (name, fmt))
                    self.assertEqual(f'(proj1 (Z.leb_le {m} {prec}) eq_refl)' in inst, m > 1, (name, fmt))
                    self.assertIn(f'Print Assumptions {name}_{fmt}.', audit, (name, fmt))
        self.assertEqual({family()[n].min_precision for n in ('upward_mul_4', 'upward_sqr_4')}, {4})
        st = files['proofs/gen/Upward4Statements.v']
        for name in NAMES:
            self.assertIn(f'Definition {name}_spec : Prop :=', st)
        # no statement assumes more of an operation than every statement does
        for p in ir.UPWARD2_ASSUMES:
            self.assertNotIn(f'{p}_ :', st)

    def test_no_existing_file_changes(self):
        # Every file the generator writes is fresh, and without the four-limb kernels every other file
        # is what it is with them.
        ks = common.kernels()
        files = build.outputs(ks)
        self.assertEqual(build.compare(common.ROOT, files), [])
        bare = ir.ordered(dict(ks), ks.folds, ks.upward, ks.upward2, {})
        other = build.outputs(bare)
        for path, text in other.items():
            if 'upward4' not in path.lower() and not path.endswith('_4.kernel'):
                self.assertEqual(files[path], text, path)


# ---------------------------------------------------------------------------------------------
# The operands: canonical states of any format, drawn at random; every state of a small format

def unbounded(f):
    return U2.unbounded(f)


def omega(f):
    return exact(interp.largest(f, False))


def ilog2(x):
    """floor(log2 x) of a Fraction x > 0."""
    e = x.numerator.bit_length() - x.denominator.bit_length()
    return e if Fraction(2) ** e <= x else e - 1


def a_zero(rnd):
    return MZERO if rnd.random() < 0.5 else PZERO


class Gen:
    """Random canonical operands of any format (binary64 included): states of 1, 2 or 4 limbs, the
    default intervals of two limbs, numbers. Bounds of every kind: +inf followed by zeros, heads
    +-Omega, near overflow, near 1, subnormal, zero (either sign), later limbs from zero to the
    farthest an upper pair allows."""

    def __init__(self, f):
        self.f, self.g = f, unbounded(f)
        self.om = omega(f)
        self.eta = Fraction(2) ** f.qmin

    def finite(self, rnd, near_top=0.1):
        f = self.f
        r = rnd.random()
        neg = rnd.random() < 0.5
        if r < 0.04:
            return interp.largest(f, neg)
        if r < 0.04 + near_top:
            e = f.qmax - rnd.randrange(min(3, f.qmax - f.qmin + 1))
        elif r < 0.25:
            e = max(f.qmin, min(f.qmax, -f.p + 1 + rnd.randrange(-3, 4)))
        elif r < 0.29:
            return a_zero(rnd)
        elif r < 0.33:
            e = f.qmin
            return interp.canon(neg, rnd.randrange(1, 1 << f.p), e)
        else:
            e = rnd.randint(f.qmin, f.qmax)
        m = (1 << (f.p - 1)) | rnd.getrandbits(f.p - 1) if f.p > 1 else 1
        return interp.canon(neg, m, e)

    def later(self, h, rnd, far=0.25, zero=0.12):
        """A limb after the limb h of an upper expansion: at most zero, and h + l above pred(h) (in
        the format with no largest number); zero after a zero and after +-Omega. The farthest with
        probability far, zero with probability zero."""
        if is_zero(h) or abs(exact(h)) == self.om or rnd.random() < zero:
            return a_zero(rnd)
        gap = exact(h) - exact(interp.pred(self.g, h))
        q = self.f.qmin
        if rnd.random() < far:
            # the farthest: the largest number below the gap
            n = int(gap / self.eta) * 2 - 1
            return interp.rnd_up(self.f, True, n, q - 1)
        top = ilog2(gap)
        while True:
            t = rnd.randint(q - 1, top)
            m = rnd.getrandbits(self.f.p + 4) | (1 << (self.f.p + 3))
            e = t - self.f.p - 3
            if Fraction(m) * Fraction(2) ** e < gap:
                return interp.rnd_up(self.f, True, m, e)

    def bound(self, rnd, k=K):
        r = rnd.random()
        if r < 0.03:
            return [(INF, False)] + [a_zero(rnd) for _ in range(k - 1)]
        out = [self.finite(rnd)]
        for _ in range(k - 1):
            out.append(self.later(out[-1], rnd))
        return out

    def state(self, rnd, k=K):
        """(U, N), the bounds of a canonical state of k limbs, bound-major."""
        r = rnd.random()
        if r < 0.03:
            return [NaN] + [rnd.choice((NaN, PZERO, MZERO)) for _ in range(k - 1)], \
                [NaN] + [rnd.choice((NaN, PZERO, MZERO)) for _ in range(k - 1)]
        if r < 0.06:
            # a point: a number and its negation
            h = self.finite(rnd)
            return [h] + [PZERO] * (k - 1), [interp.neg(h)] + [a_zero(rnd) for _ in range(k - 1)]
        while True:
            U, N = self.bound(rnd, k), self.bound(rnd, k)
            if -value(N) <= value(U):
                return U, N

    def pair(self, rnd):
        """A canonical value of two limbs of the default type, x0 = RN(x0 + x1), or an infinity."""
        if rnd.random() < 0.04:
            return [(INF, rnd.random() < 0.5), a_zero(rnd)]
        a = self.finite(rnd)
        if is_zero(a) or rnd.random() < 0.15:
            return [a, a_zero(rnd)]
        half = (exact(interp.succ(self.g, interp.absolute(a))) - abs(exact(a))) / 2
        for _ in range(20):
            t = rnd.randint(self.f.qmin - 1, max(self.f.qmin - 1, ilog2(half)))
            m = rnd.getrandbits(self.f.p + 2) | (1 << (self.f.p + 1))
            e = t - self.f.p - 1
            if Fraction(m) * Fraction(2) ** e <= half:
                b = interp.rnd_up(self.f, rnd.random() < 0.5, m, e)
                if interp.eq(interp.add(self.g, a, b), a):
                    return [a, b]
        return [a, PZERO]

    def default_interval(self, rnd):
        if rnd.random() < 0.02:
            return [(INF, False), PZERO], [(INF, True), PZERO]
        while True:
            a, b = self.pair(rnd), self.pair(rnd)
            va, vb = U2.States.pair_value(tuple(a)), U2.States.pair_value(tuple(b))
            if va <= vb and va != math.inf and vb != -math.inf:
                return a, b

    def number(self, rnd):
        r = rnd.random()
        if r < 0.03:
            return NaN
        if r < 0.08:
            return (INF, rnd.random() < 0.5)
        return self.finite(rnd)


EMPTY_TAILS = (NaN, PZERO, MZERO)


class Every:
    """Every canonical state of four limbs of a small format: the bounds (upper expansions, and +inf
    followed by zeros), with the zero later limbs of both signs, or (signs=False) of the sign +0
    only; the empty set in each of its forms (both heads NaN, every later limb a NaN or a zero of
    either sign), or (signs=False) in four of them."""

    def __init__(self, f, signs=True):
        self.f, self.g, self.signs = f, unbounded(f), signs
        values = U1.values(f)
        self.fin = fin = sorted((v for v in values if v[0] == NUM), key=exact)
        ex = [exact(v) for v in fin]
        om = omega(f)
        self.lows = {}
        for h in fin:
            H = exact(h)
            if abs(H) == om:
                lo, hi = bisect_left(ex, 0), bisect_right(ex, 0)
            else:
                lo, hi = bisect_right(ex, exact(interp.pred(self.g, h)) - H), bisect_right(ex, 0)
            self.lows[h] = (lo, hi)
        zeros = (PZERO, MZERO) if signs else (PZERO,)
        self.bounds = [[h] + list(t) for h in fin for t in self.tails(h, K - 1)]
        self.bounds += [[(INF, False)] + list(t) for t in itertools.product(zeros, repeat=K - 1)]
        self.bvals = [value(b) for b in self.bounds]
        self.sorted_bvals = sorted(self.bvals)
        if signs:
            self.empties = [([NaN] + list(t[:K - 1]), [NaN] + list(t[K - 1:]))
                            for t in itertools.product(EMPTY_TAILS, repeat=2 * K - 2)]
        else:
            self.empties = [([NaN] * K, [NaN] * K), ([NaN] + [PZERO] * (K - 1), [NaN] + [PZERO] * (K - 1)),
                            ([NaN] + [MZERO] * (K - 1), [NaN] + [MZERO] * (K - 1)),
                            ([NaN, PZERO, NaN, MZERO], [NaN, MZERO, PZERO, NaN])]

    def tails(self, h, n):
        if n == 0:
            yield ()
            return
        lo, hi = self.lows[h]
        for i in range(lo, hi):
            v = self.fin[i]
            if not self.signs and v == MZERO:
                continue
            for rest in self.tails(v, n - 1):
                yield (v,) + rest

    def slices(self):
        return len(self.bounds) + 1

    def count(self):
        n = len(self.bounds)
        return len(self.empties) + sum(n - bisect_left(self.sorted_bvals, -uv) for uv in self.bvals)

    def states(self, lo=0, hi=None):
        """The states of slices lo to hi: slice 0 the empty set, slice i those of upper bound i - 1;
        each the eight limbs bound-major."""
        for i in range(lo, self.slices() if hi is None else hi):
            if i == 0:
                for U, N in self.empties:
                    yield tuple(U) + tuple(N)
                continue
            U, uv = self.bounds[i - 1], self.bvals[i - 1]
            for N, nv in zip(self.bounds, self.bvals):
                if -nv <= uv:
                    yield tuple(U) + tuple(N)


_every = {}


def every_of(fmt, signs):
    if (fmt, signs) not in _every:
        _every[(fmt, signs)] = Every(interp.parse_format(fmt), signs)
    return _every[(fmt, signs)]


def groups(k, fmt, signs):
    """The inputs of k as groups of every case (U2.Group): a state of four limbs as its eight inputs
    (the names of the requirement), of two limbs and of one, a default interval, any other input
    every value of the format."""
    out, taken = [], set()
    S2 = U2.states_of(fmt)
    for r in k.requires:
        if r[0] == ir.UPWARD and len(r) == 2 * K + 1:
            E = every_of(fmt, signs)
            out.append(U2.Group(r[1:], E.slices(), E.count(), E.states))
        elif r[0] == ir.UPWARD and len(r) == 5:
            out.append(U2.Group(r[1:], S2.state_slices(), S2.state_count(), S2.states))
        elif r[0] == ir.UPWARD:
            out.append(U2.listed(r[1:], S2.one_limb_states()))
        elif r[0] == 'interval':
            gs = {g.name: g for g in k.inputs}
            names = tuple(gs[r[1]].limbs) + tuple(gs[r[2]].limbs)
            out.append(U2.listed(names, (a + b for a, b in S2.default_intervals())))
        taken |= set(out[-1].names)
    for v in k.input_limbs:
        if v not in taken:
            out.append(U2.listed((v,), ((x,) for x in S2.values)))
    return out


def case_count(name, fmt, signs):
    return math.prod(g.count for g in groups(family()[name], fmt, signs))


def random_case(k, G, rnd):
    """One random case of k: {input: value}."""
    given = {}
    for r in k.requires:
        if r[0] == ir.UPWARD:
            n = (len(r) - 1) // 2
            U, N = G.state(rnd, n)
            given.update(zip(r[1:], U + N))
        elif r[0] == 'interval':
            gs = {g.name: g for g in k.inputs}
            a, b = G.default_interval(rnd)
            given.update(zip(tuple(gs[r[1]].limbs) + tuple(gs[r[2]].limbs), a + b))
    for v in k.input_limbs:
        if v not in given:
            given[v] = G.number(rnd)
    return given


# ---------------------------------------------------------------------------------------------
# The special operands, two by two

def special_states(f):
    """States of four limbs at the edges: the empty set in some forms, the whole line, the half
    lines, [0, 0] with zeros of each sign, points at +-Omega and at the smallest subnormal, states
    near overflow with later limbs, states that contain zero, a state of every limb nonzero."""
    G = Gen(f)
    om = interp.largest(f, False)
    mom = interp.largest(f, True)
    eta = (NUM, False, 1, f.qmin)
    inf = (INF, False)
    Z = [PZERO] * (K - 1)

    def b(h, rnd_tail=None):
        return [h] + (rnd_tail or Z)
    one = num(1)
    out = [([NaN] * K, [NaN] * K), ([NaN] + Z, [NaN] + [MZERO] * (K - 1)),
           (b(inf), b(inf)), (b(inf), b(one)), (b(one), b(inf)), (b(inf), b(mom)), (b(mom), b(inf)),
           (b(PZERO), b(PZERO)), (b(MZERO), b(PZERO)), (b(PZERO), b(MZERO)), (b(MZERO), b(MZERO)),
           (b(om), b(mom)), (b(mom), b(om)), (b(om), b(om)), (b(mom), b(inf)),
           (b(eta), b(interp.neg(eta))), (b(eta), b(eta)), (b(one), b(one)), (b(one), b(interp.neg(one)))]
    rnd = random.Random(f'special {f.name}')
    near = 0
    while near < 8:
        # near overflow: heads in the top binades, with later limbs
        U = [G.finite(rnd, near_top=0.9)]
        N = [G.finite(rnd, near_top=0.9)]
        for _ in range(K - 1):
            U.append(G.later(U[-1], rnd))
            N.append(G.later(N[-1], rnd))
        if -value(N) <= value(U):
            out.append((U, N))
            near += 1
    # states of every limb nonzero, where the format has room for them (a format of precision 3 and
    # few exponents may have none: a bounded search)
    deep = 0
    for _ in range(20_000):
        U, N = G.state(rnd)
        if U[0][0] == NUM and all(not is_zero(v) for v in U + N):
            out.append((U, N))
            deep += 1
            if deep == 4:
                break
    return out


def special_numbers(f):
    om = interp.largest(f, False)
    return [NaN, (INF, False), (INF, True), PZERO, MZERO, om, interp.neg(om), (NUM, False, 1, f.qmin),
            (NUM, True, 1, f.qmin), num(1), num(-1)]


def special_cases(k, f):
    """Every combination of the special operands of k's inputs: {input: value}."""
    per = []
    G = Gen(f)
    rnd = random.Random(f'special cases {f.name}')
    for r in k.requires:
        if r[0] == ir.UPWARD and len(r) == 2 * K + 1:
            per.append((r[1:], [tuple(U) + tuple(N) for U, N in special_states(f)]))
        elif r[0] == ir.UPWARD:
            n = (len(r) - 1) // 2
            sts = [G.state(rnd, n) for _ in range(30)]
            per.append((r[1:], [tuple(U) + tuple(N) for U, N in sts]))
        elif r[0] == 'interval':
            gs = {g.name: g for g in k.inputs}
            ivs = [G.default_interval(rnd) for _ in range(40)]
            ivs += [([(INF, True), PZERO], [(INF, False), PZERO]), ([(INF, False), PZERO], [(INF, True), PZERO])]
            per.append((tuple(gs[r[1]].limbs) + tuple(gs[r[2]].limbs), [tuple(a) + tuple(b) for a, b in ivs]))
    taken = {n for names, _ in per for n in names}
    for v in k.input_limbs:
        if v not in taken:
            per.append(((v,), [(x,) for x in special_numbers(f)]))
    for combo in itertools.product(*(vals for _, vals in per)):
        given = {}
        for (names, _), vals in zip(per, combo):
            given.update(zip(names, vals))
        yield given


# ---------------------------------------------------------------------------------------------
# The deep cancellations: the families where the sum's result is above the exact sum v by a large
# fraction of v (found by the step that proves the passes, L-passes of the design page: the
# cancellation is deeper than four levels, and level 4's rounded sum is exposed). For every
# precision p >= 8, P = 2^p, a = 2^(p-1) + 47:
#   x = (-a 2^-p, -(2 + 51/64) 2^-2p, -(P + 4) 2^(-4p-3), -(P - 17) 2^(-5p-3))
#   y = ((a + 1) 2^-p, -(P - 3) 2^-2p, -(13P/64 - 1/4) 2^-3p, -(P - 5) 2^(-4p-3))
# exact sum 17 2^(-5p-3); add_k (m = 3) and the guard give 24 2^(-5p-3): 7/17 of v above it.

def deep_pair(p, s=0):
    P, t = Fraction(2) ** p, Fraction(2)
    a = 2 ** (p - 1) + 47
    x = [-a * t ** -p, -(2 + Fraction(51, 64)) * t ** (-2 * p), -(P + 4) * t ** (-4 * p - 3),
         -(P - 17) * t ** (-5 * p - 3)]
    y = [(a + 1) * t ** -p, -(P - 3) * t ** (-2 * p), -(13 * P / 64 - Fraction(1, 4)) * t ** (-3 * p),
         -(P - 5) * t ** (-4 * p - 3)]
    return [num(c * t ** s) for c in x], [num(c * t ** s) for c in y]


def deep_cases(k, f, rnd, count):
    """The deep cancellations (from precision 8) as the upper bounds of the sum's operands (for the
    difference, x's upper bound and y's lower bound negated), the other bounds -2^(s+2), the family
    scaled by 2^s: s = 0 first, then random shifts that keep every limb above the subnormal range
    and the bounds below Omega."""
    out = []
    lo, hi = max(f.qmin + 6 * f.p + 10, -300), min(f.qmax + f.p - 4, 300)
    if f.p < 8 or lo > hi:
        return out
    for i in range(count):
        s = rnd.randint(lo, hi) if i or not lo <= 0 <= hi else 0
        xu, yu = deep_pair(f.p, s)
        far = [num(Fraction(2) ** (s + 2))] + [PZERO] * (K - 1)
        if k.name == 'upward_sub_4':
            # x - y: the upper bound of x minus the lower bound of y, so y's negated lower bound is the
            # family's second operand
            given = dict(zip(k.requires[0][1:], xu + far))
            given.update(zip(k.requires[1][1:], far + yu))
        else:
            given = dict(zip(k.requires[0][1:], xu + far))
            given.update(zip(k.requires[1][1:], yu + far))
        out.append(given)
    return out


# The products' tiny tails: an operand (h, l, 0, 0) whose head has at most (p - 1) / 2 significant
# bits (h^2 a number: the product's level 1 is zero) and whose tail l is so far below it that h l is
# below eta (so h l and its error are -0) while l l, positive, rounds up to eta. The levels 1 and 2
# are then zero and the positive terms reach the top step fast_two_sum(h^2, a few eta) alone, whose
# error under rounding upward, -ulp(h^2) plus those eta, is not a number: the result is h^2 + ulp(h^2)
# - RU(ulp(h^2) - a few eta), about u^2 |v| above v (binary64: x = [0x1.004p-401, 0x1.004p-400 -
# 0x1p-700], the upper bound of x * x 2^-106 v above v), far from underflow (u^4 |v| far above eta).
# Sound; the width bound of stage 2 does not hold there (the measurement below).

def tiny_cases(k, f, rnd, count):
    """The tiny tails as both operands of the product (and the square's), x = [h/2, h + l]."""
    out = []
    lo, hi = (f.qmin + 4 * f.p + 1) // 2 + 1, min(-f.p, f.qmax)
    if lo > hi or f.p < 3:
        return out
    bits = (f.p - 1) // 2
    for i in range(count):
        eh = rnd.randint(lo, hi)
        h = Fraction((1 << bits) | rnd.getrandbits(bits)) * Fraction(2) ** (eh - bits)
        top = min(f.qmin - eh - 2, eh - f.p - 1)
        if top < f.qmin:
            continue
        tail = -Fraction(2) ** rnd.randint(f.qmin, top)
        U = [num(h), num(tail)] + [PZERO] * (K - 2)
        N = [num(-h / 2)] + [PZERO] * (K - 1)
        given = {}
        for r in k.requires:
            given.update(zip(r[1:], U + N))
        for v in k.input_limbs:
            given.setdefault(v, num(3))
        out.append(given)
    return out


# ---------------------------------------------------------------------------------------------
# The products near overflow (decision 22, BelowMinimum): on the fast path only the leading product
# p = RU(p0 q0) is tested below Omega; in a lane whose product is at least 0 the products of two later
# limbs are at least 0 too, and their sum v, rounded upward, enters the head line RU(p + v). The cases
# that make p + v largest: p the greatest below Omega (or a few steps under it), the heads' later limbs
# the farthest their upper pairs allow (so that p_i q_j is largest), in a lane of each kind: both
# operands at least 0 (the upper bound's lane), both at most 0 (the upper bound from the lower ones),
# of opposite signs (the lower bound's lane), both containing zero (the two candidates).

def floor_number(f, x):
    """The greatest number of the format at most x > 0, or None below eta or above Omega."""
    e = ilog2(x) - f.p - 4
    v = interp.neg(interp.rnd_up(f, True, math.floor(x / Fraction(2) ** e), e))
    if v[0] != NUM or v[2] == 0:
        return None
    while exact(interp.succ(f, v)) <= x if interp.succ(f, v)[0] == NUM else False:
        v = interp.succ(f, v)
    return v


def edge_operands(G, rnd, square):
    """(P, Q), two upper bounds of four limbs with heads p0, q0 > 0, p0 q0 at most pred(Omega) and close
    to it (P = Q for the square), their later limbs mostly the farthest."""
    f = G.f
    top = exact(interp.pred(G.g, interp.largest(f, False)))
    while True:
        if square:
            p0 = floor_number(f, Fraction(math.isqrt(int(top * 2 ** 200)), 2 ** 100))
            q0 = p0
        else:
            p0 = interp.canon(False, (1 << (f.p - 1)) | rnd.getrandbits(f.p - 1) if f.p > 1 else 1,
                              rnd.randint(f.qmin, f.qmax))
            q0 = floor_number(f, top / exact(p0))
        if p0 is None or q0 is None:
            continue
        for _ in range(rnd.choice((0, 0, 0, 1, 2))):
            q0 = interp.pred(G.g, q0)
            if square:
                p0 = q0
        if q0[0] != NUM or q0[1] or q0[2] == 0:
            continue
        P, Q = [p0], [q0]
        for _ in range(K - 1):
            P.append(G.later(P[-1], rnd, far=0.7, zero=0.05))
            Q.append(G.later(Q[-1], rnd, far=0.7, zero=0.05))
        return P, (P if square else Q)


def edge_other(G, rnd, B, sign):
    """The other bound of an operand whose bound is B (four limbs): sign 0 an interval that contains
    zero, +1 one at least 0 whose upper bound is B (the negated lower bound at most 0), -1 one at most 0
    whose negated lower bound is B."""
    while True:
        O = G.bound(rnd)
        if O[0][0] != NUM:
            continue
        if sign == 0 and value(O) >= 0 or sign != 0 and value(O) <= 0 and -value(O) <= value(B):
            return O


def edge_cases(k, f, rnd, count):
    """Count cases of the product k near overflow (edge_operands), the lanes of each kind in turn."""
    G = Gen(f)
    out = []
    for i in range(count):
        P, Q = edge_operands(G, rnd, k.name == 'upward_sqr_4')
        kind = i % 4
        if k.name == 'upward_sqr_4':
            # x^2: x at least 0 (upper bound P), at most 0 (lower bound -P), or containing zero
            sign = (1, -1, 0, 0)[kind]
            O = edge_other(G, rnd, P, sign)
            U, N = (P, O) if sign >= 0 else (O, P)
            given = dict(zip(k.requires[0][1:], U + N))
        else:
            sx, sy = ((1, 1), (-1, -1), (1, -1), (0, 0))[kind]
            X = (P, edge_other(G, rnd, P, sx))
            Y = (Q, edge_other(G, rnd, Q, sy))
            if kind == 2:
                # x at least 0, y at most 0: the lower bound x_u y_l, -(lower) = P Q with Q y's negated
                # lower bound
                Y = (Y[1], Y[0])
            if kind == 1:
                X, Y = (X[1], X[0]), (Y[1], Y[0])
            given = dict(zip(k.requires[0][1:], X[0] + X[1]))
            given.update(zip(k.requires[1][1:], Y[0] + Y[1]))
        out.append(given)
    return out


# ---------------------------------------------------------------------------------------------
# The runs through the oracle

FORMS = U2.FORMS
OPS_OF_FORM = U2.OPS_OF_FORM


def forms_of(name):
    ks = common.kernels()
    ops = {p.op for p in ir.prims(ks.upward4[name], ks.upward4)}
    axes = [(key, FORMS[key] if set(OPS_OF_FORM[key]) & ops else FORMS[key][:1]) for key in FORMS]
    return [dict(zip([a for a, _ in axes], c)) for c in itertools.product(*(v for _, v in axes))]


# The statements bind min_nl, max_nl, le0 and lt0 by their properties (min_nl_ok, max_nl_ok,
# sign_ok), not by the machine forms: a form 'free' with a salt gives every function the interpreter
# runs a choice wherever those properties leave the result free (the minimum or maximum when the
# second operand is a NaN, either of two equal values; the sign tests on a NaN or a zero), by a hash
# of the operands, so that a listing that relies on more than the properties (as the two-limb square
# relied on max_nl_nan_ok) fails the oracle.

def free_functions(salt):
    lt = interp.lt

    def pick(*xs):
        return zlib.crc32(repr((salt,) + xs).encode())

    def extreme(a, b, smaller):
        if b[0] == NAN:
            choices = [PZERO, MZERO, (INF, False), (INF, True), NaN] + ([a] if a[0] != NAN else [])
            return choices[pick('free', smaller, a, b) % len(choices)]
        if a[0] == NAN:
            return b
        if lt(a, b):
            return a if smaller else b
        if lt(b, a):
            return b if smaller else a
        return a if pick('equal', smaller, a, b) % 2 else b

    def sign(strict):
        def test(a):
            if a[0] == NAN or is_zero(a):
                return bool(pick('sign', strict, a) % 2)
            return lt(a, PZERO)
        return test
    return (lambda a, b: extreme(a, b, False)), (lambda a, b: extreme(a, b, True)), sign(False), sign(True)


def machine(form):
    m = U2.machine({key: v for key, v in form.items() if key != 'free'})
    if 'free' in form:
        m.max_nl, m.min_nl, m.le0, m.lt0 = free_functions(form['free'])
    return m


form_text = U2.form_text


def lines(job):
    """The interpreter's completed lines of a piece of a run: every case (lo to hi of the first
    group's slices), `count` samples of the seed, the special operands two by two (cases lo to hi),
    or the deep cancellations."""
    name, fmt, form, mode, a, b = job[:6]
    k = family()[name]
    f = interp.parse_format(fmt)
    m = machine(form)
    text = {}

    def limb(v):
        if v not in text:
            text[v] = interp.format_limb(v)
        return text[v]
    kinds = k.output_kinds

    def line(given):
        args = [given[v] for v in k.input_limbs]
        out = m.run(name, f, args)
        return f'{name} {fmt} ' + ' '.join(limb(x) for x in args) + ' -> ' + ' '.join(
            interp.format_mask(v) if kind == ir.MASK else limb(v) for v, kind in zip(out, kinds))
    if mode.startswith('every'):
        gs = groups(k, fmt, mode == 'every')
        rest = [list(g.cases(0, g.slices)) for g in gs[1:]]
        for first in gs[0].cases(a, b):
            for others in itertools.product(*rest):
                given = {}
                for g, vals in zip(gs, (first,) + others):
                    given.update(zip(g.names, vals))
                yield line(given)
    elif mode == 'sample':
        G = Gen(f)
        rnd = random.Random(f'{name} {fmt} {a}')
        for _ in range(b):
            yield line(random_case(k, G, rnd))
    elif mode == 'special':
        lo, hi = a
        for given in itertools.islice(special_cases(k, f), lo, hi):
            yield line(given)
    elif mode == 'edge':
        for given in edge_cases(k, f, random.Random(f'edge {name} {fmt} {a}'), b):
            yield line(given)
    elif mode == 'given':
        for given in a:
            yield line(dict(given))
    else:
        cases = deep_cases if name in SUMS else tiny_cases
        for given in cases(k, f, random.Random(f'deep {name} {fmt}'), b):
            yield line(given)


ORACLE = os.path.join(common.ROOT, 'oracle', 'kairn-oracle')


def check_command(below=False):
    """The oracle's command line; below: judge the lines of a precision below the kernel's minimum too
    (the measurements of BelowMinimum)."""
    return [sys.executable, ORACLE, 'check', '--claims', CLAIMS, '--fail-on-suspicious', '--expect-valid'] + (
        ['--ignore-min-precision'] if below else [])


def piece(job):
    """One piece judged by the oracle's command line in a process of its own: (lines, status, the
    oracle's report). A job of seven fields with the last true is judged below the minimum precision."""
    n, buf = 0, []
    with tempfile.TemporaryFile() as out:
        p = subprocess.Popen(check_command(len(job) > 6 and job[6]), stdin=subprocess.PIPE, stdout=out,
                             stderr=subprocess.STDOUT)
        try:
            for ln in lines(job):
                buf.append(ln)
                n += 1
                if len(buf) == 4096:
                    p.stdin.write(('\n'.join(buf) + '\n').encode('ascii'))
                    buf.clear()
            if buf:
                p.stdin.write(('\n'.join(buf) + '\n').encode('ascii'))
            p.stdin.close()
        except BrokenPipeError:
            pass
        status = p.wait()
        out.seek(0)
        report = out.read().decode('ascii', 'replace')
    return n, status, report


_pool = None


def pool():
    global _pool
    if _pool is None:
        _pool = ProcessPoolExecutor(max_workers=common.workers(2))
    return _pool


def run(jobs):
    """The pieces side by side: {(kernel, format, form text): lines}, [the reports of failed pieces]."""
    out, failed = {}, []
    for job, (n, status, report) in zip(jobs, pool().map(piece, jobs)):
        key = (job[0], job[1], form_text(job[2]))
        out[key] = out.get(key, 0) + n
        if status != 0:
            failed.append(f'{job[0]} {job[1]} {form_text(job[2])} {job[3]} {job[4]}..{job[5]}\n' + report[-4000:])
    return out, failed


def every_jobs(cases, piece_lines=100_000):
    jobs = []
    for name, fmt, signs in cases:
        gs = groups(family()[name], fmt, signs)
        total = math.prod(g.count for g in gs)
        step = max(1, gs[0].slices * piece_lines // max(1, total))
        mode = 'every' if signs else 'every+0'
        for form in forms_of(name):
            jobs += [(name, fmt, form, mode, lo, min(gs[0].slices, lo + step))
                     for lo in range(0, gs[0].slices, step)]
    return jobs


def sample_jobs(names, fmts, count, piece_lines=25_000):
    jobs = []
    for fmt in fmts:
        for name in names:
            forms = forms_of(name)
            per = max(1, count // len(forms))
            for i, form in enumerate(forms):
                for s in range(0, per, piece_lines):
                    jobs.append((name, fmt, form, 'sample', f'{i}:{s}', min(piece_lines, per - s)))
    return jobs


def special_jobs(names, fmts, piece_lines=20_000):
    jobs = []
    for fmt in fmts:
        f = interp.parse_format(fmt)
        for name in names:
            n = sum(1 for _ in special_cases(family()[name], f))
            for form in forms_of(name):
                jobs += [(name, fmt, form, 'special', (lo, min(n, lo + piece_lines)), '')
                         for lo in range(0, n, piece_lines)]
    return jobs


# Every case: of precision 1, every kernel with the signs of the zero later limbs reduced to +0 (and
# the empty set to four forms), and every kernel of one state with every sign and every form of the
# empty set; the full suite adds the formats of precision 1 and 2 of qmax 2 and 1, +0 reduced, for the
# kernels of one state and the others but the sums and products of two states (those of qmax 2 only),
# and every sign of the kernels of one state on the second. (Every sign of two states is 35 million
# cases of a sum at precision 1: the samples draw the signs instead.)
ONE_STATE = ('upward_neg_4', 'upward_sqr_4', 'upward_width_4', 'upward_radius_4', 'upward_bounds_4',
             'upward_empty_4', 'upward_positive_4', 'upward_negative_4', 'upward_zero_4',
             'upward_to_upward1_4', 'upward_to_upward2_4', 'upward_add_num_4', 'upward_mul_num_4',
             # Stage S1: the exact operations of one state.
             'upward_abs_4', 'upward_common_4')
OTHERS = ('upward_make_4', 'upward_from_interval_4', 'upward_from_upward1_4', 'upward_from_upward2_4')
F11, F12, F21 = U1.formats((1, 1), (1, 2), (2, 1))
EVERY_QUICK = ([(n, F11, False) for n in NAMES] + [(n, F11, True) for n in ONE_STATE])
EVERY = (EVERY_QUICK + [(n, f, False) for f in (F12, F21) for n in ONE_STATE + OTHERS] +
         [(n, F12, False) for n in ('upward_add_4', 'upward_sub_4', 'upward_mul_4', 'upward_mul_special_4',
                                    # Stage S1: the exact operations of two states.
                                    'upward_min_4', 'upward_max_4', 'upward_rel_less_4', 'upward_rel_strict_less_4')] +
         [(n, F21, True) for n in ONE_STATE])
# Samples: the formats of precision 3 to 8 of the design page, and binary64.
SAMPLED = U1.formats((3, 1), (4, 1), (5, 2), (6, 1), (6, 3), (7, 1), (7, 2), (8, 1), (8, 4)) + ['binary64']
SAMPLED_QUICK = U1.formats((3, 1), (6, 1), (8, 4)) + ['binary64']
SAMPLES = int(os.environ.get('KAIRN_GEN_UPWARD4_SAMPLES') or common.size(1_200, 200_000))
SPECIAL_FORMATS = U1.formats((3, 1), (8, 4)) + ['binary64']
SPECIAL_QUICK = U1.formats((8, 4))


class Oracle(unittest.TestCase):
    """Every kernel through the interpreter, judged by the oracle in exact arithmetic (I1 to I3 and I5'
    of the sums and products, the other claims of stage 1): no failure, no invalid line, nothing
    suspicious."""

    def check(self, jobs):
        found, failed = run(jobs)
        self.assertEqual(failed[:3], [], f'{len(failed)} pieces failed')
        return found

    def test_every_case(self):
        cases = EVERY if common.FULL else EVERY_QUICK
        found = self.check(every_jobs(cases))
        self.assertEqual({k[0] for k in found}, set(NAMES))
        want = {}
        for name, fmt, signs in cases:
            want[(name, fmt)] = want.get((name, fmt), 0) + case_count(name, fmt, signs) * len(forms_of(name))
        for (name, fmt), n in want.items():
            self.assertEqual(sum(c for k, c in found.items() if k[:2] == (name, fmt)), n, (name, fmt))

    def test_samples(self):
        fmts = SAMPLED if common.FULL else SAMPLED_QUICK
        found = self.check(sample_jobs(NAMES, fmts, SAMPLES))
        self.assertEqual({k[0] for k in found}, set(NAMES))

    def test_special_operands(self):
        fmts = SPECIAL_FORMATS if common.FULL else SPECIAL_QUICK
        found = self.check(special_jobs(NAMES, fmts))
        self.assertEqual({k[0] for k in found}, set(NAMES))

    def test_deep_cancellations_and_tiny_tails(self):
        names = ('upward_add_4', 'upward_sub_4', 'upward_mul_4', 'upward_sqr_4')
        jobs = [(n, fmt, form, 'deep', '', common.size(40, 400)) for n in names
                for fmt in ('fp:8:-300:40', 'fp:11:-300:40', 'binary64') for form in forms_of(n)]
        found = self.check(jobs)
        self.assertEqual({k[0] for k in found}, set(names))

    def test_any_functions_the_statements_bind(self):
        # min_nl, max_nl, le0 and lt0 free where their properties leave them free (free_functions):
        # the special operands, samples and the deep cases of the kernels that use them, two salts.
        names = [n for n in NAMES if {'min_nl', 'max_nl', 'le0', 'lt0'} & {
            p.op for p in ir.prims(common.kernels().upward4[n], common.kernels().upward4)}]
        jobs = []
        for salt in ('a', 'b'):
            form = {'max': 'sel', 'min': 'sel', 'sign': 'cmp', 'same': 'cmp', 'free': salt}
            for fmt in SPECIAL_QUICK + ['binary64']:
                f = interp.parse_format(fmt)
                for n in names:
                    count = sum(1 for _ in special_cases(family()[n], f))
                    jobs += [(n, fmt, form, 'special', (lo, min(count, lo + 20_000)), '')
                             for lo in range(0, count, 20_000)]
                    jobs.append((n, fmt, form, 'sample', f'free {salt}', common.size(300, 20_000)))
                    if n in ('upward_add_4', 'upward_sub_4', 'upward_mul_4', 'upward_sqr_4'):
                        jobs.append((n, fmt, form, 'deep', '', common.size(40, 400)))
        found = self.check(jobs)
        self.assertEqual({k[0] for k in found}, set(names))

    def test_the_oracle_catches_faults(self):
        # A result one step too narrow, a lower limb that breaks the invariant, a width below the exact
        # one: each fails.
        def judged(line):
            return subprocess.run(check_command(), input=line + '\n', capture_output=True, text=True).returncode
        f = 'fp:6:-10:1'
        L = interp.format_limb
        z = L(PZERO)
        x = f'{L(num(1))} {L(num(-1))} ' + ' '.join([z] * 6)
        good = f'upward_add_4 {f} {x} {x} -> {L(num(2))} {L(num(-2))} ' + ' '.join([z] * 6)
        self.assertEqual(judged(good), 0)
        self.assertNotEqual(judged(good.replace(f'-> {L(num(2))}', f'-> {L(num(Fraction(63, 32)))}')), 0)
        self.assertNotEqual(judged(good.replace(f'{L(num(-2))} {z} {z}', f'{L(num(-2))} {L(num(1))} {z}')), 0)
        w = f'upward_width_4 {f} {L(num(2))} {L(num(-1))} ' + ' '.join([z] * 6) + f' -> {L(num(Fraction(1, 2)))}'
        self.assertNotEqual(judged(w), 0)
        self.assertEqual(judged(w.replace(L(num(Fraction(1, 2))), L(num(1)))), 0)
        # The conversion to two limbs: each bound rounded up to two limbs, no more and no less.
        # x = [3/2, 2 - 1/64 - 2^-12]: the upper bound rounded up to two limbs is (2, -1/64)
        a, b, c = L(num(Fraction(-1, 64))), L(num(Fraction(-1, 2 ** 12))), L(num(Fraction(-3, 2)))
        y = f'{L(num(2))} {c} {a} {z} {b} {z} {z} {z}'
        good = f'upward_to_upward2_4 fp:6:-30:1 {y} -> {L(num(2))} {c} {a} {z}'
        self.assertEqual(judged(good), 0)
        for wrong in (Fraction(-1, 64) - Fraction(1, 2 ** 11), Fraction(-1, 64) + Fraction(1, 2 ** 11)):
            self.assertNotEqual(judged(f'upward_to_upward2_4 fp:6:-30:1 {y} -> {L(num(2))} {c} {L(num(wrong))} {z}'), 0)

    def test_the_lines_are_the_interpreters(self):
        name = 'upward_mul_4'
        form = {'max': 'nm', 'min': 'sel', 'sign': 'bits-', 'same': 'cmp'}
        done = list(lines((name, 'fp:6:-10:1', form, 'sample', 'x', 100)))
        requests = '\n'.join(ln.split(' -> ')[0] for ln in done) + '\n'
        r = subprocess.run([sys.executable, os.path.join(common.GEN, 'kairn-gen'), 'interp'] + form_text(form).split(),
                           input=requests, capture_output=True, text=True)
        self.assertEqual(r.stdout, '\n'.join(done) + '\n', r.stderr)


# ---------------------------------------------------------------------------------------------
# Below the minimum precision (decision 22). upward_mul_4 and upward_sqr_4 are claimed from precision
# upward_k.MIN_PRODUCT on, and the oracle leaves the lines of a smaller precision out of scope. Here it
# judges them anyway (--ignore-min-precision): the violations are counted and reported, not failed.
# Precision 1 has them (PINNED, the smallest cases found, which is why the minimum exists); precisions 2
# and 3 are not proved, and the design page ("The minimum precision of the products") gives the count
# of the cases run there with no violation, every case of the small formats, the samples and the
# cases near overflow (edge_cases) of the formats of fewest exponents.

def limbs_of(*vs):
    return [MZERO if v == '-0' else PZERO if v == '0' else num(Fraction(v)) for v in vs]


PINNED = {
    # x = [-9/4, 1/8], y = [-9/8, -3/4], precision 1, Omega = 16: the lane of the upper bound multiplies
    # (4, -1, -1/2, -1/4) by (2, -1/2, -1/4, -1/8). The leading product 8 is below Omega (the fast
    # path), but the products of the later limbs rounded upward make v = 16, the head line RU(8 + 16)
    # overflows to +inf, the later limbs become -inf and NaN, and the guard's passes give a NaN head.
    'upward_mul_4': ('fp:1:-3:4', (limbs_of('1/8', '-0', '0', '0'), limbs_of('4', '-1', '-1/2', '-1/4')),
                     (limbs_of('-1/2', '-1/4', '-0', '0'), limbs_of('2', '-1/2', '-1/4', '-1/8'))),
    # x = [-9/8, -1/2], its square's upper bound (2, -1/2, -1/4, -1/8) squared, the same way.
    'upward_sqr_4': ('fp:1:-3:4', (limbs_of('-1/2', '0', '-0', '-0'), limbs_of('2', '-1/2', '-1/4', '-1/8'))),
}
# The formats below the minimum measured: every exponent range of precision 1 up to qmax 4 (the
# pinned cases need qmax 4), the smallest of precisions 2 and 3, and one larger of each.
BELOW_FORMATS = U1.formats((1, 1), (1, 2), (1, 3), (1, 4), (1, 6), (2, 1), (2, 2), (2, 3), (2, 5), (3, 1),
                           (3, 2), (3, 3), (3, 6))
BELOW_SAMPLES = int(os.environ.get('KAIRN_GEN_UPWARD4_BELOW') or common.size(2_000, 400_000))
FAILED_COUNT = re.compile(r'(\d+) cases: (\d+) passed, (\d+) failed')
FIRST_FAILURE = re.compile(r'FAILURE: [^\n]*\n\s*(upward_\S+ [^\n]*)')


def measure(jobs):
    """The jobs judged below the minimum: {(kernel, precision): [lines, violations, the first violation]}."""
    out = {}
    for job, (n, _, report) in zip(jobs, pool().map(piece, [j + (True,) for j in jobs])):
        m = FAILED_COUNT.search(report)
        if not m:
            raise AssertionError(f'no count in the oracle\'s report on {job[:4]}: {report[-2000:]}')
        row = out.setdefault((job[0], interp.parse_format(job[1]).p), [0, 0, None])
        row[0] += n
        row[1] += int(m.group(3))
        first = FIRST_FAILURE.search(report)
        if row[2] is None and first:
            row[2] = first.group(1)
    return out


class BelowMinimum(unittest.TestCase):
    """The products of two intervals below their minimum precision: the smallest violations found, and
    the count of violations per precision (measured, not claimed)."""

    def pinned(self, name):
        fmt, *operands = PINNED[name]
        k = family()[name]
        given = {}
        for r, (U, N) in zip(k.requires, operands):
            given.update(zip(r[1:], U + N))
        return (name, fmt, forms_of(name)[0], 'given', (tuple(given.items()),), 1)

    def test_the_smallest_violations(self):
        for name in BELOW:
            job = self.pinned(name)
            self.assertLess(interp.parse_format(job[1]).p, upward_k.MIN_PRODUCT)
            (line,) = lines(job)
            self.assertTrue(line.split(' -> ')[1].startswith('nan '), line)
            # out of scope for the claims, and a violation when judged
            n, status, report = piece(job)
            self.assertEqual((n, status), (1, 0), report)
            self.assertIn('1 out of scope', report)
            n, status, report = piece(job + (True,))
            self.assertNotEqual(status, 0, report)
            self.assertIn('FAILURE: I1: the result is not a canonical interval', report)

    def test_measured_below_the_minimum(self):
        every = [(n, U1.formats((1, 1))[0], n == 'upward_sqr_4') for n in BELOW]
        if common.FULL:
            every += [(n, U1.formats((1, 2))[0], False) for n in BELOW] + [
                ('upward_sqr_4', f, s) for f in U1.formats((1, 2), (2, 1)) for s in (False, True)]
        jobs = every_jobs(every)
        per = BELOW_SAMPLES // 2
        for fmt in BELOW_FORMATS:
            for name in BELOW:
                form = forms_of(name)[0]
                for s in range(0, per, 25_000):
                    jobs.append((name, fmt, form, 'sample', f'below {s}', min(25_000, per - s)))
                    jobs.append((name, fmt, form, 'edge', f'{s}', min(25_000, per - s)))
        found = measure(jobs)
        rows = []
        for (name, p), (n, bad, first) in sorted(found.items(), key=lambda kv: (kv[0][1], kv[0][0])):
            rows.append(f'  {name} precision {p}: {n} cases, {bad} violations' + (f' (first: {first})' if first else ''))
        sys.stderr.write('\nbelow the minimum precision (measured, not claimed):\n' + '\n'.join(rows) + '\n')
        self.assertEqual({p for _, p in found}, set(range(1, upward_k.MIN_PRODUCT)))
        self.assertEqual({name for name, _ in found}, set(BELOW))


# ---------------------------------------------------------------------------------------------
# The listings against the module's networks and against the design's probe

def probe():
    if PROBE not in sys.path:
        sys.path.insert(0, PROBE)
    import mulfix
    import upk
    return upk, mulfix


class Networks(unittest.TestCase):
    def test_the_listings_are_the_networks(self):
        # The interpreter on each listing gives what upward_k.evaluate computes with the module's
        # networks, in every machine form, on random canonical operands and on operands that are not.
        count = common.size(40, 1000)
        for fmt in ('fp:5:-12:3', 'fp:3:-8:1', 'binary64'):
            f = interp.parse_format(fmt)
            G = Gen(f)
            for name in NAMES:
                k = family()[name]
                rnd = random.Random(f'networks {name} {fmt}')
                for form in forms_of(name):
                    m = machine(form)
                    for i in range(count):
                        if i % 4 == 3:
                            args = [G.number(rnd) for _ in k.input_limbs]
                        else:
                            given = random_case(k, G, rnd)
                            args = [given[v] for v in k.input_limbs]
                        self.assertEqual(m.run(name, f, args), upward_k.evaluate(name, m, f, args),
                                         (name, fmt, form, args))

    def in_range_state(self, G, rnd):
        """A bounded nonempty state whose heads are within a few binades of 1."""
        while True:
            U, N = G.state(rnd)
            if U[0][0] == NUM and N[0][0] == NUM and all(
                    is_zero(v[0]) or abs(math.log2(abs(exact(v[0])))) < 12 for v in (U, N)):
                return U, N

    def test_the_probe(self):
        # The sums and products lane by lane against the probe (exact values: the probe has no signed
        # zero and no overflow), on operands in range, of formats whose range keeps every operation
        # far from overflow: add_k with m = 3 and the guard of two passes (upk.safe); the repaired
        # product (mulfix.mul_kv, ORDER | CHAINFIRST) and the same guard, in the two-limb case table
        # (upk.interval_mul_k, the lexicographic maximum of guarded candidates).
        upk, mulfix = probe()
        count = common.size(150, 5000)
        stats = {}
        for fmt in ('fp:4:-60:30', 'fp:8:-120:60', 'fp:12:-160:80', 'binary64'):
            f = interp.parse_format(fmt)
            pf = upk.Fmt(f.p, f.qmin)
            G = Gen(f)
            m = machine({'max': 'sel', 'min': 'sel', 'sign': 'cmp', 'same': 'cmp'})

            def fr(limbs):
                return [exact(v) for v in limbs]

            def safe(o, z):
                r, path = upk.safe(o, z, passes=2)
                stats[path] = stats.get(path, 0) + 1
                return r

            def summ(o, x, y):
                return safe(o, upk.add_k(o, x, y, m=3))

            def prod(o, P, Q):
                return safe(o, mulfix.mul_kv(o, P, Q, mulfix.REPAIRED))

            rnd = random.Random(f'probe {fmt}')
            cases = []
            for i in range(count):
                cases.append((self.in_range_state(G, rnd), self.in_range_state(G, rnd), G.finite(rnd, near_top=0)))
            if f.p >= 8:
                for s in range(-6, 7, 3):
                    xu, yu = deep_pair(f.p, s)
                    far = [num(Fraction(2) ** (s + 2))] + [PZERO] * (K - 1)
                    cases.append(((xu, far), (yu, far), num(3)))
            for (xu, xn), (yu, yn), t in cases:
                if abs(exact(t)) > 2 ** 12:
                    t = num(3)
                o = upk.Ops(pf)
                X = [xu, xn]
                Y = [yu, yn]
                given = {}
                k = family()['upward_add_4']
                given.update(zip(k.requires[0][1:], xu + xn))
                given.update(zip(k.requires[1][1:], yu + yn))
                args = [given[v] for v in k.input_limbs]
                out = dict(zip(k.output_limbs, m.run('upward_add_4', f, args)))
                want = (summ(o, fr(xu), fr(yu)), summ(o, fr(xn), fr(yn)))
                got = ([exact(out[f'zu{i}']) for i in range(K)], [exact(out[f'zn{i}']) for i in range(K)])
                self.assertEqual(got, want, ('add', fmt, X, Y))
                out = dict(zip(k.output_limbs, m.run('upward_sub_4', f, args)))
                want = (summ(o, fr(xu), fr(yn)), summ(o, fr(xn), fr(yu)))
                got = ([exact(out[f'zu{i}']) for i in range(K)], [exact(out[f'zn{i}']) for i in range(K)])
                self.assertEqual(got, want, ('sub', fmt, X, Y))
                out = dict(zip(k.output_limbs, m.run('upward_mul_4', f, args)))
                want = upk.interval_mul_k(o, fr(xu), fr(xn), fr(yu), fr(yn), mul=prod)
                got = ([exact(out[f'zu{i}']) for i in range(K)], [exact(out[f'zn{i}']) for i in range(K)])
                self.assertEqual(got, (list(want[0]), list(want[1])), ('mul', fmt, X, Y))
                T = exact(t)
                tq = [T, 0, 0, 0]
                kn = family()['upward_add_num_4']
                gn = dict(zip(kn.requires[0][1:], xu + xn), t=t)
                an = [gn[v] for v in kn.input_limbs]
                out = dict(zip(kn.output_limbs, m.run('upward_add_num_4', f, an)))
                want = (summ(o, fr(xu), tq), summ(o, fr(xn), [-T, 0, 0, 0]))
                got = ([exact(out[f'zu{i}']) for i in range(K)], [exact(out[f'zn{i}']) for i in range(K)])
                self.assertEqual(got, want, ('add_num', fmt, X, t))
                out = dict(zip(kn.output_limbs, m.run('upward_mul_num_4', f, an)))
                aq = [abs(T), 0, 0, 0]
                want = (prod(o, fr(xu), aq), prod(o, fr(xn), aq)) if T >= 0 else \
                    (prod(o, fr(xn), aq), prod(o, fr(xu), aq))
                got = ([exact(out[f'zu{i}']) for i in range(K)], [exact(out[f'zn{i}']) for i in range(K)])
                self.assertEqual(got, want, ('mul_num', fmt, X, t))
        # the guard's three paths all taken
        self.assertTrue(all(stats.get(p) for p in (1, 2)), stats)


# ---------------------------------------------------------------------------------------------
# The invariant: its test of k - 2 pairs, the guard, the lexicographic maximum

class Invariant(unittest.TestCase):
    def lanes(self, z):
        """The two lanes of a list of upward_k.Pair (a symbolic zero +0)."""
        def v(a, i):
            if a is upward_k.ZERO:
                return PZERO
            if isinstance(a, upward_k.Pair):
                return v(a.u if i == 0 else a.n, i)
            if isinstance(a, upward_k.Scalar):
                return a.v
            return a
        return [[v(a, i) for a in z] for i in (0, 1)]

    def test_the_last_pair_is_upper_by_construction(self):
        # The guard tests the pairs 0 to k - 3 only: the last pair of the sum's and the product's
        # networks, of every renormalization pass and of the fallback is an upper pair for any finite
        # limbs it computes (renorm's last pass is top(b0, the rounded-up sum of the rest)). Checked on
        # random canonical operands, deep cancellations and operands that are not canonical.
        count = common.size(300, 20000)
        seen = 0
        for fmt in ('fp:3:-10:2', 'fp:5:-20:4', 'fp:8:-200:40', 'binary64'):
            f = interp.parse_format(fmt)
            g = unbounded(f)
            G = Gen(f)
            m = machine({'max': 'sel', 'min': 'sel', 'sign': 'cmp', 'same': 'cmp'})
            rnd = random.Random(f'last pair {fmt}')
            for i in range(count):
                if i % 5 == 4:
                    U, N = [G.finite(rnd) for _ in range(K)], [G.finite(rnd) for _ in range(K)]
                    V, W = [G.finite(rnd) for _ in range(K)], [G.finite(rnd) for _ in range(K)]
                else:
                    (U, N), (V, W) = G.state(rnd), G.state(rnd)
                inputs = {}
                for nm, lim in (('x', (U, N)), ('y', (V, W))):
                    for j in range(K):
                        inputs[f'{nm}u{j}'], inputs[f'{nm}n{j}'] = lim[0][j], lim[1][j]
                o = upward_k.Eval(m, f, inputs.items())
                x, y = o.state('x'), o.state('y')
                results = [upward_k.add_k(o, x, y), upward_k.mul_k(o, x, y)]
                for z in list(results):
                    w = z
                    for _ in range(K - 2):
                        w = upward_k.renorm(o, w, K)
                        results.append(w)
                    results.append(upward_k.fallback_two(o, w))
                for z in results:
                    for lane in self.lanes(z):
                        if all(v[0] == NUM for v in lane) and all(
                                abs(exact(v)) < omega(f) / 4 for v in lane):
                            seen += 1
                            self.assertTrue(upper_expansion(g, lane[-2:]), (fmt, lane, U, N, V, W))
        self.assertGreater(seen, 1000)

    def test_the_maximum_takes_guarded_candidates(self):
        # In the product's case where both operands contain zero in their interior, each operand of the
        # lexicographic maximum is the output of its candidate's guard and clamp (the listing's data
        # flow), and on such operands each is an upper expansion.
        k = family()['upward_mul_4']
        defs = {}
        order = []
        for st in k.body:
            for d in st.dsts:
                defs[d] = st
                order.append(d)
        lx = [st for st in k.body if st.dsts and st.dsts[0].startswith('lx') and st.op == 'select']
        self.assertEqual(len(lx), 2 * K)
        cands = []
        for st in lx:
            a, b = st.args[1].name, st.args[2].name
            for nm in (a, b):
                self.assertRegex(nm, r'^[kh](gs|cl)\d+[un]$', st)
                self.assertLess(order.index(nm), order.index(st.dsts[0]))
            cands.append((a, b))
        # the guard's selects come before the clamp, and the clamp reads them
        for nm in {n for pair in cands for n in pair if 'cl' in n}:
            src = {x.name for x in defs[nm].args if not x.const}
            self.assertTrue(any(re.match(r'^[kh]gs\d+[un]$', s) for s in src), (nm, src))
        f = interp.parse_format('fp:5:-20:4')
        g = unbounded(f)
        G = Gen(f)
        rnd = random.Random('lexmax')
        seen = 0
        per = common.size(200, 5000)
        for i, form in enumerate(forms_of('upward_mul_4')):
            m = machine(form)
            while seen < per * (i + 1):
                (U, N), (V, W) = G.state(rnd), G.state(rnd)
                if not all(exact(b[0]) > 0 for b in (U, N, V, W) if b[0][0] == NUM) or \
                        any(b[0][0] != NUM for b in (U, N, V, W)):
                    continue
                given = dict(zip(k.requires[0][1:], U + N))
                given.update(zip(k.requires[1][1:], V + W))
                vals = m.values('upward_mul_4', f, [given[v] for v in k.input_limbs])
                if not vals['okz']:
                    continue
                seen += 1
                for lane in ('u', 'n'):
                    for side in (0, 1):
                        names = [c[side] for c in cands if c[side].endswith(lane)]
                        self.assertTrue(upper_expansion(g, [vals[n] for n in names]), (form, names))


# ---------------------------------------------------------------------------------------------
# The width bound, measured and printed, not claimed

def ranges(name, sts, t=None):
    """The exact range of the kernel's set on bounded operands: (lo, hi) Fractions."""
    (a, b) = sts[0]
    if name == 'upward_add_4':
        (c, d) = sts[1]
        return a + c, b + d
    if name == 'upward_sub_4':
        (c, d) = sts[1]
        return a - d, b - c
    if name == 'upward_add_num_4':
        return a + t, b + t
    if name == 'upward_mul_num_4':
        return min(a * t, b * t), max(a * t, b * t)
    if name == 'upward_sqr_4':
        lo = 0 if a <= 0 <= b else min(a * a, b * b)
        return lo, max(a * a, b * b)
    (c, d) = sts[1]
    ps = [a * c, a * d, b * c, b * d]
    return min(ps), max(ps)


def excess_job(job):
    """The excess of the samples of one format (and of the deep cancellations, apart): {(kernel,
    'random' or 'deep'): [bounds measured, max excess / (u^4 |v| + eta), its line, max excess / (u^4
    ops + eta), its line, sides below the exact range]}, v the bound of the exact range, ops the
    operands' magnitudes (the sum of the greatest magnitude of each operand's bounds, for a product
    their product)."""
    fmt, count = job
    f = interp.parse_format(fmt)
    G = Gen(f)
    m = machine({'max': 'sel', 'min': 'sel', 'sign': 'cmp', 'same': 'cmp'})
    u4 = Fraction(1, 2 ** (4 * f.p))
    eta = Fraction(2) ** f.qmin
    out = {}
    for name in SUMS + PRODUCTS:
        k = family()[name]
        rnd = random.Random(f'excess {name} {fmt}')
        cases = [('random', random_case(k, G, rnd)) for _ in range(count)]
        if name in ('upward_add_4', 'upward_sub_4'):
            cases += [('deep', g) for g in deep_cases(k, f, rnd, max(10, count // 20))]
        if name in ('upward_mul_4', 'upward_sqr_4'):
            cases += [('tiny', g) for g in tiny_cases(k, f, rnd, max(10, count // 20))]
        for kind, given in cases:
            sts, mags = [], []
            for r in k.requires:
                vals = [given[v] for v in r[1:]]
                U, N = vals[:K], vals[K:]
                if U[0][0] != NUM or N[0][0] != NUM:
                    break
                sts.append((-value(N), value(U)))
                mags.append(max(abs(value(N)), abs(value(U))))
            else:
                t = given.get('t')
                if t is not None:
                    if t[0] != NUM:
                        continue
                    mags.append(abs(exact(t)))
                lo, hi = ranges(name, sts, exact(t) if t is not None else None)
                if max(abs(lo), abs(hi)) > omega(f) / 4:
                    continue
                res = dict(zip(k.output_limbs, m.run(name, f, [given[v] for v in k.input_limbs])))
                U = [res[f'zu{i}'] for i in range(K)]
                N = [res[f'zn{i}'] for i in range(K)]
                if U[0][0] != NUM or N[0][0] != NUM:
                    continue
                w = out.setdefault((name, kind), [0, Fraction(0), '', Fraction(0), '', 0])
                ops = sum(mags) if name in SUMS else mags[0] ** 2 if name == 'upward_sqr_4' else math.prod(mags)
                line = f'{name} {fmt} ' + ' '.join(interp.format_limb(given[v]) for v in k.input_limbs)
                for e, v in ((value(U) - hi, hi), (lo + value(N), lo)):
                    w[0] += 1
                    if e < 0:
                        w[5] += 1
                    rv = e / (u4 * abs(v) + eta)
                    ro = e / (u4 * ops + eta)
                    if rv > w[1]:
                        w[1], w[2] = rv, line
                    if ro > w[3]:
                        w[3], w[4] = ro, line
    return fmt, out


def shown(r):
    """A ratio as a number, or as a power of two when it is large."""
    return f'{float(r):.4g}' if r < 10 ** 6 else f'2^{ilog2(r)}'


class WidthBound(unittest.TestCase):
    """How far each bound of the sums' and products' results is beyond the exact range: measured and
    printed, not claimed (stage 2 of the design page claims a width bound A u^4 |v| + B eta, v the
    bound of the exact range). Each excess is printed relative to the result's bound, e / (u^4 |v| +
    eta), and relative to the operands, e / (u^4 ops + eta), ops the sum of the operands' magnitudes
    (for a product their product); the deep cancellations apart, on purpose: there the sum's result is
    7/17 of v above it (relative to v about 2^(4p) / 2.4; relative to the operands below 1); and the
    products' tiny tails apart (tiny_cases): about u^2 |v| above v, relative to v and to the operands."""

    def test_the_excess(self):
        count = common.size(300, 30000)
        fmts = U1.formats((6, 1), (8, 4)) + (U1.formats((5, 2), (7, 2)) if common.FULL else []) + \
            ['fp:8:-300:40', 'fp:11:-300:40', 'binary64']
        res = dict(pool().map(excess_job, [(fmt, count) for fmt in fmts]))
        lines = ['the width bound (not claimed): the excess e beyond the exact range, the greatest over the bounds '
                 'of bounded results',
                 f'  {"kernel":<18} {"format":<14} {"cases":<7} {"bounds":>8} {"e/(u^4|v|+eta)":>15} '
                 f'{"e/(u^4 ops+eta)":>16}']
        worst = []
        for fmt in fmts:
            for (name, kind), (n, rv, lv, ro, lo_, below) in sorted(res[fmt].items()):
                self.assertEqual(below, 0, (name, fmt, 'a bound inside the exact range'))
                lines.append(f'  {name:<18} {fmt:<14} {kind:<7} {n:>8} {shown(rv):>15} {shown(ro):>16}')
                if kind == 'random' and rv > 2 ** 10:
                    worst.append(f'    {shown(rv)} (u^4 |v| + eta): {lv}')
        if worst:
            lines += ['  the random cases beyond 2^10 (u^4 |v| + eta):'] + worst
        print('\n'.join(lines), file=sys.stderr)
        # the deep cancellations are there, and far above any A u^4 |v| relative to v; so are the tiny
        # tails, relative to v and to the operands
        for fmt in ('fp:8:-300:40', 'binary64'):
            p = interp.parse_format(fmt).p
            self.assertGreaterEqual(res[fmt][('upward_add_4', 'deep')][1], Fraction(7, 18) * 2 ** (4 * p))
            self.assertLess(res[fmt][('upward_add_4', 'deep')][3], 1)
            self.assertGreaterEqual(res[fmt][('upward_mul_4', 'tiny')][3], 2 ** p)

    def test_the_tiny_tails(self):
        # The example of the products' tiny tails in binary64 (above tiny_cases): x = [h/2, h + l],
        # h = 0x1.004p-400, l = -2^-700; the upper bound of x * x (and of the square) is h^2 + ulp(h^2) -
        # RU(ulp(h^2) - eta) with two later limbs zero, 2^-106 v above v = (h + l)^2, where u^4 |v| =
        # 2^-1012 is far above eta. Sound; a counterexample to the width bound of stage 2 at four limbs.
        f = interp.parse_format('binary64')
        h, tail = Fraction(0x1004, 0x1000) * Fraction(2) ** -400, -Fraction(2) ** -700
        U = [num(h), num(tail), PZERO, PZERO]
        N = [num(-h / 2), PZERO, PZERO, PZERO]
        for name in ('upward_mul_4', 'upward_sqr_4'):
            k = family()[name]
            given = {}
            for r in k.requires:
                given.update(zip(r[1:], U + N))
            for form in forms_of(name):
                out = dict(zip(k.output_limbs, machine(form).run(name, f, [given[v] for v in k.input_limbs])))
                z = [out[f'zu{i}'] for i in range(K)]
                v = (h + tail) ** 2
                self.assertEqual(ilog2((value(z) - v) / v), -106, (name, form))
                self.assertEqual(z[2:], [PZERO, PZERO], (name, form))

    def test_a_tail_of_one_eta(self):
        # The same at a result of ordinary size (the probe's README, section 17): x = [h/2, h + l] with
        # h = 0.875 and l = -eta in binary64. The products of the head by the tail round up to 0, that
        # of the two tails up to eta, and the upper bound of x * x (and of the square) is
        # (0.765625 + 2^-53, -(2^53 - 1) 2^-106, 0, 0), about 1.3 u^2 |v| above v = (h + l)^2: the
        # accuracy of two limbs. Sound; outside the condition on the limbs of decision 24 by its second
        # part only (a1 b1 = eta^2 > 0 and |a0 b1| + |a1 b0| = 1.75 eta, below 64 eta).
        f = interp.parse_format('binary64')
        h, tail = Fraction(7, 8), -Fraction(2) ** -1074
        U = [num(h), num(tail), PZERO, PZERO]
        N = [num(-h / 2), PZERO, PZERO, PZERO]
        for name in ('upward_mul_4', 'upward_sqr_4'):
            k = family()[name]
            given = {}
            for r in k.requires:
                given.update(zip(r[1:], U + N))
            for form in forms_of(name):
                out = dict(zip(k.output_limbs, machine(form).run(name, f, [given[v] for v in k.input_limbs])))
                z = [out[f'zu{i}'] for i in range(K)]
                self.assertEqual(value(z[:1]), Fraction(49, 64) + Fraction(2) ** -53, (name, form))
                self.assertEqual(value(z[1:2]), -(2 ** 53 - 1) * Fraction(2) ** -106, (name, form))
                self.assertEqual(z[2:], [PZERO, PZERO], (name, form))
                v = (h + tail) ** 2
                self.assertEqual(ilog2((value(z) - v) / v), -106, (name, form))

    def test_the_deep_cancellations(self):
        # The families of deep cancellation through the listings: the upper bound of x + y (and of
        # x - y) is 24 2^(s-5p-3) where the exact sum is 17 2^(s-5p-3), 7/17 of it above (sound); relative
        # to the operands' magnitudes (2^(s+2) each) the excess is 7 2^(-p-6) u^4.
        m = machine({'max': 'sel', 'min': 'sel', 'sign': 'cmp', 'same': 'cmp'})
        for fmt in ('fp:8:-300:40', 'fp:11:-300:40', 'fp:24:-600:100', 'binary64'):
            f = interp.parse_format(fmt)
            for name in ('upward_add_4', 'upward_sub_4'):
                k = family()[name]
                for given in deep_cases(k, f, random.Random(f'deep {fmt}'), 20):
                    out = dict(zip(k.output_limbs, m.run(name, f, [given[v] for v in k.input_limbs])))
                    xu = [given[v] for v in k.requires[0][1:K + 1]]
                    yu = [given[v] for v in (k.requires[1][1:K + 1] if name == 'upward_add_4'
                                             else k.requires[1][K + 1:])]
                    v = value(xu) + value(yu)
                    z = value([out[f'zu{i}'] for i in range(K)])
                    self.assertEqual((z - v) / v, Fraction(7, 17), (name, fmt))
                    # |x| + |y|: the greater magnitude of each operand's bounds, 2^(s+2) each
                    ops = 2 * exact(given[k.requires[0][K + 1]])
                    self.assertEqual((z - v) / (Fraction(1, 2 ** (4 * f.p)) * ops), Fraction(7, 2 ** (f.p + 6)),
                                     (name, fmt))


if __name__ == '__main__':
    unittest.main()
