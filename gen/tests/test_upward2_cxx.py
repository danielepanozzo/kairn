"""The C++ of the round-up interval of two limbs (docs/developer/design/upward-multi.md, "Generated
code and speed"; step M5): include/kairn/gen/upward2.hpp, UNVERIFIED, compiled in every form, bit for
bit the interpreter's. The kernels it tests require the rounding mode upward set by
kairn::upward::Scope and the options of docs/concepts/upward.md (GCC and Clang -frounding-math); the
runner, gen/tests/upward2_runner.cpp, holds a scope around each evaluation of a kernel that rounds
upward (none around upward_to_interval_2, which rounds to nearest).

- The compiled runner, built with each compiler of $KAIRN_GEN_CXX (default: c++ and g++-16, those that
  exist) at -O2 and -O3, with -ffp-contract=off, on and fast, with -frounding-math, in the form the
  target chooses (one register: SSE2 with FMA on x86-64, NEON on arm64) and in the two-number form
  forced (KAIRN_UPWARD_FORM_NUMBERS), on x86-64 with and without -mavx2 (the array form AVX2, or the
  loop); and once at -O2 without -frounding-math with Clang (the barriers alone; the compositions in
  which the program computes a product of its own in a scope, which need the options, left out of
  that build). Every build runs
  each request one by one and, with --arrays, the kernels that have an array form through it, in
  chunks of every length of a remainder, in place and not. Its lines must be those of the interpreter
  in the build's machine forms (the design page's table: NEON's FMINNM, FMAXNM and tests of the bits,
  --min nm --max nm --sign bits+ --same bits; MINPD, MAXPD and IEEE comparisons, and the two numbers'
  a < b ? a : b and a > b ? a : b, --min sel --max sel --sign cmp --same cmp), byte for byte: on random
  cases of every stratum of the one-limb tests (test_upward_cxx.py), states of two limbs, and on the
  special operands (every pair of the special states, every special number); each in binary64 (the
  kernels on double) and in binary32 (on float, the same listings). Every build also runs the stored
  results of the self-check of two limbs, of both types (--self-check).
- The compositions (gen/tests/upward2_compositions.inc, COMPOSITIONS): several kernels forced inline
  into one function of the runner, the output of a kernel printed with no barrier on it (the
  negation, the conversions from and to one limb, the predicates, upward_make_2) or a product of the
  program given to a kernel that rounds, completed by the same builds and compared byte for byte with
  the interpreter run kernel by kernel: the test of the barriers the printers leave out (the design
  page, rule U4'), with tests/objcode/objcode.py --upward2 on their object code.
- The printers: the PIN on the first input exactly in the kernels that round, a barrier on every
  register and number given and returned, on every product that feeds a sum (rule U8) and on the sign
  changes that reach an operation that rounds; each pair line one operation in a register form; the
  operations of the design page's table, and no FMIN or FMAX.
"""
import math
import os
import platform
import random
import re
import shutil
import subprocess
import unittest
from fractions import Fraction

import common
from kairn_gen import interp, ir, rules, upward, upward2_cpp

import test_upward_cxx as U1C

ENV = os.environ.get('KAIRN_GEN_CXX')
COMPILERS = ENV.split() if ENV is not None else [c for c in ('c++', 'g++-16') if shutil.which(c)]
X86 = platform.machine().lower() in ('x86_64', 'amd64')
ARM = platform.machine().lower() in ('arm64', 'aarch64')
BASE = U1C.BASE
RUNNER = os.path.join(common.TESTS, 'upward2_runner.cpp')
N = common.size(300, 6000)          # random requests per kernel

MAX = 1.7976931348623157e308
ETA = 5e-324
INF = math.inf


class Fmt(upward2_cpp._Fmt):
    """A format of the requests (that of the generator's self-check, upward2_cpp._Fmt): binary64 on
    double, binary32 on float, its numbers Python floats (a binary32 number is a binary64 one), with
    the exponent of its smallest subnormal and the neighbours of a number."""

    @property
    def qmin(self):
        return 3 - self.emax - self.p

    def next_up(self, x):
        if x != x or x == INF:
            return x
        if x == -INF:
            return -self.max
        if x == self.max:
            return INF
        if x == 0:
            return self.eta
        if x < 0:
            return -self.next_down(-x)
        return float(Fraction(x) + Fraction(self.ulp(x)))

    def next_down(self, x):
        if x != x or x == -INF:
            return x
        if x == INF:
            return self.max
        if x == -self.max:
            return -INF
        if x == 0:
            return -self.eta
        if x < 0:
            return -self.next_up(-x)
        u = self.ulp(x)
        if math.frexp(x)[0] == 0.5 and u > self.eta:
            u /= 2              # a power of two: the gap below it is that of the binade below
        return float(Fraction(x) - Fraction(u))


F64, F32 = Fmt('binary64', 53, 1024), Fmt('binary32', 24, 128)
FORMATS = (F64, F32)        # the requests of each, binary64 first


def seeded(seed, F, *parts):
    """The seed of a random stream: those of binary64 as they were before binary32."""
    return ':'.join([str(seed)] + ([] if F is F64 else [F.name]) + [str(x) for x in parts])

# The machine forms of the interpreter for each form of the header (the design page's table).
MACHINE_FORMS = {
    'NEON': dict(max_form='nm', min_form='nm', sign_form='bits+', same_form='bits'),
    'SSE2': dict(max_form='sel', min_form='sel', sign_form='cmp', same_form='cmp'),
    'NUMBERS': dict(max_form='sel', min_form='sel', sign_form='cmp', same_form='cmp'),
}


def family():
    return common.kernels().upward2


# ---------------------------------------------------------------------------------------------
# Values of two limbs of a format (binary64 or binary32), as Python floats (exact) and fractions.

def q(x):
    return Fraction(x)


def upper_pair(v, F=F64):
    """The bound of a state of two limbs of the real value v (upward-multi.md, "Values") in the format
    F: the head h = RU(v) and the second limb l = v - h, l <= 0, if l is a number of F and h is not
    +-Omega with l != 0; else None."""
    h = F.up(v)
    if math.isinf(h):
        return None
    rest = Fraction(v) - Fraction(h)
    if not F.exact(rest):
        return None
    if abs(h) == F.max and rest != 0:
        return None
    return (h, float(rest))


def value(p):
    h, l = p
    return math.inf if h == INF else Fraction(h) + Fraction(l)


def gap_below(h, F=F64):
    """h - pred(h), exact: the room of a second limb below the head h, in the format F."""
    return Fraction(h) - Fraction(F.next_down(h))


class Values:
    """Heads (test_upward_cxx's strata of numbers) of the format F and their second limbs."""

    def __init__(self, rng, F=F64):
        self.rng, self.F = rng, F

    def head(self, kind, neg=None):
        r, F = self.rng, self.F
        p = F.p
        neg = r.random() < 0.5 if neg is None else neg
        if kind == 'zero':
            return -0.0 if r.random() < 0.5 else 0.0
        if kind == 'subnormal':
            v = math.ldexp(r.randrange(1, 1 << (p - 1)), F.qmin)
        elif kind == 'tiny':
            v = math.ldexp(r.randint(1, 4), F.qmin)
        elif kind == 'omega':
            v = r.choice([F.max, F.next_down(F.max), F.next_down(F.next_down(F.max))])
        elif kind == 'wide':
            e = r.randint(F.qmin, F.emax - 1)
            v = (math.ldexp(r.randrange(1 << (p - 1), 1 << p), e - (p - 1)) if e > 2 - F.emax
                 else math.ldexp(r.randrange(1, 1 << (p - 1)), F.qmin))
            if math.isinf(v):
                v = F.max
        else:   # moderate
            v = math.ldexp(r.randrange(1 << (p - 1), 1 << p), r.randint(-12, 12) - (p - 1))
        return -v if neg else v

    def low(self, h):
        """A second limb of the head h: a zero of either sign, or -r with 0 < r < h - pred(h), of
        any magnitude, near the edge or a power of two."""
        r, F = self.rng, self.F
        zero = -0.0 if r.random() < 0.5 else 0.0
        if h == 0 or abs(h) == F.max or math.isinf(h) or r.random() < 0.2:
            return zero
        g = gap_below(h, F)
        for _ in range(20):
            roll = r.random()
            if roll < 0.1:
                cand = g - Fraction(F.ulp(g) if g > F.eta else F.eta) * r.randint(1, 3)
            elif roll < 0.2:
                cand = g / 2 ** r.randint(1, 60)
            else:
                k = r.randint(1, 60)
                m = r.randrange(1 << (F.p - 1), 1 << F.p)
                cand = g * m / (1 << F.p) / 2 ** (k - 1)
            cand = Fraction(F.near(cand)) if cand >= Fraction(F.eta) / 2 else Fraction(0)
            if 0 < cand < g and F.exact(cand):
                return -float(cand)
        return zero

    def pair(self, kind, neg=None):
        h = self.head(kind, neg)
        return (h, self.low(h))

    def number(self):
        """Any number of the format: the special ones and every stratum of heads."""
        r = self.rng
        if r.random() < 0.25:
            return r.choice(special_numbers(self.F))
        return self.head(r.choice(['moderate', 'wide', 'subnormal', 'tiny', 'zero']))


EMPTIES = [(math.nan, a, math.nan, b) for a in (math.nan, 0.0, -0.0) for b in (math.nan, 0.0, -0.0)]


def state_of(lo, hi, F=F64):
    """(uh, ul, nh, nl) of [lo, hi], lo and hi real values or pairs (an infinity a pair (inf, +-0)),
    or None when a bound has no state of two limbs in the format F."""
    u = hi if isinstance(hi, tuple) else upper_pair(hi, F)
    n = lo if isinstance(lo, tuple) else upper_pair(-lo, F)
    if u is None or n is None:
        return None
    return (u[0], u[1], n[0], n[1])


def interval(V, a, b):
    """A state of two pairs a and b: (u, n) = (a, b), the interval [-b, a], when it is not empty;
    else the interval [a, -b], each bound's pair computed (None when one has none)."""
    va, vb = value(a), value(b)
    if va == math.inf or vb == math.inf or va + vb >= 0:
        return (a[0], a[1], b[0], b[1])
    return state_of(va, -vb, V.F)


def canonical(st, F=F64):
    """Whether (uh, ul, nh, nl) is a state of two limbs of the format F (upward-multi.md, "Values")."""
    uh, ul, nh, nl = st
    if uh != uh or nh != nh:
        return uh != uh and nh != nh and all(x != x or x == 0 for x in (ul, nl))
    for h, l in ((uh, ul), (nh, nl)):
        if h == -INF or l != l or math.isinf(l):
            return False
        if h == INF or abs(h) == F.max or h == 0:
            if l != 0:
                return False
        elif not (l <= 0 and Fraction(l) > -gap_below(h, F)):
            return False
    return value((uh, ul)) >= -value((nh, nl))


STRATA = U1C.STRATA + ('cancel', 'limbs')


def random_state(V, stratum):
    """A canonical state of two limbs (uh, ul, nh, nl) of the stratum."""
    for _ in range(100):
        s = _random_state(V, stratum)
        if s is not None and canonical(s, V.F):
            return s
    raise AssertionError(f'no state of the stratum {stratum}')


def _inf_pair(r):
    return (INF, -0.0 if r.random() < 0.5 else 0.0)


def _random_state(V, stratum):
    r = V.rng
    if stratum == 'empty':
        return r.choice(EMPTIES)
    if stratum == 'whole':
        return _inf_pair(r) + _inf_pair(r)
    if stratum == 'halfline':
        a = V.pair('moderate')
        return (a + _inf_pair(r)) if r.random() < 0.5 else (_inf_pair(r) + a)
    if stratum == 'point':
        a = V.pair(r.choice(['moderate', 'wide', 'zero']))
        if a[0] == 0:
            return (a[0], a[1], -0.0 if r.random() < 0.5 else 0.0, -0.0 if r.random() < 0.5 else 0.0)
        return state_of(value(a), value(a), V.F)
    if stratum == 'zerobound':
        z = (V.head('zero'), V.head('zero'))
        other = r.choice([V.pair('moderate', False), _inf_pair(r), V.pair('wide', False)])
        return (other + z) if r.random() < 0.5 else (z + other)
    if stratum == 'omega':
        return interval(V, V.pair('omega', False), r.choice([V.pair('omega', False), V.pair('moderate'), _inf_pair(r)]))
    if stratum == 'subnormal':
        return interval(V, V.pair('subnormal'), V.pair(r.choice(['subnormal', 'moderate'])))
    if stratum == 'crossnear':
        return V.pair('tiny', False) + V.pair('tiny', False)
    if stratum == 'wide':
        return interval(V, V.pair('wide'), V.pair('wide'))
    if stratum == 'limbs':
        # bounds whose second limbs are as large as they get, near a power of two
        F = V.F
        h = math.ldexp(1.0, r.randint(-30, 30)) * r.choice([1, -1])
        a = (h, -float(gap_below(h, F) - Fraction(F.ulp(gap_below(h, F)))))
        h2 = F.next_up(h) if r.choice([INF, -INF]) > 0 else F.next_down(h)
        b = (h2, V.low(h2))
        return interval(V, a, b)
    return interval(V, V.pair('moderate'), V.pair('moderate'))


def cancelling(V, x):
    """A state near -x: sums and differences with x cancel their heads."""
    r, F = V.rng, V.F
    if x[0] != x[0] or math.isinf(x[0]) or math.isinf(x[2]):
        return random_state(V, 'uniform')
    lo, hi = -value((x[2], x[3])), value((x[0], x[1]))
    for _ in range(50):
        # (binary64: d below the sum of the heads by 2^30 to 2^110)
        d = Fraction(r.choice([0, 1, -1])) * Fraction(abs(x[0]) + abs(x[2]) + F.eta) / 2 ** r.randint(F.p - 23, 2 * F.p + 4)
        s = state_of(-hi + d, -lo + d * Fraction(r.random()), F)
        if s is not None and value((s[0], s[1])) >= -value((s[2], s[3])):
            return s
    return random_state(V, 'uniform')


def random_default(V, stratum):
    """A canonical default interval of two limbs (xl0, xl1, xu0, xu1): each bound a pair (a0, a1) with
    a0 = RN(a0 + a1), an infinity followed by a zero; the empty set ((+inf, +0), (-inf, +0))."""
    r = V.rng
    if stratum == 'empty':
        return (INF, 0.0, -INF, 0.0)
    if stratum == 'whole':
        return (-INF, r.choice([0.0, -0.0]), INF, r.choice([0.0, -0.0]))
    for _ in range(100):
        a, b = default_pair(V, stratum), default_pair(V, stratum)
        if stratum == 'halfline':
            b = (r.choice([INF, -INF]), 0.0)
        va, vb = dvalue(a), dvalue(b)
        if va > vb:
            a, b, va, vb = b, a, vb, va
        if va != INF and vb != -INF:
            return a + b
    raise AssertionError('no default interval')


def dvalue(p):
    return p[0] if math.isinf(p[0]) else Fraction(p[0]) + Fraction(p[1])


def default_pair(V, stratum):
    r, F = V.rng, V.F
    kind = {'wide': 'wide', 'subnormal': 'subnormal', 'omega': 'omega', 'crossnear': 'tiny',
            'zerobound': 'zero', 'point': 'moderate'}.get(stratum, 'moderate')
    a = V.head(kind)
    if r.random() < 0.3 or a == 0 or a != a:
        return (a, r.choice([0.0, -0.0]))
    for _ in range(20):
        b = math.ldexp(r.randrange(1 << (F.p - 1), 1 << F.p), math.frexp(a)[1] - F.p - r.randint(1, 60) - (F.p - 1))
        b = -b if r.random() < 0.5 else b
        if b != 0 and F.exact(b) and F.near(Fraction(a) + Fraction(b)) == a:
            return (a, b)
    return (a, 0.0)


def special_numbers(F=F64):
    """The special numbers of the format F (binary64: 2^1000 the large one)."""
    return [0.0, -0.0, 1.0, -1.0, INF, -INF, math.nan, F.max, -F.max, F.eta, -F.eta, 0.5, -2.5, 2.0 ** (F.emax - 24)]


SPECIAL_NUMBERS = special_numbers()


def special_states(F=F64):
    """The special states of the format F: the empty set in three of its forms, the whole line, the
    zeros, points, half-lines from zero and from one, the bounded intervals of +-Omega, the narrowest
    around zero, and bounds whose second limbs are not zero (the largest one below 1 among them)."""
    s = [EMPTIES[0], EMPTIES[4], EMPTIES[8], (INF, 0.0, INF, 0.0), (INF, -0.0, INF, -0.0),
         (0.0, 0.0, -0.0, 0.0), (0.0, -0.0, 0.0, -0.0), (-0.0, 0.0, -0.0, -0.0)]
    one = (1.0, 0.0)
    pairs = {
        'one': one, 'one-': (1.0, -2.0 ** -60), 'edge': (1.0, -(2.0 ** -F.p - 2.0 ** (1 - 2 * F.p))),
        'mone': (-1.0, 0.0), 'mone-': (-1.0, -2.0 ** -70), 'zero': (0.0, 0.0), 'mzero': (-0.0, -0.0),
        'max': (F.max, 0.0), 'mmax': (-F.max, 0.0), 'inf': (INF, 0.0), 'eta': (F.eta, 0.0), 'meta': (-F.eta, 0.0),
        'big': (2.0 ** (F.emax - 24), -2.0 ** (F.emax - 84)), 'three': (3.0, -2.0 ** (1 - F.p)), 'half': (0.5, 0.0),
    }
    bounds = [('one', 'one'), ('one-', 'mone'), ('edge', 'mone-'), ('one', 'mone'), ('inf', 'zero'),
              ('zero', 'inf'), ('inf', 'mone'), ('mone', 'inf'), ('max', 'mmax'), ('max', 'max'), ('mmax', 'inf'),
              ('eta', 'eta'), ('eta', 'meta'), ('big', 'three'), ('three', 'half'), ('half', 'mone'),
              ('inf', 'max')]
    for u, n in bounds:
        st = pairs[u] + pairs[n]
        if value((st[0], st[1])) >= -value((st[2], st[3])):
            s.append(st)
    return s


def special_defaults(F=F64):
    return [(INF, 0.0, -INF, 0.0), (-INF, 0.0, INF, 0.0), (-INF, 0.0, -3.0, 2.0 ** -55), (-INF, 0.0, 0.0, 0.0),
            (2.0, -2.0 ** -54, INF, 0.0), (0.0, 0.0, 0.0, 0.0), (-1.0, 0.0, 0.0, 0.0), (0.0, 0.0, 1.0, 2.0 ** -53),
            (1.0, 0.0, 1.0, 0.0), (F.max, 0.0, F.max, 0.0), (-F.max, 0.0, F.max, 0.0), (F.eta, 0.0, F.eta, 0.0),
            (-F.eta, 0.0, F.eta, 0.0), (1 + 2.0 ** (1 - F.p), 2.0 ** (-2 * F.p), 1 + 2.0 ** (2 - F.p), 0.0),
            (-0.0, 0.0, -0.0, -0.0)]


def one_limb_state(V, stratum):
    """A canonical state of one limb (u, n) of V's format, from the one-limb tests' strata."""
    W = U1C.Values(interp.parse_format(V.F.name), V.rng)
    u, n = U1C.random_state(W, stratum if stratum in U1C.STRATA else 'uniform')
    return [interp.format_limb(u), interp.format_limb(n)]


def limb(x):
    return 'nan' if x != x else x.hex() if not math.isinf(x) else ('inf' if x > 0 else '-inf')


def memory(st):
    """The input limbs of a state (uh, ul, nh, nl) in memory order: uh nh ul nl."""
    return [st[0], st[2], st[1], st[3]]


def inputs_of(k, V, stratum):
    """The input limbs (text) of one random case of k, in the kernel's order."""
    r = V.rng
    if k.name == 'upward_make_2':
        if stratum in ('uniform', 'point', 'wide'):
            a, b = sorted([V.number(), V.number()], key=lambda x: (x != x, x))
            return [limb(a), limb(b)]
        return [limb(V.number()), limb(V.number())]
    if k.name == 'upward_from_upward1_2':
        return one_limb_state(V, stratum)
    if k.name == 'upward_from_interval_2':
        return [limb(x) for x in random_default(V, stratum)]
    out, states = [], []
    for i in range(len(k.pair_inputs) // 2):
        if i == 1 and stratum == 'cancel':
            states.append(cancelling(V, states[0]))
        else:
            states.append(random_state(V, stratum if i == 0 or r.random() < 0.5 else r.choice(STRATA[:-2])))
    for st in states:
        out += memory(st)
    first = states[0] if states else None
    while len(out) < len(k.input_limbs):
        if first and r.random() < 0.3 and first[0] == first[0] and not math.isinf(first[0]):
            t = r.choice([first[0], -first[2], V.F.next_up(first[0]), V.F.next_down(-first[2])])
        else:
            t = V.number()
        out.append(t)
    return [x if isinstance(x, str) else limb(x) for x in out]


def special_inputs(k, F=F64):
    numbers = special_numbers(F)
    if k.name == 'upward_make_2':
        return [[limb(a), limb(b)] for a in numbers for b in numbers]
    if k.name == 'upward_from_upward1_2':
        return [[interp.format_limb(u), interp.format_limb(n)] for u, n in U1C.special_states(interp.parse_format(F.name))]
    if k.name == 'upward_from_interval_2':
        return [[limb(x) for x in d] for d in special_defaults(F)]
    groups = [[memory(s) for s in special_states(F)] for _ in range(len(k.pair_inputs) // 2)]
    groups += [[[t] for t in numbers] for _ in range(len(k.input_limbs) - 4 * len(groups))]
    out = [[]]
    for g in groups:
        out = [a + b for a in out for b in g]
    return [[x if isinstance(x, str) else limb(x) for x in case] for case in out]


def request(name, values, tag, F=F64):
    return ' '.join([name, F.name] + values) + f' #{tag}'


# ---------------------------------------------------------------------------------------------
# Compositions (gen/tests/upward2_compositions.inc): kernels forced inline into one function, an
# exact kernel's output (the kernels printed with no barrier, and upward_make_2, with none on its
# outputs) or the program's own product given to a kernel that rounds. The runner completes them as
# kernels; here the interpreter runs them kernel by kernel, the program's products rounded in the
# composition's mode, and the lines must be the same byte for byte: a compiler that fused or
# reassociated an operation across the kernels would change some of them.

COMPOSITIONS_INC = os.path.join(common.TESTS, 'upward2_compositions.inc')
COMPOSITION = re.compile(r'^KAIRN_UPWARD2_COMPOSITION\((\w+),\s*"(\w+)",\s*"(\w+)",\s*\'(\w)\',\s*"([\w ]+)",\s*(\d+),\s*(\d+),',
                         re.M)
NC = common.size(150, 3000)         # random requests per composition
SPECIAL_COMBINATIONS = 300          # at most, per composition: every combination of special operands, or a sample


def composition_table():
    """{name: (input kinds, output kinds, rounding, kernels called, the program's products, how many
    of them it negates)} of gen/tests/upward2_compositions.inc."""
    with open(COMPOSITIONS_INC, encoding='utf-8') as f:
        text = f.read()
    return {m[0]: (m[1], m[2], m[3], m[4].split(), int(m[5]), int(m[6])) for m in COMPOSITION.findall(text)}


def _make_of(i):
    return lambda K, U, x: K('upward_make_2', [U.mul(x[i], x[i + 1]), U.mul(x[i + 2], x[i + 3])])


# name: (operand groups, model). Groups: S a state (its four limbs as stored), O a state of one limb,
# N a number, B the two bounds given to upward_make_2. The model runs the kernels one by one (K) and
# the program's own operations (U.mul, rounded in the composition's mode; U.neg).
COMPOSITIONS = {
    'compose_neg_add': ('SS', lambda K, U, x: K('upward_add_2', K('upward_neg_2', x[0:4]) + x[4:8])),
    'compose_neg_sub': ('SS', lambda K, U, x: K('upward_sub_2', x[4:8] + K('upward_neg_2', x[0:4]))),
    'compose_neg_mul': ('SS', lambda K, U, x: K('upward_mul_2', K('upward_neg_2', x[0:4]) + x[4:8])),
    'compose_neg_mul_sel2': ('SS', lambda K, U, x: K('upward_mul_sel2_2', x[0:4] + K('upward_neg_2', x[4:8]))),
    'compose_neg_mul_special': ('SS', lambda K, U, x: K('upward_mul_special_2', K('upward_neg_2', x[0:4]) + x[4:8])),
    'compose_neg_sqr': ('S', lambda K, U, x: K('upward_sqr_2', K('upward_neg_2', x[0:4]))),
    'compose_neg_add_num': ('SN', lambda K, U, x: K('upward_add_num_2', K('upward_neg_2', x[0:4]) + x[4:5])),
    'compose_neg_mul_num': ('SN', lambda K, U, x: K('upward_mul_num_2', K('upward_neg_2', x[0:4]) + x[4:5])),
    'compose_neg_width': ('S', lambda K, U, x: K('upward_width_2', K('upward_neg_2', x[0:4]))),
    'compose_neg_radius': ('S', lambda K, U, x: K('upward_radius_2', K('upward_neg_2', x[0:4]))),
    'compose_neg_to_interval': ('S', lambda K, U, x: K('upward_to_interval_2', K('upward_neg_2', x[0:4]))),
    'compose_from1_add': ('OS', lambda K, U, x: K('upward_add_2', K('upward_from_upward1_2', x[0:2]) + x[2:6])),
    'compose_from1_mul': ('SO', lambda K, U, x: K('upward_mul_2', x[0:4] + K('upward_from_upward1_2', x[4:6]))),
    'compose_from1_sqr': ('O', lambda K, U, x: K('upward_sqr_2', K('upward_from_upward1_2', x[0:2]))),
    'compose_from1_mul_num': ('ON', lambda K, U, x: K('upward_mul_num_2', K('upward_from_upward1_2', x[0:2]) + x[2:3])),
    'compose_to1_from1_mul': ('SS', lambda K, U, x: K('upward_mul_2', K('upward_from_upward1_2',
                                                                         K('upward_to_upward1_2', x[0:4])) + x[4:8])),
    'compose_make_add': ('BS', lambda K, U, x: K('upward_add_2', K('upward_make_2', x[0:2]) + x[2:6])),
    'compose_make_sub': ('BS', lambda K, U, x: K('upward_sub_2', x[2:6] + K('upward_make_2', x[0:2]))),
    'compose_make_mul': ('BS', lambda K, U, x: K('upward_mul_2', K('upward_make_2', x[0:2]) + x[2:6])),
    'compose_make_mul_sel2': ('BS', lambda K, U, x: K('upward_mul_sel2_2', x[2:6] + K('upward_make_2', x[0:2]))),
    'compose_make_mul_special': ('BS', lambda K, U, x: K('upward_mul_special_2', K('upward_make_2', x[0:2]) + x[2:6])),
    'compose_make_sqr': ('B', lambda K, U, x: K('upward_sqr_2', K('upward_make_2', x[0:2]))),
    'compose_make_add_num': ('BN', lambda K, U, x: K('upward_add_num_2', K('upward_make_2', x[0:2]) + x[2:3])),
    'compose_make_mul_num': ('BN', lambda K, U, x: K('upward_mul_num_2', K('upward_make_2', x[0:2]) + x[2:3])),
    'compose_make_width': ('B', lambda K, U, x: K('upward_width_2', K('upward_make_2', x[0:2]))),
    'compose_make_radius': ('B', lambda K, U, x: K('upward_radius_2', K('upward_make_2', x[0:2]))),
    'compose_prod_make_add': ('NNNNS', lambda K, U, x: K('upward_add_2', _make_of(0)(K, U, x) + x[4:8])),
    'compose_prod_make_mul': ('NNNNS', lambda K, U, x: K('upward_mul_2', _make_of(0)(K, U, x) + x[4:8])),
    'compose_prod_make_sqr': ('NNNN', lambda K, U, x: K('upward_sqr_2', _make_of(0)(K, U, x))),
    'compose_negprod_make_mul': ('NNNNS', lambda K, U, x: K('upward_mul_2', K('upward_make_2', [
        U.neg(U.mul(x[0], x[1])), U.mul(x[2], x[3])]) + x[4:8])),
    'compose_prod_make_neg_mul': ('NNNNS', lambda K, U, x: K('upward_mul_2', K('upward_neg_2', _make_of(0)(K, U, x))
                                                             + x[4:8])),
    'compose_prod_from1_add': ('NNNNS', lambda K, U, x: K('upward_add_2', K('upward_from_upward1_2', [
        U.mul(x[0], x[1]), U.mul(x[2], x[3])]) + x[4:8])),
    'compose_prod_from1_mul': ('NNNNS', lambda K, U, x: K('upward_mul_2', K('upward_from_upward1_2', [
        U.mul(x[0], x[1]), U.mul(x[2], x[3])]) + x[4:8])),
    'compose_prod_add_num': ('SNN', lambda K, U, x: K('upward_add_num_2', x[0:4] + [U.mul(x[4], x[5])])),
    'compose_negprod_mul_num': ('SNN', lambda K, U, x: K('upward_mul_num_2', x[0:4] + [U.neg(U.mul(x[4], x[5]))])),
    'compose_negnum_mul_num': ('SN', lambda K, U, x: K('upward_mul_num_2', x[0:4] + [U.neg(x[4])])),
    'compose_make_prod': ('BN', lambda K, U, x: [U.mul(K('upward_make_2', x[0:2])[1], x[2])]),
    'compose_add_neg_mul': ('SS', lambda K, U, x: K('upward_mul_2', K('upward_neg_2', K('upward_add_2', x[0:8])) + x[0:4])),
    'compose_mul_neg_add': ('SS', lambda K, U, x: K('upward_add_2', K('upward_neg_2', K('upward_mul_2', x[0:8])) + x[4:8])),
    'compose_add_positive': ('SS', lambda K, U, x: K('upward_positive_2', K('upward_add_2', x[0:8]))),
    'compose_sub_negative': ('SS', lambda K, U, x: K('upward_negative_2', K('upward_sub_2', x[0:8]))),
    'compose_mul_zero': ('SS', lambda K, U, x: K('upward_zero_2', K('upward_mul_2', x[0:8]))),
    'compose_sqr_empty': ('S', lambda K, U, x: K('upward_empty_2', K('upward_sqr_2', x[0:4]))),
    'compose_mul_to1': ('SS', lambda K, U, x: K('upward_to_upward1_2', K('upward_mul_2', x[0:8]))),
    'compose_bounds_make_mul': ('SS', lambda K, U, x: K('upward_mul_2', K('upward_make_2', K('upward_bounds_2', x[0:4]))
                                                       + x[4:8])),
    # Stage S1: abs and is_common, exact kernels without a barrier, on results that round.
    'compose_add_abs': ('SS', lambda K, U, x: K('upward_abs_2', K('upward_add_2', x[0:8]))),
    'compose_mul_common': ('SS', lambda K, U, x: K('upward_common_2', K('upward_mul_2', x[0:8]))),
}


class _Program:
    """The program's own operations in a composition: a product rounded in its mode, a negation
    (counted when it negates a product the program computed)."""

    def __init__(self, f, rounding):
        self.f, self.rounding, self.products, self.negated, self._made = f, rounding, 0, 0, []

    def mul(self, a, b):
        self.products += 1
        z = interp.mul_ru(self.f, a, b) if self.rounding == 'u' else interp.mul(self.f, a, b)
        self._made.append(z)
        return z

    def neg(self, a):
        self.negated += any(a is z for z in self._made)
        return interp.neg(a)


def run_composition(m, f, name, ins, table=None):
    """(outputs, the kernels called in order, the program's products, how many of them it negated)
    of a composition, kernel by kernel on the interpreter."""
    table = table or composition_table()
    called = []

    def K(kernel, args):
        called.append(kernel)
        return list(m.run(kernel, f, args))
    U = _Program(f, table[name][2])
    return COMPOSITIONS[name][1](K, U, list(ins)), called, U.products, U.negated


def complete_composition(m, line, f, table):
    fields = line.split(' ')
    if fields[-1].startswith('#'):
        fields = fields[:-1]
    name = fields[0]
    ins_k, outs_k = table[name][:2]
    ins = [interp.parse_mask(t) if k == 'm' else interp.parse_limb(t) for t, k in zip(fields[2:], ins_k)]
    out = run_composition(m, f, name, ins, table)[0]
    return line + ' -> ' + ' '.join(interp.format_mask(v) if k == 'm' else interp.format_limb(v)
                                    for v, k in zip(out, outs_k))


def composition_inputs(groups, V, stratum):
    """The input limbs (text) of one random case of a composition of these operand groups."""
    r, out, first = V.rng, [], None
    for g in groups:
        if g == 'S':
            if first is not None and stratum == 'cancel':
                st = cancelling(V, first)
            else:
                st = random_state(V, stratum if first is None or r.random() < 0.5 else r.choice(STRATA[:-2]))
            first = st if first is None else first
            out += [limb(x) for x in memory(st)]
        elif g == 'O':
            out += one_limb_state(V, stratum)
        elif g == 'N':
            out.append(limb(V.number()))
        else:
            a, b = V.number(), V.number()
            if stratum in ('uniform', 'point', 'wide'):
                a, b = sorted([a, b], key=lambda x: (x != x, x))
            out += [limb(a), limb(b)]
    return out


def composition_specials(groups, rng, F=F64):
    """Special operands of a composition in the format F: every combination of the special states and
    numbers of its groups, or SPECIAL_COMBINATIONS of them drawn at random."""
    f = interp.parse_format(F.name)
    numbers = special_numbers(F)
    choices = {'S': [[limb(x) for x in memory(s)] for s in special_states(F)],
               'O': [[interp.format_limb(u), interp.format_limb(n)] for u, n in U1C.special_states(f)],
               'N': [[limb(t)] for t in numbers],
               'B': [[limb(a), limb(b)] for a in numbers for b in numbers]}
    total = math.prod(len(choices[g]) for g in groups)
    if total <= SPECIAL_COMBINATIONS:
        out = [[]]
        for g in groups:
            out = [a + b for a in out for b in choices[g]]
        return out
    return [[x for g in groups for x in rng.choice(choices[g])] for _ in range(SPECIAL_COMBINATIONS)]


def requests(seed):
    """Every request of the comparison, in each format of FORMATS (binary64, then binary32): N random
    cases per kernel, the strata in turn, then the special operands; then NC random cases of each
    composition and its special operands."""
    lines = []
    for F in FORMATS:
        for name, k in family().items():
            V = Values(random.Random(seeded(seed, F, name)), F)
            strata = U1C.MAKE_STRATA if name == 'upward_make_2' else STRATA
            for i in range(N):
                s = strata[i % len(strata)]
                lines.append(request(name, inputs_of(k, V, s), f'{s}:{i}', F))
            for i, ins in enumerate(special_inputs(k, F)):
                lines.append(request(name, ins, f'special:{i}', F))
        for name, (groups, _) in COMPOSITIONS.items():
            V = Values(random.Random(seeded(seed, F, name)), F)
            for i in range(NC):
                s = STRATA[i % len(STRATA)]
                lines.append(request(name, composition_inputs(groups, V, s), f'{s}:{i}', F))
            for i, ins in enumerate(composition_specials(groups, random.Random(seeded(seed, F, name, 'special')), F)):
                lines.append(request(name, ins, f'special:{i}', F))
    return lines


def _complete(job):
    form, lines = job
    m = interp.Machine(common.kernels(), **MACHINE_FORMS[form])
    formats, table = {}, composition_table()

    def complete(line):
        if not line.startswith('compose_'):
            return interp.complete(m, line, formats)
        fmt = line.split(' ', 2)[1]
        if fmt not in formats:
            formats[fmt] = interp.parse_format(fmt)
        return complete_composition(m, line, formats[fmt], table)
    return [complete(line) for line in lines]


def interpret(lines, form):
    """The interpreter's completions of the lines in the machine forms of the header's form, in
    parallel."""
    step = max(1, len(lines) // (4 * common.JOBS) + 1)
    parts = [lines[i:i + step] for i in range(0, len(lines), step)]
    return [x for part in common.pool().map(_complete, [(form, p) for p in parts]) for x in part]


# ---------------------------------------------------------------------------------------------
# The builds.

def configurations(compilers, levels=('-O2', '-O3')):
    """(label, command without the source) of every build of the comparison."""
    out = []
    forms = [[], ['-DKAIRN_UPWARD_FORM=KAIRN_UPWARD_FORM_NUMBERS']]
    isas = [[], ['-mavx2']] if X86 else [[]]
    for cxx in compilers:
        for level in levels:
            for c in ('off', 'on', 'fast'):
                for form in forms:
                    for isa in (isas if not form else [[]]):
                        flags = [level, f'-ffp-contract={c}', '-frounding-math'] + form + isa
                        out.append((f'{cxx} {" ".join(flags)}', [cxx] + BASE + flags))
        if U1C.is_clang(cxx):
            flags = ['-O2', '-ffp-contract=fast', '-DNDEBUG']
            out.append((f'{cxx} {" ".join(flags)} (no -frounding-math: the barriers alone)', [cxx] + BASE + flags))
    return out


@unittest.skipUnless(COMPILERS, 'no C++ compiler (set KAIRN_GEN_CXX)')
class Compiled(unittest.TestCase):
    """Every form of every kernel, bit for bit the interpreter's."""

    @classmethod
    def setUpClass(cls):
        cls.lines = requests(0)
        forms = ('NEON', 'NUMBERS') if ARM else ('SSE2',)
        cls.want = {form: interpret(cls.lines, form) for form in forms}
        cls.want.setdefault('NUMBERS', cls.want.get('SSE2'))
        # The build without -frounding-math runs every line but those of the compositions in which the
        # program computes a product of its own in a scope: that is the program's code, which the
        # environment requires to be compiled with the options (docs/concepts/upward.md); without them
        # a compiler may compute it as in rounding to nearest (Clang 18 on x86-64 computed the program's
        # -(a * b) rounded upward as (-a) * b, -RD(ab)), whatever the kernels' barriers do.
        table = composition_table()
        cls.kept = [i for i, line in enumerate(cls.lines)
                    if not (line.startswith('compose_') and table[line.split(' ', 1)[0]][4])]
        cls.builds = U1C.Builds('upward2-runner', configurations(COMPILERS), [RUNNER])

    def test_the_builds_compile(self):
        failed = [f'{label}:\n{err[-3000:]}' for (label, _), (status, err) in zip(self.builds.configs,
                                                                                 self.builds.results) if status]
        self.assertEqual(failed, [])

    def test_every_form_is_the_interpreters(self):
        failures, seen = [], set()
        for i, (label, cmd) in enumerate(self.builds.configs):
            if self.builds.results[i][0]:
                continue
            kept = range(len(self.lines)) if '-frounding-math' in cmd else self.kept
            text = '\n'.join(self.lines[j] for j in kept) + '\n'
            status, out, err = self.builds.run(i, '', ['--describe'])
            self.assertEqual(status, 0, err)
            words = out.split()
            desc = dict(zip(words[0::2], words[1::2]))
            for args in ([], ['--arrays']):
                status, out, err = self.builds.run(i, text, args)
                if status:
                    failures.append(f'{label} {" ".join(args)}: exit {status}: {err[-2000:]}')
                    continue
                seen.add((desc['form'], desc['arrays'] if args else 'none'))
                want = self.want[desc['form']]
                diff = U1C.differences([want[j] for j in kept], out)
                if diff:
                    failures.append(f'{label} {" ".join(args)} (form {desc["form"]}, arrays {desc["arrays"]}):'
                                    '\n         ' + '\n         '.join(diff))
        self.assertEqual(failures, [], '\n'.join(failures[:10]))
        native = 'SSE2' if X86 else 'NEON' if ARM else None
        if native:
            self.assertIn((native, 'none'), seen)
            self.assertIn(('NUMBERS', 'none'), seen)
            self.assertIn(('NUMBERS', 'LOOP'), seen)
            self.assertIn((native, 'AVX2' if X86 else 'NEON'), seen)
            if X86:
                self.assertIn(('SSE2', 'LOOP'), seen)

    def test_the_self_check(self):
        # The stored results of the self-check of two limbs, double and float, in every build that has
        # the options.
        failures = []
        for i, (label, cmd) in enumerate(self.builds.configs):
            if self.builds.results[i][0] or '-frounding-math' not in cmd:
                continue
            status, out, err = self.builds.run(i, '', ['--self-check'])
            if status or out.strip() != 'ok':
                failures.append(f'{label}: exit {status}: {out.strip()} {err[-500:]}')
        self.assertEqual(failures, [])

    def test_the_requests_reach_every_stratum(self):
        tags = {line.rsplit('#', 1)[1].split(':')[0] for line in self.lines}
        self.assertEqual(tags, set(STRATA) | set(U1C.MAKE_STRATA) | {'special'})
        # in each format, every kernel and composition
        names = {(line.split(' ', 2)[0], line.split(' ', 2)[1]) for line in self.lines}
        self.assertEqual(names, {(n, F.name) for F in FORMATS for n in list(family()) + list(COMPOSITIONS)})
        # Every request is a canonical case: the interpreter's form of every input limb is its text, a
        # number of the request's format.
        firsts = [i for i, line in enumerate(self.lines) if ' binary32 ' in line][:1]
        for line in self.lines[:2000] + self.lines[firsts[0]:firsts[0] + 2000]:
            F = F64 if line.split(' ', 2)[1] == 'binary64' else F32
            for t in line.split(' ')[2:-1]:
                v = interp.parse_limb(t)
                if v[0] == interp.NUM:
                    self.assertTrue(F.exact(Fraction(float.fromhex(t))), line)


class Compositions(unittest.TestCase):
    """The compositions of gen/tests/upward2_compositions.inc: the same as the models here, and every
    kernel printed with no barrier on its outputs feeding every kernel that rounds."""

    @classmethod
    def setUpClass(cls):
        cls.table = composition_table()

    def test_the_file_and_the_models(self):
        # The same names; each model, run on a random case, calls the kernels the file names, in
        # order, computes the program's products it names, takes the file's inputs and gives its
        # outputs, of the kinds of the last kernel's.
        self.assertEqual(sorted(self.table), sorted(COMPOSITIONS))
        ks = common.kernels()
        m = interp.Machine(ks, **MACHINE_FORMS['SSE2'])
        f = interp.parse_format('binary64')
        for name, (groups, _) in COMPOSITIONS.items():
            ins_k, outs_k, rounding, kernels, products, negated = self.table[name]
            V = Values(random.Random(name))
            ins = [interp.parse_limb(t) for t in composition_inputs(groups, V, 'uniform')]
            self.assertEqual(len(ins), len(ins_k), name)
            out, called, n, neg = run_composition(m, f, name, ins, self.table)
            self.assertEqual(called, kernels, name)
            self.assertEqual((n, neg), (products, negated), name)
            # the outputs of the last kernel, or the program's product of one
            last = ks.upward2[called[-1]]
            if products == 0 or len(out) == len(last.output_kinds):
                self.assertEqual(outs_k, ''.join('m' if kind == ir.MASK else 'l' for kind in last.output_kinds), name)
            self.assertEqual(len(out), len(outs_k), name)
            self.assertEqual([isinstance(v, bool) for v in out], [k == 'm' for k in outs_k], name)
            self.assertEqual(rounding, 'n' if any(ks.upward2[k].rounding == ir.NEAREST for k in called) else 'u', name)

    def test_every_output_without_a_barrier_feeds_every_kernel_that_rounds(self):
        # The outputs of upward_neg_2 and upward_make_2 (no barrier on them) feed every kernel that
        # rounds and reads a state (upward_make_2 not the conversion to the default type, which runs
        # outside a scope); upward_from_upward1_2's the sum, the product, the square and the product
        # by a number; the predicates and the conversion to one limb read a result that rounds; the
        # program's product reaches upward_make_2, upward_from_upward1_2 and a number operand.
        ks = common.kernels()
        fam = ks.upward2
        pairs = {(a, b) for _, _, _, kernels, *_ in self.table.values() for a, b in zip(kernels, kernels[1:])}
        rounding = {n for n, k in fam.items() if upward2_cpp._rounds(k) and k.pair_inputs}
        self.assertEqual(rounding, {'upward_add_2', 'upward_sub_2', 'upward_mul_2', 'upward_mul_sel2_2',
                                    'upward_mul_special_2', 'upward_sqr_2', 'upward_add_num_2', 'upward_mul_num_2',
                                    'upward_width_2', 'upward_radius_2', 'upward_to_interval_2'})
        for r in rounding:
            self.assertIn(('upward_neg_2', r), pairs, r)
            if r != 'upward_to_interval_2':
                self.assertIn(('upward_make_2', r), pairs, r)
        for r in ('upward_add_2', 'upward_mul_2', 'upward_sqr_2', 'upward_mul_num_2'):
            self.assertIn(('upward_from_upward1_2', r), pairs, r)
        bare = {n for n, k in fam.items() if upward2_cpp.Shape(k, fam).exact}
        readers = {b for a, b in pairs if a in rounding}
        self.assertEqual(bare - readers - {'upward_from_upward1_2'}, set())
        with_products = {k[0] for _, _, _, k, p, _ in self.table.values() if p}
        self.assertEqual(with_products, {'upward_make_2', 'upward_from_upward1_2', 'upward_add_num_2',
                                         'upward_mul_num_2'})


# ---------------------------------------------------------------------------------------------
# The printers.

class Printers(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.text = upward2_cpp.header(common.kernels())

    def signed(self, name):
        """(signature, body) of every one-register and two-number function named `name`: SSE2 for
        double and for float, NEON for each, the two numbers for each."""
        return re.findall(rf'\nKAIRN_GEN_FORCEINLINE void {name}(\([^\n]*)\n(.*?)\n\}}', self.text, re.S)

    def test_the_mark(self):
        ks = common.kernels()
        for text in (self.text, upward2_cpp.runner_table(ks)):
            first = ' '.join(line[2:].strip() for line in text.split('\n')[:8] if line.startswith('//'))
            self.assertIn(upward.MARK, first)

    def test_the_barriers(self):
        # The pin on the first pair input exactly in the kernels that round; a barrier on every
        # other input used and on every output that is a number or a register, in every form.
        ks = common.kernels()
        for name, k in family().items():
            rounds = upward2_cpp._rounds(k)
            functions = self.signed(name)
            self.assertEqual(len(functions), 6, name)       # SSE2, NEON, numbers; double, then float
            sh = upward2_cpp.Shape(k, ks.upward2)
            for signature, body in functions:
                numbers = 'numbers<' in signature
                if sh.exact:
                    # moves, comparisons and selections only: no barrier at all
                    self.assertNotIn('KAIRN_DETAIL_UPWARD_', body, name)
                    continue
                # (a kernel that rounds with no pair input, upward_from_interval_2, has none: the
                # rule of the one-limb printer; the pin is the barrier itself on GCC and Clang)
                self.assertEqual('KAIRN_DETAIL_UPWARD_PIN' in body, rounds and sh.first is not None, name)
                for g in upward2_cpp._groups(k, 'output'):
                    if g.kind == ir.MASK:
                        continue
                    if sh.bare_outputs:
                        # exact, its sign changes zero clears: no barrier on an output
                        for v in (g.name, *g.limbs):
                            self.assertNotIn(f'KAIRN_DETAIL_UPWARD_BARRIER({v}_o);', body, name)
                        continue
                    if g.name in k.pair_outputs:
                        if numbers:
                            for v in g.limbs:
                                self.assertIn(f'KAIRN_DETAIL_UPWARD_BARRIER({v}_o);', body, name)
                        else:
                            self.assertIn(f'KAIRN_DETAIL_UPWARD_BARRIER({g.name}_o);', body, name)
                    else:
                        for v in g.limbs:
                            self.assertIn(f'KAIRN_DETAIL_UPWARD_BARRIER({v}_o);', body, name)
                for g in upward2_cpp._groups(k, 'input'):
                    if g.kind == ir.MASK:
                        continue
                    used = [v for v in g.limbs if v in sh.used_inputs]
                    first = rounds and g.name == next(iter(k.pair_inputs), None)
                    how = 'PIN' if first else 'BARRIER'
                    if g.name in k.pair_inputs and not numbers:
                        self.assertEqual(f'KAIRN_DETAIL_UPWARD_{how}({g.name});' in body, bool(used), (name, g.name))
                    else:
                        for v in g.limbs:
                            self.assertEqual(f'KAIRN_DETAIL_UPWARD_{how}({v});' in body, v in used, (name, v))

    def test_the_exact_kernels(self):
        # The kernels printed without barriers: the predicates and the exact moves, none that rounds.
        ks = common.kernels()
        exact = {name for name, k in family().items() if upward2_cpp.Shape(k, ks.upward2).exact}
        # Stage S1: and upward_abs_2 and upward_common_2, which compare and select only (the
        # other exact kernels of stage S1 negate the lower bounds to compare them, and have barriers).
        self.assertEqual(exact, {'upward_empty_2', 'upward_positive_2', 'upward_negative_2', 'upward_zero_2',
                                 'upward_neg_2', 'upward_to_upward1_2', 'upward_from_upward1_2',
                                 'upward_abs_2', 'upward_common_2'})
        for name in exact:
            self.assertFalse(upward2_cpp._rounds(family()[name]), name)
        # The kernels whose outputs alone have none: exact, every sign change a zero clear.
        bare = {name for name, k in family().items() if upward2_cpp.Shape(k, ks.upward2).bare_outputs}
        self.assertEqual(bare, {'upward_make_2'})

    def test_a_barrier_on_every_product_that_feeds_a_sum(self):
        # Rule U8: every product of the listing that rules.contraction_products lists (one that
        # reaches a sum through select or copy), behind a barrier in every form, so that no compiler
        # contracts it with the sum.
        ks = common.kernels()
        for name, k in family().items():
            products = {p for p, _ in rules.contraction_products(k, ks.upward2)}
            own = {st.dsts[0] for st in k.body if not st.is_call}
            sh = upward2_cpp.Shape(k, ks.upward2)
            for signature, body in self.signed(name):
                numbers = 'numbers<' in signature
                for p in products & own:
                    target = p if numbers or p not in sh.lane else sh.reg[sh.lane[p][0]]
                    self.assertIn(f'KAIRN_DETAIL_UPWARD_BARRIER({target});', body, (name, p))

    def test_one_operation_per_pair_line(self):
        # In a register form each pair line of add_ru, sub_ru, mul_ru, fma_ru, fms_ru, max_nl and
        # min_nl is one intrinsic (straight printing: one function, each line once), for double and
        # for float (the functions in the order of signed(): SSE2 double, SSE2 float, NEON double,
        # NEON float).
        ops = {'add_ru': ('_mm_add_pd', 'vaddq_f64'), 'sub_ru': ('_mm_sub_pd', 'vsubq_f64'),
               'mul_ru': ('_mm_mul_pd', 'vmulq_f64'), 'fma_ru': ('_mm_fmadd_pd', 'vfmaq_f64(c'),
               'fms_ru': ('_mm_fmsub_pd', 'vfmaq_f64(vnegq_f64'), 'max_nl': ('_mm_max_pd', 'vmaxnmq_f64'),
               'min_nl': ('_mm_min_pd', 'vminnmq_f64')}
        floats = {'_mm_add_pd': '_mm_add_ps', '_mm_sub_pd': '_mm_sub_ps', '_mm_mul_pd': '_mm_mul_ps',
                  '_mm_fmadd_pd': '_mm_fmadd_ps', '_mm_fmsub_pd': '_mm_fmsub_ps', '_mm_max_pd': '_mm_max_ps',
                  '_mm_min_pd': '_mm_min_ps', 'vaddq_f64': 'vadd_f32', 'vsubq_f64': 'vsub_f32', 'vmulq_f64': 'vmul_f32',
                  'vfmaq_f64(c': 'vfma_f32(c', 'vfmaq_f64(vnegq_f64': 'vfma_f32(vneg_f32', 'vmaxnmq_f64': 'vmaxnm_f32',
                  'vminnmq_f64': 'vminnm_f32'}
        for name, k in family().items():
            if name in upward2_cpp.BRANCHED:
                continue
            bodies = [b for _, b in self.signed(name)][:4]
            for op, (x86, arm) in ops.items():
                n = sum(1 for s0, _ in k.pair_lines() if s0.op == op)
                for i, body in enumerate(bodies):
                    spelled = x86 if i < 2 else arm
                    if i % 2:
                        spelled = floats[spelled]
                    if spelled.endswith('(c'):
                        fma = spelled[:-2]
                        got = len(re.findall(rf'{fma}\((?!vneg)', body))
                    else:
                        got = body.count(spelled + '(')
                    self.assertEqual(got, n, (name, op, i))

    def test_float_computes_in_float(self):
        # The functions of float compute in float: no operation, type or constant of double in them
        # (FMA of float operands, fmaf's one rounding; nothing through double).
        for name in family():
            for signature, body in self.signed(name):
                if not any(t in signature for t in ('__m128 ', 'float32x2_t', 'numbers<float>')):
                    continue
                for word in ('double', '_pd(', '_f64', '_u64', '_s64', '_epi64', '0x7ff0', '0x7fef', '0x8000000000000000', 'fma_up(double'):
                    self.assertNotIn(word, body, (name, signature[:60]))

    def test_the_operations_of_the_table(self):
        # FMINNM and FMAXNM on arm64, never FMIN or FMAX; the tests of the sign as tests of the bits;
        # the two numbers' minimum a < b ? a : b; for double and for float.
        for word in ('vminq_f64', 'vmaxq_f64', 'vmin_f32', 'vmax_f32', 'vminq_f32', 'vmaxq_f32'):
            self.assertNotIn(word, self.text)
        for word in ('vcleq_f64(', 'vcle_f32(', 'vcleq_f32('):
            self.assertNotIn(word, self.text.split('namespace detail')[0])
        for word in ('vclezq_s64(vreinterpretq_s64_f64(', 'vcltzq_s64(vreinterpretq_s64_f64(',
                     'vclez_s32(vreinterpret_s32_f32(', 'vcltz_s32(vreinterpret_s32_f32('):
            self.assertIn(word, self.text)
        numbers = [b for name in family() for s, b in self.signed(name) if 'numbers<' in s]
        mins = [m for b in numbers for m in re.findall(r'= (\w+) > (\w+) \? (\w+) : (\w+);', b)]
        self.assertTrue(mins)
        for a, b, c, d in mins:
            self.assertEqual({a, b}, {c, d})

    def test_msvc_is_refused(self):
        self.assertIn('#if defined(_MSC_VER) && !defined(__clang__)\n#error', self.text)

    def test_the_bounds_structs(self):
        # proved for float as for double: every minimum precision is at most 24 (the statements hold
        # at binary32, which the audit checks)
        for name, k in family().items():
            self.assertLessEqual(k.min_precision or 1, 24, name)
            for t in ('double', 'float'):
                self.assertIn(f'template <> struct {name}<{t}> {{ static constexpr bool proved = '
                              f'{"true" if k.ieee_status == "proved" else "false"}; }};', self.text)

    def test_the_self_check_cases(self):
        # The self-check has its cases for double and for float, each operand a number of the type's
        # format, the cases of float those of double's kinds.
        for name, k in family().items():
            for t, F in (('double', F64), ('float', F32)):
                ops = upward2_cpp._selftest_operands(k, t)
                self.assertTrue(ops, (name, t))
                for case in ops:
                    for x in case:
                        if x is not None and x == x and not math.isinf(x):
                            self.assertTrue(F.exact(Fraction(x)), (name, t, x))
                self.assertIn(f'inline const char* {name}_{t}() noexcept', self.text)
                self.assertIn(f'inline const char* {name}_{t}_literal() noexcept', self.text)


class Formats(unittest.TestCase):
    def test_the_roundings_and_the_neighbours(self):
        # Each format's roundings and neighbours, at the largest number and the smallest subnormal:
        # the nearest rounding overflows to an infinity from the midpoint above the largest number
        # on (a sum of the random requests near it, full.crosscheck.compiled.upward2), as IEEE's.
        for F in FORMATS:
            M, u = Fraction(F.max), Fraction(F.ulp(F.max))
            self.assertEqual(F.near(M + u / 4), F.max)
            self.assertEqual(F.near(M + u / 2), INF)
            self.assertEqual(F.near(-M - u / 2), -INF)
            self.assertEqual(F.near(M + u), INF)
            self.assertEqual(F.up(M + u / 4), INF)
            self.assertEqual(F.up(-M - u / 4), -F.max)
            self.assertEqual(F.near(Fraction(F.eta) / 2), 0.0)
            self.assertEqual(F.near(Fraction(F.eta) * 3 / 4), F.eta)
            self.assertEqual(F.next_up(F.max), INF)
            self.assertEqual(F.next_down(F.eta), 0.0)
            self.assertEqual(F.next_down(1.0), 1 - 2.0 ** -F.p)
            self.assertEqual(F.next_up(1.0), 1 + 2.0 ** (1 - F.p))
            self.assertTrue(F.exact(F.max) and not F.exact(M + u) and F.exact(F.eta)
                            and not F.exact(Fraction(F.eta) / 2))


if __name__ == '__main__':
    unittest.main()
