"""The C++ kernels printed from the description of the round-up interval for any number of limbs
(include/kairn/gen/upward_generic.hpp, which kairn/upward_k.hpp ships; docs/developer/design/
upward-k.md, "Any number of limbs"), compiled at K = 2..8 and compared with the networks of
upward_k.py at K limbs run by the interpreter (upward_k.listing_at).

One class per K (TemplateK2 .. TemplateK8), each with builds of its own (the runner,
gen/tests/upward_generic_runner.cpp, compiled with -DUG_K=K by each compiler of $KAIRN_GEN_CXX, at -O2
with -ffp-contract=off and at -O3 with -ffp-contract=fast, both with -frounding-math), so that the
compile time of the large K is spread (--shard) and each K reports alone (QUICK_K: the largest K of the
quick tier). Every build runs, for every
kernel (add, sub, neg, add_num, mul, mul_num, sqr, mul_special), random canonical operands of
test_upward4.Gen at K limbs (states of every kind, numbers and their specials), the products' operands
near overflow and the sums' deep cancellations (from K = 4, precision 8), in:
- binary64 and binary32, the register form (RegOps, RegOpsF: SSE2 with FMA, or NEON; binary32 in
  lanes 0 and 1 of an SSE register, or a NEON register of two floats) and the two-number form
  (NumbersOps), under the rounding mode upward;
- the small formats of gen/tests/upward_generic_tiny.hpp (emulated, rounding upward in software),
  the two-number form;
each line bit for bit the interpreter's on the listing at K in the machine forms of the policy (the
register form's: x86 MINPD, MAXPD, CMPLEPD; arm64 FMINNM, FMAXNM, a test of the sign bit). The sum and
the product with a number compute with actual +0 limbs: bit for bit the listings traced with the
constant +0 (listing_at(..., folded=False)), and by value and state the folded ones.

At K = 4 the runner also runs the shipped kernels of include/kairn/upward4.hpp (the form the build
chooses) on the binary64 requests of the register form: the template's lines are theirs, bit for bit
(add_num and mul_num by value and state: the shipped ones are the folded networks).
"""
import math
import os
import random
import subprocess
import time
import unittest
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction

import common
from kairn_gen import interp, ir, upward_k

import test_upward_cxx as U1C
import test_upward2_cxx as U2C
import test_upward4 as T4

COMPILERS = U2C.COMPILERS
X86, ARM = U2C.X86, U2C.ARM
RUNNER = os.path.join(common.TESTS, 'upward_generic_runner.cpp')
INCLUDES = ['-I', os.path.join(common.ROOT, 'include'), '-I', common.TESTS]
BUILDS = [['-O2', '-ffp-contract=off', '-frounding-math'], ['-O3', '-ffp-contract=fast', '-frounding-math']]
# The largest K of the quick runs: the classes of larger K run with --full only. Every K is quick
# since the compile-time fix of step G4b (experiments/upward-generic/GENERATOR.md, "Compile time").
QUICK_K = 8
N = common.size(40, 1000)        # random cases per kernel, format and form
EXTRA = common.size(12, 200)     # edge and deep cases per kernel and format, where they apply
OPS = ('add', 'sub', 'neg', 'add_num', 'mul', 'mul_num', 'sqr', 'mul_special')
TWO = ('add', 'sub', 'mul', 'mul_special')
NUMBER = ('add_num', 'mul_num')
TINY = ((3, 8), (5, 16), (8, 20), (11, 21))   # (p, emax) of tiny.hpp
REGISTER = 'NEON' if ARM else 'SSE2'
MACHINES = {'register': U2C.MACHINE_FORMS[REGISTER], 'numbers': U2C.MACHINE_FORMS['NUMBERS']}
INF, NUM, NAN = interp.INF, interp.NUM, interp.NAN
PZERO = (NUM, False, 0, 0)


def tiny_format(p, emax):
    """tiny.hpp's format (p, emax) in the interpreter's notation: fp:p:emin:(emax - p), emin = 3 - emax - p."""
    return f'fp:{p}:{3 - emax - p}:{emax - p}'


def runs():
    """(format, form) of every run."""
    out = [('binary64', 'register'), ('binary64', 'numbers'), ('binary32', 'register'), ('binary32', 'numbers')]
    return out + [(tiny_format(p, e), 'numbers') for p, e in TINY]


def kernel_at(op, k, folded=True):
    return ir.parse_kernel(upward_k.listing_at(f'upward_{op}_{k}', folded), f'<upward_{op}_{k}>')


def input_order(op, k):
    """The runner's order of the inputs: x pair by pair, then y, then t."""
    names = [f'x{b}{i}' for i in range(k) for b in 'un']
    if op in TWO:
        names += [f'y{b}{i}' for i in range(k) for b in 'un']
    if op in NUMBER:
        names.append('t')
    return names


# ---------------------------------------------------------------------------------------------
# Operands: test_upward4's, at K limbs

def bounds(s, k):
    """The limbs of state s bound by bound (the upper bound's, then the negated lower bound's)."""
    return [f'{s}u{i}' for i in range(k)] + [f'{s}n{i}' for i in range(k)]


def random_case(op, k, G, rnd):
    """Random canonical states of k limbs for x (and y), a random number t: {input: value}."""
    given = {}
    for s in ('x', 'y') if op in TWO else ('x',):
        U, Nb = G.state(rnd, k)
        given.update(zip(bounds(s, k), U + Nb))
    if op in NUMBER:
        given['t'] = G.number(rnd)
    return given


def edge_operands(G, rnd, square, k):
    """test_upward4.edge_operands at k limbs: two upper bounds with heads p0, q0 > 0, p0 q0 at most
    pred(Omega) and close to it, the later limbs mostly the farthest."""
    f = G.f
    top = T4.exact(interp.pred(G.g, interp.largest(f, False)))
    while True:
        if square:
            p0 = T4.floor_number(f, Fraction(math.isqrt(int(top * 2 ** 200)), 2 ** 100))
            q0 = p0
        else:
            p0 = interp.canon(False, (1 << (f.p - 1)) | rnd.getrandbits(f.p - 1) if f.p > 1 else 1,
                              rnd.randint(f.qmin, f.qmax))
            q0 = T4.floor_number(f, top / T4.exact(p0))
        if p0 is None or q0 is None:
            continue
        for _ in range(rnd.choice((0, 0, 0, 1, 2))):
            q0 = interp.pred(G.g, q0)
            if square:
                p0 = q0
        if q0[0] != NUM or q0[1] or q0[2] == 0:
            continue
        P, Q = [p0], [q0]
        for _ in range(k - 1):
            P.append(G.later(P[-1], rnd, far=0.7, zero=0.05))
            Q.append(G.later(Q[-1], rnd, far=0.7, zero=0.05))
        return P, (P if square else Q)


def edge_other(G, rnd, B, sign, k):
    while True:
        O = G.bound(rnd, k)
        if O[0][0] != NUM:
            continue
        if sign == 0 and T4.value(O) >= 0 or sign != 0 and T4.value(O) <= 0 and -T4.value(O) <= T4.value(B):
            return O


def edge_case(kn, G, rnd, k, i):
    """test_upward4.edge_cases' case i at k limbs: the lanes of each kind in turn."""
    square = kn.name.startswith('upward_sqr_')
    P, Q = edge_operands(G, rnd, square, k)
    kind = i % 4
    if square:
        sign = (1, -1, 0, 0)[kind]
        O = edge_other(G, rnd, P, sign, k)
        U, Nb = (P, O) if sign >= 0 else (O, P)
        return dict(zip(bounds("x", k), U + Nb))
    sx, sy = ((1, 1), (-1, -1), (1, -1), (0, 0))[kind]
    X = (P, edge_other(G, rnd, P, sx, k))
    Y = (Q, edge_other(G, rnd, Q, sy, k))
    if kind == 2:
        Y = (Y[1], Y[0])
    if kind == 1:
        X, Y = (X[1], X[0]), (Y[1], Y[0])
    given = dict(zip(bounds("x", k), X[0] + X[1]))
    given.update(zip(bounds("y", k), Y[0] + Y[1]))
    return given


def deep_case(kn, f, rnd, k, i):
    """test_upward4.deep_cases' family (four limbs, from precision 8) padded with +0 to k >= 4 limbs."""
    lo, hi = max(f.qmin + 6 * f.p + 10, -300), min(f.qmax + f.p - 4, 300)
    s = rnd.randint(lo, hi) if i or not lo <= 0 <= hi else 0
    xu, yu = T4.deep_pair(f.p, s)
    pad = [PZERO] * (k - 4)
    xu, yu = xu + pad, yu + pad
    far = [T4.num(Fraction(2) ** (s + 2))] + [PZERO] * (k - 1)
    if kn.name.startswith('upward_sub_'):
        given = dict(zip(bounds("x", k), xu + far))
        given.update(zip(bounds("y", k), far + yu))
    else:
        given = dict(zip(bounds("x", k), xu + far))
        given.update(zip(bounds("y", k), yu + far))
    return given


def cases(op, k, fmt):
    """The operands of kernel op at k limbs in format fmt: {input: value}."""
    kn = kernel_at(op, k)
    f = interp.parse_format(fmt)
    G = T4.Gen(f)
    rnd = random.Random(f'upward generic {op} {k} {fmt}')
    out = [random_case(op, k, G, rnd) for _ in range(N)]
    if op in ('mul', 'sqr'):
        out += [edge_case(kn, G, rnd, k, i) for i in range(EXTRA)]
    lo, hi = max(f.qmin + 6 * f.p + 10, -300), min(f.qmax + f.p - 4, 300)
    if op in ('add', 'sub') and k >= 4 and f.p >= 8 and lo <= hi:
        out += [deep_case(kn, f, rnd, k, i) for i in range(EXTRA)]
    return out


# ---------------------------------------------------------------------------------------------
# The interpreter on the listings at K, in a pool of processes

_machines = {}


def _machine(k, form, folded):
    key = (k, form, folded)
    if key not in _machines:
        ks = {}
        for op in OPS:
            kn = kernel_at(op, k, folded or op not in NUMBER)
            ks[kn.name] = kn
        _machines[key] = interp.Machine(ks, **MACHINES[form])
    return _machines[key]


def _complete(job):
    """The interpreter's output limbs (text) of each case of a job (k, form, folded, fmt, op, inputs)."""
    k, form, folded, fmt, op, inputs = job
    m = _machine(k, form, folded)
    f = interp.parse_format(fmt)
    return [[interp.format_limb(v) for v in m.run(f'upward_{op}_{k}', f, [interp.parse_limb(t) for t in ins])]
            for ins in inputs]


def expect(jobs):
    """_complete of each job, in parallel (each job cut in pieces)."""
    pieces, where = [], []
    for j, job in enumerate(jobs):
        inputs = job[-1]
        step = max(1, len(inputs) // 8 + 1)
        for a in range(0, len(inputs), step):
            pieces.append(job[:-1] + (inputs[a:a + step],))
            where.append(j)
    out = [[] for _ in jobs]
    for j, part in zip(where, common.pool().map(_complete, pieces)):
        out[j] += part
    return out


def exact(v):
    return Fraction(v[2]) * Fraction(2) ** v[3] * (-1 if v[1] else 1)


def value_and_state(texts):
    """A state's bounds as extended values (the upper bound, the negated lower bound): an exact
    Fraction, 'inf', '-inf', 'nan' (an empty state's heads), or the limbs themselves if a later limb is
    not a number."""
    z = [interp.parse_limb(t) for t in texts]

    def bound(limbs):
        h = limbs[0]
        if h[0] == NAN:
            return 'nan'
        if h[0] == INF:
            return '-inf' if h[1] else 'inf'
        if any(v[0] != NUM for v in limbs):
            return tuple(texts)
        return sum((exact(v) for v in limbs), Fraction(0))
    return bound(z[0::2]), bound(z[1::2])


def canon(text):
    return interp.format_limb(interp.parse_limb(text))


def parse_line(line):
    """(the request, the output limbs as canonical text) of a completed line."""
    req, _, outs = line.partition(' -> ')
    return req, [canon(t) for t in outs.split()]


def requests_at(k, forms=None):
    """The requests at k limbs, (op, fmt, form, request line) each, and the interpreter's output limbs
    of each request line: on the listings traced with +0 (want), and on the folded listings of the
    kernels with a number (folded). forms: the forms to run (all of runs()' by default)."""
    requests, work = [], []
    for fmt, form in runs():
        if forms is not None and form not in forms:
            continue
        for op in OPS:
            order = input_order(op, k)
            kn = kernel_at(op, k)
            assert list(kn.input_limbs) == order, (op, kn.input_limbs)
            ins = [[interp.format_limb(c[v]) for v in order] for c in cases(op, k, fmt)]
            for x in ins:
                requests.append((op, fmt, form, f'{op} {fmt} {form} ' + ' '.join(x)))
            work.append((k, form, False, fmt, op, ins))
            if op in NUMBER:
                work.append((k, form, True, fmt, op, ins))
    done = expect(work)
    want, folded = {}, {}
    for job, outs in zip(work, done):
        k_, form, is_folded, fmt, op, ins = job
        for x, z in zip(ins, outs):
            key = f'{op} {fmt} {form} ' + ' '.join(x)
            (folded if is_folded else want)[key] = z
    return requests, want, folded


def differences(requests, want, folded, lines):
    """The lines of a runner that differ from the interpreter's, bit for bit (bad), and those of the
    kernels with a number that differ in value or state from the folded listings (bad_value), each
    (line, expected); a request echoed wrong is an AssertionError."""
    bad, bad_value = [], []
    for (op, fmt, form, req), line in zip(requests, lines):
        got_req, got = parse_line(line)
        if got_req != req:
            raise AssertionError(f'the runner answered {got_req!r} to {req!r}')
        if got != want[req]:
            bad.append((line, want[req]))
        if op in NUMBER and value_and_state(got) != value_and_state(folded[req]):
            bad_value.append((line, folded[req]))
    return bad, bad_value


class _Template:
    K = None

    @classmethod
    def setUpClass(cls):
        if not COMPILERS:
            raise unittest.SkipTest('no C++ compiler (set KAIRN_GEN_CXX)')
        if cls.K > QUICK_K and not common.FULL:
            raise unittest.SkipTest(f'K = {cls.K}: with --full only (QUICK_K)')
        k = cls.K
        d = common.scratch(f'upward-generic-k{k}')
        cls.builds = []
        jobs = []
        for cxx in COMPILERS:
            for flags in BUILDS:
                exe = os.path.join(d, f'runner{len(jobs)}')
                jobs.append((f'{cxx} {" ".join(flags)}',
                             [cxx] + U1C.BASE + flags + [f'-DUG_K={k}'] + INCLUDES + [RUNNER, '-o', exe], exe))

        def build(job):
            t0 = time.monotonic()
            status, err = U1C.compile_(job[1])
            return job[0], job[2], status, err, time.monotonic() - t0
        with ThreadPoolExecutor(max(1, min(common.JOBS, len(jobs)))) as ex:
            cls.builds = list(ex.map(build, jobs))
        # The requests and the interpreter's lines, once for every build.
        cls.requests, cls.want, cls.folded = requests_at(k)

    def run_build(self, exe, text):
        r = subprocess.run([exe], input=text, capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stderr[-2000:])
        return r.stdout.splitlines()

    def test_builds(self):
        """Every build compiles, warnings as errors (each build's time appended to the file
        $KAIRN_GEN_TIMES when set; the builds of one K run in parallel)."""
        if os.environ.get('KAIRN_GEN_TIMES'):
            with open(os.environ['KAIRN_GEN_TIMES'], 'a') as f:
                for label, exe, status, err, secs in self.builds:
                    f.write(f'K={self.K} {label}: {secs:.1f} s, status {status}\n')
        for label, exe, status, err, secs in self.builds:
            with self.subTest(build=label):
                self.assertEqual(status, 0, f'{label} ({secs:.0f} s): {err[-3000:]}')

    def test_the_listings(self):
        """Every build, every kernel, format and form: bit for bit the interpreter on the listing at K
        (add_num, mul_num: with +0 limbs; by value and state, the folded listing)."""
        text = ''.join(r[3] + '\n' for r in self.requests)
        for label, exe, status, err, secs in self.builds:
            if status != 0:
                continue
            lines = self.run_build(exe, text)
            self.assertEqual(len(lines), len(self.requests), label)
            bad, bad_value = differences(self.requests, self.want, self.folded, lines)
            with self.subTest(build=label):
                self.assertEqual(bad[:3], [],
                                 f'{len(bad)} of {len(lines)} lines differ from the listings at K={self.K}')
                self.assertEqual(bad_value[:3], [],
                                 f'{len(bad_value)} differ in value or state from the folded listings')


class _Shipped:
    def test_the_shipped_kernels(self):
        """K = 4, binary64: the shipped kernels' lines (include/kairn/upward4.hpp, the build's form)
        are the template's in the register form, bit for bit (add_num and mul_num by value and state)."""
        reqs = [r for r in self.requests if r[1] == 'binary64' and r[2] == 'register']
        text = ''.join(r[3] + '\n' for r in reqs)
        shipped_text = ''.join(r[3].replace(' register ', ' shipped ', 1) + '\n' for r in reqs)
        for label, exe, status, err, secs in self.builds:
            if status != 0:
                continue
            mine = self.run_build(exe, text)
            theirs = self.run_build(exe, shipped_text)
            bad = []
            for (op, *_), a, b in zip(reqs, mine, theirs):
                za, zb = parse_line(a)[1], parse_line(b)[1]
                if (value_and_state(za) != value_and_state(zb)) if op in NUMBER else (za != zb):
                    bad.append((a, b))
            with self.subTest(build=label):
                self.assertEqual(len(mine), len(reqs))
                self.assertEqual(bad[:3], [], f'{len(bad)} of {len(reqs)} differ from the shipped kernels')


class TemplateK2(_Template, unittest.TestCase):
    K = 2


class TemplateK3(_Template, unittest.TestCase):
    K = 3


class TemplateK4(_Template, _Shipped, unittest.TestCase):
    K = 4


class TemplateK5(_Template, unittest.TestCase):
    K = 5


class TemplateK6(_Template, unittest.TestCase):
    K = 6


class TemplateK7(_Template, unittest.TestCase):
    K = 7


class TemplateK8(_Template, unittest.TestCase):
    K = 8


if __name__ == '__main__':
    unittest.main()
