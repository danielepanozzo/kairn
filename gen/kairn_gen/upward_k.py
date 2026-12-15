"""The generic networks of the round-up interval of k limbs, and the listings of four limbs they
expand into (docs/developer/design/upward-k.md, "The networks", "The other kernels", "The invariant,
its test and its fallback", "The generator and the proofs").

The kernels of four limbs whose IEEE-model statement is proved are those of IEEE_THEOREMS, all 21
since version 0.7.0 (stage 1 of the design page's work breakdown, steps G5a and G5b); a kernel not
there would be UNVERIFIED. Their statements are generated (upward4.py) and judged by the oracle in
the tests (gen/tests/test_upward4.py).

The networks are written once, as functions of k over an interface of operations, as the probe's
experiments/upward-k/py/upk.py and py/mulfix.py write them (their sources are cited there and on the
design page; no code is taken from them): the blocks two_sum, fast_two_sum, two_sum_nonpos,
two_sum3; heads (two_sum's error, then the cascade of the experimental four-limb header); renorm
(repeated vector sums, Priest 1991, JMMP16); the sum add_k with m = k - 1 levels gathered exactly;
the repaired product mul_k (the probe's mul_kv with the flags ORDER and CHAINFIRST, the design
page's "The product's accuracy"); the test of the invariant and the guard (k - 2 renormalization
passes, then the two-limb normalization: decision 16); and the lexicographic maximum of two canonical
expansions. Every operation rounds upward (add_ru, sub_ru, mul_ru, fma_ru, fms_ru), so each network
is an upper bound for any inputs; the minimum and the maximum are min_nl and max_nl.

The kernels of four limbs are written once over the same interface (KERNELS, `kernel_*` below), lane
by lane: a state is k pair inputs (u_i, n_i), lane 0 its upper bound and lane 1 its lower bound
negated, and both lanes of an interval run the same network on their own operands, so that every
operation is one pair line of the listing. Their specials, the test and the guard are written here
too, once, after the two-limb listings' (gen/kernels/upward_*_2.kernel).

Two interfaces run them:
- Trace: writes the straight-line listing in the kernel format of ir.py (one pair line per operation
  on two lanes, one statement per operation on scalars); `listing(name)` is the text of
  gen/kernels/NAME.kernel, which is committed, and which `kairn-gen check` expands again and
  compares (build.py);
- Eval: evaluates the same code on a format of the interpreter with the interpreter's operations
  (interp.Machine), without any listing: the tests compare it with the interpreter on the listing.

A symbolic zero (ZERO) stands for an operand that is 0 on real numbers (the later limbs of a number
t taken as the expansion (t, 0, ..., 0)): an operation that is exact on real numbers when one
operand is zero is not written (add, sub, two_sum, fast_two_sum, two_sum_nonpos and two_sum3 with a
zero operand return the other one and zero errors; a product by zero is zero; fma with a zero
product is its addend), which is how the design page's sum and product with a number are traced
from add_k and mul_k ("The other kernels"). A zero that reaches any other operation is the constant
+0. Every such identity holds on real numbers for every value of the other operand.

Like every module that writes what the proofs are about, this one is trusted: its listings are
read by the Rocq printer and by the C++ printers as written, and the tests compare them with its
evaluation, with the interpreter and with the probe's reference implementation.
"""
from fractions import Fraction

from . import interp, upward

K = 4
MODULE = 'gen/kairn_gen/upward_k.py'


class _Zero:
    """The symbolic zero: 0 on real numbers, not written."""

    def __repr__(self):
        return 'ZERO'


ZERO = _Zero()


class Const:
    """A constant operand: 0 (+0), inf, max, nan or up(1/2)."""

    def __init__(self, name):
        self.name = name

    def __repr__(self):
        return f'Const({self.name})'


C0, CINF, CMAX, CNAN, CHALF = Const('0'), Const('inf'), Const('max'), Const('nan'), Const('up(1/2)')


class Pair:
    """A value of two lanes (lane 0, lane 1): in Trace two names, in Eval two values."""

    def __init__(self, u, n):
        self.u, self.n = u, n

    def lane(self, i):
        return Scalar(self.u if i == 0 else self.n)

    def swap(self):
        return Pair(self.n, self.u)

    def bcast(self, i):
        v = self.u if i == 0 else self.n
        return Pair(v, v)


class Scalar:
    """A value of one lane: a number or a mask."""

    def __init__(self, v):
        self.v = v


def _is_zero(a):
    return a is ZERO


def _is_pair(ops, args, dst):
    """An operation is a pair line when an operand is a pair, when its lanes differ, or when its
    result is named as a pair."""
    return any(isinstance(a, Pair) for a in args) or ops[0] != ops[1] or isinstance(dst, tuple)


# ---------------------------------------------------------------------------------------------
# The interfaces

class _Ops:
    """The operations, written once for both interfaces: the folds of the symbolic zero, then
    `_emit(op, args, dst)`, which Trace writes and Eval computes. `dst` names the result (an output
    of the kernel): a name, or (lane 0 name, lane 1 name) for a pair."""

    # Rounded upward.
    def add(self, a, b, dst=None):
        if _is_zero(b) and dst is None:
            return a
        if _is_zero(a) and dst is None:
            return b
        return self._emit('add_ru', (a, b), dst)

    def sub(self, a, b, dst=None):
        if _is_zero(b) and dst is None:
            return a
        return self._emit('sub_ru', (a, b), dst)

    def mul(self, a, b, dst=None):
        if (_is_zero(a) or _is_zero(b)) and dst is None:
            return ZERO
        return self._emit('mul_ru', (a, b), dst)

    def fma(self, a, b, c, dst=None):
        if dst is None and (_is_zero(a) or _is_zero(b)):
            return c
        if dst is None and _is_zero(c):
            return self.mul(a, b)
        return self._emit('fma_ru', (a, b, c), dst)

    def fms(self, a, b, c, dst=None):
        if dst is None and (_is_zero(a) or _is_zero(b)) and _is_zero(c):
            return ZERO
        if dst is None and _is_zero(c):
            return self.mul(a, b)
        return self._emit('fms_ru', (a, b, c), dst)

    # Exact.
    def min(self, a, b, dst=None):
        return self._emit('min_nl', (a, b), dst)

    def max(self, a, b, dst=None):
        return self._emit('max_nl', (a, b), dst)

    def abs(self, a, dst=None):
        return self._emit('abs', (a,), dst)

    def neg(self, a, dst=None):
        return self._emit('neg', (a,), dst)

    def copy(self, a, dst=None):
        return self._emit('copy', (a,), dst)

    def lt(self, a, b, dst=None):
        return self._emit('lt', (a, b), dst)

    def le(self, a, b, dst=None):
        return self._emit('le', (a, b), dst)

    def eq(self, a, b, dst=None):
        return self._emit('eq', (a, b), dst)

    def unord(self, a, b, dst=None):
        return self._emit('unord', (a, b), dst)

    def le0(self, a, dst=None):
        return self._emit('le0', (a,), dst)

    def and_(self, a, b, dst=None):
        return self._emit('and', (a, b), dst)

    def or_(self, a, b, dst=None):
        return self._emit('or', (a, b), dst)

    def not_(self, a, dst=None):
        return self._emit('not', (a,), dst)

    def sel(self, m, a, b, dst=None):
        return self._emit('select', (m, a, b), dst)

    def ge_abs(self, a, b):
        """|a| >= |b|: two absolute values and a comparison, all exact."""
        return self.le(self.abs(b), self.abs(a))

    def neg_lane(self, a, lane, dst=None):
        """The sign of one lane of a pair changed: copy | neg (lane 1) or neg | copy (lane 0)."""
        return self._emit2(('copy', 'neg') if lane == 1 else ('neg', 'copy'), (a,), dst)

    def comment(self, text):
        pass

    prefix = ''        # the stem of a candidate of the products, before every stem of its network
    k = None           # the number of limbs of the kernels run on this interface (None: K)

    def stem(self, s):
        pass

    def limbs(self):
        """The number of limbs of a state of the kernels run on this interface: K unless the
        interface was made for another number (Trace(k), Eval(..., k)); the kernels below are written
        once for every number of limbs, and only the descriptions of SPECS are those of K = 4."""
        return K if self.k is None else self.k

    # The inputs, by the names of the descriptions.
    def state(self, name, k=None):
        """The pair inputs of a state of k limbs (default: limbs()): name0 = nameu0 namen0, ..."""
        return [self.pair(f'{name}u{i}', f'{name}n{i}') for i in range(self.limbs() if k is None else k)]

    def pair(self, u, n):
        return Pair(self._input(u), self._input(n))

    def scalar(self, name):
        return Scalar(self._input(name))


class Trace(_Ops):
    """Writes the listing: statements as text, pair lines lane 0 on the left. Names are a stem, a
    counter of the stem and, in a pair line, the lane (u, n)."""

    def __init__(self, k=None):
        self.lines = []        # ('stmt', lane-0 text, lane-1 text or None) or ('comment', text)
        self.count = {}
        self._stem = 'v'
        self.taken = set()
        self.k = k

    def stem(self, s):
        self._stem = self.prefix + s

    def comment(self, text):
        self.lines.append(('comment', text))

    def _input(self, name):
        return name

    def _fresh(self):
        i = self.count.get(self._stem, 0) + 1
        self.count[self._stem] = i
        return f'{self._stem}{i}'

    def _name(self, dst, pair):
        if dst is not None:
            names = dst if pair else (dst,)
        else:
            base = self._fresh()
            names = (base + 'u', base + 'n') if pair else (base,)
        for n in names:
            if n in self.taken:
                raise ValueError(f'value {n} defined twice')
            self.taken.add(n)
        return names

    @staticmethod
    def _text(a, lane):
        if a is ZERO:
            return '0'
        if isinstance(a, Const):
            return '0' if a.name == '0' else f'const {a.name}'
        if isinstance(a, Pair):
            return Trace._text(a.u if lane == 0 else a.n, lane)
        if isinstance(a, Scalar):
            return a.v
        if isinstance(a, str):
            return a
        raise TypeError(f'operand {a!r}')

    def _emit(self, op, args, dst):
        return self._emit2((op, op), args, dst)

    def _emit2(self, ops, args, dst):
        pair = _is_pair(ops, args, dst)
        names = self._name(dst, pair)
        if pair:
            left = f'{names[0]} = {ops[0]}({", ".join(self._text(a, 0) for a in args)})'
            right = f'{names[1]} = {ops[1]}({", ".join(self._text(a, 1) for a in args)})'
            self.lines.append(('stmt', left, right))
            return Pair(names[0], names[1])
        self.lines.append(('stmt', f'{names[0]} = {ops[0]}({", ".join(self._text(a, 0) for a in args)})', None))
        return Scalar(names[0])

    def call(self, kernel, args, dsts):
        """A call of a kernel of the family: its outputs named dsts, in its output order."""
        for n in dsts:
            self.taken.add(n)
        text = f'({", ".join(dsts)}) = {kernel}({", ".join(self._text(a, 0) for a in args)})'
        self.lines.append(('stmt', text, None))
        return [Scalar(n) for n in dsts]

    def body(self):
        """The listing's body, its pair lines aligned."""
        width = max((len(t[1]) for t in self.lines if t[0] == 'stmt' and t[2] is not None), default=0)
        out = []
        for t in self.lines:
            if t[0] == 'comment':
                out.append(f'# {t[1]}')
            elif t[2] is None:
                out.append(t[1])
            else:
                out.append(f'{t[1].ljust(width)} | {t[2]}')
        return out


class Eval(_Ops):
    """Evaluates on a format of the interpreter, with the operations of `machine` (an
    interp.Machine, which also gives its machine forms of min_nl, max_nl, le0 and same)."""

    def __init__(self, machine, fmt, inputs, k=None):
        self.m, self.f, self.inputs = machine, fmt, dict(inputs)
        self.k = k

    def _input(self, name):
        return self.inputs[name]

    def _val(self, a, lane):
        if a is ZERO:
            return (interp.NUM, False, 0, 0)
        if isinstance(a, Const):
            return (interp.NUM, False, 0, 0) if a.name == '0' else self.m._const(self.f, a.name)
        if isinstance(a, Pair):
            return self._val(a.u if lane == 0 else a.n, lane)
        if isinstance(a, Scalar):
            return a.v
        return a

    def _emit(self, op, args, dst):
        return self._emit2((op, op), args, dst)

    def _emit2(self, ops, args, dst):
        pair = _is_pair(ops, args, dst)
        if pair:
            return Pair(*(self.m._op(ops[i], self.f, [self._val(a, i) for a in args], False) for i in (0, 1)))
        return Scalar(self.m._op(ops[0], self.f, [self._val(a, 0) for a in args], False))

    def call(self, kernel, args, dsts):
        fn, names, k = callee(kernel)
        sub = Eval(self.m, self.f, zip(names, [self._val(a, 0) for a in args]), k=k)
        return [Scalar(v) for v in flatten(sub, fn(sub))]


# ---------------------------------------------------------------------------------------------
# The blocks (docs/developer/design/upward-k.md, "The building blocks")

def two_sum(o, a, b):
    """s = RU(a + b) and the smaller of Knuth's two error terms, each rounded up."""
    if _is_zero(b):
        return a, ZERO
    if _is_zero(a):
        return b, ZERO
    s = o.add(a, b)
    t1 = o.add(o.sub(a, s), b)
    t2 = o.add(o.sub(b, s), a)
    return s, o.min(t1, t2)


def fast_two_sum(o, a, b):
    """s = RU(a + b) and RU(RU(a - s) + b): Dekker's Fast2Sum rounded upward."""
    if _is_zero(b):
        return a, ZERO
    if _is_zero(a):
        return b, ZERO
    s = o.add(a, b)
    return s, o.add(o.sub(a, s), b)


def two_sum_nonpos(o, a, b):
    """fast_two_sum(min, max): exact for a, b <= 0 (Upward2RealSum.v, two_sum_nonpos_exact)."""
    if _is_zero(b):
        return a, ZERO
    if _is_zero(a):
        return b, ZERO
    return fast_two_sum(o, o.min(a, b), o.max(a, b))


def two_sum3(o, a, b):
    """s = RU(a + b), r = RU(a - s), then fast_two_sum(r, b): the error of the sum as two numbers
    (the experimental renorm4_mul's idiom)."""
    s = o.add(a, b)
    r = o.sub(a, s)
    y, k = fast_two_sum(o, r, b)
    return s, y, k


def two_sum3_any(o, a, b):
    """two_sum3 after ordering the operands by magnitude (a comparison and two selects)."""
    if _is_zero(b):
        return a, ZERO, ZERO
    if _is_zero(a):
        return b, ZERO, ZERO
    m = o.ge_abs(a, b)
    return two_sum3(o, o.sel(m, a, b), o.sel(m, b, a))


def rusum_left(o, terms):
    """RU(RU(L0 + L1) + L2) ...: one number at least the sum of the list."""
    acc = terms[0]
    for t in terms[1:]:
        acc = o.add(acc, t)
    return acc


def rusum_bottom(o, terms):
    """The same from the last term up."""
    acc = terms[-1]
    for t in reversed(terms[:-1]):
        acc = o.add(acc, t)
    return acc


TOPS = {'two_sum': two_sum, 'fast_two_sum': fast_two_sum, 'two_sum_nonpos': two_sum_nonpos}


def heads(o, x0, y0, m):
    """s = RU(x0 + y0) and m numbers c_1..c_m whose sum is at least the error x0 + y0 - s: c_1 is
    two_sum's error, then the cascade with the operand a of the larger magnitude and the other b:
    n_1 = RU(RU(a - s) - c_1), c_2 = RU(b + n_1), n_2 = RU(n_1 - c_2), c_3 = RU(b + n_2), ..."""
    s, c1 = two_sum(o, x0, y0)
    cs = [c1]
    if m >= 2:
        big = o.ge_abs(x0, y0)
        a = o.sel(big, x0, y0)
        b = o.sel(big, y0, x0)
        n = o.sub(a, s)
        prev = c1
        for _ in range(2, m + 1):
            n = o.sub(n, prev)
            prev = o.add(b, n)
            cs.append(prev)
    return s, cs


def renorm(o, b, k, top='two_sum', lower='two_sum_nonpos', exact3=0):
    """k limbs from the list b of terms by repeated vector sums from the last term up: each pass
    makes one limb, its errors (at most zero) the next pass's terms; the pass that makes the last
    two limbs keeps no error (top(b0, the rounded-up sum of the rest)), so that the last pair is an
    upper pair for any inputs. The steps at positions 1..exact3 are two_sum3 (the product's)."""
    if k == 1:
        return [rusum_bottom(o, b)]
    if len(b) == 1:
        return [b[0]] + [ZERO] * (k - 1)
    if k == 2:
        w = rusum_bottom(o, b[1:])
        z0, z1 = TOPS[top](o, b[0], w)
        return [z0, z1]
    v = b[-1]
    errs = []
    for i in range(len(b) - 2, 0, -1):
        if i <= exact3:
            v, y, kk = two_sum3_any(o, b[i], v)
            errs += [kk, y]
        else:
            v, w = TOPS[lower](o, b[i], v)
            errs.append(w)
    z0, w1 = TOPS[top](o, b[0], v)
    errs.append(w1)
    errs.reverse()
    return [z0] + renorm(o, errs, k - 1, top='two_sum_nonpos')


# ---------------------------------------------------------------------------------------------
# The sum and the product, one lane each (both lanes at once on pairs)

def add_k_heads(o, x, y, m=None):
    """add_k and the heads' sum s0 (which the specials read): the sum of two expansions of k limbs,
    m levels gathered exactly (default k - 1). The design page's "The sum", steps 1 to 5."""
    k = len(x)
    if m is None:
        m = k - 1
    if k == 1:
        s = o.add(x[0], y[0])
        return s, [s]
    o.stem('hd')
    o.comment('the heads: two_sum and the cascade')
    s0, cs = heads(o, x[0], y[0], k - 1)
    o.stem('lm')
    o.comment('the later limbs: two_sum_nonpos, exact')
    S, E = [None] * k, [None] * k
    for i in range(1, k):
        S[i], E[i] = two_sum_nonpos(o, x[i], y[i])
    o.stem('lv')
    o.comment(f'the levels: 1 to {m} gathered by two_sum_nonpos, their errors carried one level down')
    carries = []
    t = [None] * (k + 1)
    for j in range(1, k):
        terms = [cs[j - 1], S[j]] + ([E[j - 1]] if j >= 2 else []) + carries
        if j <= m:
            acc = terms[0]
            carries = []
            for term in terms[1:]:
                acc, err = two_sum_nonpos(o, acc, term)
                carries.append(err)
            t[j] = acc
        else:
            t[j] = rusum_left(o, terms)
            carries = []
    t[k] = rusum_left(o, [E[k - 1]] + carries)
    o.stem('hs')
    o.comment('the head with level 1: two_sum')
    v, g = two_sum(o, s0, t[1])
    o.stem('rn')
    o.comment('the renormalization, two_sum at the top')
    return s0, renorm(o, [v, g] + t[2:k + 1], k)


def add_k(o, x, y, m=None):
    return add_k_heads(o, x, y, m)[1]


def mul_k_lead(o, P, Q):
    """mul_k and its leading product p (which the fix-up tests): the repaired product of two
    expansions of k limbs (the probe's mul_kv with ORDER and CHAINFIRST, py/mulfix.py), the design
    page's "The product", steps 1 to 6."""
    k = len(P)
    if k == 1:
        p = o.mul(P[0], Q[0])
        return p, [p]
    o.stem('pp')
    o.comment('the leading product and its error')
    p = o.mul(P[0], Q[0])
    ms = {j: [] for j in range(1, k + 1)}
    ps = {j: [] for j in range(1, k + 1)}
    es = {j: [] for j in range(1, k + 1)}
    es[1].append(o.fms(P[0], Q[0], p))
    o.comment(f'the products of levels 1 to {k - 2} and their errors')
    for j in range(1, k - 1):
        for i in range(0, j + 1):
            m_ = o.mul(P[i], Q[j - i])
            (ps if 0 < i < j else ms)[j].append(m_)
            es[j + 1].append(o.fms(P[i], Q[j - i], m_))
    o.stem('pc')
    o.comment(f'the chain of levels {k - 1} and below, from the lowest level up')
    pairs = [(i, lev - i) for lev in range(2 * (k - 1), k - 2, -1) for i in range(k - 1, -1, -1)
             if 0 <= lev - i < k]
    i0, j0 = pairs[0]
    chain = o.mul(P[i0], Q[j0])
    for (i, j) in pairs[1:]:
        chain = o.fma(P[i], Q[j], chain)
    o.stem('pl')
    o.comment('the levels: the products first, the errors apart, then the two; the last level the chain first')
    carries = []
    t = [None] * k
    for j in range(1, k):
        if j <= k - 2:
            nc = []
            pa = ms[j][0]
            for term in ms[j][1:]:
                pa, err = two_sum_nonpos(o, pa, term)
                nc.append(err)
            for term in ps[j]:
                if j <= k - 3:
                    pa, y_, k_ = two_sum3_any(o, pa, term)
                    nc += [y_, k_]
                else:
                    pa, err = two_sum(o, pa, term)
                    nc.append(err)
            terms = es[j] + carries
            ea = terms[0]
            for term in terms[1:]:
                ea, err = two_sum_nonpos(o, ea, term)
                nc.append(err)
            if not ps[j]:
                acc, err = two_sum_nonpos(o, pa, ea)
                nc.append(err)
            elif j <= k - 3:
                acc, y_, k_ = two_sum3_any(o, pa, ea)
                nc += [y_, k_]
            else:
                acc, err = two_sum(o, pa, ea)
                nc.append(err)
            t[j] = acc
            carries = nc
        else:
            t[j] = rusum_left(o, [chain] + es[j] + carries)
    o.stem('pr')
    o.comment('the renormalization, fast_two_sum at the top')
    return p, renorm(o, [p] + t[1:], k, top='fast_two_sum', lower='two_sum', exact3=k - 3)


def mul_k(o, P, Q):
    return mul_k_lead(o, P, Q)[1]


# ---------------------------------------------------------------------------------------------
# The invariant: its test, the guard, the lexicographic maximum

def tested(o, z):
    """The test of the invariant on every pair but the last (an upper pair by construction):
    RU(z_i + z_{i+1}) = z_i for i = 0..k-3, and of the results; one mask (per lane)."""
    ok = None
    for i in range(len(z) - 2):
        if _is_zero(z[i + 1]):
            continue                    # (z_i, 0) is an upper pair for every number z_i
        q = o.add(z[i], z[i + 1])
        e = o.eq(q, z[i])
        ok = e if ok is None else o.and_(ok, e)
    return ok


def fallback_two(o, z):
    """two_sum(z_0, the rounded-up sum of the rest), padded with zeros: canonical by construction."""
    h, l = two_sum(o, z[0], rusum_bottom(o, z[1:]))
    return [h, l] + [ZERO] * (len(z) - 2)


def materialize(z):
    """The limbs of an output: a symbolic zero becomes +0."""
    return [C0 if _is_zero(v) else v for v in z]


def guard(o, z, both, passes=None):
    """The guard of a result (decision 16): z where the test holds; otherwise, lane by lane, the first
    of up to `passes` renormalizations of it (renorm, two_sum at the top; default k - 2) that passes
    the test, else the two-limb normalization of the last. With `both`, the test of the two lanes is
    also one scalar mask, and z is selected by it first, so that the fast path is one select (the
    shape of a fix-up, which the C++ printers branch on)."""
    k = len(z)
    if passes is None:
        passes = max(1, k - 2)
    o.stem('gt')
    o.comment('the test of the invariant: RU(z_i + z_(i+1)) = z_i for every pair but the last')
    ok = tested(o, z)
    if ok is None:
        return materialize(z)
    okall = o.and_(ok.lane(0), ok.lane(1)) if isinstance(ok, Pair) and both else None
    o.stem('gp')
    o.comment(f'the guard (decision 16): up to {passes} renormalizations, then the two-limb normalization')
    tries = []
    w = z
    for _ in range(passes):
        w = renorm(o, w, k)
        tries.append((w, tested(o, w)))
    last = materialize(fallback_two(o, w))
    o.stem('gs')
    r = last
    for w, okw in reversed(tries):
        r = materialize(w) if okw is None else [o.sel(okw, a, b) for a, b in zip(materialize(w), r)]
    zm = materialize(z)
    r = [o.sel(ok, a, b) for a, b in zip(zm, r)]
    if okall is None:
        return r
    return [o.sel(okall, a, b) for a, b in zip(zm, r)]


def clamp(o, z, dst=None):
    """A head that is not finite and below Omega in magnitude (+inf, +-Omega, a NaN) gets zero later
    limbs: the state's form there, and a bound that is still an upper one (each later limb is at
    most zero)."""
    o.stem('cl')
    ma = o.abs(z[0])
    mk = o.lt(ma, CMAX)
    mb = o.not_(mk)
    return [z[0]] + [o.sel(mb, C0, v, dst=None if dst is None else dst[i + 1]) for i, v in enumerate(z[1:])]


def lexmax(o, a, b):
    """The greater of two canonical expansions: the lexicographic maximum of their limbs (the order
    of the values, the probe's lexlt_iff), compared by IEEE comparisons, which are exact and need no
    property of max_nl or same; equal lists give b."""
    k = len(a)
    o.stem('lx')
    o.comment('the lexicographic maximum: a > b at the first limb where they differ')
    gt = [o.lt(b[i], a[i]) for i in range(k)]
    eq = [o.eq(a[i], b[i]) for i in range(k - 1)]
    agt = gt[k - 1]
    for i in range(k - 2, -1, -1):
        agt = o.or_(gt[i], o.and_(eq[i], agt))
    return [o.sel(agt, a[i], b[i]) for i in range(k)]


# ---------------------------------------------------------------------------------------------
# The kernels of four limbs, over the interface (docs/developer/design/upward-k.md, "The other
# kernels"). Each returns its outputs in the order of its description's output groups: a Pair per
# output pair, a Scalar per number or mask.

def out_names(k=None, z='z'):
    """The names of the output pairs of a state of k limbs (default K)."""
    return [(f'{z}u{i}', f'{z}n{i}') for i in range(K if k is None else k)]


def _specials_sum(o, s0, g, dsts):
    """The sum's specials, as at two limbs: a heads' sum +inf makes the bound +inf; then a head that
    is a NaN, infinite or +-Omega gets zero later limbs (clamp)."""
    o.stem('sp')
    o.comment("the specials: a heads' sum +inf makes the bound +inf; a head that is NaN, infinite or +-MAX gets "
              'zero later limbs')
    si = o.eq(s0, CINF)
    h = o.sel(si, CINF, g[0], dst=dsts[0] if dsts else None)
    return clamp(o, [h] + g[1:], dst=dsts)


def kernel_add(o, y=None):
    """x + y: add_k on each lane, the guard, the specials."""
    x = o.state('x')
    y = o.state('y') if y is None else y
    s0, z = add_k_heads(o, x, y)
    g = guard(o, z, both=True)
    return _specials_sum(o, s0, g, out_names(o.limbs()))


def kernel_sub(o):
    """x - y: the sum on y's lanes exchanged (a swap of each register, exact)."""
    o.comment('x + (-y): the lanes of y exchanged, a swap of each register (exact)')
    return kernel_add(o, [p.swap() for p in o.state('y')])


def kernel_neg(o):
    o.comment('the lanes exchanged, limb by limb')
    return [o.copy(p.swap(), dst=d) for p, d in zip(o.state('x'), out_names(o.limbs()))]


def kernel_add_num(o, zero=ZERO):
    """x + t: add_k with y = (t, 0, ..., 0), traced with the operations on a zero left out; the
    select for a t that is not finite. With zero=C0 the later limbs of y are the constant +0 and
    no operation is left out (the network the generic Rocq model computes, which the tests compare
    with the template of experiments/upward-generic/printed)."""
    x = o.state('x')
    t = o.scalar('t')
    o.stem('tt')
    o.comment('[t, t] is the expansions (t, 0, 0, 0) and (-t, 0, 0, 0)')
    tt = o.neg_lane(t, 1)
    s0, z = add_k_heads(o, x, [tt] + [zero] * (o.limbs() - 1))
    g = guard(o, z, both=True)
    zs = _specials_sum(o, s0, g, None)
    o.stem('nf')
    o.comment('a t that is infinite or a NaN is the whole line: the result the whole line, or the empty set')
    ta = o.abs(t)
    ft = o.lt(ta, CINF)
    nf = o.not_(ft)
    wh = o.add(x[0], CINF)
    d = out_names(o.limbs())
    return [o.sel(nf, wh, zs[0], dst=d[0])] + [o.sel(nf, C0, v, dst=d[i + 1]) for i, v in enumerate(zs[1:])]


def _big(o, p, dst):
    """The scalar mask: a lane of the leading product p is not below Omega in magnitude (or a NaN)."""
    o.stem('g')
    ga = o.abs(p)
    gk = o.lt(ga, CMAX)
    gb = o.not_(gk)
    return o.or_(gb.lane(0), gb.lane(1), dst=dst)


def _product(o, P, Q, stem):
    """One candidate: mul_k on both lanes, the guard and the clamp; and the scalar mask of its
    leading products not below Omega."""
    outer, o.prefix = o.prefix, stem
    p, z = mul_k_lead(o, P, Q)
    big = _big(o, p, dst=stem + 'big')
    g = guard(o, z, both=True)
    c = clamp(o, g)
    o.prefix = outer
    return big, c


def _special_call(o, x, y):
    """upward_mul_special_k on x and y (each a list of k pairs, or of constants for a number's
    later limbs; k = 4: upward_mul_special_4): its outputs as pairs."""
    def lanes(p):
        return (p.lane(0), p.lane(1)) if isinstance(p, Pair) else (p, p)
    k = len(x)
    args = [a for p in x + y for a in lanes(p)]
    names = [n for i in range(k) for n in (f'su{i}', f'sn{i}')]
    outs = o.call(f'upward_mul_special_{k}', args, names)
    return [Pair(outs[2 * i].v, outs[2 * i + 1].v) for i in range(k)]


def kernel_mul(o):
    """x * y: the two-limb case table on the heads' signs, mul_k per lane, the guard and the clamp;
    where both operands contain zero, two candidates and their lexicographic maximum; the slow path
    where an operand is not bounded and nonempty or a leading product is not below Omega."""
    x, y = o.state('x'), o.state('y')
    o.comment('the signs of the heads: b <= 0 | a >= 0 and d <= 0 | c >= 0 (sign_ok)')
    sx = o.le0(x[0], dst=('bx', 'ax'))
    sy = o.le0(y[0], dst=('dy', 'cy'))
    bx, ax, dy, cy = sx.lane(0), sx.lane(1), sy.lane(0), sy.lane(1)
    o.comment('the cases of the two-limb table: x >= 0 first (x = [0, 0] counted so), then x <= 0; the same for y')
    nax = o.not_(ax, dst='nax')
    xneg = o.and_(bx, nax, dst='xneg')
    nbx = o.not_(bx, dst='nbx')
    xz = o.and_(nax, nbx, dst='xz')
    ncy = o.not_(cy, dst='ncy')
    yneg = o.and_(dy, ncy, dst='yneg')
    ndy = o.not_(dy, dst='ndy')
    yz = o.and_(ncy, ndy, dst='yz')
    o.stem('pa')
    o.comment('P: x where y >= 0, swap(x) where y <= 0; where 0 is inside y, dup0(x) for x >= 0 and dup1(x) for x <= 0')
    pa = [o.sel(ax, xi.bcast(0), xi.bcast(1)) for xi in x]
    o.stem('pb')
    pb = [o.sel(yneg, xi.swap(), a) for xi, a in zip(x, pa)]
    o.stem('pq')
    P = [o.sel(cy, xi, b) for xi, b in zip(x, pb)]
    o.stem('qa')
    o.comment('Q before its sign: y where x >= 0, swap(y) where x <= 0; where 0 is inside x, dup0(y) for y >= 0 and '
              'dup1(y) for y <= 0')
    qa = [o.sel(cy, yi.bcast(0), yi.bcast(1)) for yi in y]
    o.stem('qb')
    qb = [o.sel(xneg, yi.swap(), a) for yi, a in zip(y, qa)]
    o.stem('qc')
    qc = [o.sel(ax, yi, b) for yi, b in zip(y, qb)]
    o.comment('its sign: lane 1 negated where x and y have one sign each the same, lane 0 where they have opposite '
              'signs, each a sign change of one lane of an operand, exact')
    sap = o.and_(ax, cy, dst='sap')
    san = o.and_(xneg, yneg, dst='san')
    sa = o.or_(sap, san, dst='sa')
    sbp = o.and_(ax, yneg, dst='sbp')
    sbn = o.and_(xneg, cy, dst='sbn')
    sb = o.or_(sbp, sbn, dst='sb')
    o.stem('fa')
    fa = [o.neg_lane(q, 1) for q in qc]
    o.stem('fb')
    fb = [o.neg_lane(q, 0) for q in qc]
    o.stem('qd')
    qd = [o.sel(sb, b, q) for b, q in zip(fb, qc)]
    o.stem('qq')
    Q = [o.sel(sa, a, d) for a, d in zip(fa, qd)]
    o.comment('one candidate per lane')
    fbig, f = _product(o, P, Q, 'f')
    zz = o.and_(xz, yz, dst='zz')
    nzz = o.not_(zz, dst='nzz')
    fsmall = o.not_(fbig, dst='fsmall')
    ok = o.and_(nzz, fsmall, dst='ok')
    o.comment("the case of two operands containing zero in their interior: two candidates per lane, (ac | -ad) "
              "and (bd | -bc)")
    kbig, kc = _product(o, [xi.bcast(1) for xi in x], [yi.swap() for yi in y], 'k')
    hbig, hc = _product(o, [xi.bcast(0) for xi in x], y, 'h')
    khbig = o.or_(kbig, hbig, dst='khbig')
    khsmall = o.not_(khbig, dst='khsmall')
    okz = o.and_(zz, khsmall, dst='okz')
    zm = lexmax(o, kc, hc)
    o.comment('the slow path for every other case: an empty or unbounded operand, 0 times an infinity, an overflow')
    s = _special_call(o, x, y)
    o.stem('th')
    tz = [o.sel(okz, a, b) for a, b in zip(zm, s)]
    return [o.sel(ok, a, b, dst=d) for a, b, d in zip(f, tz, out_names(o.limbs()))]


def kernel_mul_special(o):
    """The slow path of the products: upward_mul_1 on the heads (gen/kernels/upward_mul_1.kernel,
    statement for statement, as upward_mul_special_2), padded with later limbs +0."""
    x, y = o.state('x'), o.state('y')
    o.comment('upward_mul_1, statement for statement, on (xu0, xn0) and (yu0, yn0)')
    ny = o.neg(y[0], dst=('nyu', 'nyn'))
    q1 = o.mul(x[0], y[0].bcast(0), dst=('q1u', 'q1n'))
    q2 = o.mul(x[0].swap(), y[0].bcast(1), dst=('q2u', 'q2n'))
    q3 = o.mul(x[0].swap(), ny.bcast(0), dst=('q3u', 'q3n'))
    q4 = o.mul(x[0], ny.bcast(1), dst=('q4u', 'q4n'))
    e1 = o.unord(q1, q1, dst=('e1u', 'e1n'))
    m1 = o.sel(e1, C0, q1, dst=('m1u', 'm1n'))
    m2 = o.max(q2, m1, dst=('m2u', 'm2n'))
    m3 = o.max(q3, m2, dst=('m3u', 'm3n'))
    m4 = o.max(q4, m3, dst=('m4u', 'm4n'))
    e = o.unord(x[0], y[0], dst=('eu', 'en'))
    d = out_names(o.limbs())
    z0 = o.sel(e, CNAN, m4, dst=d[0])
    o.comment('the later limbs: +0')
    return [z0] + [o.copy(Pair(C0, C0), dst=d[i]) for i in range(1, o.limbs())]


def kernel_mul_num(o, zero=ZERO):
    """x * t: mul_k with Q = (|t|, 0, ..., 0) traced with the operations on a zero left out, the
    lanes of x exchanged for t < 0; the guard and the clamp; the slow path with Interval(t). With
    zero=C0 the later limbs of Q are the constant +0 and no operation is left out (as
    kernel_add_num)."""
    x = o.state('x')
    t = o.scalar('t')
    o.comment('t < 0: the lanes of x exchanged')
    tneg = o.lt(t, C0, dst='tneg')
    o.stem('pr')
    P = [o.sel(tneg, xi.swap(), xi) for xi in x]
    ta = o.abs(t, dst='ta')
    ft = o.lt(ta, CINF, dst='ft')
    tz = o.eq(t, C0, dst='tz')
    nt = o.neg(t, dst='nt')
    mt = o.sel(tz, C0, nt, dst='mt')
    tu = o.sel(ft, t, CINF, dst='tu')
    tn = o.sel(ft, mt, CINF, dst='tn')
    o.comment('mul_k of P by (|t|, 0, 0, 0)')
    fbig, f = _product(o, P, [ta] + [zero] * (o.limbs() - 1), 'f')
    ok = o.not_(fbig, dst='ok')
    o.comment('the slow path: the product with Interval(t); ok is also false for every t infinite or a NaN, and '
              '0 times an infinity')
    s = _special_call(o, x, [Pair(tu.v, tn.v)] + [C0] * (o.limbs() - 1))
    return [o.sel(ok, a, b, dst=d) for a, b, d in zip(f, s, out_names(o.limbs()))]


def kernel_sqr(o):
    """x * x: mul_k of (M, m) by (M, -m), M the greater of the two bounds (the lexicographic maximum,
    in both lanes) and m: xn where a >= 0, xu where b <= 0, 0 otherwise (as sqr_r at two limbs);
    the guard and the clamp; the slow path."""
    x = o.state('x')
    o.comment('M = the greater of the expansions xu and xn, in both lanes')
    M = lexmax(o, x, [p.swap() for p in x])
    o.comment('the signs of the heads: b <= 0 | a >= 0 (sign_ok)')
    sz = o.le0(x[0], dst=('bz', 'az'))
    bz, az = sz.lane(0), sz.lane(1)
    o.stem('sh')
    o.comment('lane 1 of m: xn where a >= 0, otherwise xu where b <= 0, otherwise 0')
    sh = [o.sel(az, p, p.swap()) for p in x]
    keep = o.or_(az, bz, dst='keep')
    o.stem('kh')
    kh = [o.sel(keep, v, C0) for v in sh]
    o.comment('P = (M, m), Q = (M, -m): the mask of lane 1, (false, true)')
    ln = o.lt(Pair(CINF, C0), Pair(C0, CINF), dst=('lna', 'lnb'))
    o.stem('ph')
    P = [o.sel(ln, a, b) for a, b in zip(kh, M)]
    o.stem('qh')
    Q = [o.neg_lane(p, 1) for p in P]
    fbig, f = _product(o, P, Q, 'f')
    ok = o.not_(fbig, dst='ok')
    o.comment('the slow path: the product x x')
    s = _special_call(o, x, x)
    return [o.sel(ok, a, b, dst=d) for a, b, d in zip(f, s, out_names(o.limbs()))]


def kernel_width(o, half=False):
    """width(x): lane 0 of upward_add_k(x, -x) (k = 4: upward_add_4), its head after the guard;
    radius: RU(w / 2)."""
    x = o.state('x')
    k = o.limbs()
    o.comment('x + (-x): lane 0 of the sum is U + N, the width; its head is at least it')
    args = [a for p in x for a in (p.lane(0), p.lane(1))] + [a for p in x for a in (p.lane(1), p.lane(0))]
    names = [n for i in range(k) for n in (f'wu{i}', f'wn{i}')]
    w = o.call(f'upward_add_{k}', args, names)
    if half:
        return [o.mul(w[0], CHALF, dst='r')]
    return [o.copy(w[0], dst='w')]


def kernel_radius(o):
    return kernel_width(o, half=True)


def kernel_make(o):
    """[lo, hi] as an interval: make_r of two limbs, the later limbs zero (exact selects)."""
    lo, hi = o.scalar('lo'), o.scalar('hi')
    ok = o.le(lo, hi, dst='ok')
    nl = o.lt(lo, CINF, dst='nl')
    mi = o.neg(CINF, dst='mi')
    nu = o.lt(mi, hi, dst='nu')
    va = o.and_(ok, nl, dst='va')
    v = o.and_(va, nu, dst='v')
    rv = o.lt(hi, lo, dst='rv')
    lz = o.eq(lo, C0, dst='lz')
    nlo = o.neg(lo, dst='nlo')
    mlo = o.sel(lz, C0, nlo, dst='mlo')
    oh = o.sel(rv, CNAN, CINF, dst=('ohu', 'ohn'))
    ol = o.sel(rv, CNAN, C0, dst=('olu', 'oln'))
    d = out_names(o.limbs())
    o.comment('(hi, -lo): a make; the later limbs 0')
    return [o.sel(v, Pair(hi.v, mlo.v), oh, dst=d[0])] + [o.sel(v, C0, ol, dst=d[i]) for i in range(1, o.limbs())]


def kernel_from_upward1(o):
    x = o.pair('xu', 'xn')
    e = o.unord(x, x, dst=('eu', 'en'))
    d = out_names(o.limbs())
    o.comment('a NaN stays (the empty set), otherwise +0')
    return [o.copy(x, dst=d[0])] + [o.sel(e, x, C0, dst=d[i]) for i in range(1, o.limbs())]


def kernel_to_upward1(o):
    o.comment('the heads')
    return [o.copy(o.state('x')[0], dst=('zu', 'zn'))]


def kernel_from_upward2(o):
    d = out_names(o.limbs())
    o.comment('the two limbs, then later limbs +0')
    return [o.copy(o.pair('xuh', 'xnh'), dst=d[0]), o.copy(o.pair('xul', 'xnl'), dst=d[1])] + \
        [o.copy(Pair(C0, C0), dst=d[i]) for i in range(2, o.limbs())]


def kernel_to_upward2(o):
    x = o.state('x')
    o.comment('the first two limbs')
    return [o.copy(x[0], dst=('zuh', 'znh')), o.copy(x[1], dst=('zul', 'znl'))]


def kernel_from_interval(o):
    """Each bound of the default Interval<double, 2> peeled into four limbs, lane by lane: each limb
    the rounding up of the rest r + s, the new rest (b - z) + s' with b the larger of r and s in
    magnitude and s' the other (the experimental header's peel); a head that is not finite and below
    Omega gets zero later limbs; the default empty set (+inf, -inf) the empty set."""
    o.comment('H = (h0, -l0), L = (h1, -l1): the two limbs of hi and of -lo')
    r = o.neg_lane(o.pair('xu0', 'xl0'), 1, dst=('hhu', 'hhn'))
    s = o.neg_lane(o.pair('xu1', 'xl1'), 1, dst=('hlu', 'hln'))
    zs = []
    o.stem('pe')
    o.comment("the peel: z = RU(r + s), then r = RU(b - z) and s = s', b the larger of r and s in magnitude")
    for _ in range(o.limbs() - 1):
        zs.append(o.add(r, s))
        rb = o.ge_abs(r, s)
        b = o.sel(rb, r, s)
        sm = o.sel(rb, s, r)
        r = o.sub(b, zs[-1])
        s = sm
    zs.append(o.add(r, s))
    c = clamp(o, zs)
    o.comment('the default empty set (+inf, -inf)')
    em = o.eq(o.scalar('xl0'), CINF, dst='em')
    d = out_names(o.limbs())
    return [o.sel(em, CNAN, v, dst=d[i]) for i, v in enumerate(c)]


def kernel_bounds(o):
    x = o.state('x')
    xu, xn = x[0].lane(0), x[0].lane(1)
    em = o.unord(xu, xu, dst='em')
    nl = o.neg(xn, dst='nl')
    ninf = o.neg(CINF, dst='ninf')
    return [o.sel(em, CINF, nl, dst='zl'), o.sel(em, ninf, xu, dst='zu')]


def kernel_empty(o):
    xu = o.state('x')[0].lane(0)
    return [o.unord(xu, xu, dst='m')]


def kernel_positive(o):
    return [o.lt(o.state('x')[0].lane(1), C0, dst='m')]


def kernel_negative(o):
    return [o.lt(o.state('x')[0].lane(0), C0, dst='m')]


def kernel_zero(o):
    x = o.state('x')
    a = o.le(C0, x[0].lane(1), dst='a')
    b = o.le(C0, x[0].lane(0), dst='b')
    return [o.and_(a, b, dst='m')]


# Stage S1 (docs/developer/design/upward-multi.md, "The exact operations of stage S1"): the
# operations of IEEE 1788 that select or compare bounds of the same side. Two canonical bounds compare
# as the lexicographic order of their limbs (the probe's lexlt_iff), a lower bound through its negation
# (the registers (u_i, -n_i), rule P2); a bound is selected whole.

def lexless(o, a, b, strict=True):
    """a < b (strict) or a <= b in the lexicographic order of two lists of limbs, by IEEE comparisons:
    lt at the first limb where they differ, the last limb compared by lt or le. A pair when the limbs
    are pairs: each lane its own comparison."""
    last = len(a) - 1
    o.comment('the lexicographic order: a below b at the first limb where they differ' +
              ('' if strict else ', or equal'))
    lt = [o.lt(a[i], b[i]) for i in range(last)] + [(o.lt if strict else o.le)(a[last], b[last])]
    eq = [o.eq(a[i], b[i]) for i in range(last)]
    r = lt[last]
    for i in range(last - 1, -1, -1):
        r = o.or_(lt[i], o.and_(eq[i], r))
    return r


def _negated(o, s):
    """The registers (u_i, -n_i) of a state: the limbs of its upper bound and of its lower bound, as
    they compare (copy | neg, exact)."""
    return [o.neg_lane(p, 1) for p in s]


def kernel_abs(o):
    """abs(x) = [mig, mag]: lane 0 the greater of the bounds U and N, lane 1 the lesser, raised to 0
    when its head is above 0; each selected whole."""
    x = o.state('x')
    o.stem('ca')
    o.comment('(U < N, N < U): the bounds against each other')
    c = lexless(o, x, [p.swap() for p in x])
    o.stem('ga')
    o.comment('(max(U, N), min(U, N)), limb by limb')
    g = [o.sel(c, p.bcast(1), p.bcast(0)) for p in x]
    o.stem('qa')
    o.comment('(never, 0 below min(U, N)): a head compares with 0 as its value does')
    q = o.lt(Pair(CINF, C0), g[0])
    d = out_names(o.limbs())
    return [o.sel(q, Pair(CINF, C0), g[0], dst=d[0])] + [o.sel(q, C0, g[i], dst=d[i]) for i in range(1, o.limbs())]


def kernel_min(o, greater=False):
    """min(x, y) (max(x, y) with greater): each side's bounds compared lexicographically, the lower
    bounds through their negations, and selected whole; the empty set after a test."""
    x, y = o.state('x'), o.state('y')
    o.stem('s')
    o.comment('the bounds of x as they compare, (b, a), and those of y, (d, c)')
    sx = _negated(o, x)
    o.stem('t')
    ty = _negated(o, y)
    o.stem('c')
    o.comment('(b < d, a < c)')
    c = lexless(o, sx, ty)
    o.stem('w')
    o.comment('(max(b, d), -max(a, c))' if greater else '(min(b, d), -min(a, c))')
    w = [o.sel(c, q, p) if greater else o.sel(c, p, q) for p, q in zip(x, y)]
    e = o.unord(x[0], y[0], dst=('eu', 'en'))
    d = out_names(o.limbs())
    o.comment('an operand empty: the empty set, later limbs +0')
    return [o.sel(e, CNAN, w[0], dst=d[0])] + [o.sel(e, C0, w[i], dst=d[i]) for i in range(1, o.limbs())]


def kernel_max(o):
    return kernel_min(o, greater=True)


def kernel_rel_less(o, strict=False):
    """IEEE 1788 less (strictLess with strict): a <= c and b <= d, each side compared lexicographically
    (strictly, or an infinite bound: a = -inf, d = +inf), or both empty."""
    x, y = o.state('x'), o.state('y')
    o.stem('s')
    o.comment('the bounds of x as they compare, (b, a), and those of y, (d, c)')
    sx = _negated(o, x)
    o.stem('t')
    ty = _negated(o, y)
    o.stem('g')
    o.comment('(b < d, a < c)' if strict else '(b <= d, a <= c)')
    g = lexless(o, sx, ty, strict=strict)
    gu, gn = g.lane(0), g.lane(1)
    if strict:
        o.comment('an infinite bound: d = +inf, a = -inf (the heads)')
        ju = o.eq(y[0].lane(0), CINF, dst='ju')
        jn = o.eq(x[0].lane(1), CINF, dst='jn')
        gu = o.or_(gu, ju, dst='hu')
        gn = o.or_(gn, jn, dst='hn')
    bo = o.and_(gu, gn, dst='bo')
    ex = o.unord(x[0].lane(0), x[0].lane(0), dst='ex')
    ey = o.unord(y[0].lane(0), y[0].lane(0), dst='ey')
    o.comment('both empty')
    ee = o.and_(ex, ey, dst='ee')
    return [o.or_(bo, ee, dst='m')]


def kernel_rel_strict_less(o):
    return kernel_rel_less(o, strict=True)


def kernel_common(o):
    """isCommonInterval: both heads below +inf (a NaN for the empty set)."""
    x = o.state('x')
    hu = o.lt(x[0].lane(0), CINF, dst='hu')
    hn = o.lt(x[0].lane(1), CINF, dst='hn')
    return [o.and_(hu, hn, dst='m')]


# ---------------------------------------------------------------------------------------------
# The descriptions

def _limbs(name, k=K):
    return ','.join(f'{name}u{i}' for i in range(k)) + ',' + ','.join(f'{name}n{i}' for i in range(k))


def _state_in(name, stored=True, k=K):
    return [('pair', f'{name}{i}', f'{name}u{i}', f'{name}n{i}', stored) for i in range(k)]


def _req(name, k=K):
    return 'upward ' + ' '.join(f'{name}u{i}' for i in range(k)) + ' ' + ' '.join(f'{name}n{i}' for i in range(k))


def _tails(x='x', first=1):
    return [f'{x}u{i}' for i in range(first, K)] + [f'{x}n{i}' for i in range(first, K)]


def _unused(names, why):
    return [(n, why) for n in names]


Z4 = ','.join(f'zu{i}' for i in range(K)) + ' ' + ','.join(f'zn{i}' for i in range(K))
X4, Y4 = f'x={_limbs("x")}', f'y={_limbs("y")}'
STATE_OUT = [('pair', f'z{i}', f'zu{i}', f'zn{i}') for i in range(K)]
SOUND = 'tight=none bounded_only_when=abs_le({s},omega)'
CONE_SUM = ('each lane is a bound of its own and a head that is not finite is part of a state (an unbounded bound, '
            'or the empty set); the guard and the specials are selected after explicit tests; encloses_interval '
            'states what comes out')
CONE_MUL = ('the bounds are the greatest of candidate products, each guarded and clamped, the slow path selected '
            'after explicit tests of the leading products; encloses_interval states what comes out')
CONE_MASK = ('the result is a mask, which has no non-finite value, and a comparison with NaN is false; certain '
             'states what comes out for every canonical operand')
HEAD_TELLS = 'the head tells: the later limbs are not read'
WHY_SOUND = ('Stage 1 claims I1 to I3 and I5\': a canonical result, empty exactly when an operand is, containing '
             'the exact range, bounded only if the range is within Omega; no bound of its distance to the exact range '
             '(I4\') is claimed (tight=none): stage 2 states it (decision 18).')

# The minimum precision of the products of two intervals (decision 22; the design page, "The minimum
# precision of the products"): on the fast path only the leading product is tested below Omega, and
# the products of two later limbs, at least 0 in a lane whose product is, are rounded upward; at
# precision 1 their sum v takes the head line RU(p + v) above Omega (a NaN head out of the guard).
# The proof bounds v from the canonical operands, which holds from precision 4 on.
MIN_PRODUCT = 4
MIN_PRODUCT_WHY = (f'Claimed from precision {MIN_PRODUCT} on (min_precision, decision 22): at precision 1 the head '
                   'line of the fast path can overflow, the products of the later limbs rounded upward taking it '
                   'above Omega (a NaN head); precisions 2 and 3 are not proved.')

SPECS = {
    'upward_add_4': dict(
        fn=kernel_add,
        doc=('The sum of two intervals of four limbs rounded upward: add_k on each lane (the heads by two_sum '
             'and the cascade, the later limbs by two_sum_nonpos, levels 1 to 3 gathered exactly), the test of '
             'the invariant and its guard (two renormalizations, then the two-limb normalization: decision 16), '
             'then the specials of the two-limb sum. ' + WHY_SOUND),
        inputs=_state_in('x') + _state_in('y'), outputs=STATE_OUT, requires=[_req('x'), _req('y')],
        ensures=f'encloses_interval {Z4} x+y {X4} {Y4} ' + SOUND.format(s='x+y'),
        source=f'{MODULE}: add_k (k = 4, m = 3), the guard and the specials', cone=CONE_SUM),
    'upward_sub_4': dict(
        fn=kernel_sub,
        doc=('The difference of two intervals of four limbs rounded upward: upward_add_4\'s network on the lanes '
             'of y exchanged. ' + WHY_SOUND),
        inputs=_state_in('x') + _state_in('y'), outputs=STATE_OUT, requires=[_req('x'), _req('y')],
        ensures=f'encloses_interval {Z4} x-y {X4} {Y4} ' + SOUND.format(s='x-y'),
        source=f'{MODULE}: add_k (k = 4, m = 3) on the lanes of y exchanged, the guard and the specials',
        cone=CONE_SUM),
    'upward_neg_4': dict(
        fn=kernel_neg, doc='The negation of an interval of four limbs: the lanes exchanged, exact.',
        inputs=_state_in('x'), outputs=STATE_OUT, requires=[_req('x')],
        ensures=f'encloses_interval {Z4} -x {X4} tight=exact bounded_when=abs_le(-x,omega) bounded_exactly',
        source=f'{MODULE}: the lanes exchanged, limb by limb',
        cone='each lane is a bound of its own, copied; encloses_interval states what comes out'),
    'upward_add_num_4': dict(
        fn=kernel_add_num,
        doc=('The sum of an interval of four limbs and a number rounded upward: add_k with y = (t, 0, 0, 0), '
             'traced with the operations on a zero left out, the guard and the specials; for a t that is not '
             'finite, the whole line or the empty set. ' + WHY_SOUND),
        inputs=_state_in('x') + [('limb', 't')], outputs=STATE_OUT, requires=[_req('x')],
        ensures=f'encloses_interval {Z4} x+t {X4} numbers=t ' + SOUND.format(s='x+t'),
        source=f'{MODULE}: add_k (k = 4, m = 3) with y = (t, 0, 0, 0), the guard and the specials',
        cone=CONE_SUM),
    'upward_mul_4': dict(
        fn=kernel_mul,
        doc=('The product of two intervals of four limbs rounded upward: the two-limb case table on the heads\' '
             'signs, mul_k on each lane (the repaired product of the probe), the guard and the clamp of each '
             'candidate; where both operands contain zero in their interior, two candidates and their '
             'lexicographic maximum; the slow path upward_mul_special_4 where an operand is empty or unbounded or '
             'a leading product is not below Omega. ' + WHY_SOUND + ' ' + MIN_PRODUCT_WHY),
        inputs=_state_in('x') + _state_in('y'), outputs=STATE_OUT, requires=[_req('x'), _req('y')],
        ensures=f'encloses_interval {Z4} x*y {X4} {Y4} ' + SOUND.format(s='x*y'),
        source=f'{MODULE}: mul_k (k = 4) in the case table, the guard, the clamp, lexmax; the slow path '
               'upward_mul_special_4', cone=CONE_MUL, min_precision=MIN_PRODUCT),
    'upward_mul_special_4': dict(
        fn=kernel_mul_special, entry=False,
        doc=('The product of two intervals of four limbs rounded upward for every canonical operand, the slow '
             'path of the products: the one-limb product of the round-up interval (upward_mul_1) on the heads, '
             'each result padded with later limbs +0, as upward_mul_special_2 at two limbs (decision 9). The heads '
             'of a canonical state are a canonical one-limb state that contains it (each later limb is at most '
             '0); the bounds are those of the exact range of the heads\' intervals rounded outward: one-limb '
             'accuracy, and no distance to the exact range is claimed.'),
        inputs=_state_in('x', stored=False) + _state_in('y', stored=False), outputs=STATE_OUT,
        requires=[_req('x'), _req('y')],
        ensures=f'encloses_interval {Z4} x*y {X4} {Y4} ' + SOUND.format(s='x*y'),
        source=f'{MODULE}: upward_mul_1 on the heads, padded with later limbs +0',
        unused=_unused(_tails('x') + _tails('y'), 'the heads alone make a one-limb state that contains the '
                                                  'operand (each later limb is at most 0)'),
        cone='the bounds are the greatest of rounded products of the heads, a NaN candidate dropped, the empty set '
             'selected after an explicit test, and the later limbs +0; encloses_interval states what comes out'),
    'upward_mul_num_4': dict(
        fn=kernel_mul_num,
        doc=('The product of an interval of four limbs and a number rounded upward: mul_k with Q = (|t|, 0, 0, '
             '0), traced with the operations on a zero left out, the lanes of x exchanged for t < 0; the guard and '
             'the clamp; the slow path with Interval(t). ' + WHY_SOUND),
        inputs=_state_in('x') + [('limb', 't')], outputs=STATE_OUT, requires=[_req('x')],
        ensures=f'encloses_interval {Z4} x*t {X4} numbers=t ' + SOUND.format(s='x*t'),
        source=f'{MODULE}: mul_k (k = 4) with Q = (|t|, 0, 0, 0), the guard and the clamp; the slow path '
               'upward_mul_special_4', cone=CONE_MUL),
    'upward_sqr_4': dict(
        fn=kernel_sqr,
        doc=('The square of an interval of four limbs rounded upward: mul_k of (M, m) by (M, -m), M the '
             'lexicographic maximum of the two bounds, m as in the two-limb square; the guard and the clamp; the '
             'slow path. ' + WHY_SOUND + ' ' + MIN_PRODUCT_WHY),
        inputs=_state_in('x'), outputs=STATE_OUT, requires=[_req('x')],
        ensures=f'encloses_interval {Z4} x*x {X4} ' + SOUND.format(s='x*x'),
        source=f'{MODULE}: mul_k (k = 4) of (M, m) by (M, -m), the guard and the clamp; the slow path '
               'upward_mul_special_4', cone=CONE_MUL, min_precision=MIN_PRODUCT),
    'upward_width_4': dict(
        fn=kernel_width,
        doc=('The width of an interval of four limbs rounded upward: the head of lane 0 of upward_add_4(x, -x), '
             'at least U + N. Stage 1 claims the bound of the two-limb width without its distance to the exact '
             'width; the excess is measured, not claimed.'),
        inputs=_state_in('x'), outputs=[('limb', 'w')], requires=[_req('x')],
        ensures=f'width w x {X4}', source=f'{MODULE}: the head of upward_add_4(x, -x)',
        cone='the result is the head of a sum, +inf for an unbounded interval and NaN for the empty set; width '
             'states what comes out'),
    'upward_radius_4': dict(
        fn=kernel_radius,
        doc=('The radius of an interval of four limbs rounded upward: RU of half the head of lane 0 of '
             'upward_add_4(x, -x).'),
        inputs=_state_in('x'), outputs=[('limb', 'r')], requires=[_req('x')],
        ensures=f'width r x {X4} half', source=f'{MODULE}: RU of half the head of upward_add_4(x, -x)',
        cone='the result is the head of a sum halved, +inf for an unbounded interval and NaN for the empty set; '
             'width states what comes out'),
    'upward_make_4': dict(
        fn=kernel_make,
        doc=('The interval [lo, hi] of four limbs: the two-limb make, the later limbs zero; exact, in every '
             'rounding mode.'),
        inputs=[('limb', 'lo'), ('limb', 'hi')], outputs=STATE_OUT, requires=[],
        ensures=f'makes_interval {Z4} from=lo,hi', source=f'{MODULE}: the two-limb make, the later limbs 0',
        cone='every limb is selected after explicit tests of the two values; makes_interval states what comes out '
             'for every pair of values'),
    'upward_from_upward1_4': dict(
        fn=kernel_from_upward1,
        doc='The conversion from the one-limb round-up interval: the later limbs +0 (NaN for the empty set); exact.',
        inputs=[('pair', 'x', 'xu', 'xn', True)], outputs=STATE_OUT, requires=['upward xu xn'],
        ensures=f'same_set {Z4} from=xu,xn', source=f'{MODULE}: the head, then later limbs +0 (a NaN kept)',
        cone='each lane is a bound of its own, copied; same_set states what comes out'),
    'upward_to_upward1_4': dict(
        fn=kernel_to_upward1,
        doc='The conversion to the one-limb round-up interval: the heads, each bound rounded outward; exact.',
        inputs=_state_in('x'), outputs=[('pair', 'z', 'zu', 'zn')], requires=[_req('x')],
        ensures=f'encloses_interval zu zn x {X4} tight=rounded bounded_when=abs_le(x,omega) bounded_exactly',
        source=f'{MODULE}: the heads', unused=_unused(_tails('x'), HEAD_TELLS),
        cone='each lane is a bound of its own, copied; encloses_interval states what comes out'),
    'upward_from_upward2_4': dict(
        fn=kernel_from_upward2,
        doc='The conversion from the two-limb round-up interval: the later limbs +0; exact.',
        inputs=[('pair', 'xh', 'xuh', 'xnh', True), ('pair', 'xl', 'xul', 'xnl', True)], outputs=STATE_OUT,
        requires=['upward xuh xul xnh xnl'], ensures=f'same_set {Z4} from=xuh,xul,xnh,xnl',
        source=f'{MODULE}: the two limbs, then later limbs +0',
        cone='each lane is a bound of its own, copied; same_set states what comes out'),
    'upward_to_upward2_4': dict(
        fn=kernel_to_upward2,
        doc=('The conversion to the two-limb round-up interval: the first two limbs of each bound, which are '
             'its value rounded up to two limbs; exact.'),
        inputs=_state_in('x'), outputs=[('pair', 'zh', 'zuh', 'znh'), ('pair', 'zl', 'zul', 'znl')],
        requires=[_req('x')],
        ensures=f'encloses_interval zuh,zul znh,znl x {X4} tight=rounded bounded_when=abs_le(x,omega) bounded_exactly',
        source=f'{MODULE}: the first two limbs',
        unused=_unused(_tails('x', first=2), 'the first two limbs tell: the later limbs are not read'),
        cone='each lane is a bound of its own, copied; encloses_interval states what comes out'),
    'upward_from_interval_4': dict(
        fn=kernel_from_interval,
        doc=('The conversion from the default Interval<double, 2>: each bound peeled into four limbs, lane by '
             'lane (the peel of the experimental four-limb header of versions 0.5.0 and 0.6.0), a head that is '
             'not finite and below Omega with later limbs 0, the default empty set (+inf, -inf) the empty set.'),
        inputs=[('group', 'xl', ['xl0', 'xl1']), ('group', 'xu', ['xu0', 'xu1'])], outputs=STATE_OUT,
        requires=['interval xl xu'],
        ensures=f'encloses_interval {Z4} x x=xl,xu tight=outward;rel=16*u^4;abs=0;when=bounded_when '
                'bounded_when=abs_le(x,-1) bounded_only_when=abs_le(x,omega)',
        source=(f'{MODULE}: the peel of the experimental header of 0.5.0 and 0.6.0, lane by lane '
                '(kairn/experimental/upward4.hpp, removed in 0.7.0)'),
        cone='every limb is selected after explicit tests of the empty set and of a head not finite and below '
             'Omega; encloses_interval states what comes out'),
    'upward_bounds_4': dict(
        fn=kernel_bounds,
        doc=('The bounds of an interval of four limbs rounded upward as numbers: -n0 and u0, the lower bound '
             'rounded down and the upper bound rounded up; +inf and -inf for the empty set; exact.'),
        inputs=_state_in('x'), outputs=[('limb', 'zl'), ('limb', 'zu')], requires=[_req('x')],
        ensures=f'encloses_interval zl zu x {X4} tight=rounded bounded_when=abs_le(x,omega) bounded_exactly',
        source=f'{MODULE}: the heads',
        unused=_unused(_tails('x'), 'the heads are the bounds rounded: the later limbs are not read'),
        cone='each bound is a head of its own, selected after a test of the empty set; encloses_interval states '
             'what comes out'),
    'upward_empty_4': dict(
        fn=kernel_empty, doc='Whether an interval of four limbs is empty: its upper head is a NaN; exact.',
        inputs=_state_in('x'), outputs=[('mask', 'm')], requires=[_req('x')],
        ensures=f'certain m empty x {X4} exact', source=f'{MODULE}: the upper head',
        unused=_unused(['xn0'], 'the upper head alone tells the empty set') + _unused(_tails('x'), HEAD_TELLS),
        cone=CONE_MASK),
    'upward_positive_4': dict(
        fn=kernel_positive, doc='Whether every member of an interval of four limbs is positive: n0 < 0; exact.',
        inputs=_state_in('x'), outputs=[('mask', 'm')], requires=[_req('x')],
        ensures=f'certain m lt 0 x {X4} exact', source=f'{MODULE}: the lower head',
        unused=_unused(['xu0'], 'the lower bound alone tells') + _unused(_tails('x'), HEAD_TELLS),
        cone=CONE_MASK),
    'upward_negative_4': dict(
        fn=kernel_negative, doc='Whether every member of an interval of four limbs is negative: u0 < 0; exact.',
        inputs=_state_in('x'), outputs=[('mask', 'm')], requires=[_req('x')],
        ensures=f'certain m lt x 0 {X4} exact', source=f'{MODULE}: the upper head',
        unused=_unused(['xn0'], 'the upper bound alone tells') + _unused(_tails('x'), HEAD_TELLS),
        cone=CONE_MASK),
    'upward_zero_4': dict(
        fn=kernel_zero, doc='Whether 0 is a member of an interval of four limbs: n0 >= 0 and u0 >= 0; exact.',
        inputs=_state_in('x'), outputs=[('mask', 'm')], requires=[_req('x')],
        ensures=f'certain m member 0 x {X4} exact', source=f'{MODULE}: the heads',
        unused=_unused(_tails('x'), HEAD_TELLS), cone=CONE_MASK),
    # Stage S1 (upward-multi.md, "The exact operations of stage S1").
    'upward_abs_4': dict(
        fn=kernel_abs,
        doc=('The absolute value of an interval of four limbs, IEEE 1788 abs: the image [mig X, mag X], stored as '
             '(max(U, N), min(U, N, 0)) of the two bounds U and N, compared lexicographically (the order of their '
             'values) and selected whole, the lesser raised to 0 when its head is above 0; exact, in every '
             'rounding mode; the empty set stays empty.'),
        inputs=_state_in('x'), outputs=STATE_OUT, requires=[_req('x')],
        ensures=f'encloses_interval {Z4} abs(x) {X4} tight=exact bounded_when=abs_le(abs(x),omega) bounded_exactly',
        source=f'{MODULE}: lexless of the bounds against each other, the bounds selected whole (upward_abs_1 on '
               'expansions)',
        cone=('the limbs are selected among the limbs of the operand and 0, a bound whole, a NaN head passing '
              'through every select; encloses_interval states what comes out for every canonical state')),
    'upward_min_4': dict(
        fn=kernel_min,
        doc=('The lesser of two intervals of four limbs, IEEE 1788 min: [min(a, c), min(b, d)], each side\'s '
             'bounds compared lexicographically (the order of their values), the lower bounds through their '
             'negations, and selected whole; the empty set when an operand is empty. Exact, in every rounding '
             'mode.'),
        inputs=_state_in('x') + _state_in('y'), outputs=STATE_OUT, requires=[_req('x'), _req('y')],
        ensures=(f'encloses_interval {Z4} min(x,y) {X4} {Y4} tight=exact bounded_when=abs_le(min(x,y),omega) '
                 'bounded_exactly'),
        source=f'{MODULE}: lexless of the registers (u_i, -n_i), the bounds selected whole (upward_min_1 on '
               'expansions)',
        cone=('the limbs are selected among the limbs of the operands, a bound whole, and the empty set after an '
              'explicit test; encloses_interval states what comes out for every pair of canonical states')),
    'upward_max_4': dict(
        fn=kernel_max,
        doc=('The greater of two intervals of four limbs, IEEE 1788 max: [max(a, c), max(b, d)], each side\'s '
             'bounds compared lexicographically (the order of their values), the lower bounds through their '
             'negations, and selected whole; the empty set when an operand is empty. Exact, in every rounding '
             'mode.'),
        inputs=_state_in('x') + _state_in('y'), outputs=STATE_OUT, requires=[_req('x'), _req('y')],
        ensures=(f'encloses_interval {Z4} max(x,y) {X4} {Y4} tight=exact bounded_when=abs_le(max(x,y),omega) '
                 'bounded_exactly'),
        source=f'{MODULE}: lexless of the registers (u_i, -n_i), the bounds selected whole (upward_max_1 on '
               'expansions)',
        cone=('the limbs are selected among the limbs of the operands, a bound whole, and the empty set after an '
              'explicit test; encloses_interval states what comes out for every pair of canonical states')),
    'upward_rel_less_4': dict(
        fn=kernel_rel_less,
        doc=('Whether an interval of four limbs is weakly less than another, IEEE 1788 less: a <= c and b <= d, '
             'each side compared lexicographically, the lower bounds through their negations; true for two empty '
             'sets, false for one. Exact, in every rounding mode.'),
        inputs=_state_in('x') + _state_in('y'), outputs=[('mask', 'm')], requires=[_req('x'), _req('y')],
        ensures=f'certain m less x y {X4} {Y4} exact',
        source=f'{MODULE}: lexless of the registers (u_i, -n_i), and tests of emptiness (upward_rel_less_1 on '
               'expansions)', cone=CONE_MASK),
    'upward_rel_strict_less_4': dict(
        fn=kernel_rel_strict_less,
        doc=('Whether an interval of four limbs is strictly less than another, IEEE 1788 strictLess: (a < c or '
             'a = -inf) and (b < d or d = +inf), each side compared lexicographically, the lower bounds through '
             'their negations, an infinite bound told by its head; true for two empty sets, false for one. Exact, '
             'in every rounding mode.'),
        inputs=_state_in('x') + _state_in('y'), outputs=[('mask', 'm')], requires=[_req('x'), _req('y')],
        ensures=f'certain m strict_less x y {X4} {Y4} exact',
        source=f'{MODULE}: lexless of the registers (u_i, -n_i), tests of the infinite bounds and of emptiness '
               '(upward_rel_strict_less_1 on expansions)', cone=CONE_MASK),
    'upward_common_4': dict(
        fn=kernel_common,
        doc=('Whether an interval of four limbs is a common interval of IEEE 1788 (isCommonInterval): nonempty '
             'and bounded, both heads below +inf. Exact, in every rounding mode.'),
        inputs=_state_in('x'), outputs=[('mask', 'm')], requires=[_req('x')],
        ensures=f'certain m common x {X4} exact', source=f'{MODULE}: the heads (upward_common_1 on the heads)',
        unused=_unused(_tails('x'), HEAD_TELLS), cone=CONE_MASK),
}

KERNELS = {name: spec['fn'] for name, spec in SPECS.items()}

# The kernels of four limbs whose IEEE-model statement (proofs/gen/Upward4Statements.v) is proved:
# the file and the name of the theorem, written in the listing as its ieee_theorem (with status and
# ieee_status proved), which proofs/gen/Upward4Audit.v checks. Every other kernel is unverified.
# Each theorem is stated for every format from the kernel's minimum precision on (MIN_PRODUCT for the
# products of two intervals, 1 for the others); the audit checks it at each format of IEEE_FORMATS too,
# those of the C++ types the kernels are generated for (upward2.FORMATS: binary64 is `double`,
# binary32 is `float`, its 24 bits above MIN_PRODUCT).
IEEE_FORMATS = ('binary64', 'binary32')
IEEE_THEOREMS = {
    'upward_neg_4': 'proofs/theories/IeeeUpward4Exact.v upward_neg_4_correct',
    'upward_make_4': 'proofs/theories/IeeeUpward4Exact.v upward_make_4_correct',
    'upward_from_upward1_4': 'proofs/theories/IeeeUpward4Exact.v upward_from_upward1_4_correct',
    'upward_to_upward1_4': 'proofs/theories/IeeeUpward4Exact.v upward_to_upward1_4_correct',
    'upward_from_upward2_4': 'proofs/theories/IeeeUpward4Exact.v upward_from_upward2_4_correct',
    'upward_to_upward2_4': 'proofs/theories/IeeeUpward4Exact.v upward_to_upward2_4_correct',
    'upward_from_interval_4': 'proofs/theories/IeeeUpward4FromInterval.v upward_from_interval_4_correct',
    'upward_bounds_4': 'proofs/theories/IeeeUpward4Exact.v upward_bounds_4_correct',
    'upward_empty_4': 'proofs/theories/IeeeUpward4Predicates.v upward_empty_4_correct',
    'upward_positive_4': 'proofs/theories/IeeeUpward4Predicates.v upward_positive_4_correct',
    'upward_negative_4': 'proofs/theories/IeeeUpward4Predicates.v upward_negative_4_correct',
    'upward_zero_4': 'proofs/theories/IeeeUpward4Predicates.v upward_zero_4_correct',
    'upward_mul_special_4': 'proofs/theories/IeeeUpward4MulSpecial.v upward_mul_special_4_correct',
    'upward_add_4': 'proofs/theories/IeeeUpward4Sum.v upward_add_4_correct',
    'upward_sub_4': 'proofs/theories/IeeeUpward4Sum.v upward_sub_4_correct',
    'upward_add_num_4': 'proofs/theories/IeeeUpward4Sum.v upward_add_num_4_correct',
    'upward_width_4': 'proofs/theories/IeeeUpward4Sum.v upward_width_4_correct',
    'upward_radius_4': 'proofs/theories/IeeeUpward4Sum.v upward_radius_4_correct',
    'upward_mul_4': 'proofs/theories/IeeeUpward4Mul.v upward_mul_4_correct',
    'upward_mul_num_4': 'proofs/theories/IeeeUpward4MulNum.v upward_mul_num_4_correct',
    'upward_sqr_4': 'proofs/theories/IeeeUpward4Sqr.v upward_sqr_4_correct',
    # Stage S1.
    'upward_abs_4': 'proofs/theories/IeeeUpward4Order.v upward_abs_4_correct',
    'upward_min_4': 'proofs/theories/IeeeUpward4Order.v upward_min_4_correct',
    'upward_max_4': 'proofs/theories/IeeeUpward4Order.v upward_max_4_correct',
    'upward_rel_less_4': 'proofs/theories/IeeeUpward4Order.v upward_rel_less_4_correct',
    'upward_rel_strict_less_4': 'proofs/theories/IeeeUpward4Order.v upward_rel_strict_less_4_correct',
    'upward_common_4': 'proofs/theories/IeeeUpward4Order.v upward_common_4_correct',
}


def input_limbs(spec):
    out = []
    for g in spec['inputs']:
        if g[0] == 'pair':
            out += [g[2], g[3]]
        elif g[0] == 'group':
            out += list(g[2])
        else:
            out.append(g[1])
    return out


def flatten(o, outs):
    """A kernel's outputs as values in its output order (Eval)."""
    vals = []
    for v in outs:
        if isinstance(v, Pair):
            vals += [o._val(v, 0), o._val(v, 1)]
        else:
            vals.append(o._val(v, 0))
    return vals


def _wrap(text, width=100, prefix='# '):
    lines, cur = [], prefix
    for w in text.split():
        if len(cur) + len(w) + (0 if cur == prefix else 1) > width:
            lines.append(cur)
            cur = prefix + w
        else:
            cur += ('' if cur == prefix else ' ') + w
    lines.append(cur)
    return lines


def _interface(name, inputs, outputs):
    """The lines kernel:, rounding:, input: and output: of a listing."""
    lines = [f'kernel:        {name}', 'rounding:      upward']
    for g in inputs:
        if g[0] == 'pair':
            lines.append(f'input:         pair {"stored " if g[4] else ""}{g[1]} = {g[2]} {g[3]}')
        elif g[0] == 'group':
            lines.append(f'input:         {g[1]} = {" ".join(g[2])}')
        else:
            lines.append(f'input:         {g[1]}')
    for g in outputs:
        if g[0] == 'pair':
            lines.append(f'output:        pair {g[1]} = {g[2]} {g[3]}')
        elif g[0] == 'mask':
            lines.append(f'output:        mask {g[1]}')
        else:
            lines.append(f'output:        {g[1]}')
    return lines


def listing(name):
    """The text of gen/kernels/NAME.kernel."""
    spec = SPECS[name]
    o = Trace()
    spec['fn'](o)
    theorem = IEEE_THEOREMS.get(name)
    status = ('Proved in the IEEE model (ieee_theorem).' if theorem else
              'UNVERIFIED: no proof yet; stage 1 of the design page proves it.')
    head = (f'{spec["doc"]} (docs/developer/design/upward-k.md, "The other kernels".) {status} '
            f'Generated by {MODULE} from its generic networks, k = {K}: '
            'do not edit, change the module and run python3 gen/kairn-gen build. ' + upward.MARK)
    lines = _wrap(head)
    lines += _interface(name, spec['inputs'], spec['outputs'])
    for r in spec['requires']:
        lines.append(f'requires:      {r}')
    lines.append(f'ensures:       {spec["ensures"]}')
    lines.append(f'min_precision: {spec.get("min_precision", 1)}')
    lines.append(f'source:        {spec["source"]}')
    lines.append('license:       algorithm: MIT')
    lines.append(f'status:        {"proved" if theorem else "unverified"}')
    lines.append('domain:        extended')
    lines.append('ieee_only:     yes')
    lines.append(f'ieee_status:   {"proved" if theorem else "unverified"}')
    if theorem:
        lines.append(f'ieee_theorem:  {theorem}')
    for a in spec.get('assumes', []):
        lines.append(f'assumes:       {a}')
    if spec.get('entry', True):
        lines.append('entry:         yes')
    for n, why in spec.get('unused', []):
        lines.append(f'unused:        {n} {why}')
    lines.append(f'cone_exempt:   {spec["cone"]}')
    lines.append('')
    lines += o.body()
    return '\n'.join(lines) + '\n'


def listings():
    """{path relative to the repository: text} of every listing of four limbs."""
    return {f'gen/kernels/{name}.kernel': listing(name) for name in SPECS}


def evaluate(name, machine, fmt, inputs):
    """The outputs of kernel `name` on `inputs` (values in the order of its input limbs), computed by
    the module's own networks with the operations of `machine` on format `fmt`, without the listing.
    NAME = upward_OP_k may name the kernel at any k (callee)."""
    fn, names, k = callee(name)
    o = Eval(machine, fmt, zip(names, inputs), k=k)
    return flatten(o, fn(o))


# ---------------------------------------------------------------------------------------------
# The kernels at any number of limbs k (experiments/upward-generic: the template for any K is checked
# against these listings through the interpreter). The kernel functions above are written once for
# every k; SPECS describes them at k = 4 only, and nothing below is a description of gen/kernels.

def _split(name):
    """('upward_OP', k) of a kernel name upward_OP_k."""
    stem, _, k = name.rpartition('_')
    if not stem.startswith('upward_') or not k.isdigit() or f'{stem}_{K}' not in SPECS:
        raise KeyError(f'{name} is not a kernel upward_OP_k of the family')
    return stem, int(k)


def _at(groups, k):
    """Input or output groups of a kernel of SPECS at k limbs: each state of four limbs (the pairs
    s0 .. s3 = su_i sn_i that _state_in and STATE_OUT write) becomes one of k limbs; every other group
    is the same at every k."""
    out, seen = [], set()
    for g in groups:
        stem = g[1].rstrip('0123456789') if g[0] == 'pair' else None
        i = g[1][len(stem):] if stem is not None else ''
        if stem and i and g[2] == f'{stem}u{i}' and g[3] == f'{stem}n{i}':
            if stem not in seen:
                seen.add(stem)
                out += [(g[0], f'{stem}{j}', f'{stem}u{j}', f'{stem}n{j}') + tuple(g[4:]) for j in range(k)]
        else:
            out.append(g)
    return out


def callee(name):
    """(the function, the names of its input limbs in their order, k) of the kernel NAME =
    upward_OP_k of the family at any k (a call of a listing: upward_mul_special_k, upward_add_k): the
    function of upward_OP_4 on states of k limbs."""
    if name in SPECS:
        return SPECS[name]['fn'], input_limbs(SPECS[name]), K
    stem, k = _split(name)
    spec = SPECS[f'{stem}_{K}']
    return spec['fn'], input_limbs({'inputs': _at(spec['inputs'], k)}), k


def listing_at(name, folded=True):
    """The listing of kernel NAME = upward_OP_k at k limbs, for the interpreter: its inputs and
    outputs at k and the body traced at k from the kernel function of upward_OP_4 (at k = 4 and
    folded, the body of gen/kernels/upward_OP_4.kernel). It carries no claim, status or theorem: it
    is not a description of gen/kernels. folded=False: the sum and the product with a number with
    later limbs +0 (zero=C0), no operation left out, the network of the generic Rocq model."""
    stem, k = _split(name)
    spec = SPECS[f'{stem}_{K}']
    o = Trace(k)
    if folded:
        spec['fn'](o)
    else:
        spec['fn'](o, zero=C0)
    lines = [f'# {stem} at k = {k}, traced by {MODULE} for the tests: not a description of gen/kernels.']
    lines += _interface(name, _at(spec['inputs'], k), _at(spec['outputs'], k))
    lines.append('')
    lines += o.body()
    return '\n'.join(lines) + '\n'
