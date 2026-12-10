"""Round-up expansions of k limbs: a reference implementation in exact rational arithmetic.

The model is the one of the proofs' real model (proofs/theories/Format.v): numbers of the format
F of precision p with gradual underflow below eta = 2^emin and NO overflow; RU is the rounding
toward +infinity of that format. Every operation that rounds is one rounding RU of its exact
result. Values are Python Fractions, so every exact quantity (the sum of the limbs, the exact
sum of two operands) is exact.

What is here (all of it a probe, nothing of it shipped):
- Fmt: the format and its rounding RU, pred, the gap below a number;
- Ops: the operations, each counted (add_ru, sub_ru, mul_ru, fma_ru, fms_ru, min, max, the tests
  and selects), so that the operation counts per kernel and per k are measured, not estimated;
- the building blocks of the two-limb design (two_sum, fast_two_sum, two_sum_nonpos), and the
  generic algorithms over a list of limbs (the definitions the Rocq files transcribe):
    heads(x0, y0, m)        the heads' sum and its error as m numbers (a cascade)
    add_k(x, y, m)          the sum of two k-limb expansions, m levels gathered exactly
    renorm(b, k)            the renormalization of a list of terms into k limbs
    mul_k(P, Q)             the product of two k-limb expansions (any signs)
    canonical(z)            the invariant: z_i = RU(z_i + z_{i+1}) for every i
  and the fallback that makes a result canonical where the invariant test fails;
- ports of the shipped two-limb sum (add_r, the listing upward_add_2 without its specials) and
  product (pair_mul) and of the experimental four-limb networks (qadd_accurate with its
  two_sum_cascade and renorm5_sum; qmul with renorm4_mul) of include/kairn/experimental/
  upward4.hpp, for the comparisons;
- the interval (two lanes: the upper bound and the negated lower bound) and the ball (a k-limb
  centre and one radius), both computed upward.
"""
from fractions import Fraction as Q
from collections import Counter


class Fmt:
    """The format of precision p, gradual underflow below eta = 2^emin, no largest number."""

    def __init__(self, p, emin):
        self.p, self.emin = p, emin
        self.u = Q(1, 2 ** p)
        self.eta = Q(2) ** emin

    @staticmethod
    def _ilog2(x):
        # floor(log2 |x|) for a nonzero Fraction x
        a, b = abs(x.numerator), x.denominator
        e = a.bit_length() - b.bit_length()
        if e >= 0:
            if a < (b << e):
                e -= 1
        else:
            if (a << -e) < b:
                e -= 1
        return e

    def ulp_exp(self, x):
        if x == 0:
            return self.emin
        return max(self._ilog2(x) - self.p + 1, self.emin)

    def ru(self, x):
        x = Q(x)
        if x == 0:
            return Q(0)
        q = self.ulp_exp(x)
        # ceil(x / 2^q) * 2^q
        if q >= 0:
            num, den = x.numerator, x.denominator * (1 << q)
        else:
            num, den = x.numerator * (1 << -q), x.denominator
        m = -((-num) // den)
        return Q(m) * (Q(2) ** q)

    def rd(self, x):
        return -self.ru(-Q(x))

    def isnum(self, x):
        return self.ru(x) == x

    def pred(self, x):
        """The greatest number of F below the number x of F."""
        x = Q(x)
        if x > 0:
            q = self.ulp_exp(x)
            # at a normal power of two the spacing below is half the spacing above
            if q > self.emin and x == Q(2) ** (q + self.p - 1):
                q -= 1
            return x - Q(2) ** q
        return -self._succ(-x)

    def _succ(self, x):
        # least number > x, x >= 0
        if x == 0:
            return self.eta
        return x + Q(2) ** self.ulp_exp(x)

    def gap_below(self, h):
        return h - self.pred(h)


class Ops:
    """The operations of the IR rounded upward, each counted."""

    def __init__(self, fmt):
        self.f = fmt
        self.n = Counter()

    def add(self, a, b):
        self.n['add'] += 1
        return self.f.ru(a + b)

    def sub(self, a, b):
        self.n['add'] += 1
        return self.f.ru(a - b)

    def mul(self, a, b):
        self.n['mul'] += 1
        return self.f.ru(a * b)

    def fma(self, a, b, c):
        self.n['fma'] += 1
        return self.f.ru(a * b + c)

    def fms(self, a, b, c):
        self.n['fma'] += 1
        return self.f.ru(a * b - c)

    def min(self, a, b):
        self.n['minmax'] += 1
        return a if a <= b else b

    def max(self, a, b):
        self.n['minmax'] += 1
        return b if a <= b else a

    def ge_abs(self, a, b):
        # |a| >= |b|: two absolute values (exact) and a comparison
        self.n['test'] += 1
        return abs(a) >= abs(b)

    def sel(self, m, a, b):
        self.n['select'] += 1
        return a if m else b

    def test(self, v=True):
        self.n['test'] += 1
        return v

    def neg(self, a):
        self.n['neg'] += 1
        return -a

    def total(self):
        return sum(self.n.values())


# --- The building blocks of the two-limb design (Upward2RealSum.v) -----------------------------

def two_sum(o, a, b):
    s = o.add(a, b)
    t1 = o.add(o.sub(a, s), b)
    t2 = o.add(o.sub(b, s), a)
    return s, o.min(t1, t2)


def fast_two_sum(o, a, b):
    s = o.add(a, b)
    return s, o.add(o.sub(a, s), b)


def two_sum_nonpos(o, a, b):
    return fast_two_sum(o, o.min(a, b), o.max(a, b))


def two_sum3(o, a, b):
    """a + b as three numbers s + y + k, for |a| >= |b| and b of either sign (the experimental
    four-limb product's idiom, renorm4_mul): s = RU(a + b), r = a - s, then fast_two_sum(r, b).
    Under rounding up the error of RU(a + b) is not a number when b is positive and far below a
    (its exact value needs more than p bits); split in two numbers it is exact as long as b is
    not far below r (r is about one unit of a). An upper bound for any inputs (every operation
    rounds up); y and k are not positive when the steps are exact."""
    s_ = o.add(a, b)
    r = o.sub(a, s_)
    y, k = fast_two_sum(o, r, b)
    return s_, y, k


def two_sum3_any(o, a, b):
    """two_sum3 after ordering the operands by magnitude (one comparison, two selections)."""
    m = o.ge_abs(a, b)
    return two_sum3(o, o.sel(m, a, b), o.sel(m, b, a))


def rusum_left(o, L):
    """RU(RU(L0 + L1) + L2) ... (one number at least the sum of the list)."""
    acc = L[0]
    for t in L[1:]:
        acc = o.add(acc, t)
    return acc


def rusum_bottom(o, L):
    """The same from the last term up: RU(RU(L[-1] + L[-2]) + L[-3]) ..."""
    acc = L[-1]
    for t in reversed(L[:-1]):
        acc = o.add(acc, t)
    return acc


# --- The generic sum ----------------------------------------------------------------------------

def heads(o, x0, y0, m):
    """s = RU(x0 + y0) and m numbers c_1..c_m whose sum is at least the error x0 + y0 - s.

    c_1 is two_sum's error (the least number at least the error, any operands); for m >= 2 the
    cascade of the experimental four-limb header continues it with the operand a of the greater
    magnitude and the other b: r = RU(a - s), n_1 = RU(r - c_1), c_2 = RU(b + n_1),
    n_2 = RU(n_1 - c_2), c_3 = RU(b + n_2), ... An upper bound for any numbers with no lemma.
    """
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
    """k limbs from a list b of terms by repeated vector sums.

    Each pass is a vector sum from the bottom (its lower steps by `lower`, its top step by `top`);
    its head is a limb and its errors, all not positive (errors of sums rounded up), are the next
    pass's terms, whose steps are all two_sum_nonpos. The last pass, the one that makes the last two
    limbs, keeps no error: it is top(b0, RU-sum of the rest), so that the last pair is
    upper-normalized by construction (as the two-limb sum's last two_sum). At k = 2 this is exactly
    the end of the two-limb listing: two_sum(v, RU(f + g)).
    For the sum every term after the first is not positive, so `lower` is two_sum_nonpos (exact
    errors). For the product the terms from level 2 on may be positive (p1 q1 for two positive
    operands), so its first pass's lower steps are two_sum, and the steps at positions
    1..exact3 (those whose loss would exceed u^k) are two_sum3, whose error is two numbers.
    """
    tops = {'two_sum': two_sum, 'fast_two_sum': fast_two_sum, 'two_sum_nonpos': two_sum_nonpos}
    if k == 1:
        return [rusum_bottom(o, b)]
    if len(b) == 1:
        return [b[0]] + [Q(0)] * (k - 1)
    if k == 2:
        w = rusum_bottom(o, b[1:])
        z0, z1 = tops[top](o, b[0], w)
        return [z0, z1]
    v = b[-1]
    errs = []
    for i in range(len(b) - 2, 0, -1):
        if i <= exact3:
            v, y, kk = two_sum3_any(o, b[i], v)
            errs += [kk, y]
        else:
            v, w = tops[lower](o, b[i], v)
            errs.append(w)
    z0, w1 = tops[top](o, b[0], v)
    errs.append(w1)
    errs.reverse()
    return [z0] + renorm(o, errs, k - 1, top='two_sum_nonpos')


def add_k(o, x, y, m=None):
    """The sum of two k-limb expansions rounded upward (one lane; the generic network).

    m = the number of levels gathered exactly (default k - 1, the "accurate" form; m = k - 2
    is the two-limb listing's choice). Steps:
      1. the heads: s0, c_1..c_{k-1} = heads(x0, y0, k - 1);
      2. the later limbs: (s_i, e_i) = two_sum_nonpos(x_i, y_i), i = 1..k-1;
      3. the levels: level j holds c_j, s_j, e_{j-1} (j >= 2) and the errors carried from level
         j - 1; levels 1..m are gathered by two_sum_nonpos with their errors carried to the
         next level, the others are rounded into one number;
      4. (v, g) = two_sum(s0, t_1): the head with level 1 (a cancellation of the heads);
      5. renorm([v, g, t_2, .., t_k], k).
    """
    k = len(x)
    assert len(y) == k
    if m is None:
        m = k - 1
    if k == 1:
        return [o.add(x[0], y[0])]
    s0, cs = heads(o, x[0], y[0], k - 1)
    S, E = [None] * k, [None] * k
    for i in range(1, k):
        S[i], E[i] = two_sum_nonpos(o, x[i], y[i])
    carries = []
    t = [None] * (k + 1)
    for j in range(1, k):
        L = [cs[j - 1], S[j]] + ([E[j - 1]] if j >= 2 else []) + carries
        if j <= m:
            acc = L[0]
            carries = []
            for term in L[1:]:
                acc, err = two_sum_nonpos(o, acc, term)
                carries.append(err)
            t[j] = acc
        else:
            t[j] = rusum_left(o, L)
            carries = []
    t[k] = rusum_left(o, [E[k - 1]] + carries)
    v, g = two_sum(o, s0, t[1])
    return renorm(o, [v, g] + t[2:k + 1], k)


# --- The generic product --------------------------------------------------------------------------

def mul_k(o, P, Q_):
    """An upper expansion of P Q for k-limb P, Q of any signs (one lane; the generic network).

    Level j holds the products p_i q_{j-i}. Levels 0..k-2: each product as mul_ru and its error
    fms_ru (exact when nothing underflows), the error one level down; levels k-1 and below: one
    chain of fused operations rounded up, from the lowest level up. Levels 1..k-2 are gathered
    by two_sum (terms of either sign) with their errors carried down; level k-1 is rounded into
    one number. Then renorm([p, t_1, .., t_{k-1}], k) with fast_two_sum at the top (the head is
    the product of the heads). At k = 2 this is the two-limb pair_mul: p, e = fms(p0, q0, p),
    c = fma(p0, q1, fma(p1, q0, mul(p1, q1))), w = RU(e + c), fast_two_sum(p, w).
    """
    k = len(P)
    if k == 1:
        return [o.mul(P[0], Q_[0])]
    p = o.mul(P[0], Q_[0])
    levels = {j: [] for j in range(1, k + 1)}
    levels[1].append(('e', o.fms(P[0], Q_[0], p)))
    for j in range(1, k - 1):
        for i in range(0, j + 1):
            m_ = o.mul(P[i], Q_[j - i])
            e_ = o.fms(P[i], Q_[j - i], m_)
            # p_i q_{j-i} with i, j - i >= 1 is the product of two tails: positive in the first lane
            levels[j].append(('p' if 0 < i < j else 'm', m_))
            levels[j + 1].append(('e', e_))
    pairs = sorted([(i, j) for i in range(k) for j in range(k) if i + j >= k - 1],
                   key=lambda ij: (-(ij[0] + ij[1]), -ij[0]))
    i, j = pairs[0]
    chain = o.mul(P[i], Q_[j])
    for (i, j) in pairs[1:]:
        chain = o.fma(P[i], Q_[j], chain)
    carries = []
    t = [None] * k
    for j in range(1, k):
        ms = [v for (kind, v) in levels[j] if kind == 'm']
        ps = [v for (kind, v) in levels[j] if kind == 'p']
        es = [v for (kind, v) in levels[j] if kind == 'e']
        L = ms + es + carries + ps
        if j <= k - 2:
            # the terms not positive in either lane (products by a head, errors of products and
            # of sums rounded up) first, by two_sum_nonpos: exact, one carry each; then the
            # products of two tails (positive in the first lane, possibly far below the sum):
            # two_sum3 at levels up to k - 3 (exact, two carries), two_sum at level k - 2 (its
            # loss is below u^k)
            nonpos = ms + es + carries
            acc = nonpos[0]
            carries = []
            for term in nonpos[1:]:
                acc, err = two_sum_nonpos(o, acc, term)
                carries.append(err)
            for term in ps:
                if j <= k - 3:
                    acc, y_, k_ = two_sum3_any(o, acc, term)
                    carries += [y_, k_]
                else:
                    acc, err = two_sum(o, acc, term)
                    carries.append(err)
            t[j] = acc
        else:
            t[j] = rusum_left(o, L + [chain])
    return renorm(o, [p] + t[1:], k, top='fast_two_sum', lower='two_sum', exact3=k - 3)


# --- The invariant and its fallback -----------------------------------------------------------------

def canonical(f, z):
    """z_i = RU(z_i + z_{i+1}) for every adjacent pair, every limb a number of F."""
    return all(f.isnum(a) for a in z) and all(f.ru(z[i] + z[i + 1]) == z[i] for i in range(len(z) - 1))


def canonical_strong(f, z):
    return all(f.ru(sum(z[i:])) == z[i] for i in range(len(z)))


def failing_pairs(f, z):
    return [i for i in range(len(z) - 1) if f.ru(z[i] + z[i + 1]) != z[i]]


def tested(o, z):
    """The invariant test as the listing would compute it: k - 1 sums and comparisons."""
    ok = True
    for i in range(len(z) - 1):
        o.n['add'] += 1
        o.n['test'] += 1
        ok = ok and (o.f.ru(z[i] + z[i + 1]) == z[i])
    return ok


def fallback_two(o, z):
    """A canonical upper expansion of sum(z) by construction: two_sum(z0, RU-sum of the rest),
    padded with zeros (the four-limb design's step 3 of F-A, generic)."""
    k = len(z)
    if k == 1:
        return list(z)
    h, l = two_sum(o, z[0], rusum_bottom(o, z[1:]))
    return [h, l] + [Q(0)] * (k - 2)


def safe(o, z, passes=None):
    """The fallback, generic: keep z if canonical; else renormalize again, up to `passes` times
    (default k - 2), keeping the first canonical result; else the two-limb normalization padded.
    Returns (result, path): 1 kept, 2 renormalized, 3 two limbs. passes = 1 is the four-limb
    design's F-A; for k >= 5 it is not enough (results/sample_k568_fallback_FA.txt: after deep
    cancellations its two-limb path loses all but two limbs), while k - 2 passes sufficed in every
    sample (README, the invariant)."""
    if tested(o, z):
        return z, 1
    k = len(z)
    if passes is None:
        passes = max(1, k - 2)
    for _ in range(passes):
        z = renorm(o, z, k)
        if tested(o, z):
            return z, 2
    return fallback_two(o, z), 3


# --- Ports of the shipped and experimental networks (for comparisons) ------------------------------

def add_r(o, xh, xl, yh, yl):
    """The two-limb listing upward_add_2 without its specials (Upward2RealSum.add_r)."""
    s, e = two_sum(o, xh, yh)
    t, f = two_sum_nonpos(o, xl, yl)
    v, g = two_sum(o, s, o.add(e, t))
    return two_sum(o, v, o.add(f, g))


def pair_mul(o, ph, pl, qh, ql):
    """The two-limb pair_mul (Upward2RealDefs.pair_mul)."""
    p = o.mul(ph, qh)
    e = o.fms(ph, qh, p)
    c = o.fma(ph, ql, o.fma(pl, qh, o.mul(pl, ql)))
    w = o.add(e, c)
    return fast_two_sum(o, p, w)


def cascade4(o, x, y):
    big = o.ge_abs(x, y)
    a = o.sel(big, x, y)
    b = o.sel(big, y, x)
    s = o.add(x, y)
    r = o.sub(a, s)
    c1 = o.add(r, b)
    n1 = o.sub(r, c1)
    c2 = o.add(b, n1)
    n2 = o.sub(n1, c2)
    c3 = o.add(b, n2)
    return s, c1, c2, c3


def renorm5_sum(o, c0, c1, c2, c3, c4):
    v, w4 = two_sum_nonpos(o, c3, c4)
    v, w3 = two_sum_nonpos(o, c2, v)
    v, w2 = two_sum_nonpos(o, c1, v)
    z0, w1 = two_sum(o, c0, v)
    v, k4 = two_sum_nonpos(o, w3, w4)
    v, k3 = two_sum_nonpos(o, w2, v)
    z1, k2 = two_sum_nonpos(o, w1, v)
    v, j4 = two_sum_nonpos(o, k3, k4)
    z2, j3 = two_sum_nonpos(o, k2, v)
    z3 = o.add(j3, j4)
    return [z0, z1, z2, z3]


def qadd_accurate(o, x, y):
    """The experimental four-limb sum's fast network (upward4.hpp, qadd_accurate)."""
    s0, c1, c2, c3 = cascade4(o, x[0], y[0])
    s1, e1 = two_sum_nonpos(o, x[1], y[1])
    s2, e2 = two_sum_nonpos(o, x[2], y[2])
    s3, e3 = two_sum_nonpos(o, x[3], y[3])
    t1, f1 = two_sum_nonpos(o, s1, c1)
    s0, t1 = two_sum(o, s0, t1)
    u, g1 = two_sum_nonpos(o, s2, e1)
    u, g2 = two_sum_nonpos(o, u, f1)
    t2, g3 = two_sum_nonpos(o, u, c2)
    u, h1 = two_sum_nonpos(o, s3, e2)
    u, h2 = two_sum_nonpos(o, u, g1)
    t3, h3 = two_sum_nonpos(o, u, g2)
    t4 = o.add(o.add(c3, g3), o.add(e3, o.add(h1, o.add(h2, h3))))
    return renorm5_sum(o, s0, t1, t2, t3, t4)


def renorm4_mul(o, c0, c1, c2, c3):
    """The experimental renorm4_mul without its tests of exactness (they protect tightness only;
    the four-limb design removes them, decision 5)."""
    v, w3 = two_sum(o, c2, c3)
    s1 = o.add(c1, v)
    r = o.sub(c1, s1)
    o.test()
    y, k = fast_two_sum(o, r, v)
    z0, w1 = fast_two_sum(o, c0, s1)
    v, k3 = two_sum_nonpos(o, y, w3)
    z1, k2 = two_sum_nonpos(o, w1, v)
    z2, z3 = two_sum_nonpos(o, k2, o.add(k3, k))
    return [z0, z1, z2, z3]


def qmul(o, a, b):
    """The experimental four-limb product network (upward4.hpp, qmul, kMixed = false), without
    the tests of exactness and of underflow."""
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    p = o.mul(a0, b0)
    e00 = o.fms(a0, b0, p)
    m01, m10 = o.mul(a0, b1), o.mul(a1, b0)
    e01, e10 = o.fms(a0, b1, m01), o.fms(a1, b0, m10)
    m02, m11, m20 = o.mul(a0, b2), o.mul(a1, b1), o.mul(a2, b0)
    e02, e11, e20 = o.fms(a0, b2, m02), o.fms(a1, b1, m11), o.fms(a2, b0, m20)
    c3 = o.fma(a0, b3, o.fma(a1, b2, o.fma(a2, b1, o.mul(a3, b0))))
    c4 = o.fma(a1, b3, o.fma(a2, b2, o.fma(a3, b1, o.fma(a2, b3, o.fma(a3, b2, o.mul(a3, b3))))))
    t1, f1 = two_sum(o, m01, m10)
    t1, f2 = two_sum(o, t1, e00)
    u, g1 = two_sum(o, m02, m20)
    u, g2 = two_sum(o, u, m11)
    kk, h1 = two_sum_nonpos(o, e01, e10)
    kk, h2 = two_sum_nonpos(o, kk, f1)
    kk, h3 = two_sum_nonpos(o, kk, f2)
    t2, g3 = two_sum(o, u, kk)
    t3 = o.add(o.add(o.add(g1, g2), o.add(g3, h1)),
               o.add(o.add(h2, h3), o.add(o.add(e02, e11), o.add(e20, o.add(c3, c4)))))
    return renorm4_mul(o, p, t1, t2, t3)


# --- Values and the interval -------------------------------------------------------------------------

def val(z):
    return sum(z, Q(0))


def neg_list(z):
    return [-a for a in z]


def head_le0(z):
    return z[0] <= 0


def lexmax(z, w):
    """The greater of two canonical expansions: the lexicographic maximum of their limbs."""
    for a, b in zip(z, w):
        if a != b:
            return z if a > b else w
    return z


def interval_mul_k(o, xu, xn, yu, yn, mul=mul_k):
    """The product of two intervals [-xn, xu] x [-yn, yu] (k-limb upper bounds xu and negated lower
    bounds xn), by the signs of the heads, as the two-limb kernel's case table (mul_branch):
    returns (zu, zn). Every lane is a product network on bounds or negated bounds, so its value is
    at least the corner product it is used for."""
    b_le0, a_ge0 = head_le0(xu), head_le0(xn)    # b <= 0, a >= 0
    d_le0, c_ge0 = head_le0(yu), head_le0(yn)
    o.n['test'] += 4
    # corners: b = xu, a = -xn, d = yu, c = -yn
    if a_ge0 and c_ge0:      # x >= 0, y >= 0: [ac, bd]
        return mul(o, xu, yu), mul(o, neg_list(xn), yn)
    if b_le0 and d_le0:      # x <= 0, y <= 0: [bd, ac]
        return mul(o, xn, yn), mul(o, neg_list(xu), yu)
    if a_ge0 and d_le0:      # x >= 0, y <= 0: [bc, ad]
        return mul(o, neg_list(xn), yu), mul(o, xu, yn)
    if b_le0 and c_ge0:      # x <= 0, y >= 0: [ad, bc]
        return mul(o, xu, neg_list(yn)), mul(o, xn, yu)
    if a_ge0:                # x >= 0, y contains 0: [bc, bd]
        return mul(o, xu, yu), mul(o, xu, yn)
    if b_le0:                # x <= 0, y contains 0: [ad, ac]
        return mul(o, xn, yn), mul(o, xn, yu)
    if c_ge0:                # y >= 0, x contains 0: [ad, bd]
        return mul(o, xu, yu), mul(o, xn, yu)
    if d_le0:                # y <= 0, x contains 0: [bc, ac]
        return mul(o, xn, yn), mul(o, xu, yn)
    # both contain 0: hi = max(bd, ac), -lo = max(-ad, -bc)
    return (lexmax(mul(o, xu, yu), mul(o, xn, yn)), lexmax(mul(o, xn, yu), mul(o, xu, yn)))


# --- The ball rounded upward ----------------------------------------------------------------------------

def mag(o, c):
    """An upper bound of |sum(c)| for any numbers: the greater of the RU-sums of c and of -c."""
    return o.max(rusum_bottom(o, c), rusum_bottom(o, [o.neg(a) for a in c]))


def spread_cheap(o, z, n):
    """An upper bound of sum(z) + sum(n), limb by limb then summed: RU-sum of RU(z_i + n_i).
    Two-limb accurate only: z and n are the upper expansions of v and -v, whose limbs do not
    cancel one by one (z0 + n0 is a gap of the format), so each sum rounds at u^2 of v."""
    return rusum_bottom(o, [o.add(a, b) for a, b in zip(z, n)])


def spread(o, z, n, add=None):
    """An upper bound of sum(z) + sum(n) with k-limb accuracy: the RU-sum of the k-limb sum of z
    and n (the width of the interval [-n, z], as the interval's width kernel computes it)."""
    return rusum_bottom(o, (add or add_k)(o, z, n))


def ball_add_B(o, cx, rx, cy, ry, add=add_k):
    """Ball sum, two-lane form: the centre's sum computed upward on both lanes (z >= cx + cy,
    n >= -(cx + cy): the interval sum of the point intervals), the radius RU(RU(rx + ry) + w)
    with w >= sum(z) + sum(n) >= |sum(z) - (cx + cy)|. Containment needs only the upper-bound
    chains of the network."""
    z = add(o, cx, cy)
    n = add(o, neg_list(cx), neg_list(cy))
    w = spread(o, z, n)
    return z, o.add(o.add(rx, ry), w)


def ball_add_A(o, cx, rx, cy, ry, A, B, add=add_k):
    """Ball sum, a-priori form: one lane, the radius RU(RU(rx + ry) + RU(A mag(z) + B)), for an
    excess bound sum(z) - (cx + cy) <= A |cx + cy| + B of the network (A, B as fractions; the
    caller passes a PROVED pair, e.g. the two-limb 64 u^2, 16 eta). Containment needs that bound."""
    z = add(o, cx, cy)
    mz = mag(o, z)
    A1 = o.f.ru(A / (1 - A))      # |cx + cy| <= (|z| + B) / (1 - A)
    e = o.fma(A1, mz, o.f.ru(B / (1 - A) + B))
    return z, o.add(o.add(rx, ry), e)


def ball_mul_B(o, cx, rx, cy, ry, mul=mul_k):
    z = mul(o, cx, cy)
    n = mul(o, neg_list(cx), cy)
    w = spread(o, z, n)
    ax, ay = mag(o, cx), mag(o, cy)
    r = o.fma(ax, ry, o.fma(ay, rx, o.fma(rx, ry, w)))
    return z, r


def ball_sqr_B(o, cx, rx, mul=mul_k):
    z = mul(o, cx, cx)
    n = mul(o, neg_list(cx), cx)
    w = spread(o, z, n)
    ax = mag(o, cx)
    t = o.fma(ax, o.add(rx, rx), o.fma(rx, rx, w))
    return z, t
