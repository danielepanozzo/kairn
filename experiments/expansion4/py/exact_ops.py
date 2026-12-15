"""The exact operations of the experimental four-limb number (include/kairn/experimental/expansion4.hpp,
EXPERIMENTAL, PARTLY VERIFIED; these operations NOT VERIFIED), checked exhaustively in small binary formats: every normalized four-limb
number of the format, each result compared with the exact one in integer arithmetic. *Measured*, not
proved: what the header argues for float and double is checked here where every case can be tried.

The format F(p, qmin, qmax): the numbers m 2^q with |m| < 2^p and qmin <= q <= qmax, so with gradual
underflow below 2^(qmin + p - 1), eta = 2^qmin and e_max = qmax + p (every number below 2^e_max).
Values are Python integers in units of eta. A four-limb (x0, x1, x2, x3) is normalized when
x_i = RN(x_i + x_(i+1)) for i = 0, 1, 2 (rounding to nearest, ties to even).

What is checked, as the header computes it:
- the roundings to an integer (floor, ceil, trunc, round away, round to even): the limbs up to the
  first that is not an integer, that limb rounded (a half-integer limb decided by the sign of the
  next limb, and with a zero tail by the rule of the tie), the later limbs zero, then the
  renormalization of Hida, Li and Bailey (ARITH 15, 2001) with TwoSum: the value exact and the result
  normalized; a sum that overflows is counted apart (only in formats with e_max <= 4p + 3, which
  float and double are not);
- ldexp for n <= 0: each limb rounded to nearest after the scaling, then the same renormalization:
  normalized, within eta of 2^n x;
- to_down and to_up from the leading pair (x0, x1), and the sign from x0: equal to the exact ones;
- numeric_limits: the largest normalized number is (Omega, h1, h2, h3) of the header, and every
  value m 2^e with 2^(4p-1) <= m < 2^(4p), 2^e >= eta, up to it, is the value of a normalized number
  (digits = 4p).

    python3 exact_ops.py               the formats below (about 15 seconds)
    python3 exact_ops.py P QMIN QMAX   one format, every check
    python3 exact_ops.py digits P      every integer of 4p bits, in F(p, 0, 6p)

Results recorded on 2026-12-14 (every check, 0 failures each): the roundings on F(3, -6, 4),
F(3, -8, 8), F(2, -6, 6), F(2, -6, 10), F(3, -6, 13), F(4, -8, 8) (16 207 to 2 236 807 numbers;
overflows 58, 46, 18, 0, 0 and 622, all where e_max <= 4p + 3); ldexp on F(3, -8, 3), F(2, -8, 4),
F(4, -6, 2), F(3, -10, 2) for n from 0 down to below the range (largest error 0.74 eta); to_down,
to_up and sign on F(3, -6, 4), F(2, -6, 6), F(4, -4, 3); the largest number on F(2, -20, 6),
F(3, -30, 8), F(4, -30, 9), F(5, -40, 12); digits: every integer of 4p bits on F(p, 0, 6p) for p = 2
to 5 (far below the largest number), and every value of 4p bits up to the largest number on
F(2, 0, 10), F(2, 0, 14), F(3, 0, 14), F(3, 0, 18), F(4, 0, 20), F(2, -2, 9), F(3, -1, 13).
"""
import bisect
import sys


class F:
    def __init__(self, p, qmin, qmax):
        self.p, self.qmin, self.qmax = p, qmin, qmax
        self.omega = ((1 << p) - 1) << (qmax - qmin)
        self.e_max = qmax + p
        self.one = 1 << -qmin if qmin <= 0 else None   # 1 in units of eta (None: 1 is below eta's grid)

    def rn(self, v):
        """RN of the integer v (units of eta), ties to even; None when it overflows."""
        if v == 0:
            return 0
        a = abs(v)
        q = max(0, a.bit_length() - self.p)
        m, rem = divmod(a, 1 << q)
        if q > 0 and (rem > 1 << (q - 1) or (rem == 1 << (q - 1) and m & 1)):
            m += 1
        if m >= 1 << self.p:
            m >>= 1
            q += 1
        r = m << q
        return None if r > self.omega else (r if v > 0 else -r)

    def rn_scaled(self, v, n):
        """RN(v 2^n) for n <= 0, v in units of eta: the format's grid at v 2^n."""
        sh = -n
        a = abs(v)
        q = max(0, a.bit_length() - sh - self.p)
        tot = q + sh
        m, rem = divmod(a, 1 << tot)
        if tot > 0 and (rem > 1 << (tot - 1) or (rem == 1 << (tot - 1) and m & 1)):
            m += 1
        if m >= 1 << self.p:
            m >>= 1
            q += 1
        return (m << q) if v >= 0 else -(m << q)

    def floats(self):
        out = {0}
        for q in range(0, self.qmax - self.qmin + 1):
            for m in range((1 << (self.p - 1)) if q > 0 else 1, 1 << self.p):
                out.add(m << q)
                out.add(-(m << q))
        return sorted(out)


class Overflow(Exception):
    pass


def two_sum(fm, a, b):
    s = fm.rn(a + b)
    if s is None:
        raise Overflow
    return s, a + b - s


def normalized(fm, x):
    return all(fm.rn(x[i] + x[i + 1]) == x[i] for i in range(3))


def quads(fm, lead_lo=0, lead_hi=None):
    """Every normalized four-limb number whose leading limb is between lead_lo and lead_hi in magnitude."""
    lead_hi = fm.omega if lead_hi is None else lead_hi
    fl = fm.floats()
    tails = {}

    def tail(a):
        if a not in tails:
            tails[a] = [t for t in fl if fm.rn(a + t) == a and (a != 0 or t == 0)]
        return tails[a]
    for x0 in fl:
        if lead_lo <= abs(x0) <= lead_hi:
            for x1 in tail(x0):
                for x2 in tail(x1):
                    for x3 in tail(x2):
                        yield (x0, x1, x2, x3)


def renormalize(fm, c):
    """The header's renormalize: Hida, Li and Bailey's, with TwoSum."""
    c0, c1, c2, c3 = c
    s, c3 = two_sum(fm, c2, c3)
    s, c2 = two_sum(fm, c1, s)
    c0, c1 = two_sum(fm, c0, s)
    z0, z1, z2, z3 = c0, c1, 0, 0
    if z1 != 0:
        z1, z2 = two_sum(fm, z1, c2)
        if z2 != 0:
            z2, z3 = two_sum(fm, z2, c3)
        else:
            z1, z2 = two_sum(fm, z1, c3)
    else:
        z0, z1 = two_sum(fm, z0, c2)
        if z1 != 0:
            z1, z2 = two_sum(fm, z1, c3)
        else:
            z0, z1 = two_sum(fm, z0, c3)
    return (z0, z1, z2, z3)


KINDS = ("floor", "ceil", "trunc", "even", "away")


def rounding(kind, num, den):
    """The integer that kind makes of num/den."""
    f, d = divmod(num, den)
    if kind == "floor":
        return f
    if kind == "ceil":
        return f + (d != 0)
    if kind == "trunc":
        return f if num >= 0 else f + (d != 0)
    if 2 * d != den:
        return f + (2 * d > den)
    if kind == "even":
        return f + (f & 1)
    return f + 1 if num > 0 else f


def to_integer(fm, kind, x):
    """The header's to_integer."""
    one = fm.one
    lim = lambda k, a: rounding(k, a, one) * one     # the one-limb rounding, exact
    is_int = lambda a: a % one == 0
    i = next((j for j in range(4) if not is_int(x[j])), 4)
    if i == 4:
        return x
    a, nxt = x[i], (x[i + 1] if i < 3 else 0)
    if kind in ("floor", "ceil"):
        r = lim(kind, a)
    elif kind == "trunc":
        r = lim("floor" if x[0] > 0 else "ceil", a)
    elif not is_int(a + a):
        r = lim("even", a)
    elif nxt > 0:
        r = a + one // 2
    elif nxt < 0:
        r = a - one // 2
    elif kind == "even":
        r = lim("even", a)
    else:
        r = a + one // 2 if x[0] > 0 else a - one // 2
    return renormalize(fm, list(x[:i]) + [r] + [0] * (3 - i))


def check_roundings(fm):
    n = bad = over = 0
    for x in quads(fm):
        n += 1
        for kind in KINDS:
            try:
                z = to_integer(fm, kind, x)
            except Overflow:
                over += 1
                continue
            if sum(z) != rounding(kind, sum(x), fm.one) * fm.one or not normalized(fm, z):
                bad += 1
                if bad <= 5:
                    print("  FAIL", kind, x, "->", z)
    print("roundings  F(%d, %d, %d), e_max %d: %d numbers, %d failures, %d overflows%s" % (
        fm.p, fm.qmin, fm.qmax, fm.e_max, n, bad, over,
        "" if not over else " (e_max <= 4p + 3: %s)" % (fm.e_max <= 4 * fm.p + 3)))
    return bad == 0 and (over == 0 or fm.e_max <= 4 * fm.p + 3)


def check_ldexp(fm, nlo):
    n = bad = 0
    worst = 0.0
    for x in quads(fm):
        for k in range(nlo, 1):
            n += 1
            z = renormalize(fm, tuple(fm.rn_scaled(v, k) for v in x))
            err = abs(sum(z) * (1 << -k) - sum(x)) / (1 << -k)
            worst = max(worst, err)
            if not normalized(fm, z) or err >= 1:
                bad += 1
                if bad <= 5:
                    print("  FAIL ldexp", x, k, "->", z)
    print("ldexp      F(%d, %d, %d), n from 0 to %d: %d cases, %d failures, largest error %.4f eta" % (
        fm.p, fm.qmin, fm.qmax, nlo, n, bad, worst))
    return bad == 0


def check_directed(fm):
    fl = fm.floats()
    n = bad = 0
    for x in quads(fm):
        n += 1
        v = sum(x)
        i = fl.index(x[0])
        down = (fl[i - 1] if i > 0 else "-inf") if x[1] < 0 else x[0]
        up = (fl[i + 1] if i + 1 < len(fl) else "+inf") if x[1] > 0 else x[0]
        j = bisect.bisect_right(fl, v)
        k = bisect.bisect_left(fl, v)
        want_down = fl[j - 1] if j > 0 else "-inf"
        want_up = fl[k] if k < len(fl) else "+inf"
        if down != want_down or up != want_up or (x[0] > 0) - (x[0] < 0) != (v > 0) - (v < 0):
            bad += 1
            if bad <= 5:
                print("  FAIL to_down/to_up/sign", x)
    print("to_down, to_up, sign  F(%d, %d, %d): %d numbers, %d failures" % (fm.p, fm.qmin, fm.qmax, n, bad))
    return bad == 0


def largest(fm):
    """The header's max(), in units of eta."""
    p, e = fm.p, fm.e_max
    u = lambda k: 1 << (k - fm.qmin)
    return (fm.omega + u(e - p - 1) - u(e - 2 * p - 1) + u(e - 2 * p - 2) - u(e - 3 * p - 2) +
            u(e - 3 * p - 3) - u(e - 4 * p - 3))


def check_largest(fm):
    best = max(sum(x) for x in quads(fm, fm.omega, fm.omega))
    ok = best == largest(fm)
    print("max()      F(%d, %d, %d): largest normalized value %s the header's" % (
        fm.p, fm.qmin, fm.qmax, "is" if ok else "IS NOT"))
    return ok


def check_digits(fm):
    vals = set(sum(x) for x in quads(fm))
    top = max(vals)
    p = fm.p
    total = missing = 0
    e = 0
    while (1 << (4 * p - 1)) << e <= top:
        for m in range(1 << (4 * p - 1), 1 << (4 * p)):
            v = m << e
            if v > top:
                break
            total += 1
            missing += v not in vals
        e += 1
    print("digits     F(%d, %d, %d): %d values of 4p bits up to the largest, %d not four-limb numbers" % (
        fm.p, fm.qmin, fm.qmax, total, missing))
    return missing == 0


def check_integers(p):
    """Every integer m with 2^(4p-1) <= m < 2^(4p) the value of a normalized number of F(p, 0, 6p)
    (eta = 1, far below the largest number): the leading limbs between 2^(4p-1) and 2^(4p) suffice."""
    fm = F(p, 0, 6 * p)
    lo, hi = 1 << (4 * p - 1), 1 << (4 * p)
    vals = set(sum(x) for x in quads(fm, lo, hi))
    missing = sum(m not in vals for m in range(lo, hi))
    print("digits     F(%d, 0, %d): %d integers of 4p bits, %d not four-limb numbers" % (p, 6 * p, hi - lo, missing))
    return missing == 0


def main(argv):
    ok = True
    if len(argv) == 2 and argv[0] == "digits":
        ok &= check_integers(int(argv[1]))
    elif len(argv) == 3:
        fm = F(*map(int, argv))
        ok &= check_roundings(fm)
        ok &= check_ldexp(fm, fm.qmin - fm.qmax - fm.p - 2)
        ok &= check_directed(fm)
        ok &= check_largest(fm)
        if fm.qmin == 0:
            ok &= check_digits(fm)
    else:
        for f in ((3, -6, 4), (2, -6, 10), (3, -8, 8)):
            ok &= check_roundings(F(*f))
        for f, nlo in (((3, -8, 3), -12), ((2, -8, 4), -14)):
            ok &= check_ldexp(F(*f), nlo)
        for f in ((3, -6, 4), (2, -6, 6)):
            ok &= check_directed(F(*f))
        for f in ((2, -20, 6), (3, -30, 8)):
            ok &= check_largest(F(*f))
        for f in ((2, 0, 10), (3, 0, 14)):
            ok &= check_digits(F(*f))
        for p in (2, 3, 4, 5):
            ok &= check_integers(p)
    print("all checks passed" if ok else "FAILURES")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
