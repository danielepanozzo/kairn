"""Sanity checks of upk.py: the generic algorithms at k = 2 against the two-limb listings (the same
values and the same operation counts), and at k = 3..5 the upper bound, the numbers of F, the later
limbs not positive and the last pair upper-normalized, on random canonical operands."""
import random
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from upk import Fmt, Ops, Q, add_k, add_r, mul_k, pair_mul, canonical, val, neg_list, qadd_accurate, qmul  # noqa: E402


def rnum(f, lo=-12, hi=4):
    m = random.randint(2 ** (f.p - 1), 2 ** f.p - 1)
    e = random.randint(lo, hi)
    return f.ru(Q(random.choice([-1, 1]) * m) * Q(2) ** (e - f.p + 1))


def rcanon(f, k):
    """A canonical k-limb expansion of a random rational V: z_i = RU(V - z_0 - ... - z_{i-1})."""
    V = rnum(f) + Q(random.randint(-2 ** 40, 2 ** 40), 2 ** 60) * rnum(f)
    z, r = [], V
    for _ in range(k):
        h = f.ru(r)
        z.append(h)
        r = r - h
    return z


def main():
    f = Fmt(5, -20)
    for x in [Q(1), Q(3, 2), Q(-1), Q(0), f.eta, -f.eta, Q(2) ** -16]:
        p = f.pred(x)
        assert p < x and f.isnum(p) and f.ru((p + x) / 2) == x, (x, p)
    random.seed(1)
    for _ in range(3000):
        x, y = rcanon(f, 2), rcanon(f, 2)
        assert canonical(f, x) and canonical(f, y)
        o, o2 = Ops(f), Ops(f)
        a = add_r(o, x[0], x[1], y[0], y[1])
        b = add_k(o2, x, y, m=0)
        assert list(a) == b and o.n == o2.n, (x, y, a, b, o.n, o2.n)
        o3, o4 = Ops(f), Ops(f)
        c = pair_mul(o3, x[0], x[1], y[0], y[1])
        d = mul_k(o4, x, y)
        assert list(c) == d and o3.n == o4.n, (x, y, c, d)
    print("k=2: add_k(m=0) is add_r and mul_k is pair_mul (values and counts):", dict(o.n), dict(o3.n))
    for k in (3, 4, 5):
        nc = 0
        for _ in range(2000):
            x, y = rcanon(f, k), rcanon(f, k)
            for fn, exact in ((lambda o: add_k(o, x, y), val(x) + val(y)),
                              (lambda o: mul_k(o, x, y), val(x) * val(y)),
                              (lambda o: mul_k(o, neg_list(x), y), -val(x) * val(y))):
                o = Ops(f)
                z = fn(o)
                assert all(f.isnum(t) for t in z)
                assert all(t <= 0 for t in z[1:]), z
                assert val(z) >= exact
                assert f.ru(z[-2] + z[-1]) == z[-2]
            nc += not canonical(f, add_k(Ops(f), x, y))
        print("k=%d: bounds, formats, tails <= 0, last pair normalized; sum not canonical in %d of 2000" % (k, nc))
    for name, fn in (("add_k(4)", lambda o: add_k(o, rcanon(f, 4), rcanon(f, 4))),
                     ("qadd_accurate", lambda o: qadd_accurate(o, rcanon(f, 4), rcanon(f, 4))),
                     ("mul_k(4)", lambda o: mul_k(o, rcanon(f, 4), rcanon(f, 4))),
                     ("qmul", lambda o: qmul(o, rcanon(f, 4), rcanon(f, 4)))):
        o = Ops(f)
        fn(o)
        print(name, dict(o.n), o.total())


if __name__ == "__main__":
    main()
