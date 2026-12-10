# Exact simulation on integer counts of eta = 2^emin (sums of numbers of F stay integers).
# Format: precision p, gradual underflow; a count n is a number of F iff n == 0 or
# n = M*2^e with |M| < 2^p, e >= 0.
import random, itertools, sys

class F:
    def __init__(s, p): s.p = p
    def q(s, n):   # quantum exponent of a nonzero count
        e = abs(n).bit_length() - s.p
        return e if e > 0 else 0
    def ru(s, n):
        if n == 0: return 0
        e = s.q(n)
        if e == 0: return n
        m = -((-n) >> e)   # ceil(n / 2^e)
        return m << e
    def isnum(s, n): return s.ru(n) == n
    def pred(s, n):
        # greatest number < n
        if n > 0:
            e = s.q(n)
            if e > 0 and n == 1 << (s.p - 1 + e): return n - (1 << (e - 1))
            return n - (1 << e)
        return -s.succ(-n)
    def succ(s, n):  # least number > n, n >= 0
        if n == 0: return 1
        return n + (1 << s.q(n))

def two_sum(f, a, b):
    s = f.ru(a + b)
    t1 = f.ru(f.ru(a - s) + b)
    t2 = f.ru(f.ru(b - s) + a)
    return s, min(t1, t2)

def fast_two_sum(f, a, b):
    s = f.ru(a + b)
    return s, f.ru(f.ru(a - s) + b)

def two_sum_nonpos(f, a, b):
    return fast_two_sum(f, min(a, b), max(a, b))

def rusum_bottom(f, L):
    acc = L[-1]
    for t in reversed(L[:-1]): acc = f.ru(acc + t)
    return acc

def rusum_left(f, L):
    acc = L[0]
    for t in L[1:]: acc = f.ru(acc + t)
    return acc

def renorm(f, b, k, top=two_sum):
    if k == 1: return [rusum_bottom(f, b)]
    if len(b) == 1: return [b[0]] + [0] * (k - 1)
    if k == 2:
        return list(top(f, b[0], rusum_bottom(f, b[1:])))
    v = b[-1]; errs = []
    for i in range(len(b) - 2, 0, -1):
        v, w = two_sum_nonpos(f, b[i], v)
        errs.append(w)
    z0, w1 = top(f, b[0], v)
    errs.append(w1); errs.reverse()
    return [z0] + renorm(f, errs, k - 1, top=two_sum_nonpos)

def heads(f, x0, y0, m):
    s, c1 = two_sum(f, x0, y0)
    cs = [c1]
    if m >= 2:
        big = abs(x0) >= abs(y0)
        a, b = (x0, y0) if big else (y0, x0)
        n = f.ru(a - s); prev = c1
        for _ in range(2, m + 1):
            n = f.ru(n - prev)
            prev = f.ru(b + n)
            cs.append(prev)
    return s, cs

def add_k(f, x, y, m=None):
    k = len(x)
    if m is None: m = k - 1
    if k == 1: return [f.ru(x[0] + y[0])]
    s0, cs = heads(f, x[0], y[0], k - 1)
    S, E = [None] * k, [None] * k
    for i in range(1, k):
        S[i], E[i] = two_sum_nonpos(f, x[i], y[i])
    carries = []
    t = [None] * (k + 1)
    for j in range(1, k):
        L = [cs[j - 1], S[j]] + ([E[j - 1]] if j >= 2 else []) + carries
        if j <= m:
            acc = L[0]; carries = []
            for term in L[1:]:
                acc, err = two_sum_nonpos(f, acc, term)
                carries.append(err)
            t[j] = acc
        else:
            t[j] = rusum_left(f, L); carries = []
    t[k] = rusum_left(f, [E[k - 1]] + carries)
    v, g = two_sum(f, s0, t[1])
    return renorm(f, [v, g] + t[2:k + 1], k)

def peel(f, X, k):
    z = []
    R = X
    for i in range(k):
        zi = f.ru(R)
        z.append(zi); R -= zi
    return z

def add_k_b(f, x, y, m=None):
    """the list b given to the final renorm of add_k."""
    k = len(x)
    if m is None: m = k - 1
    s0, cs = heads(f, x[0], y[0], k - 1)
    S, E = [None] * k, [None] * k
    for i in range(1, k):
        S[i], E[i] = two_sum_nonpos(f, x[i], y[i])
    carries = []
    t = [None] * (k + 1)
    for j in range(1, k):
        L = [cs[j - 1], S[j]] + ([E[j - 1]] if j >= 2 else []) + carries
        if j <= m:
            acc = L[0]; carries = []
            for term in L[1:]:
                acc, err = two_sum_nonpos(f, acc, term)
                carries.append(err)
            t[j] = acc
        else:
            t[j] = rusum_left(f, L); carries = []
    t[k] = rusum_left(f, [E[k - 1]] + carries)
    v, g = two_sum(f, s0, t[1])
    return s0, t, [v, g] + t[2:k + 1]

def lg(n):
    import math
    if n == 0: return '0'
    return ('-' if n < 0 else '+') + '2^%.2f' % math.log2(abs(n))

def pair_ok(f, a, b): return f.ru(a + b) == a
def failing(f, z): return [i for i in range(len(z) - 1) if not pair_ok(f, z[i], z[i + 1])]
def canonical(f, z): return all(f.isnum(a) for a in z) and not failing(f, z)
def strong_ok(f, z): return [f.ru(sum(z[i:])) == z[i] for i in range(len(z))]

def rand_num(f, lo_e, hi_e, sign=None):
    """a random number of F with magnitude about 2^e, e in [lo_e, hi_e] (counts)."""
    e = random.randint(lo_e, hi_e)
    if e < f.p:
        n = random.randint(0, (1 << e) if e >= 0 else 1)
    else:
        n = random.randint(1 << (f.p - 1), (1 << f.p) - 1) << (e - f.p + 1)
    if sign is None: sign = random.choice([-1, 1])
    return sign * n

def rand_canonical(f, k, top_e):
    """a random canonical k-limb upper expansion with head magnitude ~2^top_e."""
    while True:
        z0 = rand_num(f, top_e - 1, top_e)
        z = [z0]
        ok = True
        for i in range(1, k):
            # z_i in (pred(z_{i-1}) - z_{i-1}, 0], then strong form fixed later
            g = z[-1] - f.pred(z[-1])   # gap below
            if g <= 1:
                z.append(0); continue
            # choose z_i uniformly-ish among numbers in (-g, 0]
            e = random.randint(0, max(0, g.bit_length() - 1))
            c = -rand_num(f, max(0, e - 3), e, sign=1)
            if -c >= g: c = 0
            z.append(c)
        if canonical(f, z) and all(strong_ok(f, z)):
            return z
