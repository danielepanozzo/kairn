# The counterexample families of cex3.py and cex4.py (every precision p >= 8), as exact rationals
# and as integer counts of a small unit (for sim.py).
from fractions import Fraction as Q

def family3(p, s=0):
    """k = 3: v = 17 2^(-4p-2) (times 2^s); the guarded sum gives 20 2^(-4p-2)."""
    P = Q(2) ** p; t = Q(2)
    a = 2 ** (p - 1) + 47
    rho = Q(51, 64)
    x = [-a * t ** -p, -(2 + rho) * t ** (-2 * p), -(P - 17) * t ** (-4 * p - 2)]
    y = [(a + 1) * t ** -p, -(P - 3) * t ** (-2 * p), -((1 - rho) * P - Q(1, 4)) * t ** (-3 * p)]
    return [c * t ** s for c in x], [c * t ** s for c in y]

def family4(p, s=0):
    """k = 4: v = 17 2^(-5p-3) (times 2^s); the guarded sum gives 24 2^(-5p-3)."""
    P = Q(2) ** p; t = Q(2)
    a = 2 ** (p - 1) + 47
    x = [-a * t ** -p, -(2 + Q(51, 64)) * t ** (-2 * p), -(P + 4) * t ** (-4 * p - 3), -(P - 17) * t ** (-5 * p - 3)]
    y = [(a + 1) * t ** -p, -(P - 3) * t ** (-2 * p), -(13 * P / 64 - Q(1, 4)) * t ** (-3 * p), -(P - 5) * t ** (-4 * p - 3)]
    return [c * t ** s for c in x], [c * t ** s for c in y]

def as_counts(k, p):
    """The family as integer counts of 2^-e, e chosen 60 bits below the smallest limb's unit, so
    that nothing is near the subnormal range of sim.F(p); returns (x, y, e)."""
    x, y = family3(p) if k == 3 else family4(p)
    e = (4 * p + 2 if k == 3 else 5 * p + 3) + 60
    sc = Q(2) ** e
    cx, cy = [c * sc for c in x], [c * sc for c in y]
    assert all(c.denominator == 1 for c in cx + cy)
    return [int(c) for c in cx], [int(c) for c in cy], e
