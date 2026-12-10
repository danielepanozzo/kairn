# A family of counterexamples, for every precision p >= 8, to "the k-limb sum is within
# A u^k |v| + B eta of the exact sum v" at k = 3: add_k with m = k - 1 = 2, then the guard (one
# pass of renormalization) gives a canonical result above v by 3/17 of v.
#   x = (-a 2^-p, -(2 + rho) 2^-2p, -(2^p - 17) 2^(-4p-2))
#   y = ((a + 1) 2^-p, -(2^p - 3) 2^-2p, -((1 - rho) 2^p - 1/4) 2^-3p)
# with a = 2^(p-1) + 47 and rho = 51/64 (so that every limb is a number of p bits); the exact
# sum is v = 17 2^(-4p-2), about 4 u^4 |x|: the cancellation goes one level deeper than the
# three limbs. Checked with the exact reference model (../upk.py, rationals); far from
# underflow (emin far below every intermediate), at several scales. Exit status 1 on a mismatch.
import os, sys
from fractions import Fraction as Q
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import upk

def family(p, scale_exp=0):
    P = Q(2) ** p
    two = Q(2)
    a = 2 ** (p - 1) + 47
    rho = Q(51, 64)
    x = [-a * two ** -p, -(2 + rho) * two ** (-2 * p), -(P - 17) * two ** (-4 * p - 2)]
    y = [(a + 1) * two ** -p, -(P - 3) * two ** (-2 * p), -((1 - rho) * P - Q(1, 4)) * two ** (-3 * p)]
    s = two ** scale_exp
    return [c * s for c in x], [c * s for c in y]

def run(p, emin, scale_exp=0):
    fm = upk.Fmt(p, emin)
    o = upk.Ops(fm)
    x, y = family(p, scale_exp)
    ok = upk.canonical(fm, x) and upk.canonical(fm, y)
    z = upk.add_k(o, x, y)          # m = k - 1
    zs, path = upk.safe(o, z)       # the test, then up to k - 2 passes, then two limbs
    v = sum(x) + sum(y)
    unit = Q(2) ** (scale_exp - 4 * p - 2)
    E = sum(zs) - v
    good = ok and path == 2 and upk.canonical(fm, zs) and v == 17 * unit and E == 3 * unit
    print('p=%d emin=%d scale 2^%d: operands canonical %s; guard path %d (2: the passes); result canonical %s'
          % (p, emin, scale_exp, ok, path, upk.canonical(fm, zs)))
    print('   v = %s * 2^%d; result - v = %s * 2^%d; (result - v)/v = %s; (result - v)/(u^3 |v|) = %.3e'
          % (v / unit, scale_exp - 4 * p - 2, E / unit, scale_exp - 4 * p - 2, E / v,
             float(E / v * Q(2) ** (3 * p))))
    return good

if __name__ == '__main__':
    res = [run(p, -4 * p - 60) for p in (8, 11, 24)]
    res.append(run(53, -1074))           # binary64
    res.append(run(53, -1074, 600))      # binary64, scaled up
    if not all(res):
        print('MISMATCH'); sys.exit(1)
    print('all cases as stated')
