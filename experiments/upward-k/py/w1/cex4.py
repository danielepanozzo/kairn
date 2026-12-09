# A family for k = 4 and every precision p >= 8 (P = 2^p, a = 2^(p-1) + 47):
#   x = (-a 2^-p, -(2 + 51/64) 2^-2p, -(P + 4) 2^(-4p-3), -(P - 17) 2^(-5p-3))
#   y = ((a + 1) 2^-p, -(P - 3) 2^-2p, -(13P/64 - 1/4) 2^-3p, -(P - 5) 2^(-4p-3))
# exact sum v = 17 2^(-5p-3); add_k (m = 3) and the guard (passes) give a canonical result of
# value 24 2^(-5p-3), above v by 7/17 of v; the experimental four-limb qadd_accurate, guarded the
# same way, gives the same. Checked with ../upk.py (rationals). Exit status 1 on a mismatch.
import os, sys
from fractions import Fraction as Q
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import upk

def family(p, s=0):
    P = Q(2) ** p; t = Q(2)
    a = 2 ** (p - 1) + 47
    x = [-a * t ** -p, -(2 + Q(51, 64)) * t ** (-2 * p), -(P + 4) * t ** (-4 * p - 3), -(P - 17) * t ** (-5 * p - 3)]
    y = [(a + 1) * t ** -p, -(P - 3) * t ** (-2 * p), -(13 * P / 64 - Q(1, 4)) * t ** (-3 * p), -(P - 5) * t ** (-4 * p - 3)]
    return [c * t ** s for c in x], [c * t ** s for c in y]

res = []
for p, emin, s in ((8, -120, 0), (11, -150, 0), (24, -300, 0), (53, -1074, 0), (53, -1074, 600)):
    fm = upk.Fmt(p, emin); o = upk.Ops(fm)
    x, y = family(p, s)
    ok = upk.canonical(fm, x) and upk.canonical(fm, y)
    v = sum(x) + sum(y)
    unit = Q(2) ** (s - 5 * p - 3)
    z = upk.add_k(o, x, y); zs, path = upk.safe(o, z)
    q = upk.qadd_accurate(o, x, y); qs, qpath = upk.safe(o, q)
    good = (ok and path == 2 and upk.canonical(fm, zs) and v == 17 * unit and sum(zs) == 24 * unit
            and sum(qs) == 24 * unit)
    res.append(good)
    print('p=%d scale 2^%d: operands canonical %s; v = %s units of 2^(%d)' % (p, s, ok, v / unit, s - 5 * p - 3))
    print('   add_k + safe: path %d, canonical %s, result %s units, (r - v)/v = %s, (r - v)/(u^4 v) = %.3e'
          % (path, upk.canonical(fm, zs), sum(zs) / unit, (sum(zs) - v) / v, float((sum(zs) - v) / v * Q(2) ** (4 * p))))
    print('   qadd_accurate + safe: path %d, (r - v)/v = %s' % (qpath, (sum(qs) - v) / v))
if not all(res):
    print('MISMATCH'); sys.exit(1)
print('all cases as stated')
