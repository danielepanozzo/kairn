# Step W3: the width bound E <= A_k u^k |v| is FALSE for the generic product at k >= 6, far from
# underflow (binary64, |v| about 1): P = (1, -2^-900, 0, ...), Q = (1, -2^-60, -2^-120, 0, ...).
# The level 2 gathers its products by two_sum3 (j <= k - 3) and the positive product of two tails
# a1 b1 (about 2^-960) far below a0 b2 (2^-120) loses about rho^3 |a0 b2| there; relative to u^k |v|
# this is about 2^(53 (k - 3) - 120 - 159): small at k <= 5, large from k = 6.
#   python3 generic_k.py
from net import *

if __name__ == '__main__':
    f = upk.Fmt(53, -1074)
    for k in (3, 4, 5, 6, 7):
        P = [Q(1), -Q(2) ** -900] + [Q(0)] * (k - 2)
        Qv = [Q(1), -Q(2) ** -60, -Q(2) ** -120] + [Q(0)] * (k - 3)
        assert upk.canonical(f, P) and upk.canonical(f, Qv)
        zs, path, v, E = run(f, P, Qv)
        print('k %d: E/(u^k|v|) = %.4g, log2(E/|v|) = %d, guard path %d' % (
            k, fl(E / (f.u ** k * abs(v))), lg(E / abs(v)), path))
