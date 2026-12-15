"""Step E2: magnitude bounds through add44 assuming every Fast2Sum exact (O1): each register bounded by a
polynomial in u times |x0| (Sx) and |y0| (Sy). Gives the constant of the dropped errors (O2, form A)."""
from fractions import Fraction as Fr
from e2abs import NET

def padd(a, b):
    r = dict(a)
    for k, v in b.items(): r[k] = r.get(k, 0) + v
    return r
def pmulu(a, n=1): return {k + n: v for k, v in a.items()}
def pscale(a, c): return {k: v * c for k, v in a.items()}
# bounds: pair (poly for Sx, poly for Sy)
def badd(a, b): return (padd(a[0], b[0]), padd(a[1], b[1]))
def bmulu(a): return (pmulu(a[0]), pmulu(a[1]))
def bscale(a, c): return (pscale(a[0], c), pscale(a[1], c))
def order(a): return min([k for k, v in list(a[0].items()) + list(a[1].items()) if v] or [99])
def lead(a):
    o = order(a); return a[0].get(o, 0) + a[1].get(o, 0)
def bmin(a, b):
    oa, ob = order(a), order(b)
    if oa != ob: return a if oa > ob else b
    return a if lead(a) <= lead(b) else b
def ev(a, u):   # value with Sx = Sy = 1 bounded by max: we need coefficient of S = Sx + Sy: take max of the two
    vx = sum(v * u ** k for k, v in a[0].items()); vy = sum(v * u ** k for k, v in a[1].items())
    return max(vx, vy)

one = {0: Fr(1)}
regs = [({0: Fr(1)}, {}), ({}, {0: Fr(1)}), ({1: Fr(1)}, {}), ({}, {1: Fr(1)}), ({2: Fr(1)}, {}), ({}, {2: Fr(1)}), ({3: Fr(1)}, {}), ({}, {3: Fr(1)})]
drops = []
for (k, i, j) in NET:
    a, b = regs[i], regs[j]
    sab = badd(a, b)
    s = badd(sab, bmulu(sab))                 # |RN(a+b)| <= (1+u)(|a|+|b|)
    e = bmin(bmin(a, b), bmulu(sab))          # |err| <= min(|a|,|b|), <= u(|a|+|b|)
    regs[i] = s
    if k == 'PL':
        regs[j] = ({}, {}); drops.append(e)
    else:
        regs[j] = e
tot = drops[0]
for d in drops[1:]: tot = badd(tot, d)
print('drop orders', [order(d) for d in drops], 'leading coefficients', [lead(d) for d in drops])
print('total: order', order(tot))
for p in (3, 5, 11, 24, 53):
    u = Fr(1, 2 ** p)
    c = ev(tot, u) / u ** 4
    print('p=%d: |dropped| <= %.4f u^4 max(|x0|,|y0|)-weighted, i.e. <= %.4f u^4 (|x0|+|y0|)' % (p, float(c), float(c)))
