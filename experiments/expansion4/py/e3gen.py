"""EXPERIMENT (step E3), untrusted: the clauses of the abstraction of an accumulation network (TwoSum
and PL gates; Fast2Sum gates are modeled as TwoSum, sound once earlier gates are proved exact). Atoms:
sigma(x) - sigma(y) <= c0 + c1 p. Each object r has variables Z (1 iff r = 0), S (1 iff r > 0), M (mag),
V (2-adic valuation), H (least H with |r| <= 2^H), N (mag(2^M - |r|) - 1), L (mag(|r| - 2^(M-1))). Each
rule is tagged with its schema name. The clauses must equal those of rocq/E3Gen.v, now proofs/theories/AbsClauses.v (the trusted mirror):
a certificate is checked against the Rocq clauses, so a difference only makes the check fail."""
import sys

ATTRS = 'ZSMVHNL'


NOBJ = 8 + 3 * 31


def obj_index(r):
    if r[0] in 'xy':
        return (0 if r[0] == 'x' else 4) + int(r[1:])
    t = int(r[1:])
    return 8 + 3 * (t - 1) + 'cse'.index(r[0])


def obj_name(i):
    if i < 8:
        return ('x' if i < 4 else 'y') + str(i % 4)
    t, k = divmod(i - 8, 3)
    return 'cse'[k] + str(t + 1)


class Gen:
    def __init__(self):
        self.vars = {'ZERO': 0}
        self.names = ['ZERO'] + [ATTRS[k % 8] + obj_name(k // 8) if k % 8 < len(ATTRS) else '-'
                                 for k in range(8 * NOBJ)]
        for i, n in enumerate(self.names):
            if n != '-':
                self.vars[n] = i
        self.atoms = {}       # (x, y, c0, c1) -> id (1-based)
        self.alist = []
        self.clauses = []     # (tag, [lits])
        self.objs = []

    def v(self, name):
        return self.vars[name]

    def le(self, x, y, c0=0, c1=0):
        """raw literal sigma(x) - sigma(y) <= c0 + c1 p (the atoms are numbered by intern, in write)."""
        xi, yi = self.v(x), self.v(y)
        key = (xi, yi, c0, c1)
        if key in self.atoms:
            return self.atoms[key]
        self.alist.append(key)
        self.atoms[key] = len(self.alist)
        return len(self.alist)

    def C(self, tag, *lits):
        self.clauses.append((tag, list(lits)))

    # literal helpers
    def isz(self, r): return self.le('ZERO', 'Z' + r, -1)
    def nz(self, r): return -self.isz(r)
    def pos(self, r): return self.le('ZERO', 'S' + r, -1)
    def npos(self, r): return -self.pos(r)
    def A(self, a, r): return a + r


def obj(G, r, fmt=True):
    """base facts of one object."""
    G.objs.append(r)
    M, V, H, N = 'M' + r, 'V' + r, 'H' + r, 'N' + r
    z = G.isz(r)
    G.C('B_Z01', G.le('ZERO', 'Z' + r, 0))
    G.C('B_Z01', G.le('Z' + r, 'ZERO', 1))
    G.C('B_S01', G.le('ZERO', 'S' + r, 0))
    G.C('B_S01', G.le('S' + r, 'ZERO', 1))
    G.C('B_zero_pos', -z, G.npos(r))
    G.C('B_VM', z, G.le(V, M, -1))
    G.C('B_HM', z, G.le(H, M, 0))
    G.C('B_HM', z, G.le(M, H, 1))
    G.C('B_Hpow', z, G.le(M, V, 1), G.le(M, H, 0))
    G.C('B_Hpow', z, -G.le(M, V, 1), G.le(H, M, -1))
    G.C('B_NM', z, G.le(N, M, -1))
    G.C('B_NV', z, G.le(V, N, 0))
    G.C('B_Npow', z, G.le(M, V, 1), G.le(N, M, -2))
    G.C('B_Npow', z, -G.le(M, V, 1), G.le(M, N, 1))
    L = 'L' + r
    G.C('B_LM', z, G.le(L, M, -1))
    G.C('B_Lpow', z, G.le(M, V, 1), G.le(V, L, -1))       # not pow => L >= V + 1
    G.C('B_Lpow', z, -G.le(M, V, 1), G.le(L, V, -1))      # pow => L = V - 1
    G.C('B_Lpow', z, -G.le(M, V, 1), G.le(V, L, 1))
    G.C('B_LN', z, -G.le(M, L, 1), G.le(N, M, -2))        # L >= M - 1 => N <= M - 2
    G.C('B_LN', z, G.le(M, L, 1), G.le(M, N, 2))          # L <= M - 2 => N >= M - 2
    if fmt:
        G.C('F_MV', z, G.le(M, V, 0, 1))


def same(G, tag, pre, a, b, attrs=ATTRS):
    """pre (literals whose disjunction is the clause prefix) or: a and b agree on Z, S and, when nonzero,
    on the other attributes."""
    for at in attrs:
        if at in 'ZS':
            G.C(tag, *pre, G.le(at + a, at + b, 0))
            G.C(tag, *pre, G.le(at + b, at + a, 0))
        else:
            G.C(tag, *pre, G.isz(a), G.le(at + a, at + b, 0))
            G.C(tag, *pre, G.isz(a), G.le(at + b, at + a, 0))


def eqv(G, x, y):
    return [-G.le(x, y, 0), -G.le(y, x, 0)]   # clause prefix: x != y


def qA(G, x): return ('M' + x, 0, G.isz(x), 'V' + x, x)
def qQ(G, x): return ('N' + x, 1, None, 'V' + x, None)
def qR(G, x): return ('L' + x, 0, G.le('M' + x, 'V' + x, 1), 'V' + x, None)


def plus(G, tag, pre, X, Y, Z):
    """X = Y + Z for nonnegative quantities, each (var, offset, zero literal or None): mag X = var + offset."""
    (vX, oX, zX, wX, _), (vY, oY, zY, wY, _), (vZ, oZ, zZ, wZ, _) = X, Y, Z
    zl = lambda z: [z] if z is not None else []
    # X a power of two (valuation = mag - 1) and Y nonzero => mZ <= mX - 1
    powX = G.le(vX, wX, 1 - oX)
    for (Y1, Z1) in ((Y, Z), (Z, Y)):
        G.C(tag + '_pow', *pre, *zl(zX), -powX, *zl(Y1[2]), *zl(Z1[2]), G.le(Z1[0], vX, oX - 1 - Z1[1]))
        if Z1[4] is not None:
            # X = 2^(mX-1), Z in the binade below: Y = 2^(mX-1) - Z = q_Z
            z = Z1[4]
            adj = [-G.le(Z1[0], vX, oX - 1 - Z1[1]), -G.le(vX, Z1[0], Z1[1] + 1 - oX)]
            G.C(tag + '_powq', *pre, *zl(zX), -powX, *zl(Y1[2]), *adj, G.le(Y1[0], 'N' + z, 1 - Y1[1]))
            G.C(tag + '_powq', *pre, *zl(zX), -powX, *zl(Y1[2]), *adj, G.le('N' + z, Y1[0], Y1[1] - 1))
    G.C(tag, *pre, *zl(zY), G.le(vY, vX, oX - oY))
    G.C(tag, *pre, *zl(zZ), G.le(vZ, vX, oX - oZ))
    G.C(tag, *pre, *zl(zX), G.le(vX, vY, oY + 1 - oX), G.le(vX, vZ, oZ + 1 - oX))
    # one summand zero: X equals the other
    if zY is not None:
        G.C(tag + '_zero', *pre, -zY, *zl(zZ), G.le(vX, vZ, oZ - oX))
    if zZ is not None:
        G.C(tag + '_zero', *pre, -zZ, *zl(zY), G.le(vX, vY, oY - oX))
    for (Y1, Z1) in ((Y, Z), (Z, Y)):
        (vY1, oY1, zY1, _, _), (vZ1, oZ1, zZ1, _, _) = Y1, Z1
        far = G.le(vZ1, vX, oX - 2 - oZ1)          # mZ <= mX - 2
        G.C(tag, *pre, *zl(zX), -far, G.le(vX, vY1, 1 + oY1 - oX))
        if zY1 is not None:
            G.C(tag, *pre, *zl(zX), -far, -zY1)
    if zX is not None:
        if zY is None: G.C(tag, *pre, -zX)
        else: G.C(tag, *pre, zY, -zX)
        if zZ is None: G.C(tag, *pre, -zX)
        else: G.C(tag, *pre, zZ, -zX)
        if zY is not None and zZ is not None:
            G.C(tag, *pre, zX, -zY, -zZ)


def sum_rules(G, a, b, c):
    """c = a + b exactly; a, b format numbers."""
    obj(G, c, fmt=False)
    Ma, Mb, Mc = 'M' + a, 'M' + b, 'M' + c
    Va, Vb, Vc = 'V' + a, 'V' + b, 'V' + c
    Ha, Hb, Hc = 'H' + a, 'H' + b, 'H' + c
    za, zb, zc = G.isz(a), G.isz(b), G.isz(c)
    same(G, 'S_zero_l', [-za], c, b)
    same(G, 'S_zero_r', [-zb], c, a)
    nzab = [za, zb]
    # cancellation to zero
    for at in 'MVHNL':
        G.C('S_cancel', *nzab, -zc, G.le(at + a, at + b, 0))
        G.C('S_cancel', *nzab, -zc, G.le(at + b, at + a, 0))
    G.C('S_cancel', *nzab, -zc, G.pos(a), G.pos(b))
    G.C('S_cancel', *nzab, -zc, G.npos(a), G.npos(b))
    # magnitude and valuation
    G.C('S_Mmax', *nzab, zc, G.le(Mc, Ma, 1), G.le(Mc, Mb, 1))
    G.C('S_Vmin', *nzab, zc, G.le(Va, Vc, 0), G.le(Vb, Vc, 0))
    for (u, w) in ((a, b), (b, a)):
        lt = G.le('V' + u, 'V' + w, -1)
        G.C('S_Vlt', *nzab, -lt, -zc)
        G.C('S_Vlt', *nzab, -lt, G.le(Vc, 'V' + u, 0))
        G.C('S_Vlt', *nzab, -lt, G.le('V' + u, Vc, 0))
    G.C('S_Veq', *nzab, *eqv(G, Va, Vb), zc, G.le(Va, Vc, -1))
    eqM = eqv(G, Ma, Mb)
    # same signs: |c| = |a| + |b|
    for sg in (1, -1):
        pre = nzab + ([-G.pos(a), -G.pos(b)] if sg == 1 else [G.pos(a), G.pos(b)])
        G.C('S_same', *pre, -zc)
        G.C('S_same', *pre, G.pos(c) if sg == 1 else G.npos(c))
        plus(G, 'S_same_A', pre, qA(G, c), qA(G, a), qA(G, b))
        # equal magnitudes: Mc = Ma + 1, r_c = r_a + r_b, q_c = q_a + q_b
        G.C('S_same_eq', *pre, *eqM, G.le(Ma, Mc, -1))
        plus(G, 'S_same_eq', pre + eqM, qR(G, c), qR(G, a), qR(G, b))
        plus(G, 'S_same_eq', pre + eqM, qQ(G, c), qQ(G, a), qQ(G, b))
        for (u, w) in ((a, b), (b, a)):
            dom = [-G.le('M' + w, 'M' + u, -1)]          # condition M_w < M_u
            nocarry = [-G.le(Mc, 'M' + u, 0)]            # condition Mc <= M_u
            plus(G, 'S_same_nocarry', pre + dom + nocarry, qR(G, c), qR(G, u), qA(G, w))
            plus(G, 'S_same_nocarry', pre + dom + nocarry, qQ(G, u), qQ(G, c), qA(G, w))
            carry = [-G.le('M' + u, Mc, -1)]             # condition Mc >= M_u + 1
            plus(G, 'S_same_carry', pre + dom + carry, qA(G, w), qR(G, c), qQ(G, u))
    # opposite signs: |c| = ||a| - |b||
    for sg in (1, -1):
        pre = nzab + ([-G.pos(a), G.pos(b)] if sg == 1 else [G.pos(a), -G.pos(b)])
        for (u, w) in ((a, b), (b, a)):
            # c has the sign of u: |u| = |c| + |w|
            su = [-G.pos(c)] if (sg == 1) == (u == a) else [G.pos(c)]
            plus(G, 'S_opp_A', pre + su + [zc], qA(G, u), qA(G, c), qA(G, w))
            plus(G, 'S_opp_eq', pre + eqM + su + [zc], qR(G, u), qA(G, c), qR(G, w))
            plus(G, 'S_opp_eq', pre + eqM + su + [zc], qQ(G, w), qA(G, c), qQ(G, u))
            dom = [-G.le('M' + w, 'M' + u, -1)]
            Mu = 'M' + u
            G.C('S_opp_dom', *pre, *dom, -zc)
            G.C('S_opp_dom', *pre, *dom, G.pos(c) if (sg == 1) == (u == a) else G.npos(c))
            noborrow = [-G.le(Mu, Mc, 0)]                # condition Mc >= M_u
            plus(G, 'S_opp_noborrow', pre + dom + noborrow, qR(G, u), qR(G, c), qA(G, w))
            plus(G, 'S_opp_noborrow', pre + dom + noborrow, qQ(G, c), qQ(G, u), qA(G, w))
            borrow = [-G.le(Mc, Mu, -1)]                 # condition Mc <= M_u - 1
            adj = [-G.le(Mu, 'M' + w, 1), -G.le('M' + w, Mu, -1)]   # M_w = M_u - 1
            plus(G, 'S_opp_borrow1', pre + adj + borrow, qA(G, c), qR(G, u), qQ(G, w))
            far = [-G.le('M' + w, Mu, -2)]               # M_w <= M_u - 2
            G.C('S_opp_far', *pre, *far, G.le(Mu, Mc, 1))
            plus(G, 'S_opp_borrow2', pre + far + borrow, qA(G, w), qQ(G, c), qR(G, u))
    # closed bounds
    G.C('S_H', *nzab, zc, G.le(Hc, Ha, 1), G.le(Hc, Hb, 1))
    for (u, w) in ((a, b), (b, a)):
        G.C('S_Hlt', *nzab, -G.le('H' + u, 'H' + w, -1), zc, G.le(Mc, 'H' + w, 1))


def absorb_conds(G, u, w):
    """conjunctions (lists of literals), each implying RN(u + w) = u for nonzero u, w."""
    Mu, Vu, Mw, Hw = 'M' + u, 'V' + u, 'M' + w, 'H' + w
    notpow = -G.le(Mu, Vu, 1)
    even = G.le(Mu, Vu, -1, 1)
    return [[G.le(Mw, Mu, -2, -1)],                                   # |w| < ulp(u)/4
            [G.le(Mw, Mu, -1, -1), notpow],                           # |w| < ulp(u)/2, u not pow
            [G.le(Mw, Mu, -1, -1), G.pos(u), G.pos(w)],               # |w| < ulp(u)/2, same signs
            [G.le(Mw, Mu, -1, -1), G.npos(u), G.npos(w)],
            [G.le(Hw, Mu, -1, -1), even, notpow],                     # |w| <= ulp(u)/2, u even
            [G.le(Hw, Mu, -1, -1), even, G.pos(u), G.pos(w)],
            [G.le(Hw, Mu, -1, -1), even, G.npos(u), G.npos(w)],
            [G.le(Hw, Mu, -2, -1)]]                                   # |w| <= ulp(u)/4


def rnd_rules(G, a, b, c, s, e):
    """s = RN(c), e = c - s, c = a + b."""
    obj(G, s)
    obj(G, e)
    Mc, Vc, Nc, Hc = 'M' + c, 'V' + c, 'N' + c, 'H' + c
    Ms, Vs, Ns, Hs = 'M' + s, 'V' + s, 'N' + s, 'H' + s
    Me, Ve, He = 'M' + e, 'V' + e, 'H' + e
    zc, zs, ze = G.isz(c), G.isz(s), G.isz(e)
    G.C('R_zero', -zc, zs)
    G.C('R_zero', -zc, ze)
    exact = G.le(Mc, Vc, 0, 1)
    same(G, 'R_exact', [zc, -exact], s, c)
    G.C('R_exact', zc, -exact, ze)
    ine = [zc, exact]
    G.C('R_inexact', *ine, -zs)
    G.C('R_inexact', *ine, -ze)
    G.C('R_inexact', *ine, -G.pos(c), G.pos(s))
    G.C('R_inexact', *ine, G.pos(c), G.npos(s))
    G.C('R_inexact', *ine, G.le(Mc, Ms, 0))
    G.C('R_inexact', *ine, G.le(Ms, Mc, 1))
    G.C('R_inexact', *ine, G.le(Ve, Vc, 0))
    G.C('R_inexact', *ine, G.le(Vc, Ve, 0))
    G.C('R_inexact', *ine, G.le(Me, Mc, 0, -1))
    G.C('R_inexact', *ine, G.le(He, Mc, -1, -1))
    up = G.le(Mc, Ms, -1)     # Ms >= Mc + 1
    G.C('R_up', *ine, -up, G.le(Ms, Vs, 1))
    G.C('R_up', *ine, -up, G.le(Nc, Mc, -1, -1))
    G.C('R_up', *ine, -up, G.le(Me, Nc, 1))
    G.C('R_up', *ine, -up, G.le(Nc, Me, -1))
    G.C('R_up', *ine, -up, -G.pos(c), G.npos(e))
    G.C('R_up', *ine, -up, G.pos(c), G.pos(e))
    # tie: Vc = Mc - p - 1 => |e| = 2^(Mc-p-1), s even
    tie = [-G.le(Vc, Mc, -1, -1), -G.le(Mc, Vc, 1, 1)]
    G.C('R_tie', *ine, *tie, G.le(Mc, Me, 0, 1))
    G.C('R_tie', *ine, *tie, G.le(Me, Ve, 1))
    G.C('R_tie', *ine, *tie, G.le(Ms, Vs, -1, 1))
    # not a tie: Vc <= Mc - p - 2 => Me <= Mc - p - 1
    G.C('R_notie', *ine, -G.le(Vc, Mc, -2, -1), G.le(Me, Mc, -1, -1))
    Lc, Ls, Le_ = 'L' + c, 'L' + s, 'L' + e
    # r_c below half an ulp: s = +-2^(Mc-1), e = r_c (c not pow)
    dn = [G.le(Mc, Vc, 1), -G.le(Lc, Mc, -1, -1)]
    G.C('R_down_pow', *ine, *dn, G.le(Ms, Vs, 1))
    G.C('R_down_pow', *ine, *dn, G.le(Ms, Mc, 0))
    G.C('R_down_pow', *ine, *dn, G.le(Me, Lc, 0))
    G.C('R_down_pow', *ine, *dn, G.le(Lc, Me, 0))
    G.C('R_down_pow', *ine, *dn, -G.pos(c), G.pos(e))
    G.C('R_down_pow', *ine, *dn, G.pos(c), G.npos(e))
    # s a power of two with Ms = Mc: r_c <= half ulp: Lc <= Mc - p
    G.C('R_pow_L', *ine, G.le(Mc, Ms, -1), -G.le(Ms, Vs, 1), G.le(Lc, Mc, 0, -1))
    # q_s = q_c +- |e|, r_s = r_c +- |e| (no change of binade)
    G.C('R_N2', *ine, G.le(Mc, Ms, -1), G.le(Ns, Nc, 1), G.le(Ns, Mc, 0, -1))
    G.C('R_L2', *ine, G.le(Mc, Ms, -1), G.le(Ms, Vs, 1), G.le(Ls, Lc, 1), G.le(Ls, Mc, 0, -1))
    # r_c >= ulp: s not pow, Ls in [Lc, Lc + 1]
    big = [-G.le(Mc, Lc, -1, 1)]   # Lc >= Mc - p + 1
    G.C('R_L', *ine, *big, G.le(Mc, Ms, -1), G.le(Ms, Vs, 2), G.le(Lc, Ls, 0))
    G.C('R_L', *ine, *big, G.le(Mc, Ms, -1), G.le(Ls, Lc, 1))
    # no change of binade: |c| = |s| +- |e| and the same for q and r
    nob = [-G.le(Ms, Mc, 0)]
    for sg in (1, -1):
        towards = [-G.pos(c), -G.pos(e)] if sg == 1 else [G.pos(c), G.pos(e)]
        plus(G, 'R_down', ine + nob + towards, qA(G, c), qA(G, s), qA(G, e))
        plus(G, 'R_down', ine + nob + towards, qQ(G, s), qQ(G, c), qA(G, e))
        plus(G, 'R_down', ine + nob + towards, qR(G, c), qR(G, s), qA(G, e))
        away = [-G.pos(c), G.pos(e)] if sg == 1 else [G.pos(c), -G.pos(e)]
        plus(G, 'R_away', ine + nob + away, qA(G, s), qA(G, c), qA(G, e))
        plus(G, 'R_away', ine + nob + away, qQ(G, c), qQ(G, s), qA(G, e))
        plus(G, 'R_away', ine + nob + away, qR(G, s), qR(G, c), qA(G, e))
    # error at most each operand
    for u in (a, b):
        G.C('R_err_le', ze, G.isz(u), G.le(Me, 'M' + u, 0))
        G.C('R_err_le', ze, G.isz(u), G.le(He, 'H' + u, 0))
        G.C('R_err_le', ze, -G.isz(u))
    # monotone bounds
    G.C('R_H', zc, G.le(Hs, Hc, 0))
    G.C('R_N', zc, G.le(Mc, Ms, -1), -G.le(Mc, Nc, 0, 1), G.le(Nc, Ns, 0))
    for (u, w) in ((a, b), (b, a)):
        G.C('R_Hlt', G.isz(u), G.isz(w), -G.le('H' + u, 'H' + w, -1), zs, G.le(Ms, 'H' + w, 1))
    # u on the rounding grid of c (V_u >= Mc - p): e is the centered remainder of w
    for (u, w) in ((a, b), (b, a)):
        zu, zw = G.isz(u), G.isz(w)
        grid = [-G.le(Mc, 'V' + u, 0, 1)]              # Mc - p <= V_u
        small = [-G.le('M' + w, Mc, -1, -1)]           # M_w <= Mc - p - 1
        same(G, 'R_grid_small', ine + [zu, zw] + grid + small, s, u)
        same(G, 'R_grid_small', ine + [zu, zw] + grid + small, e, w)
        mid = [-G.le('M' + w, Mc, 0, -1), -G.le(Mc, 'M' + w, 0, 1), G.le('M' + w, 'V' + w, 1)]   # M_w = Mc - p, w not pow
        G.C('R_grid_mid', *ine, zu, zw, *grid, *mid, G.le(Me, 'N' + w, 1))
        G.C('R_grid_mid', *ine, zu, zw, *grid, *mid, G.le('N' + w, Me, -1))
        G.C('R_grid_mid', *ine, zu, zw, *grid, *mid, G.le(Ve, 'V' + w, 0))
        G.C('R_grid_mid', *ine, zu, zw, *grid, *mid, -G.pos(w), G.npos(e))
        G.C('R_grid_mid', *ine, zu, zw, *grid, *mid, G.pos(w), G.pos(e))
    # absorption: w small against u => s = u, e = w
    for (u, w) in ((a, b), (b, a)):
        zu, zw = G.isz(u), G.isz(w)
        Mu, Vu, Mw, Hw, Vw = 'M' + u, 'V' + u, 'M' + w, 'H' + w, 'V' + w
        conds = [[-l for l in cd] for cd in absorb_conds(G, u, w)]
        for cd in conds:
            pre = [zu, zw] + cd
            same(G, 'R_absorb', pre, s, u)
            same(G, 'R_absorb', pre, e, w)


def inputs(G, v, n=4):
    for i in range(n):
        obj(G, '%s%d' % (v, i))
    for i in range(n - 1):
        a, b = '%s%d' % (v, i), '%s%d' % (v, i + 1)
        Ma, Va, Mb, Hb, Vb = 'M' + a, 'V' + a, 'M' + b, 'H' + b, 'V' + b
        # a = RN(a + b)
        G.C('I_nz', G.nz(a), G.isz(b))
        G.C('I_half', G.isz(b), G.le(Hb, Ma, -1, -1))
        # |b| = ulp(a)/2 => a even
        G.C('I_tie', G.isz(b), -G.le(Ma, Mb, 0, 1), G.le(Ma, Va, -1, 1))
        # a a power of two, opposite signs => |b| <= ulp(a)/4
        for sg in (1, -1):
            pre = [G.isz(b), -G.le(Ma, Va, 1)] + ([-G.pos(a), G.pos(b)] if sg == 1 else [G.pos(a), -G.pos(b)])
            G.C('I_pow', *pre, G.le(Hb, Ma, -2, -1))


NET = [('TS', 0, 1), ('TS', 2, 3), ('TS', 4, 5), ('TS', 6, 7), ('FS', 0, 2), ('PL', 1, 7), ('TS', 3, 4),
       ('TS', 5, 6), ('TS', 1, 6), ('FS', 2, 3), ('TS', 4, 5), ('FS', 0, 2), ('FS', 3, 4), ('TS', 1, 3),
       ('FS', 2, 6), ('PL', 4, 5), ('TS', 1, 2), ('TS', 3, 4), ('FS', 0, 1), ('TS', 2, 3), ('PL', 4, 6),
       ('FS', 1, 2), ('TS', 3, 4), ('FS', 0, 1), ('FS', 2, 3), ('FS', 1, 2), ('PL', 3, 4), ('FS', 0, 1),
       ('FS', 2, 3), ('FS', 1, 2), ('FS', 2, 3)]


def build(sub=False):
    G = Gen()
    inputs(G, 'x')
    inputs(G, 'y')
    regs = ['x0', 'y0', 'x1', 'y1', 'x2', 'y2', 'x3', 'y3']
    info = []
    for t, (k, i, j) in enumerate(NET):
        a, b = regs[i], regs[j]
        c, s, e = 'c%d' % (t + 1), 's%d' % (t + 1), 'e%d' % (t + 1)
        sum_rules(G, a, b, c)
        rnd_rules(G, a, b, c, s, e)
        info.append((t + 1, k, a, b, c, s, e))
        regs[i] = s
        regs[j] = e if k != 'PL' else None
    return G, regs, info


def crit_goal(G, a, b):
    """negation of: a = 0 or b = 0 or M_b <= V_a + 1."""
    return [[G.nz(a)], [G.nz(b)], [-G.le('M' + b, 'V' + a, 1)]]


def o3_goal(G, a, b):
    """negation of: b = 0 or one absorption condition (then RN(a + b) = a)."""
    return [[G.nz(b)]] + [[G.isz(a)] + [-l for l in cd] for cd in absorb_conds(G, a, b)]


def o2_goal(G, e, k):
    """negation of: e = 0 or |e| < 2^(M(x0) - 4p + k) (x0 nonzero) or the same with y0."""
    return [[G.nz(e)], [G.isz('x0'), -G.le('M' + e, 'Mx0', k, -4)], [G.isz('y0'), -G.le('M' + e, 'My0', k, -4)]]


def o2r_goal(G, e, z0, k):
    """negation of: e = 0 or (z0 nonzero and |e| < 2^(M(z0) - 4p + k))."""
    return [[G.nz(e)], [G.isz(z0), -G.le('M' + e, 'M' + z0, k, -4)]]


def intern(G, cls):
    """atoms renumbered in order of first appearance in the clause list (the order E3Gen.v uses): a raw
    literal (x, y, c0, c1, sign) is the atom x - y <= c0 + c1 p or its negation; a raw atom whose negation
    (y, x, -c0 - 1, -c1) is already numbered is the negative literal of that atom."""
    ids = {}
    alist = []
    out = []
    for lits in cls:
        cl = []
        for l in lits:
            x, y, c0, c1 = G.alist[abs(l) - 1]
            sg = l > 0
            if (x, y, c0, c1) not in ids:
                nk = (y, x, -c0 - 1, -c1)
                if nk in ids:
                    x, y, c0, c1, sg = y, x, -c0 - 1, -c1, not sg
                else:
                    alist.append((x, y, c0, c1))
                    ids[(x, y, c0, c1)] = len(alist)
            k = ids[(x, y, c0, c1)]
            cl.append(k if sg else -k)
        out.append(cl)
    return alist, out


def checksums(alist, icls):
    """the checksums of E3Gen.v (sum_atoms, sum_clauses)."""
    def mix(h, v):
        return (h * 5 + v) & 1099511627775
    ha = 7
    for (x, y, c0, c1) in alist:
        ha = mix(mix(mix(mix(ha, x), y), c0), c1)
    hc = 11
    for c in icls:
        for l in c:
            hc = mix(hc, l)
        hc = mix(hc, 99991)
    return ha, hc


def write(G, goal, path):
    cls = [lits for (tag, lits) in G.clauses] + goal
    alist, icls = intern(G, cls)
    ha, hc = checksums(alist, icls)
    with open(path + '.sum', 'w') as f:
        f.write('%d %d %d %d\n' % (len(alist), len(icls), ha, hc))
    with open(path, 'w') as f:
        f.write('%d %d\n' % (len(G.names), len(alist)))
        for (x, y, c0, c1) in alist:
            f.write('%d %d %d %d\n' % (x, y, c0, c1))
        f.write('%d\n' % len(icls))
        for lits in icls:
            f.write('%d %s\n' % (len(lits), ' '.join(str(l) for l in lits)))


if __name__ == '__main__':
    G, regs, info = build()
    print(len(G.names), 'vars', len(G.alist), 'atoms', len(G.clauses), 'clauses', file=sys.stderr)
    # e3gen.py OUTDIR: writes OUTDIR/NAME.txt, the problem of each goal (the base clauses then the goal's)
    outdir = sys.argv[1]
    for (t, k, a, b, c, s, e) in info:
        if k == 'FS':
            G2 = G
            write(G, crit_goal(G, a, b), '%s/crit%d.txt' % (outdir, t))
    for i in range(3):
        write(G, o3_goal(G, regs[i], regs[i + 1]), '%s/o3_%d.txt' % (outdir, i))
    for (t, k, a, b, c, s, e) in info:
        if k == 'PL':
            for kk in range(-2, 6):
                write(G, o2_goal(G, e, kk), '%s/o2_%d_%d.txt' % (outdir, t, kk))
            for kk in range(0, 4):
                write(G, o2r_goal(G, e, regs[0], kk), '%s/o2r_%d_%d.txt' % (outdir, t, kk))
    with open('%s/tags.txt' % outdir, 'w') as f:
        for (tag, lits) in G.clauses:
            f.write(tag + '\n')
        for i in range(20):
            f.write('goal\n')
    with open('%s/names.txt' % outdir, 'w') as f:
        for n in G.names:
            f.write(n + '\n')
