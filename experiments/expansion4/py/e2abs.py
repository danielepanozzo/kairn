"""Step E2: an abstraction of the four-limb sum network add44 at a concrete precision p. Each value r
(inputs; for each gate the exact sum, its rounding and the error) has M_r = mag r, V_r its 2-adic
valuation, H_r the least H with |r| <= 2^H, T_r = [|r| >= 1.5 2^(M-1)], Z_r = [r = 0]; each rule of a
sum and of its rounding is a clause over x - y <= c (sound for sums of two numbers of a format,
gradual underflow included). The goal of a Fast2Sum gate: |B| < 2^(V_A + 1) (crit) or the weaker
exactness conditions (fs). py/e2emit.py writes a problem for cpp/e2dl.cpp. EXPERIMENT."""
from e2clauses import CDCL as Solver


def neg(l):
    return -l

NET = [('TS', 0, 1), ('TS', 2, 3), ('TS', 4, 5), ('TS', 6, 7), ('FS', 0, 2), ('PL', 1, 7), ('TS', 3, 4),
       ('TS', 5, 6), ('TS', 1, 6), ('FS', 2, 3), ('TS', 4, 5), ('FS', 0, 2), ('FS', 3, 4), ('TS', 1, 3),
       ('FS', 2, 6), ('PL', 4, 5), ('TS', 1, 2), ('TS', 3, 4), ('FS', 0, 1), ('TS', 2, 3), ('PL', 4, 6),
       ('FS', 1, 2), ('TS', 3, 4), ('FS', 0, 1), ('FS', 2, 3), ('FS', 1, 2), ('PL', 3, 4), ('FS', 0, 1),
       ('FS', 2, 3), ('FS', 1, 2), ('FS', 2, 3)]


class Facts:
    useT = True

    def __init__(self, p, inv='lt', extra=()):
        self.p = p
        self.S = Solver()
        self.inv = inv
        self.extra = extra

    # literals
    def L(self, a, b, c):
        return self.S.lit(a, b, c)

    def nz(self, r):
        return self.L('Z' + r, 'ZERO', 0)

    def z(self, r):
        return self.L('ZERO', 'Z' + r, -1)

    def M(self, r):
        return 'M' + r

    def V(self, r):
        return 'V' + r

    def C(self, g, *lits):
        self.S.clause(g, lits)

    def value(self, g, r, fmt=True):
        S = self
        S.C(g, S.L('Z' + r, 'ZERO', 1))
        S.C(g, S.L('ZERO', 'Z' + r, 0))
        S.C(g, S.z(r), S.L(S.V(r), S.M(r), -1))           # V <= M - 1
        if fmt:
            S.C(g, S.z(r), S.L(S.M(r), S.V(r), self.p))    # M - V <= p
        # H: the least H with |r| <= 2^H: M - 1 for a power of two, else M
        S.C(g, S.z(r), S.L('H' + r, S.M(r), 0))
        S.C(g, S.z(r), S.L(S.M(r), 'H' + r, 1))
        S.C(g, S.z(r), S.L(S.M(r), S.V(r), 1), S.L(S.M(r), 'H' + r, 0))
        S.C(g, S.z(r), neg(S.L(S.M(r), S.V(r), 1)), S.L('H' + r, S.M(r), -1))
        if fmt and self.useT:
            # T: 1 iff |r| >= 1.5 2^(M-1); 0 for a power of two, 1 for two significant bits
            S.C(g, S.L('T' + r, 'ZERO', 1))
            S.C(g, S.L('ZERO', 'T' + r, 0))
            S.C(g, S.z(r), neg(S.L(S.M(r), S.V(r), 1)), S.L('T' + r, 'ZERO', 0))
            S.C(g, S.z(r), neg(S.L(S.M(r), S.V(r), 2)), S.L(S.M(r), S.V(r), 1), S.L('ZERO', 'T' + r, -1))

    def eq(self, g, cond, a, b):
        """cond (list of literals whose negations are in the clause) => a = b (all attributes)."""
        S = self
        pre = [neg(l) for l in cond]
        S.C(g, *pre, S.L('Z' + a, 'Z' + b, 0))
        S.C(g, *pre, S.L('Z' + b, 'Z' + a, 0))
        for att in 'MVH':
            S.C(g, *pre, S.z(a), S.L(att + a, att + b, 0))
            S.C(g, *pre, S.z(a), S.L(att + b, att + a, 0))

    def sum(self, g, sg, a, b):
        """sg = a + b exactly (a, b numbers of the format)."""
        S = self
        p = self.p
        S.value(g, sg, fmt=False)
        S.eq(g, [S.z(a)], sg, b)
        S.eq(g, [S.z(b)], sg, a)
        nzab = [S.z(a), S.z(b)]   # clause prefix: a = 0 or b = 0 or ...
        S.C(g, *nzab, S.z(sg), S.L(S.M(sg), S.M(a), 1), S.L(S.M(sg), S.M(b), 1))
        for (u, w) in ((a, b), (b, a)):
            far = S.L(S.M(w), S.M(u), -2)   # M_w <= M_u - 2
            S.C(g, *nzab, neg(far), S.nz(sg))
            S.C(g, *nzab, neg(far), S.L(S.M(u), S.M(sg), 1))
            S.C(g, *nzab, neg(far), S.L(S.M(sg), S.M(u), 1))
            lowv = S.L(S.V(u), S.V(w), -1)   # V_u < V_w
            S.C(g, *nzab, neg(lowv), S.nz(sg))
            S.C(g, *nzab, neg(lowv), S.L(S.V(sg), S.V(u), 0))
            S.C(g, *nzab, neg(lowv), S.L(S.V(u), S.V(sg), 0))
        # closed bounds: H_sg <= max(H_a, H_b) + 1; H_a < H_b => M_sg <= H_b + 1
        S.C(g, *nzab, S.z(sg), S.L('H' + sg, 'H' + a, 1), S.L('H' + sg, 'H' + b, 1))
        for (u, w) in ((a, b), (b, a)):
            S.C(g, *nzab, neg(S.L('H' + u, 'H' + w, -1)), S.z(sg), S.L(S.M(sg), 'H' + w, 1))
        for (u, w) in ((a, b), (b, a)):
            # no carry: |w| < 2^V_u  =>  |sg| < 2^M_u
            S.C(g, *nzab, neg(S.L(S.M(w), S.V(u), 0)), S.z(sg), S.L(S.M(sg), S.M(u), 0))
            # no borrow: |w| < 2^V_u and u has two bits or more => |sg| >= 2^(M_u - 1)
            S.C(g, *nzab, neg(S.L(S.M(w), S.V(u), 0)), S.L(S.M(u), S.V(u), 1), S.nz(sg))
            S.C(g, *nzab, neg(S.L(S.M(w), S.V(u), 0)), S.L(S.M(u), S.V(u), 1), S.L(S.M(u), S.M(sg), 0))
            S.C(g, *nzab, neg(S.L(S.M(w), S.V(u), -1)), S.nz(sg))
            S.C(g, *nzab, neg(S.L(S.M(w), S.V(u), -1)), S.L(S.M(u), S.M(sg), 1))
        if self.useT:
            for (u, w) in ((a, b), (b, a)):
                Tu = S.L('ZERO', 'T' + u, -1)     # T_u = 1
                near = S.L(S.M(w), S.M(u), -1)    # M_w <= M_u - 1
                far = S.L(S.M(w), S.M(u), -2)
                S.C(g, *nzab, neg(Tu), neg(near), S.nz(sg))
                S.C(g, *nzab, neg(Tu), neg(near), S.L(S.M(u), S.M(sg), 1))
                S.C(g, *nzab, neg(Tu), neg(far), S.L(S.M(u), S.M(sg), 0))
                S.C(g, *nzab, Tu, neg(far), S.z(sg), S.L(S.M(sg), S.M(u), 0))
        # equal valuations: zero or valuation up
        S.C(g, *nzab, neg(S.L(S.V(a), S.V(b), 0)), neg(S.L(S.V(b), S.V(a), 0)), S.z(sg),
            S.L(S.V(a), S.V(sg), -1))
        # zero sum: a = -b
        for att in 'MV':
            S.C(g, *nzab, S.nz(sg), S.L(att + a, att + b, 0))
            S.C(g, *nzab, S.nz(sg), S.L(att + b, att + a, 0))

    def rnd(self, g, sg, s, e, a, b):
        """s = RN(sg), e = sg - s, sg = a + b."""
        S = self
        p = self.p
        S.value(g, s)
        S.value(g, e)
        S.C(g, S.z(sg), S.nz(s))
        S.C(g, S.nz(sg), S.z(s))
        S.C(g, S.nz(sg), S.z(e))
        exact = S.L(S.M(sg), S.V(sg), p)
        S.eq(g, [S.nz(sg), exact], s, sg)
        S.C(g, S.z(sg), neg(exact), S.z(e))
        ine = [S.z(sg), exact]
        S.C(g, *ine, S.nz(e))
        S.C(g, *ine, S.L(S.M(sg), S.M(s), 0))
        S.C(g, *ine, S.L(S.M(s), S.M(sg), 1))
        S.C(g, *ine, S.L(S.V(e), S.V(sg), 0))
        S.C(g, *ine, S.L(S.V(sg), S.V(e), 0))
        S.C(g, *ine, S.L(S.M(e), S.M(sg), -p))
        S.C(g, S.z(e), S.L(S.M(e), S.M(a), 0))
        S.C(g, S.z(e), S.L(S.M(e), S.M(b), 0))
        S.C(g, S.z(e), S.L('H' + e, 'H' + a, 0))
        S.C(g, S.z(e), S.L('H' + e, 'H' + b, 0))
        S.C(g, S.z(sg), S.L('H' + s, 'H' + sg, 0))
        S.C(g, S.z(e), S.L('H' + e, S.M(sg), -p - 1))
        for (u, w) in ((a, b), (b, a)):
            S.C(g, S.z(u), S.z(w), neg(S.L('H' + u, 'H' + w, -1)), S.z(s), S.L(S.M(s), 'H' + w, 1))
            S.C(g, S.z(u), S.z(w), neg(S.L(S.M(w), S.V(u), -1)), S.z(s), S.L(S.M(s), S.M(u), 0))
            # absorption: |w| < ulp(u)/4 => s = u, e = w
            absorb = S.L(S.M(w), S.M(u), -p - 2)
            self.absorb_rules(g, u, w, s, e, [S.z(u), S.z(w), neg(absorb)])
            # |w| < ulp(u)/2 and u not a power of two
            self.absorb_rules(g, u, w, s, e, [S.z(u), S.z(w), neg(S.L(S.M(w), S.M(u), -p - 1)), S.L(S.M(u), S.V(u), 1)])
            S.C(g, S.z(u), S.z(w), neg(absorb), S.nz(s))
            for att in 'MVH':
                S.C(g, S.z(u), S.z(w), neg(absorb), S.L(att + s, att + u, 0))
                S.C(g, S.z(u), S.z(w), neg(absorb), S.L(att + u, att + s, 0))
            if self.useT:
                S.C(g, S.z(u), S.z(w), neg(absorb), S.L('T' + s, 'T' + u, 0))
                S.C(g, S.z(u), S.z(w), neg(absorb), S.L('T' + u, 'T' + s, 0))
            S.C(g, S.z(u), S.z(w), neg(absorb), S.nz(e))
            for att in 'MVH':
                S.C(g, S.z(u), S.z(w), neg(absorb), S.L(att + e, att + w, 0))
                S.C(g, S.z(u), S.z(w), neg(absorb), S.L(att + w, att + e, 0))
            if self.useT:
                S.C(g, S.z(u), S.z(w), S.L('ZERO', 'T' + u, -1), neg(S.L(S.M(w), S.M(u), -2)), S.z(s), S.L(S.M(s), S.M(u), 0))

    def absorb_rules(self, g, u, w, s, e, pre):
        S = self
        S.C(g, *pre, S.nz(s))
        for att in 'MVH':
            S.C(g, *pre, S.L(att + s, att + u, 0))
            S.C(g, *pre, S.L(att + u, att + s, 0))
        if self.useT:
            S.C(g, *pre, S.L('T' + s, 'T' + u, 0))
            S.C(g, *pre, S.L('T' + u, 'T' + s, 0))
        S.C(g, *pre, S.nz(e))
        for att in 'MVH':
            S.C(g, *pre, S.L(att + e, att + w, 0))
            S.C(g, *pre, S.L(att + w, att + e, 0))
        if self.useT:
            S.C(g, *pre, S.L('T' + e, 'T' + w, 0))
            S.C(g, *pre, S.L('T' + w, 'T' + e, 0))

    def inputs(self):
        S = self
        p = self.p
        for v in 'xy':
            for i in range(4):
                S.value('in', '%s%d' % (v, i))
            for i in range(3):
                a, b = '%s%d' % (v, i), '%s%d' % (v, i + 1)
                S.C('in', S.nz(a), S.z(b))
                S.C('in', S.z(b), S.L(S.M(b), S.M(a), -p))
                if self.inv == 'half':
                    S.C('in', S.z(b), S.L('H' + b, S.M(a), -p - 1))


def build(p, upto=31, inv='half'):
    F = Facts(p, inv)
    F.inputs()
    regs = ['x0', 'y0', 'x1', 'y1', 'x2', 'y2', 'x3', 'y3']
    info = []
    for t, (k, i, j) in enumerate(NET[:upto]):
        a, b = regs[i], regs[j]
        g = 'g%d' % (t + 1)
        sg, s, e = 's%d' % (t + 1), 'r%d' % (t + 1), 'e%d' % (t + 1)
        F.sum(g, sg, a, b)
        F.rnd(g, sg, s, e, a, b)
        info.append((t + 1, k, a, b, sg, s, e))
        regs[i] = s
        regs[j] = e if k != 'PL' else 'ZZ'
    return F, regs, info


def fs_goal(F, a, b, sg):
    """negation of: a = 0 or b = 0 or M_b <= M_a or sg = 0 or sg exact."""
    S = F
    return [S.nz(a), S.nz(b), S.L(S.M(a), S.M(b), -1), S.nz(sg), neg(S.L(S.M(sg), S.V(sg), F.p))]


def crit_goal(F, a, b):
    """negation of: a = 0 or b = 0 or M_b <= V_a + 1."""
    S = F
    return [S.nz(a), S.nz(b), neg(S.L(S.M(b), S.V(a), 1))]


if __name__ == '__main__':
    import sys
    p = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    for t0 in range(1, 32):
        F, regs, info = build(p, upto=t0)
        (t, k, a, b, sg, s, e) = info[-1]
        if k != 'FS':
            continue
        for kind, goal in (('fs', fs_goal(F, a, b, sg)), ('crit', crit_goal(F, a, b))):
            for l in goal:
                F.S.clause('goal', [l])
            try:
                r = F.S.solve(budget=200000)
                print('S%d %s: %s (nodes %d)' % (t, kind, 'NOT PROVED' if r else 'proved', F.S.nodes), flush=True)
            except RuntimeError:
                print('S%d %s: budget exceeded' % (t, kind), flush=True)
            F.S.clauses = [c for c in F.S.clauses if c[0] != 'goal']
