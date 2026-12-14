"""Step E2: a clause store and a slow CDCL(T) for integer difference logic (cpp/e2dl.cpp is the fast one).

Atoms: (x, y, c) meaning x - y <= c over integer variables (indices). A literal is a signed atom
id: +k the atom, -k its negation (y - x <= -c - 1). Not part of the library.
"""
import sys

sys.setrecursionlimit(100000)


class CDCL:
    def __init__(self):
        self.names = ['ZERO']
        self.vidx = {'ZERO': 0}
        self.atoms = [None]          # id -> (x, y, c)
        self.aidx = {}               # (x, y, c) -> signed id
        self.orig = []               # (group, [lits])

    def var(self, n):
        if n not in self.vidx:
            self.vidx[n] = len(self.names)
            self.names.append(n)
        return self.vidx[n]

    def lit(self, a, b, c):
        key = (self.var(a), self.var(b), c)
        if key in self.aidx:
            return self.aidx[key]
        nkey = (key[1], key[0], -c - 1)
        if nkey in self.aidx:
            return -self.aidx[nkey]
        k = len(self.atoms)
        self.atoms.append(key)
        self.aidx[key] = k
        return k

    def edge(self, l):
        x, y, c = self.atoms[abs(l)]
        if l > 0:
            return (x, y, c)
        return (y, x, -c - 1)

    def show(self, l):
        x, y, c = self.edge(l)
        return '%s - %s <= %d' % (self.names[x], self.names[y], c)

    def clause(self, group, lits):
        self.orig.append((group, list(lits)))

    rev = False
    vsids = True

    def solve(self, groups=None, budget=10 ** 7):
        n = len(self.names)
        out = [[] for _ in range(n)]        # y -> list of (x, c, lit)
        pi = [0] * n
        ptrail = []                          # (v, old) for undo; ('E', y) for edges
        val = {}                             # atom id -> True/False
        level = {}
        reason = {}                          # atom id -> clause index or None (decision)
        trail = []                           # signed lits
        lim = []                             # trail length at each decision level
        plim = []
        qhead = [0]
        act = {}
        inc = [1.0]
        phase = {}
        clauses = []                         # (lits, origins)
        for i, (g, lits) in enumerate(self.orig):
            if groups is None or g in groups:
                clauses.append((list(dict.fromkeys(lits)), frozenset([i])))
        occurs = {}

        def index(ci):
            for l in clauses[ci][0]:
                occurs.setdefault(l, []).append(ci)

        for ci in range(len(clauses)):
            index(ci)

        def value(l):
            v = val.get(abs(l))
            if v is None:
                return None
            return v if l > 0 else (not v)

        def theory_add(l):
            """add edge; return None or the list of lits forming a negative cycle."""
            x, y, c = self.edge(l)
            out[y].append((x, c, l))
            ptrail.append(('E', y))
            if pi[x] <= pi[y] + c:
                return None
            par = {x: (y, l)}
            ptrail.append((x, pi[x]))
            pi[x] = pi[y] + c
            stack = [x]
            while stack:
                u = stack.pop()
                pu = pi[u]
                for (w, d, lw) in out[u]:
                    if pi[w] > pu + d:
                        if w == y:
                            # cycle: y -> x ... -> u -> y
                            cyc = [lw]
                            cur = u
                            while cur != x:
                                pv, pl = par[cur]
                                cyc.append(pl)
                                cur = pv
                            cyc.append(l)
                            return cyc
                        ptrail.append((w, pi[w]))
                        pi[w] = pu + d
                        par[w] = (u, lw)
                        stack.append(w)
            return None

        def assign(l, r):
            phase[abs(l)] = l > 0
            val[abs(l)] = l > 0
            level[abs(l)] = len(lim)
            reason[abs(l)] = r
            trail.append(l)
            ptrail.append(('L', None))
            return theory_add(l)

        def backjump(lv):
            stop = None
            while len(lim) > lv:
                stop = lim.pop()
                pstop = plim.pop()
            if stop is None:
                return
            while len(trail) > stop:
                l = trail.pop()
                del val[abs(l)]
                del level[abs(l)]
                del reason[abs(l)]
            while len(ptrail) > pstop:
                k, d = ptrail.pop()
                if k == 'E':
                    out[d].pop()
                elif k != 'L':
                    pi[k] = d
            qhead[0] = len(trail)

        def check(ci):
            """None if fine, 'conf' if falsified, else performs the unit assignment (may return a cycle)."""
            lits = clauses[ci][0]
            unassigned = None
            nun = 0
            for l in lits:
                v = value(l)
                if v is True:
                    return None
                if v is None:
                    nun += 1
                    unassigned = l
                    if nun > 1:
                        return None
            if nun == 0:
                return ('conf', ci)
            cyc = assign(unassigned, ci)
            if cyc is not None:
                clauses.append(([-x for x in cyc], frozenset()))
                index(len(clauses) - 1)
                return ('conf', len(clauses) - 1)
            return None

        first = [True]

        def propagate():
            """returns conflict clause index or None."""
            if first[0]:
                first[0] = False
                for ci in range(len(clauses)):
                    r = check(ci)
                    if r is not None:
                        return r[1]
            while qhead[0] < len(trail):
                q = trail[qhead[0]]
                qhead[0] += 1
                for ci in list(occurs.get(-q, ())):
                    r = check(ci)
                    if r is not None:
                        return r[1]
            return None

        def propagate_old():
            qi = 0
            changed = True
            while changed:
                changed = False
                for ci, (lits, _) in enumerate(clauses):
                    unassigned = None
                    nun = 0
                    sat = False
                    for l in lits:
                        v = value(l)
                        if v is True:
                            sat = True
                            break
                        if v is None:
                            nun += 1
                            unassigned = l
                            if nun > 1:
                                break
                    if sat or nun > 1:
                        continue
                    if nun == 0:
                        return ci
                    cyc = assign(unassigned, ci)
                    changed = True
                    if cyc is not None:
                        clauses.append(([-x for x in cyc], frozenset()))
                        index(len(clauses) - 1)
                        return len(clauses) - 1
            return None

        def analyze(ci):
            lits, orig = clauses[ci]
            cur = len(lim)
            seen = set()
            learnt = []
            origins = set(orig)
            pending = 0
            for l in lits:
                a = abs(l)
                if a in seen:
                    continue
                seen.add(a)
                if level[a] == cur:
                    pending += 1
                elif level[a] > 0:
                    learnt.append(l)
                else:
                    r = reason[a]
                    if r is not None:
                        origins |= self._level0_origins(a, reason, clauses, level)
            idx = len(trail) - 1
            while True:
                while abs(trail[idx]) not in seen:
                    idx -= 1
                p = trail[idx]
                idx -= 1
                pending -= 1
                if pending == 0:
                    learnt.append(-p)
                    break
                r = reason[abs(p)]
                rl, ro = clauses[r]
                origins |= ro
                for l in rl:
                    a = abs(l)
                    if a == abs(p) or a in seen:
                        continue
                    seen.add(a)
                    if level[a] == cur:
                        pending += 1
                    elif level[a] > 0:
                        learnt.append(l)
                    else:
                        origins |= self._level0_origins(a, reason, clauses, level)
            bj = max([level[abs(l)] for l in learnt if l != -p] or [0])
            return learnt, frozenset(origins), bj

        nconf = 0
        while True:
            ci = propagate()
            if ci is not None:
                nconf += 1
                if nconf > budget:
                    raise RuntimeError('budget')
                if not lim:
                    # unsat: collect origins of the conflict at level 0
                    origins = set(clauses[ci][1])
                    for l in clauses[ci][0]:
                        origins |= self._level0_origins(abs(l), reason, clauses, level)
                    self.core = origins
                    self.conflicts = nconf
                    return False
                learnt, origins, bj = analyze(ci)
                for l in learnt:
                    act[abs(l)] = act.get(abs(l), 0.0) + inc[0]
                inc[0] *= 1.05
                if inc[0] > 1e100:
                    for k in act:
                        act[k] *= 1e-100
                    inc[0] *= 1e-100
                backjump(bj)
                clauses.append((learnt, origins))
                index(len(clauses) - 1)
                r = check(len(clauses) - 1)
                if r is not None and not lim:
                    ci = r[1]
                    origins = set(clauses[ci][1])
                    for l in clauses[ci][0]:
                        origins |= self._level0_origins(abs(l), reason, clauses, level)
                    self.core = origins
                    self.conflicts = nconf
                    return False
                continue
            # decide: first unassigned literal of the first unsatisfied clause
            dec = None
            best = -1.0
            for (lits, _) in (reversed(clauses) if self.rev else clauses):
                if any(value(l) is True for l in lits):
                    continue
                for l in lits:
                    if value(l) is None:
                        a = act.get(abs(l), 0.0) if self.vsids else 0.0
                        if a > best:
                            best = a
                            ph = phase.get(abs(l))
                            dec = l if ph is None else (abs(l) if ph else -abs(l))
            if dec is None:
                self.model = {self.names[i]: pi[i] - pi[0] for i in range(n)}
                self.conflicts = nconf
                return True
            lim.append(len(trail))
            plim.append(len(ptrail))
            cyc = assign(dec, None)
            if cyc is not None:
                clauses.append(([-x for x in cyc], frozenset()))
                index(len(clauses) - 1)

    def _level0_origins(self, a, reason, clauses, level, memo=None):
        out = set()
        stack = [a]
        seen = set()
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            r = reason.get(v)
            if r is None:
                continue
            lits, orig = clauses[r]
            out |= orig
            for l in lits:
                if abs(l) != v:
                    stack.append(abs(l))
        return out
