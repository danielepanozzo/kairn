"""Step E2: write the problem of one gate for cpp/e2dl.cpp: e2emit.py P GATE crit|fs FILE."""
import sys
from e2abs import *

def write(F, path):
    S = F.S
    with open(path, 'w') as f:
        f.write('%d %d\n' % (len(S.names), len(S.atoms) - 1))
        for (x, y, c) in S.atoms[1:]:
            f.write('%d %d %d\n' % (x, y, c))
        f.write('%d\n' % len(S.orig))
        for i, (g, lits) in enumerate(S.orig):
            f.write('%d %d %s\n' % (i, len(lits), ' '.join(str(l) for l in lits)))

if __name__ == '__main__':
    p = int(sys.argv[1]); t0 = int(sys.argv[2]); kind = sys.argv[3]; path = sys.argv[4]
    F, regs, info = build(p, upto=t0)
    (t, k, a, b, sg, s, e) = info[-1]
    goal = fs_goal(F, a, b, sg) if kind == 'fs' else crit_goal(F, a, b)
    for l in goal: F.S.clause('goal', [l])
    write(F, path)
