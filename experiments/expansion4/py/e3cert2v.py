#!/usr/bin/env python3
"""EXPERIMENT (step E3), untrusted: write a solver certificate (cpp/e3sat.cpp) as Rocq data files for
   E3Dl.check.
   e3cert2v.py CERT NAME OUTDIR [STEPS_PER_DEF] [DEFS_PER_FILE]
   Writes OUTDIR/D_NAME_k.v (data) and prints the module names, in order, on stdout."""
import sys

cert, name, outdir = sys.argv[1], sys.argv[2], sys.argv[3]
per_def = int(sys.argv[4]) if len(sys.argv) > 4 else 200
per_file = int(sys.argv[5]) if len(sys.argv) > 5 else 10

steps = []
with open(cert) as f:
    for line in f:
        t = line.split()
        if not t:
            continue
        if t[0] == 'T':
            sid, n = int(t[1]), int(t[2])
            lits = t[3:3 + n]
            m = int(t[3 + n])
            cyc = t[4 + n:4 + n + m]
            assert sorted(map(int, lits)) == sorted(map(int, cyc)), line
            steps.append('T %d [%s]' % (sid, ';'.join(cyc)))
        else:
            sid, n = int(t[1]), int(t[2])
            lits = t[3:3 + n]
            h = int(t[3 + n])
            hints = t[4 + n:4 + n + h]
            steps.append('R %d [%s] [%s]%%positive' % (sid, ';'.join(lits), ';'.join(hints)))

defs = [steps[i:i + per_def] for i in range(0, len(steps), per_def)]
mods = []
for fi in range(0, len(defs), per_file):
    mod = 'D_%s_%d' % (name, fi // per_file)
    with open('%s/%s.v' % (outdir, mod), 'w') as g:
        g.write('From Stdlib Require Import ZArith List.\nFrom E4 Require Import E3Dl E3Cert.\n'
                'Import ListNotations.\nOpen Scope Z_scope.\n')
        for di in range(fi, min(fi + per_file, len(defs))):
            g.write('Definition d_%s_%d : list step := [\n%s].\n' % (name, di, ';\n'.join(defs[di])))
    mods.append(mod)
print(' '.join(mods))
print(' '.join('d_%s_%d' % (name, di) for di in range(len(defs))))
