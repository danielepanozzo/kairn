#!/usr/bin/env python3
"""Untrusted: write the certificate files of the theorem of add_4_4 (proofs/theories/Add44Top.v):
   one file Add44Cert_NAME.v per goal, holding the string written by cpp/e3pack.cpp, the certificate
   that proofs/theories/DlDecode.v decodes from it, and the lemma that checks it.
   e3mkcert.py PROBDIR CERTDIR : reads PROBDIR/summary.txt (pmin) and PROBDIR/NAME.pack (the
   strings); writes CERTDIR/Add44Cert_NAME.v (CERTDIR: proofs/theories/certs); prints the names."""
import re
import sys

probdir, certdir = sys.argv[1], sys.argv[2]
# gate operands (objects) of add44, from AbsClauses.add44_gates_o; FS gates; dropped-error sums; output objects
GATES = [(0,4),(1,5),(2,6),(3,7),(9,12),(10,19),(13,15),(16,18),(24,31),(22,27),(28,30),(21,36),(37,39),(33,45),
         (43,34),(46,40),(48,51),(49,54),(42,57),(58,60),(61,52),(64,66),(67,69),(63,72),(73,75),(79,81),(82,76),
         (78,84),(85,87),(91,93),(97,94)]
FS = [5, 10, 12, 13, 15, 19, 22, 24, 25, 26, 28, 29, 30, 31]
OUT = [90, 96, 99, 100]
O2R = {6: 2, 16: 1, 21: 0, 27: 0}

pmin = {}
for line in open('%s/summary.txt' % probdir):
    m = re.match(r'(\S+): UNSAT .* pmin (\d+)', line)
    if m:
        pmin[m.group(1)] = int(m.group(2))

goals = []
for t in FS:
    a, b = GATES[t - 1]
    goals.append(('crit%d' % t, 'crit_goal %d %d' % (a, b)))
for i in range(3):
    goals.append(('o3_%d' % i, 'o3_goal %d %d' % (OUT[i], OUT[i + 1])))
for t, k in O2R.items():
    goals.append(('o2r_%d_%d' % (t, k), 'o2r_goal %d %d (%d)' % (10 + 3 * (t - 1), OUT[0], k)))

mods = []
for name, goal in goals:
    data = open('%s/%s.pack' % (probdir, name)).read().split()
    with open('%s/Add44Cert_%s.v' % (certdir, name), 'w') as f:
        f.write('(* The certificate of the goal %s of the sum add_4_4 (proofs/theories/Add44Top.v), written by\n'
                '   experiments/expansion4/py/e3mkcert.py from the solver\'s certificate\n'
                '   (experiments/expansion4/cpp/run_e3.sh). The string and the decoder are untrusted: cert_%s\n'
                '   is the list of steps that DlDecode.decode makes of the string, and the lemma checks it with\n'
                '   DlCheck.check, proved sound, whatever that list is. Rocq\'s virtual machine runs the decoder\n'
                '   and the checker in one computation (vm_cast_no_check), so that the proof holds the string\n'
                '   and the decoder, and its assumptions list Rocq\'s primitive integers, strings and arrays\n'
                '   beside the four axioms (the owner\'s decision of 2026-12-16: proofs/audit/audit.py, and\n'
                '   docs/getting-started/guarantees.md). *)\n' % (name, name))
        f.write('From Stdlib Require Import ZArith List.\nFrom Corelib Require PrimString.\n'
                'Import PrimString.PStringNotations.\nFrom Kairn Require Import DlCheck AbsClauses AbsRefute DlDecode.\n\n')
        f.write('Definition data_%s : PrimString.string := "\n%s\n"%%pstring.\n\n' % (name, '\n'.join(data)))
        f.write('Definition cert_%s : list step := decode (intern base_cls (%s)) data_%s.\n\n'
                % (name, goal, name))
        f.write('Lemma %s_ok : exists c, refutes base_cls %d (%s) c = true.\n' % (name, pmin[name], goal))
        f.write('Proof. exists cert_%s. vm_cast_no_check (eq_refl true). Qed.\n' % name)
    mods.append('Add44Cert_' + name)
print(' '.join(mods))
