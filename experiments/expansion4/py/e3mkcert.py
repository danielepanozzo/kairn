#!/usr/bin/env python3
"""Untrusted: write the certificate files of the theorem of add_4_4 (proofs/theories/Add44Top.v):
   one file Add44Cert_NAME.v per goal, holding the string written by cpp/e3pack.cpp, the certificate
   that proofs/theories/DlDecode.v writes out from it, and the lemma it proves.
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
                '   (experiments/expansion4/cpp/run_e3.sh). The string is untrusted data: DlDecode.decode writes\n'
                '   out from it, with the virtual machine, the certificate cert_%s (a plain list of steps),\n'
                '   and the lemma checks that certificate with DlCheck.check, proved sound. The string and the\n'
                '   decoder do not occur in the lemma\'s proof. *)\n' % (name, name))
        f.write('From Stdlib Require Import ZArith List.\nFrom Corelib Require PrimString.\n'
                'Import PrimString.PStringNotations.\nFrom Kairn Require Import DlCheck AbsClauses AbsRefute DlDecode.\n\n')
        f.write('Definition data_%s : PrimString.string := "\n%s\n"%%pstring.\n\n' % (name, '\n'.join(data)))
        f.write('Definition cert_%s : list (list step) :=\n  Eval vm_compute in chunks 400 (decode (intern base_cls (%s)) data_%s).\n\n'
                % (name, goal, name))
        f.write('Lemma %s_ok : exists c, refutes base_cls %d (%s) c = true.\n' % (name, pmin[name], goal))
        f.write('Proof. exists (concat cert_%s). vm_cast_no_check (eq_refl true). Qed.\n' % name)
    mods.append('Add44Cert_' + name)
print(' '.join(mods))
