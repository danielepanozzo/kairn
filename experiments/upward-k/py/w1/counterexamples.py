"""Counterexamples to "the guarded k-limb sum is within A u^k |v| + B eta of the exact sum v", checked.

    python3 counterexamples.py [--hw <b64check> [N]]

Each case below records: the format (precision p, eta = 2^emin), two canonical k-limb operands x and
y, the exact sum v, the network's result z = add_k(x, y, m = k - 1), the guarded result zs (the
invariant's test, up to k - 2 renormalization passes, the two-limb normalization) and the path (0
canonical as computed; n canonical after n passes; k - 1 the two-limb normalization). Numbers are
exact: "m*2^e" or hex floats (binary64). The script recomputes everything with the exact model
../upk.py (rationals) and checks, for every case:
  - the operands are canonical (upper expansions: z_i = RU(z_i + z_{i+1}));
  - v, z, zs and the path are the recorded ones;
  - FAR from underflow: every exact argument of every rounding (the network, the passes, the tests)
    and every operand limb is zero or of magnitude >= 2^(emin + p) (wk.TFmt);
  - E = value(zs) - v >= |v| / 8: an error of order one relative to v, so no A u^k |v| + B eta
    bound with A below 2^(pk - 3) (and B eta far below |v|) holds;
  - for the cases of kind 'shallow' instead: a cancellation of depth 1 or 2 only (|v| > u^3 S),
    with E >= u^(k-1) |v| / 8 (no result-relative A below 2^(p-3) holds there either);
and exits 1 on any mismatch. With --hw it also runs the binary64 cases through cpp/b64check (the
same networks traced to C++, run on the hardware with the rounding mode upward; built as its head
says) and compares limb by limb, then N random binary64 cases (deep cancellations, default 2000).

Where the cases come from:
  - "exhaustive": the case of greatest E/|v| among the far cases of an exhaustive run of
    cpp/wide.cpp (results/w1/), the smallest precisions;
  - "ones3", "ones4": the family the exhaustive worst cases belong to, written out above the cases;
    E = (2^p - 1) v at k = 3 and (2^(2p) - 1) v at k = 4, at p = 3, 8, 11, 24, and in binary64 at
    three scales;
  - "cex3", "cex4": the families of cex3.py and cex4.py (every p >= 8), at p = 8, 11, 24, and in
    binary64 (p = 53, emin = -1074) at three scales.
"""
import os
import random
import subprocess
import sys
from fractions import Fraction as Q

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import wk  # noqa: E402
import upk  # noqa: E402

CASES = [
    # --- exhaustive runs (cpp/wide.cpp), the greatest E/|v| far from underflow ---
    # results/w1/w_k3_p2_m2.txt: every pair with |x0| in [1, 2), 2^-10 <= |y0| <= |x0| or y0 = 0
    dict(name='exhaustive, k = 3, p = 2 (E = 3 v)', k=3, p=2, emin=-40,
         x='[3*2^-1, -3*2^-3, -3*2^-9]',
         y='[-1*2^0, -3*2^-5, -3*2^-7]',
         v='1*2^-9', z='[1*2^-5, -3*2^-7, 0]',
         zs='[1*2^-7, 0, 0]', path=1),
    # results/w1/w_k3_p4_m2_D6.txt: |x0| in [1, 2), 2^-8 <= |y0| <= |x0| or 0, tails within 6 binades
    dict(name='exhaustive, k = 3, p = 4 (E = 15 v)', k=3, p=4, emin=-48,
         x='[15*2^-3, -15*2^-11, -15*2^-19]',
         y='[-7*2^-2, -15*2^-7, -15*2^-15]',
         v='1*2^-19', z='[1*2^-11, -15*2^-15, 0]',
         zs='[1*2^-15, 0, 0]', path=1),
    # results/w1/w_k4_p2_m3_D8.txt: |x0| in [1, 2), 2^-6 <= |y0| <= |x0| or 0, tails within 8 binades
    dict(name='exhaustive, k = 4, p = 2 (E = 15 v)', k=4, p=2, emin=-40,
         x='[1*2^0, -3*2^-6, -3*2^-10, -3*2^-12]',
         y='[-3*2^-2, -3*2^-4, -3*2^-8, -3*2^-14]',
         v='1*2^-14', z='[1*2^-6, -3*2^-8, -3*2^-10, 0]',
         zs='[1*2^-10, 0, 0, 0]', path=2),
    # --- the all-ones family, which the exhaustive worst cases above are members of (U = 2^p):
    # k = 3: x = [(U-1) U^4, -(U-1) U^2, -(U-1)], y = [-(U-2) U^4, -(U-1) U^3, -(U-1) U], v = 1,
    #        guarded result U, so E = (U - 1) v = (2^p - 1) v;
    # k = 4: x = [(U-1) U^8, -(U-1) U^4, -(U-1) U^3, -(U-1) U^2],
    #        y = [-(U-2) U^8, -(U-1) U^7, -(U-1) U^6, -(U-1) U^5], v = U^2, guarded result U^4,
    #        so E = (U^2 - 1) v = (2^(2p) - 1) v;
    # scaled by U^-5 (k = 3) and U^-9 (k = 4) to put the heads in [1/2, 1), and in binary64 by
    # a further power of two. The guarded result keeps one limb: a power of two above v. ---
    dict(name='ones3, p = 3', k=3, p=3, emin=-24,
         x='[7*2^-3, -7*2^-9, -7*2^-15]',
         y='[-3*2^-2, -7*2^-6, -7*2^-12]',
         v='1*2^-15', z='[1*2^-9, -7*2^-12, 0]',
         zs='[1*2^-12, 0, 0]', path=1),
    dict(name='ones3, p = 8', k=3, p=8, emin=-64,
         x='[255*2^-8, -255*2^-24, -255*2^-40]',
         y='[-127*2^-7, -255*2^-16, -255*2^-32]',
         v='1*2^-40', z='[1*2^-24, -255*2^-32, 0]',
         zs='[1*2^-32, 0, 0]', path=1),
    dict(name='ones3, p = 11', k=3, p=11, emin=-88,
         x='[2047*2^-11, -2047*2^-33, -2047*2^-55]',
         y='[-1023*2^-10, -2047*2^-22, -2047*2^-44]',
         v='1*2^-55', z='[1*2^-33, -2047*2^-44, 0]',
         zs='[1*2^-44, 0, 0]', path=1),
    dict(name='ones3, p = 24', k=3, p=24, emin=-192,
         x='[16777215*2^-24, -16777215*2^-72, -16777215*2^-120]',
         y='[-8388607*2^-23, -16777215*2^-48, -16777215*2^-96]',
         v='1*2^-120', z='[1*2^-72, -16777215*2^-96, 0]',
         zs='[1*2^-96, 0, 0]', path=1),
    dict(name='ones3, binary64', k=3, p=53, emin=-1074,
         x='[0x1.fffffffffffffp-1, -0x1.fffffffffffffp-107, -0x1.fffffffffffffp-213]',
         y='[-0x1.ffffffffffffep-1, -0x1.fffffffffffffp-54, -0x1.fffffffffffffp-160]',
         v='1*2^-265', z='[0x1.0000000000000p-159, -0x1.fffffffffffffp-160, 0x0.0p+0]',
         zs='[0x1.0000000000000p-212, 0x0.0p+0, 0x0.0p+0]', path=1),
    dict(name='ones3, binary64, scaled by 2^700', k=3, p=53, emin=-1074,
         x='[0x1.fffffffffffffp+699, -0x1.fffffffffffffp+593, -0x1.fffffffffffffp+487]',
         y='[-0x1.ffffffffffffep+699, -0x1.fffffffffffffp+646, -0x1.fffffffffffffp+540]',
         v='1*2^435', z='[0x1.0000000000000p+541, -0x1.fffffffffffffp+540, 0x0.0p+0]',
         zs='[0x1.0000000000000p+488, 0x0.0p+0, 0x0.0p+0]', path=1),
    dict(name='ones3, binary64, scaled by 2^-700', k=3, p=53, emin=-1074,
         x='[0x1.fffffffffffffp-701, -0x1.fffffffffffffp-807, -0x1.fffffffffffffp-913]',
         y='[-0x1.ffffffffffffep-701, -0x1.fffffffffffffp-754, -0x1.fffffffffffffp-860]',
         v='1*2^-965', z='[0x1.0000000000000p-859, -0x1.fffffffffffffp-860, 0x0.0p+0]',
         zs='[0x1.0000000000000p-912, 0x0.0p+0, 0x0.0p+0]', path=1),
    dict(name='ones4, p = 3', k=4, p=3, emin=-40,
         x='[7*2^-3, -7*2^-15, -7*2^-18, -7*2^-21]',
         y='[-3*2^-2, -7*2^-6, -7*2^-9, -7*2^-12]',
         v='1*2^-21', z='[1*2^-9, -7*2^-12, -7*2^-15, 0]',
         zs='[1*2^-15, 0, 0, 0]', path=2),
    dict(name='ones4, p = 8', k=4, p=8, emin=-100,
         x='[255*2^-8, -255*2^-40, -255*2^-48, -255*2^-56]',
         y='[-127*2^-7, -255*2^-16, -255*2^-24, -255*2^-32]',
         v='1*2^-56', z='[1*2^-24, -255*2^-32, -255*2^-40, 0]',
         zs='[1*2^-40, 0, 0, 0]', path=2),
    dict(name='ones4, p = 11', k=4, p=11, emin=-130,
         x='[2047*2^-11, -2047*2^-55, -2047*2^-66, -2047*2^-77]',
         y='[-1023*2^-10, -2047*2^-22, -2047*2^-33, -2047*2^-44]',
         v='1*2^-77', z='[1*2^-33, -2047*2^-44, -2047*2^-55, 0]',
         zs='[1*2^-55, 0, 0, 0]', path=2),
    dict(name='ones4, p = 24', k=4, p=24, emin=-260,
         x='[16777215*2^-24, -16777215*2^-120, -16777215*2^-144, -16777215*2^-168]',
         y='[-8388607*2^-23, -16777215*2^-48, -16777215*2^-72, -16777215*2^-96]',
         v='1*2^-168', z='[1*2^-72, -16777215*2^-96, -16777215*2^-120, 0]',
         zs='[1*2^-120, 0, 0, 0]', path=2),
    dict(name='ones4, binary64', k=4, p=53, emin=-1074,
         x='[0x1.fffffffffffffp-1, -0x1.fffffffffffffp-213, -0x1.fffffffffffffp-266, -0x1.fffffffffffffp-319]',
         y='[-0x1.ffffffffffffep-1, -0x1.fffffffffffffp-54, -0x1.fffffffffffffp-107, -0x1.fffffffffffffp-160]',
         v='1*2^-371', z='[0x1.0000000000000p-159, -0x1.fffffffffffffp-160, -0x1.fffffffffffffp-213, 0x0.0p+0]',
         zs='[0x1.0000000000000p-265, 0x0.0p+0, 0x0.0p+0, 0x0.0p+0]', path=2),
    dict(name='ones4, binary64, scaled by 2^500', k=4, p=53, emin=-1074,
         x='[0x1.fffffffffffffp+499, -0x1.fffffffffffffp+287, -0x1.fffffffffffffp+234, -0x1.fffffffffffffp+181]',
         y='[-0x1.ffffffffffffep+499, -0x1.fffffffffffffp+446, -0x1.fffffffffffffp+393, -0x1.fffffffffffffp+340]',
         v='1*2^129', z='[0x1.0000000000000p+341, -0x1.fffffffffffffp+340, -0x1.fffffffffffffp+287, 0x0.0p+0]',
         zs='[0x1.0000000000000p+235, 0x0.0p+0, 0x0.0p+0, 0x0.0p+0]', path=2),
    dict(name='ones4, binary64, scaled by 2^-600', k=4, p=53, emin=-1074,
         x='[0x1.fffffffffffffp-601, -0x1.fffffffffffffp-813, -0x1.fffffffffffffp-866, -0x1.fffffffffffffp-919]',
         y='[-0x1.ffffffffffffep-601, -0x1.fffffffffffffp-654, -0x1.fffffffffffffp-707, -0x1.fffffffffffffp-760]',
         v='1*2^-971', z='[0x1.0000000000000p-759, -0x1.fffffffffffffp-760, -0x1.fffffffffffffp-813, 0x0.0p+0]',
         zs='[0x1.0000000000000p-865, 0x0.0p+0, 0x0.0p+0, 0x0.0p+0]', path=2),
    # --- the family of cex3.py (k = 3, E = 3/17 v) ---
    dict(name='cex3, p = 8', k=3, p=8, emin=-72,
         x='[-175*2^-8, -179*2^-22, -239*2^-34]',
         y='[11*2^-4, -253*2^-16, -207*2^-26]',
         v='17*2^-34', z='[1*2^-24, -251*2^-32, 0]',
         zs='[5*2^-32, 0, 0]', path=1),
    dict(name='cex3, p = 11', k=3, p=11, emin=-84,
         x='[-1071*2^-11, -179*2^-28, -2031*2^-46]',
         y='[67*2^-7, -2045*2^-22, -1663*2^-35]',
         v='17*2^-46', z='[1*2^-33, -2043*2^-44, 0]',
         zs='[5*2^-44, 0, 0]', path=1),
    dict(name='cex3, p = 24', k=3, p=24, emin=-136,
         x='[-8388655*2^-24, -179*2^-54, -16777199*2^-98]',
         y='[524291*2^-20, -16777213*2^-48, -13631487*2^-74]',
         v='17*2^-98', z='[1*2^-72, -16777211*2^-96, 0]',
         zs='[5*2^-96, 0, 0]', path=1),
    dict(name='cex3, binary64', k=3, p=53, emin=-1074,
         x='[-0x1.000000000002fp-1, -0x1.6600000000000p-105, -0x1.fffffffffffefp-162]',
         y='[0x1.0000000000030p-1, -0x1.ffffffffffffdp-54, -0x1.9ffffffffffffp-109]',
         v='17*2^-214', z='[0x1.0000000000000p-159, -0x1.ffffffffffffbp-160, 0x0.0p+0]',
         zs='[0x1.4000000000000p-210, 0x0.0p+0, 0x0.0p+0]', path=1),
    dict(name='cex3, binary64, scaled by 2^300', k=3, p=53, emin=-1074,
         x='[-0x1.000000000002fp+299, -0x1.6600000000000p+195, -0x1.fffffffffffefp+138]',
         y='[0x1.0000000000030p+299, -0x1.ffffffffffffdp+246, -0x1.9ffffffffffffp+191]',
         v='17*2^86', z='[0x1.0000000000000p+141, -0x1.ffffffffffffbp+140, 0x0.0p+0]',
         zs='[0x1.4000000000000p+90, 0x0.0p+0, 0x0.0p+0]', path=1),
    dict(name='cex3, binary64, scaled by 2^-800', k=3, p=53, emin=-1074,
         x='[-0x1.000000000002fp-801, -0x1.6600000000000p-905, -0x1.fffffffffffefp-962]',
         y='[0x1.0000000000030p-801, -0x1.ffffffffffffdp-854, -0x1.9ffffffffffffp-909]',
         v='17*2^-1014', z='[0x1.0000000000000p-959, -0x1.ffffffffffffbp-960, 0x0.0p+0]',
         zs='[0x1.4000000000000p-1010, 0x0.0p+0, 0x0.0p+0]', path=1),
    # --- the family of cex4.py (k = 4, E = 7/17 v) ---
    dict(name='cex4, p = 8', k=4, p=8, emin=-100,
         x='[-175*2^-8, -179*2^-22, -65*2^-33, -239*2^-43]',
         y='[11*2^-4, -253*2^-16, -207*2^-26, -251*2^-35]',
         v='17*2^-43', z='[1*2^-24, -255*2^-32, -253*2^-40, 0]',
         zs='[3*2^-40, 0, 0, 0]', path=2),
    dict(name='cex4, p = 11', k=4, p=11, emin=-115,
         x='[-1071*2^-11, -179*2^-28, -513*2^-45, -2031*2^-58]',
         y='[67*2^-7, -2045*2^-22, -1663*2^-35, -2043*2^-47]',
         v='17*2^-58', z='[1*2^-33, -2047*2^-44, -2045*2^-55, 0]',
         zs='[3*2^-55, 0, 0, 0]', path=2),
    dict(name='cex4, p = 24', k=4, p=24, emin=-180,
         x='[-8388655*2^-24, -179*2^-54, -4194305*2^-97, -16777199*2^-123]',
         y='[524291*2^-20, -16777213*2^-48, -13631487*2^-74, -16777211*2^-99]',
         v='17*2^-123', z='[1*2^-72, -16777215*2^-96, -16777213*2^-120, 0]',
         zs='[3*2^-120, 0, 0, 0]', path=2),
    dict(name='cex4, binary64', k=4, p=53, emin=-1074,
         x='[-0x1.000000000002fp-1, -0x1.6600000000000p-105, -0x1.0000000000002p-162, -0x1.fffffffffffefp-216]',
         y='[0x1.0000000000030p-1, -0x1.ffffffffffffdp-54, -0x1.9ffffffffffffp-109, -0x1.ffffffffffffbp-163]',
         v='17*2^-268', z='[0x1.0000000000000p-159, -0x1.fffffffffffffp-160, -0x1.ffffffffffffdp-213, 0x0.0p+0]',
         zs='[0x1.8000000000000p-264, 0x0.0p+0, 0x0.0p+0, 0x0.0p+0]', path=2),
    dict(name='cex4, binary64, scaled by 2^600', k=4, p=53, emin=-1074,
         x='[-0x1.000000000002fp+599, -0x1.6600000000000p+495, -0x1.0000000000002p+438, -0x1.fffffffffffefp+384]',
         y='[0x1.0000000000030p+599, -0x1.ffffffffffffdp+546, -0x1.9ffffffffffffp+491, -0x1.ffffffffffffbp+437]',
         v='17*2^332', z='[0x1.0000000000000p+441, -0x1.fffffffffffffp+440, -0x1.ffffffffffffdp+387, 0x0.0p+0]',
         zs='[0x1.8000000000000p+336, 0x0.0p+0, 0x0.0p+0, 0x0.0p+0]', path=2),
    dict(name='cex4, binary64, scaled by 2^-700', k=4, p=53, emin=-1074,
         x='[-0x1.000000000002fp-701, -0x1.6600000000000p-805, -0x1.0000000000002p-862, -0x1.fffffffffffefp-916]',
         y='[0x1.0000000000030p-701, -0x1.ffffffffffffdp-754, -0x1.9ffffffffffffp-809, -0x1.ffffffffffffbp-863]',
         v='17*2^-968', z='[0x1.0000000000000p-859, -0x1.fffffffffffffp-860, -0x1.ffffffffffffdp-913, 0x0.0p+0]',
         zs='[0x1.8000000000000p-964, 0x0.0p+0, 0x0.0p+0, 0x0.0p+0]', path=2),
    # --- shallow cancellations (kind 'shallow'): depth d = floor(log2(S/|v|)/p) of 1 or 2, so
    # |v| > u^(d+1) S, and yet E >= u^(k-1) |v| / 8, i.e. E/(u^k |v|) >= 2^(p-3): no result-relative
    # A below 2^(p-3) holds even under the hypothesis |v| > u^(d+1) S (S = |x| + |y|). The excess is
    # the bottom level's rounding, about u^(k+1) S (results/w1/s_k3_b64_walk.txt) ---
    dict(name='binary64, depth 1', kind='shallow', k=3, p=53, emin=-1074,
         x='[0x1.037a257dd06e6p-1, -0x1.8000000000000p-59, -0x1.b38bc99dc1dffp-165]',
         y='[-0x1.037a257dd06e5p-1, -0x1.f400000000001p-54, -0x1.115c3aaac56cfp-109]',
         v='-2942673739850444637965267798597119*2^-217', z='[-0x1.222b875558ad9p-106, -0x1.c6ce2f2677077p-159, 0x0.0p+0]',
         zs='[-0x1.222b875558ad9p-106, -0x1.c6ce2f2677077p-159, 0x0.0p+0]', path=0),
    dict(name='binary64, depth 2', kind='shallow', k=3, p=53, emin=-1074,
         x='[0x1.422592a042c13p-1, -0x1.3ffffffffffffp-59, -0x1.dae2838c7d259p-112]',
         y='[-0x1.422592a042c12p-1, -0x1.f600000000000p-54, -0x1.75081c8ffd197p-213]',
         v='1655392354383601690963387530053221147027189353*2^-265', z='[0x1.28ebe39c16e00p-115, -0x1.9000000000000p-160, 0x0.0p+0]',
         zs='[0x1.28ebe39c16d38p-115, 0x0.0p+0, 0x0.0p+0]', path=1),
]


def lst(s):
    return [wk.num(t) for t in s.strip()[1:-1].split(',')]


def check(c):
    """Returns (ok, line)."""
    k, p, emin = c['k'], c['p'], c['emin']
    fm = wk.TFmt(p, emin)
    x, y = lst(c['x']), lst(c['y'])
    errs = []
    if len(x) != k or len(y) != k:
        errs.append('length')
    if not (upk.canonical(fm, x) and upk.canonical(fm, y)):
        errs.append('operands not canonical')
    r = wk.run_sum(fm, x, y)
    if r['v'] != wk.num(c['v']):
        errs.append('v %s' % wk.show(r['v']))
    if r['z'] != lst(c['z']):
        errs.append('network result %s' % wk.shows(r['z']))
    if r['zs'] != lst(c['zs']):
        errs.append('guarded result %s' % wk.shows(r['zs']))
    if r['path'] != c['path']:
        errs.append('path %d' % r['path'])
    if not r['far']:
        errs.append('not far from underflow')
    if not upk.canonical(fm, r['zs']) or r['E'] < 0:
        errs.append('guarded result not canonical or below v')
    E, v = r['E'], r['v']
    if c.get('kind', 'deep') == 'deep':
        if v == 0 or 8 * E < abs(v):
            errs.append('E < |v|/8')
    else:
        u = Q(1, 2 ** p)
        if v == 0 or wk.depth(r['S'], v, p) not in (1, 2) or 8 * E < u ** (k - 1) * abs(v):
            errs.append('not a shallow case with E >= u^(k-1)|v|/8')
    line = '%-38s k=%d p=%2d: E/|v| = %-6s E/(u^k|v|) = %.4g  depth %d  path %d' % (
        c['name'], k, p, E / abs(v) if v else 'inf', float(E / abs(v) * Q(2) ** (p * k)) if v else float('inf'),
        wk.depth(r['S'], v, p), r['path'])
    return not errs, line + ('' if not errs else '  MISMATCH: ' + '; '.join(errs))


def hw_cases(exe, cases):
    """Runs cases [(k, x, y)] (binary64 Fractions) through b64check; returns [(z, zs, path)]."""
    lines = ['sum %d %d %s %s' % (k, k - 1, ' '.join(float(a).hex() for a in x), ' '.join(float(a).hex() for a in y))
             for (k, x, y) in cases]
    out = subprocess.run([exe], input='\n'.join(lines) + '\n', capture_output=True, text=True, check=True).stdout
    res = []
    for line in out.strip().split('\n'):
        a, b, c = line.split('|')
        res.append(([Q(float.fromhex(t)) for t in a.split()], [Q(float.fromhex(t)) for t in b.split()], int(c)))
    return res


def rand_b64_deep(k):
    """A random pair of canonical binary64 expansions with a cancellation, scaled by a random power of
    two: a deep-cancellation walk or a randomized member of the cex3/cex4 families (b64_sample.py)."""
    import b64_sample
    fm = upk.Fmt(53, -1074)
    for _ in range(10000):
        x, y = b64_sample.gen_walk(fm, k) if random.random() < 0.6 else b64_sample.gen_family(fm, k)
        s = Q(2) ** random.randint(-150, 150)
        x = [b * s for b in x]
        y = [b * s for b in y]
        if upk.canonical(fm, x) and upk.canonical(fm, y):
            return x, y
    raise RuntimeError('no case')


def main():
    hw = None
    N = 2000
    if len(sys.argv) >= 3 and sys.argv[1] == '--hw':
        hw = sys.argv[2]
        if len(sys.argv) >= 4:
            N = int(sys.argv[3])
    bad = 0
    for c in CASES:
        ok, line = check(c)
        print(line)
        bad += not ok
    if hw:
        b64 = [c for c in CASES if c['p'] == 53 and c['emin'] == -1074]
        res = hw_cases(hw, [(c['k'], lst(c['x']), lst(c['y'])) for c in b64])
        for c, (z, zs, path) in zip(b64, res):
            same = z == lst(c['z']) and zs == lst(c['zs']) and path == c['path']
            print('hardware, %-28s network %s, guarded %s, path %d: %s' % (c['name'], wk.hexs(z), wk.hexs(zs), path,
                                                                         'same' if same else 'DIFFERENT'))
            bad += not same
        random.seed(12345)
        rnd = []
        for i in range(N):
            k = 3 + i % 2
            x, y = rand_b64_deep(k)
            rnd.append((k, x, y))
        res = hw_cases(hw, rnd)
        diff = 0
        big = 0
        for (k, x, y), (z, zs, path) in zip(rnd, res):
            fm = wk.TFmt(53, -1074)
            r = wk.run_sum(fm, x, y)
            if r['z'] != z or r['zs'] != zs or r['path'] != path:
                diff += 1
                if diff <= 3:
                    print('hardware DIFFERENT: x = %s y = %s' % (wk.hexs(x), wk.hexs(y)))
            if r['v'] != 0 and 8 * r['E'] >= abs(r['v']):
                big += 1
        print('hardware, %d random binary64 deep cancellations (k = 3 and 4): %d differ from the exact model; '
              '%d have E >= |v|/8' % (N, diff, big))
        bad += diff
    print('exit %d' % (1 if bad else 0))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
