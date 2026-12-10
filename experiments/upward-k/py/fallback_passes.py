"""How many renormalization passes make the sum's result canonical after deep cancellations, and how
far the four-limb design's fallback F-A (one pass, then two limbs) lands, in binary64.

    python3 fallback_passes.py [N]     (N deep cancellations per k, default 300)

For each k: the histogram of the passes needed (0: canonical already), the largest excess over
u^k |v| + eta after repeated passes, and after F-A.
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from upk import Fmt, Ops, add_k, canonical, renorm, safe, val  # noqa: E402
from sample import draw, canon_of  # noqa: E402


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    f = Fmt(53, -1074)
    for k in (3, 4, 5, 6, 8):
        rng = random.Random(k)
        hist, worst, worst_fa = {}, 0.0, 0.0
        for _ in range(n):
            X, Y = draw(f, k, 'cancel_deep', rng)
            x, y = canon_of(f, X, k), canon_of(f, Y, k)
            ex = val(x) + val(y)
            scale = f.u ** k * abs(ex) + f.eta
            z = add_k(Ops(f), x, y)
            passes = 0
            while not canonical(f, z) and passes < 3 * k:
                z = renorm(Ops(f), z, k)
                passes += 1
            hist[passes] = hist.get(passes, 0) + 1
            assert canonical(f, z) and val(z) >= ex
            worst = max(worst, float((val(z) - ex) / scale))
            z_fa, _ = safe(Ops(f), add_k(Ops(f), x, y), passes=1)
            assert canonical(f, z_fa) and val(z_fa) >= ex
            r = (val(z_fa) - ex) / scale
            worst_fa = max(worst_fa, float(r) if r < 10 ** 300 else float('inf'))
        print("k = %d: passes needed %s; after them E/(u^k|v| + eta) <= %.3g; after F-A <= %.3g" % (
            k, dict(sorted(hist.items())), worst, worst_fa))


if __name__ == '__main__':
    main()
