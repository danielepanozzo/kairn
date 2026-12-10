"""The C++ port (cpp/toy.hpp, `exhaustive file`) against the Python reference (upk.py): random
canonical operands on small formats, every result limb compared exactly.

    python3 crosscheck.py path/to/exhaustive [cases]
"""
import os
import random
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from upk import Fmt, Ops, Q, add_k, mul_k, qadd_accurate, qmul  # noqa: E402
from sanity import rcanon  # noqa: E402


def main():
    exe = sys.argv[1]
    cases = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    random.seed(7)
    lines, expect = [], []
    for c in range(cases):
        p = random.choice([3, 4, 5, 6])
        k = random.choice([1, 2, 3, 4, 5])
        emin = -(p * (k + 2) + 6)
        f = Fmt(p, emin)
        x, y = rcanon(f, k), rcanon(f, k)
        if random.random() < 0.3:      # cancellations
            y = [-t for t in x]
            y[-1] = f.ru(y[-1] + random.choice([0, 1, -1]) * f.eta * 4) if k > 1 else y[-1]
            if not all(f.isnum(t) for t in y):
                y = rcanon(f, k)
        unit = Q(2) ** (2 * emin)
        cnt = lambda t: str(int(t / unit))
        lines.append(" ".join([str(p), str(emin), str(k)] + [cnt(t) for t in x] + [cnt(t) for t in y]))
        o = Ops(f)
        outs = [add_k(o, x, y, k - 1)]
        if k >= 2:
            outs.append(add_k(o, x, y, k - 2))
        outs.append(mul_k(o, x, y))
        if k == 4:
            outs.append(qadd_accurate(o, x, y))
            outs.append(qmul(o, x, y))
        expect.append(" ".join(cnt(t) for z in outs for t in z))
    res = subprocess.run([exe, "file"], input="\n".join(lines) + "\n", capture_output=True, text=True, check=True)
    got = [ln.strip() for ln in res.stdout.splitlines()]
    assert len(got) == len(expect), (len(got), len(expect))
    bad = sum(1 for a, b in zip(got, expect) if a != b)
    print("crosscheck: %d cases, %d differ" % (len(expect), bad))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
