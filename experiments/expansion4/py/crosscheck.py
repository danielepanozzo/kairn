"""Recompute completed lines of the oracle's protocol (KERNEL FORMAT inputs [#TAG] -> outputs) with the
Python networks of nets4.py, in exact arithmetic at the line's format, and compare the outputs value
for value (the signs of zeros aside). A second, independent transcription of the networks against
the C++ one (the emulator of exh4.cpp or the hardware runner hw4.cpp).

    python3 crosscheck.py FILE...      prints the number of lines, of differences, and the first ones
"""
import sys

import nets4
from nets4 import F


def main(paths):
    lines = diffs = overflow = 0
    shown = 0
    for path in paths:
        with open(path) as fh:
            for line in fh:
                line = line.strip()
                if not line or line.startswith("#") or "->" not in line:
                    continue
                left, right = line.split("->")
                toks = left.split()
                name, fmtname = toks[0], toks[1]
                if name not in nets4.KERNELS:
                    continue
                fmt = F.parse_format(fmtname)
                ins = [F.parse_limb(fmt, t) for t in toks[2:] if not t.startswith("#")]
                outs = [F.parse_limb(fmt, t) for t in right.split()]
                if any(type(v) is not int for v in ins):
                    continue
                lines += 1
                try:
                    z = nets4.KERNELS[name][1](nets4.Exact(fmt), ins)
                except nets4.Overflow:
                    overflow += 1
                    continue
                if z != outs:
                    diffs += 1
                    if shown < 5:
                        shown += 1
                        print("DIFF", line)
                        print("  python:", " ".join(F.fixed_hex(fmt, v) for v in z))
    print("lines %d differences %d overflow-in-python %d" % (lines, diffs, overflow))
    return 1 if diffs else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
