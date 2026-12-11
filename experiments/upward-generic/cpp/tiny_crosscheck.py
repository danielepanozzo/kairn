"""tiny.hpp against gen/kairn_gen/interp.py: reads the lines of tiny_crosscheck (stdin) and checks each
with interp.py's operations rounded upward (add_ru, sub_ru, mul_ru, fma_ru, fms_ru), its comparisons,
succ, pred and member, value and sign of zero included (interp's NaN has no payload).

Usage (from the repository root):
  tiny_crosscheck P EMAX [0|1] | python3 experiments/upward-generic/cpp/tiny_crosscheck.py
"""
import os
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'gen'))

from kairn_gen import interp  # noqa: E402


def main():
    f = None
    n = bad = 0
    counts = {}
    for line in sys.stdin:
        w = line.split()
        if w[0] == 'format':
            f = interp.parse_format(w[1])
            continue
        op = w[0]
        args = [interp.parse_limb(t) for t in w[1:-1]] if op not in ('member',) else [interp.parse_limb(w[1])]
        got = w[-1]
        if op == 'add':
            want = interp.format_limb(interp.add_ru(f, *args))
        elif op == 'sub':
            want = interp.format_limb(interp.sub_ru(f, *args))
        elif op == 'mul':
            want = interp.format_limb(interp.mul_ru(f, *args))
        elif op == 'fma':
            want = interp.format_limb(interp.fma_ru(f, *args))
        elif op == 'fms':
            want = interp.format_limb(interp.fms_ru(f, *args))
        elif op == 'succ':
            want = interp.format_limb(interp.succ(f, args[0]))
        elif op == 'pred':
            want = interp.format_limb(interp.pred(f, args[0]))
        elif op in ('lt', 'le', 'eq'):
            want = '1' if getattr(interp, op)(*args) else '0'
        elif op == 'member':
            want = '1' if interp.member(f, args[0]) else '0'
        else:
            raise SystemExit(f'unknown line {line!r}')
        if op not in ('lt', 'le', 'eq', 'member'):
            got = interp.format_limb(interp.parse_limb(got))
        n += 1
        counts[op] = counts.get(op, 0) + 1
        if got != want:
            bad += 1
            if bad <= 10:
                print(f'MISMATCH {line.strip()}: interp.py gives {want}')
    print(f'{f.name}: {n} operations checked ({", ".join(f"{k} {v}" for k, v in sorted(counts.items()))}), '
          f'{bad} mismatches')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
