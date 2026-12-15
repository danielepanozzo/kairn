"""What the functions of a set of stage S1 on a ball claim (interval.hpp: abs, min, max, sqr and the
roundings to an integer of Ball<T, K>, through the interval of the ball), checked in exact rational
arithmetic on what tests/api/ball_functions_exact.cpp computes through the public headers.

    python3 tests/api/ball_functions_exact.py PROGRAM [N]

For each line "NAME K FORMAT X... [Y...] = Z... MARKED" (a ball as its center's limbs and its
radius; the empty set has a NaN radius, the whole line a radius +inf), with the members of a finite
ball the closed interval [c - r, c + r] of the exact sum c of its limbs:
- Z is the empty set exactly when an operand is;
- otherwise Z contains the image of the members (abs, min and max of independent operands, sqr) or
  the hull of the image (the roundings: floor, ceil, trunc, round ties away from zero, roundeven
  ties to even): the whole line when that set is unbounded, and when it is bounded either the
  whole line or a ball whose members include it;
- abs, min and max of one limb return an operand itself, or the negation of X for abs, when the
  order is certain on the interval of one limb, [RD(c - r), RU(c + r)]: abs gives X when c - r >= 0
  and -X when c + r <= 0 (RD and RU keep those signs); min gives X and max Y when c_x + r_x <=
  c_y - r_y, both representable, and the reverse with the operands exchanged;
- MARKED is 1: the form with a marked operand gave the same bits.
It fails also on a stream in which some function, number of limbs and format did not meet the empty
set, the whole line, a finite result, and for abs, min and max a selected operand and a result of
the interval.
"""
import math
import subprocess
import sys
from fractions import Fraction

INF = float("inf")
FORMATS = {"binary64": (53, -1074, 1024), "binary32": (24, -149, 128)}
UNARY = ("abs", "sqr", "floor", "ceil", "trunc", "round", "roundeven")
BINARY = ("min", "max")
SELECTING = ("abs", "min", "max")


def value(text):
    if text == "nan":
        return None
    if text == "inf":
        return INF
    if text == "-inf":
        return -INF
    return Fraction(float.fromhex(text))


class Ball:
    """A ball as printed: its limbs and radius as texts, and its members."""

    def __init__(self, fields):
        self.text = tuple(fields)
        limbs, r = [value(t) for t in fields[:-1]], value(fields[-1])
        self.empty = r is None
        self.whole = r == INF
        if self.empty or self.whole:
            self.lo, self.hi = (None, None) if self.empty else (-INF, INF)
            return
        if any(x is None or abs(x) == INF for x in limbs):
            raise ValueError("a finite ball with a center that is not finite: %s" % " ".join(fields))
        c = sum(limbs, Fraction(0))
        self.lo, self.hi = c - r, c + r
        self.c, self.r = c, r

    def negated_text(self):
        def neg(t):
            if t == "nan":
                return t
            return t[1:] if t.startswith("-") else "-" + t
        return tuple(neg(t) for t in self.text[:-1]) + (self.text[-1],)


def representable(x, fmt):
    """Whether the rational x is a finite number of the format."""
    p, emin, emax = FORMATS[fmt]
    if x == 0:
        return True
    a = abs(x)
    if a >= Fraction(2) ** emax:
        return False
    e = a.numerator.bit_length() - a.denominator.bit_length()
    if Fraction(2) ** e > a:
        e -= 1
    return (a / Fraction(2) ** max(e - p + 1, emin)).denominator == 1


def show(x):
    """A short text of a rational, also beyond the range of a double."""
    try:
        return repr(float(x))
    except OverflowError:
        return "about 2^%d" % (abs(x.numerator).bit_length() - x.denominator.bit_length()) if x > 0 else \
            "about -2^%d" % (abs(x.numerator).bit_length() - x.denominator.bit_length())


def round_away(x):
    s = -1 if x < 0 else 1
    return s * math.floor(abs(x) + Fraction(1, 2))


ROUNDINGS = {"floor": math.floor, "ceil": math.ceil, "trunc": math.trunc, "round": round_away,
             "roundeven": round}


def image(name, xs):
    """The image, or its hull, as (lo, hi), each a Fraction or an infinity."""
    if name in BINARY:
        (a1, b1), (a2, b2) = xs
        f = min if name == "min" else max
        return f(a1, a2), f(b1, b2)
    ((a, b),) = xs
    if name in ("abs", "sqr"):
        if a >= 0:
            lo, hi = a, b
        elif b <= 0:
            lo, hi = -b, -a
        else:
            lo, hi = Fraction(0), max(-a, b)
        if name == "sqr":
            lo, hi = lo * lo if lo != INF else INF, hi * hi if hi != INF else INF
        return lo, hi
    f = ROUNDINGS[name]
    return (a if abs(a) == INF else f(a)), (b if abs(b) == INF else f(b))


def check(line):
    """The failures of one line, and the situations it reached."""
    words = line.split()
    name, k, fmt = words[0], int(words[1]), words[2]
    n = 2 if name in BINARY else 1
    eq = words.index("=")
    ops = [Ball(words[3 + i * (k + 1): 3 + (i + 1) * (k + 1)]) for i in range(n)]
    z = Ball(words[eq + 1: eq + 2 + k])
    marked = words[eq + 2 + k]
    fails, seen = [], set()
    if marked != "1":
        fails.append("the marked form gave other bits")
    if any(x.empty for x in ops):
        seen.add("empty")
        if not z.empty:
            fails.append("an operand is empty, the result is not")
        return fails, seen
    if z.empty:
        return fails + ["the result is empty, no operand is"], seen
    lo, hi = image(name, [(x.lo, x.hi) for x in ops])
    if any(x.whole for x in ops):
        seen.add("whole")
    if z.whole:
        seen.add("result whole")
    else:
        if abs(lo) == INF or abs(hi) == INF:
            fails.append("the image is unbounded, the result is not the whole line")
        elif not (z.lo <= lo and hi <= z.hi):
            fails.append("the result [%s, %s] does not contain the image [%s, %s]" % (show(z.lo), show(z.hi),
                                                                                      show(lo), show(hi)))
        seen.add("finite")
    if name in SELECTING:
        selected = z.text in [x.text for x in ops] or (name == "abs" and z.text == ops[0].negated_text())
        seen.add("selected" if selected else "through")
        if k == 1 and not any(x.whole for x in ops):
            if name == "abs":
                x = ops[0]
                want = x.text if x.lo >= 0 else x.negated_text() if x.hi <= 0 else None
                if want is not None and z.text != want:
                    fails.append("the sign is certain, the result is not %s" % ("X" if x.lo >= 0 else "-X"))
            else:
                x, y = ops
                first, second = (x, y) if name == "min" else (y, x)
                if representable(x.hi, fmt) and representable(y.lo, fmt) and x.hi <= y.lo and z.text != first.text:
                    fails.append("X precedes Y, the result is not %s" % ("X" if name == "min" else "Y"))
                elif (representable(y.hi, fmt) and representable(x.lo, fmt) and y.hi <= x.lo and
                      not x.hi <= y.lo and z.text != second.text):
                    fails.append("Y precedes X, the result is not %s" % ("Y" if name == "min" else "X"))
    return fails, seen


def main(argv):
    if len(argv) < 2:
        sys.exit(__doc__)
    p = subprocess.run(argv[1:3], stdout=subprocess.PIPE, check=False)
    if p.returncode != 0:
        print("%s exited with %d" % (argv[1], p.returncode))
        return 1
    failures, reached, lines = [], {}, 0
    for line in p.stdout.decode().splitlines():
        if not line.strip():
            continue
        lines += 1
        fails, seen = check(line)
        failures += ["%s: %s" % (line, f) for f in fails]
        words = line.split()
        reached.setdefault((words[0], words[1], words[2]), set()).update(seen)
    wanted = {"empty", "whole", "finite", "result whole"}
    for name in UNARY + BINARY:
        for k in ("1", "2"):
            for fmt in FORMATS:
                got = reached.get((name, k, fmt), set())
                need = wanted | ({"selected", "through"} if name in SELECTING else set())
                if need - got:
                    failures.append("%s of %s limbs in %s: no case of %s" % (name, k, fmt, ", ".join(sorted(need - got))))
    for f in failures[:40]:
        print(f)
    print("%d calls checked, %d failures" % (lines, len(failures)))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
