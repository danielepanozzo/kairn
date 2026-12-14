#!/usr/bin/env python3
"""Probe S0 (experiments only): the constants of the exp prototype, as rigorous enclosures computed in
exact rational arithmetic (standard library only), printed as a C++ header.

Constants (each an interval [lo, hi] of rationals that contains the real constant):
  - 1/n!, n = 0..24: exact rationals (lo = hi);
  - ln(2)/64 split as c0 + c1 + c2 + tail: c_i doubles of at most 35 significant bits (so that k c_i
    is exact for |k| < 2^17), and an enclosure of the tail;
    ln 2 = sum_{k>=1} 1/(k 2^k) (the series of -ln(1 - 1/2)), truncated after M terms, remainder at most
    1/((M+1) 2^M);
  - 2^(j/64), j = 0..63: floor(2^(j/64) 2^M) is the 64th integer root of 2^(j + 64 M), computed as six
    nested integer square roots (floor(sqrt(floor(y))) = floor(sqrt(y)) for real y >= 0).

For each enclosure the header gives:
  - the round-up interval of four limbs: the upper expansion of hi (z0 = RU(hi), z_i = RU(hi - z0 - ...
    - z_{i-1})) and the upper expansion of -lo, limbs interleaved (u0, n0, u1, n1, ...), as
    kairn::upward::Interval<double, 4>::from_limbs reads them (the two-limb interval is its conversion,
    which keeps the first two limbs of each expansion: outward);
  - the default Interval<double, 2>: a lower pair <= lo and an upper pair >= hi, each normalized to
    nearest;
  - Ball<double, 2>: a center pair normalized to nearest and a radius (a double) with
    [c - r, c + r] containing [lo, hi].
"""
from fractions import Fraction as Fr
from math import factorial, isqrt
import sys

M = 600  # bits of the rational approximations


def ru(x: Fr) -> float:
    """The least double >= x (normal range assumed, x != 0 handled)."""
    if x == 0:
        return 0.0
    neg = x < 0
    a = -x if neg else x
    # exponent e with 2^e <= a < 2^(e+1)
    e = a.numerator.bit_length() - a.denominator.bit_length()
    if Fr(2) ** e > a:
        e -= 1
    # significand of 53 bits: m = a / 2^(e-52)
    scale = Fr(2) ** (e - 52)
    q = a / scale
    m_floor = q.numerator // q.denominator
    exact = (m_floor * q.denominator == q.numerator)
    if neg:
        m = m_floor  # -RD(a) = RU(-a): truncation of the magnitude
    else:
        m = m_floor if exact else m_floor + 1
    v = float(m) * 2.0 ** (e - 52) if e - 52 >= -1074 else None
    if v is None:
        raise ValueError("subnormal constant")
    return -v if neg else v


def rd(x: Fr) -> float:
    return -ru(-x)


def rn(x: Fr) -> float:
    lo, hi = rd(x), ru(x)
    if lo == hi:
        return lo
    dl, dh = x - Fr(lo), Fr(hi) - x
    if dl < dh:
        return lo
    if dh < dl:
        return hi
    return lo if (int.from_bytes(__import__('struct').pack('>d', lo), 'big') & 1) == 0 else hi


def upper_expansion(x: Fr, k: int):
    z = []
    r = x
    for _ in range(k):
        zi = ru(r) if r != 0 else 0.0
        z.append(zi)
        r -= Fr(zi)
    assert r <= 0
    return z


def upward_limbs(lo: Fr, hi: Fr, k: int = 4):
    u = upper_expansion(hi, k)
    n = upper_expansion(-lo, k)
    out = []
    for i in range(k):
        out += [u[i], n[i]]
    return out


def pair_nearest(x: Fr):
    h = rn(x)
    l = rn(x - Fr(h))
    return h, l


def default2(lo: Fr, hi: Fr):
    # lower pair <= lo: h = RN(lo), l = RD(lo - h); upper pair >= hi: h = RN(hi), l = RU(hi - h).
    lh = rn(lo)
    ll = rd(lo - Fr(lh))
    uh = rn(hi)
    ul = ru(hi - Fr(uh))
    for (h, l) in ((lh, ll), (uh, ul)):
        assert rn(Fr(h) + Fr(l)) == h, (h, l)
    assert Fr(lh) + Fr(ll) <= lo and Fr(uh) + Fr(ul) >= hi
    return [lh, ll], [uh, ul]


def ball2(lo: Fr, hi: Fr):
    c = (lo + hi) / 2
    h, l = pair_nearest(c)
    cv = Fr(h) + Fr(l)
    r = ru(max(hi - cv, cv - lo))
    assert cv - Fr(r) <= lo and cv + Fr(r) >= hi
    return [h, l], r


def ln2_bounds():
    s = Fr(0)
    terms = M + 8
    for k in range(1, terms + 1):
        s += Fr(1, k * 2 ** k)
    return s, s + Fr(1, (terms + 1) * 2 ** terms)


def iroot64(y: int) -> int:
    for _ in range(6):
        y = isqrt(y)
    return y


def pow2_64(j: int):
    a = iroot64(2 ** (j + 64 * M))
    return Fr(a, 2 ** M), Fr(a + 1, 2 ** M)


def trunc_bits(x: Fr, bits: int) -> float:
    """x truncated toward zero to a double of at most `bits` significant bits."""
    neg = x < 0
    a = -x if neg else x
    e = a.numerator.bit_length() - a.denominator.bit_length()
    if Fr(2) ** e > a:
        e -= 1
    scale = Fr(2) ** (e - bits + 1)
    q = a / scale
    m = q.numerator // q.denominator
    v = float(m) * 2.0 ** (e - bits + 1)
    return -v if neg else v


def h(v: float) -> str:
    return float.hex(v)


def emit_const(name, lo, hi, out):
    ul = upward_limbs(lo, hi, 4)
    l2, u2 = default2(lo, hi)
    c, r = ball2(lo, hi)
    out.append(f"    // {name}")
    out.append("    {{" + ", ".join(h(v) for v in ul) + "}, {" + ", ".join(h(v) for v in l2) + "}, {" +
               ", ".join(h(v) for v in u2) + "}, {" + ", ".join(h(v) for v in c) + "}, " + h(r) + "},")


def main():
    out = []
    out.append("// Generated by experiments/t1-s0/py/gen_exp_constants.py: do not edit. Rigorous enclosures, exact")
    out.append("// rational arithmetic; see the generator for the method of each constant.")
    out.append("#pragma once")
    out.append("namespace t1s0::expc {")
    out.append("struct Const {")
    out.append("    double up4[8];      // round-up interval of four limbs: u0, n0, u1, n1, u2, n2, u3, n3")
    out.append("    double lo2[2], hi2[2];   // default Interval<double, 2>: bounds normalized to nearest")
    out.append("    double c2[2], r2;   // Ball<double, 2>: center, radius")
    out.append("};")
    out.append("inline constexpr int kMaxN = 24;")
    out.append("inline const Const inv_fact[kMaxN + 1] = {")
    for n in range(0, 25):
        v = Fr(1, factorial(n))
        emit_const(f"1/{n}!", v, v, out)
    out.append("};")
    lo2, hi2 = ln2_bounds()
    L_lo, L_hi = lo2 / 64, hi2 / 64
    # pieces of 35 bits from the lower bound; the tail enclosure is [L_lo - S, L_hi - S]
    pieces = []
    rest = L_lo
    for _ in range(3):
        c = trunc_bits(rest, 35)
        pieces.append(c)
        rest -= Fr(c)
    S = sum(Fr(c) for c in pieces)
    out.append("inline const double ln2_64_pieces[3] = {" + ", ".join(h(c) for c in pieces) + "};")
    out.append("inline const Const ln2_64_tail[1] = {")
    emit_const("ln(2)/64 - (c0 + c1 + c2)", L_lo - S, L_hi - S, out)
    out.append("};")
    out.append("inline const Const ln2_64[1] = {")
    emit_const("ln(2)/64", L_lo, L_hi, out)
    out.append("};")
    out.append(f"inline const double inv_ln2_64 = {h(rn(Fr(64) / ((lo2 + hi2) / 2)))};   // 64/ln 2, an approximation")
    out.append("inline const Const pow2_j64[64] = {")
    for j in range(64):
        lo, hi = pow2_64(j)
        if j == 0:
            lo = hi = Fr(1)
        emit_const(f"2^({j}/64)", lo, hi, out)
    out.append("};")
    out.append("}  // namespace t1s0::expc")
    sys.stdout.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
