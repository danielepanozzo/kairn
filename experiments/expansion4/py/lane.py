#!/usr/bin/env python3
"""One lane of the library's round-up interval kernels, as C++, for the one-lane round-up number of
Part B (experiments/expansion4/README.md). EXPERIMENT: reads gen/kernels/*.kernel (read only) and
writes cpp/ru4_gen.hpp.

A kernel of the interval has two columns, the lane u (the upper bound) and the lane n (the upper
bound of the negated lower bound), and a few statements shared by both lanes (the guard's decision,
the slow path's). The number of Part B keeps the lane u only: its statements are printed as they
are; a shared statement that reads a variable of the lane n reads its twin of the lane u instead
(the decision of the guard of one lane: "both lanes pass" becomes "the lane passes"). A statement of
the lane u that reads an input of the lane n is kept only where the caller gives those inputs (the
product's operands P and Q are chosen by the caller from x, y and their negations).

The operations (the kernel language of gen/kairn_gen, as the generated headers print them):
add_ru, sub_ru, mul_ru, fma_ru, fms_ru round upward (the caller sets the mode); min_nl(a, b) is
"b > a ? a : b", max_nl(a, b) "a > b ? a : b"; abs clears the sign; le, lt, eq, le0 compare; select,
copy, neg, not, and, or; const inf, max, nan.

  python3 py/lane.py > cpp/ru4_gen.hpp
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[3]
KDIR = ROOT / "gen" / "kernels"

STMT = re.compile(r"^\s*([A-Za-z_][A-Za-z0-9_]*)\s*=\s*([a-z0-9_]+)\((.*)\)\s*$")


def split_args(s):
    return [a.strip() for a in s.split(",")] if s.strip() else []


def parse(name):
    """The statements of a kernel: a list of (left, right, shared) where left and right are
    (lhs, op, args) of the two lanes or None, shared a single statement or None; and the map from
    every variable of lane n to its twin of lane u."""
    text = (KDIR / f"{name}.kernel").read_text()
    out, twin = [], {}
    for line in text.splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        m = re.match(r"^input:\s+pair stored \w+ = (\w+) (\w+)", line)
        if m:
            twin[m.group(2)] = m.group(1)
            continue
        if re.match(r"^[a-z_]+:\s", line):
            continue
        if line.startswith("("):   # a call of another kernel (the slow path): handled by the caller
            out.append(("call", line))
            continue
        parts = line.split("|")
        if len(parts) == 2:
            l, r = STMT.match(parts[0].strip()), STMT.match(parts[1].strip())
            assert l and r, line
            twin[r.group(1)] = l.group(1)
            out.append(("pair", (l.group(1), l.group(2), split_args(l.group(3)))))
        else:
            m = STMT.match(line.strip())
            assert m, line
            out.append(("shared", (m.group(1), m.group(2), split_args(m.group(3)))))
    return out, twin


def cexpr(op, a):
    def v(x):
        if x == "0":
            return "T(0)"
        if x.startswith("const "):
            c = x.split()[1]
            return {"inf": "std::numeric_limits<T>::infinity()", "max": "std::numeric_limits<T>::max()",
                    "nan": "std::numeric_limits<T>::quiet_NaN()"}[c]
        return x
    a = [v(x) for x in a]
    table = {
        "add_ru": lambda: f"{a[0]} + {a[1]}",
        "sub_ru": lambda: f"{a[0]} - {a[1]}",
        "mul_ru": lambda: f"{a[0]} * {a[1]}",
        "fma_ru": lambda: f"std::fma({a[0]}, {a[1]}, {a[2]})",
        "fms_ru": lambda: f"std::fma({a[0]}, {a[1]}, -{a[2]})",
        "min_nl": lambda: f"{a[1]} > {a[0]} ? {a[0]} : {a[1]}",
        "max_nl": lambda: f"{a[0]} > {a[1]} ? {a[0]} : {a[1]}",
        "abs": lambda: f"std::fabs({a[0]})",
        "le": lambda: f"{a[0]} <= {a[1]}",
        "lt": lambda: f"{a[0]} < {a[1]}",
        "eq": lambda: f"{a[0]} == {a[1]}",
        "le0": lambda: f"{a[0]} <= T(0)",
        "select": lambda: f"{a[0]} ? {a[1]} : {a[2]}",
        "copy": lambda: f"{a[0]}",
        "neg": lambda: f"-{a[0]}",
        "not": lambda: f"!{a[0]}",
        "and": lambda: f"{a[0]} && {a[1]}",
        "or": lambda: f"{a[0]} || {a[1]}",
        "unord": lambda: f"({a[0]} != {a[0]} || {a[1]} != {a[1]})",
    }
    return table[op]()


BOOL_OPS = {"le", "lt", "eq", "le0", "not", "and", "or", "unord"}


def lane(name, start=None, stop=None, inputs=(), outputs=(), flags=(), guard=None):
    """C++ for lane u of kernel `name`, statements from the first whose lhs is `start` (or the
    beginning) up to the one before `stop`; `inputs` the variables the function takes, `outputs`
    those it returns (arrays), `flags` booleans it returns. `guard` = (first, test, passed, failed,
    final): the statements from `first` to those defining `final` are the guard of decision 16, run
    only where `test` fails (as the library prints it: a branch, the guard out of line): `final` is
    `passed` where the test holds, `failed` (computed by the guard) where it does not."""
    stmts, twin = parse(name)
    body, defined, on = [], set(inputs), start is None
    in_guard, skip = False, set()
    if guard:
        g_first, g_test, g_pass, g_fail, g_final = guard
    for kind, st in stmts:
        if kind == "call":
            if on and stop is None:
                raise SystemExit(f"{name}: a call inside the range")
            continue
        lhs, op, args = st
        if not on and lhs == start:
            on = True
        if stop is not None and lhs == stop:
            break
        if not on:
            continue
        if kind == "shared":
            args = [twin.get(a, a) if a in twin else a for a in args]
        if guard and lhs == g_first:
            in_guard = True
            body.append(f"    T {', '.join(g_final)};")
            body.append(f"    if ({g_test}) [[likely]] {{")
            body += [f"        {f} = {p};" for f, p in zip(g_final, g_pass)]
            body.append("    } else {")
        if in_guard and lhs in g_final:
            defined.add(lhs)
            if lhs == g_final[-1]:
                body += [f"        {f} = {q};" for f, q in zip(g_final, g_fail)]
                body.append("    }")
                in_guard = False
            continue
        if in_guard and lhs not in g_fail and any(lhs == x for x in skip):
            continue
        for a in args:
            if a == "0" or a.startswith("const ") or a in defined:
                continue
            raise SystemExit(f"{name}: {lhs} reads {a}, not defined in the lane")
        ty = "bool" if op in BOOL_OPS else "T"
        ind = "        " if in_guard else "    "
        if in_guard and re.match(r"^f?gs\d+u$", lhs) and lhs not in g_fail:
            # the selects of the guard after its failed values (gs9u .. gs12u): the test decides
            if int(re.sub(r"\D", "", lhs)) > int(re.sub(r"\D", "", g_fail[-1])):
                defined.add(lhs)
                continue
        body.append(f"{ind}const {ty} {lhs} = {cexpr(op, args)};")
        defined.add(lhs)
    for o in list(outputs) + list(flags):
        if o not in defined:
            raise SystemExit(f"{name}: output {o} not computed")
    return body


def emit_fn(fname, params, body, ret):
    s = [f"template <class T>", f"KAIRN_E4_INLINE void {fname}({params}) noexcept {{"]
    s += body + ret + ["}", ""]
    return "\n".join(s)


def main():
    out = []
    out.append("""// GENERATED by experiments/expansion4/py/lane.py from gen/kernels/upward_add_4.kernel and
// upward_mul_4.kernel (lane u, the interval's proved networks): do not edit, rerun the script.
// EXPERIMENT (experiments/expansion4/README.md, Part B): the networks of the one-lane round-up number.
// Every operation rounds upward: the caller sets the mode (kairn::upward::Scope) and compiles with
// -frounding-math. The first input is pinned as in the library's kernels (KAIRN_DETAIL_UPWARD_PIN).
#pragma once
#include <cmath>
#include <limits>

#include <kairn/upward.hpp>

#if defined(__GNUC__)
#define KAIRN_E4_INLINE inline __attribute__((always_inline))
#else
#define KAIRN_E4_INLINE inline
#endif

namespace e4ru {
""")
    # the sum: the whole kernel, lane u
    ins = [f"xu{i}" for i in range(4)] + [f"yu{i}" for i in range(4)]
    body = lane("upward_add_4", inputs=ins, outputs=[f"zu{i}" for i in range(4)],
                guard=("gp1u", "gt5u", ["rn16u", "rn34u", "rn40u", "rn42u"],
                       [f"gs{i}u" for i in range(5, 9)], [f"gs{i}u" for i in range(13, 17)]))
    pre = ["    T xu0 = x[0];", "    KAIRN_DETAIL_UPWARD_PIN(xu0);"]
    pre += [f"    const T xu{i} = x[{i}];" for i in range(1, 4)]
    pre += [f"    const T yu{i} = y[{i}];" for i in range(4)]
    ret = [f"    z[{i}] = zu{i};" for i in range(4)]
    out.append("// The sum, lane u of upward_add_4: the heads by two_sum and the cascade, the later limbs by\n"
               "// two_sum_nonpos, the levels, the renormalization, the test of the invariant and its guard,\n"
               "// the specials of the interval's upper bound.")
    out.append(emit_fn("add4_lane", "const T* x, const T* y, T* z", pre + body, ret))
    # the product's network: lane u of one candidate, from P and Q
    ins = [f"pq{i}u" for i in range(1, 5)] + [f"qq{i}u" for i in range(1, 5)]
    body = lane("upward_mul_4", start="fpp1u", stop="zz", inputs=ins,
                outputs=["fgs13u", "fcl4u", "fcl5u", "fcl6u"], flags=["fbig"],
                guard=("fgp1u", "fgt5u", ["fpr17u", "fpr32u", "fpr38u", "fpr40u"],
                       [f"fgs{i}u" for i in range(5, 9)], [f"fgs{i}u" for i in range(13, 17)]))
    pre = ["    T pq1u = p[0];", "    KAIRN_DETAIL_UPWARD_PIN(pq1u);"]
    pre += [f"    const T pq{i + 1}u = p[{i}];" for i in range(1, 4)]
    pre += [f"    const T qq{i + 1}u = q[{i}];" for i in range(4)]
    ret = ["    z[0] = fgs13u;", "    z[1] = fcl4u;", "    z[2] = fcl5u;", "    z[3] = fcl6u;", "    big = fbig;"]
    out.append("// The product's network mul_k, lane u of one candidate of upward_mul_4 on the operands P and Q\n"
               "// the caller chooses by the signs (the case table): the leading product and its error, the\n"
               "// levels, the chain, the renormalization, the test and the guard, the clamp; big where the\n"
               "// leading product is not below Omega in magnitude (the slow path's case).")
    out.append(emit_fn("mulk4", "const T* p, const T* q, T* z, bool& big", pre + body, ret))
    out.append("}  // namespace e4ru\n")
    sys.stdout.write("\n".join(out))


if __name__ == "__main__":
    main()
