#!/usr/bin/env python3
"""The axiom audit of the Kairn proofs. Python 3, standard library only.

  audit.py scan FILE.v ...
      Text search. Fails if a proof file contains, outside comments and strings, one of the
      words that introduce an unproved statement: Admitted, admit, Axiom, Parameter (and
      their plural and synonymous forms: Axioms, Parameters, Conjecture, Conjectures,
      give_up). This check is early and readable; the next one is the one that counts.

  audit.py assumptions AUDIT.v OUTPUT ALLOWED
      AUDIT.v is a Rocq file with one `Print Assumptions NAME.` per theorem, and OUTPUT is
      what compiling it printed. Fails if any theorem depends on an assumption that is not
      listed in ALLOWED, if a theorem's report is missing, or if the output contains
      anything this script does not understand. A theorem closed with Admitted shows up
      here as an axiom named after itself. One exception, theorem by theorem: those that
      CERTIFICATE_THEOREMS (below) names for AUDIT.v may also depend on the primitives of
      CERTIFICATE_PRIMITIVES, and on nothing else, and must depend on one of them.

Exit status: 0 when the audit passes, 1 when it fails, 2 on a usage error.
"""
import os
import re
import sys

# The owner's decision of 2026-12-16: the sum and the difference of four limbs rest on certificates
# (proofs/theories/certs/) that Rocq's virtual machine decodes and checks in one computation, so that
# the decoder (proofs/theories/DlDecode.v) is in their proofs, and with it the built-in primitives it
# uses: 63-bit integers, strings and arrays, which Rocq's kernel and its virtual machine implement
# and Print Assumptions lists beside the axioms. These are the primitives observed, by name, and no
# others; they are allowed only to the theorems of CERTIFICATE_THEOREMS.
CERTIFICATE_PRIMITIVES = frozenset({
    "PrimInt63.int", "PrimInt63.add", "PrimInt63.sub", "PrimInt63.mul", "PrimInt63.eqb",
    "PrimInt63.ltb", "PrimInt63.land", "PrimInt63.lor", "PrimInt63.lxor", "PrimInt63.lsl",
    "PrimInt63.lsr",
    "PrimString.string", "PrimString.length", "PrimString.get",
    "PrimArray.array", "PrimArray.make", "PrimArray.get", "PrimArray.set",
})

# The theorems that rest on those certificates, by audit file (relative to proofs/) and by the name
# the file gives to Print Assumptions. A name listed here that its file does not audit, or whose
# theorem depends on none of those primitives, is an error, so that the list names exactly the
# theorems that need it and cannot outlive them. Every other theorem of every audit file has
# ALLOWED alone. (The bridges add_4_4_ieee_bridge and sub_4_4_ieee_bridge rest on no certificate.)
CERTIFICATE_THEOREMS = {
    "gen/Audit.v": frozenset({"add_4_4_correct", "sub_4_4_correct"}),
    "gen/IeeeAudit.v": frozenset({"add_4_4_ieee_correct", "sub_4_4_ieee_correct"}),
    "audit/HandAudit.v": frozenset({"IeeeAdd44.add_4_4_ieee_finite", "IeeeAdd44.sub_4_4_ieee_finite",
                                    "add_sub_4_4_binary64_binary32"}),
    # The negative control of this exception (audit/BadPrimitives.v, not part of the library): two
    # theorems listed, one not, which the Makefile expects accepted, rejected and rejected.
    "audit/BadPrimitives.v": frozenset({"listed_primitives_only", "listed_extra_axiom"}),
}
PROOFS = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

FORBIDDEN = re.compile(
    r"(?<![\w'])(Admitted|admit|Axiom|Axioms|Parameter|Parameters|Conjecture|Conjectures|give_up)(?![\w'])")


def strip_comments(text):
    """Replace Rocq comments (which nest) and string literals by spaces, keeping newlines,
    so that line numbers are preserved."""
    out, depth, i, n, in_string = [], 0, 0, len(text), False
    while i < n:
        c = text[i]
        if in_string:
            if c == '"':
                in_string = False
            out.append("\n" if c == "\n" else " ")
            i += 1
        elif text.startswith("(*", i):
            depth += 1
            out.append("  ")
            i += 2
        elif depth and text.startswith("*)", i):
            depth -= 1
            out.append("  ")
            i += 2
        elif c == '"':
            # A string, in code or inside a comment (Rocq lexes strings inside comments).
            in_string = True
            out.append(" ")
            i += 1
        elif depth:
            out.append("\n" if c == "\n" else " ")
            i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def scan(paths):
    hits = 0
    for path in paths:
        with open(path, encoding="utf-8") as f:
            code = strip_comments(f.read())
        for lineno, line in enumerate(code.split("\n"), 1):
            for m in FORBIDDEN.finditer(line):
                print(f"  FORBIDDEN    {path}:{lineno}: {m.group(1)}")
                hits += 1
    if hits == 0:
        print(f"  {len(paths)} files: no Admitted, admit, Axiom or Parameter")
    return 1 if hits else 0


def assumptions(source, output, allowed_path):
    with open(allowed_path, encoding="utf-8") as f:
        allowed = {l.strip() for l in f if l.strip() and not l.startswith("#")}
    with open(source, encoding="utf-8") as f:
        theorems = re.findall(r"Print\s+Assumptions\s+([\w.']+?)\s*\.(?:\s|$)", strip_comments(f.read()))
    # One block per Print Assumptions, in order. A block is either the line
    # "Closed under the global context" or the line "Axioms:" followed by entries
    # "name : type"; the type may continue on lines that start with white space.
    blocks, current, unknown = [], None, []
    with open(output, encoding="utf-8") as f:
        for raw in f:
            line = raw.rstrip("\n")
            if not line.strip():
                continue
            if line.strip() == "Closed under the global context":
                blocks.append([])
                current = None
            elif line.strip() == "Axioms:":
                current = []
                blocks.append(current)
            elif line[0].isspace():
                if current is None:
                    unknown.append(line)
            elif current is not None:
                current.append(re.split(r"[\s:]", line, maxsplit=1)[0])
            else:
                unknown.append(line)
    failed = False
    if unknown:
        failed = True
        print("  NOT UNDERSTOOD (the audit file must print nothing but assumptions):")
        for line in unknown[:10]:
            print(f"    {line}")
    if len(blocks) != len(theorems) or not theorems:
        failed = True
        print(f"  MISMATCH     {len(theorems)} theorems audited in {source}, {len(blocks)} reports in {output}")
    listed = CERTIFICATE_THEOREMS.get(os.path.relpath(os.path.abspath(source), PROOFS).replace(os.sep, "/"),
                                      frozenset())
    for name in sorted(listed - set(theorems)):
        failed = True
        print(f"  MISSING      {name}: listed in CERTIFICATE_THEOREMS for {source}, not audited there")
    for name, axioms in zip(theorems, blocks):
        primitives = CERTIFICATE_PRIMITIVES if name in listed else frozenset()
        bad = sorted(a for a in axioms if a not in allowed and a not in primitives)
        unneeded = name in listed and not any(a in primitives for a in axioms)
        if bad or unneeded:
            failed = True
        status = "REJECTED" if bad else "UNNEEDED" if unneeded else "ok      "
        detail = "closed under the global context" if not axioms else f"{len(axioms)} axioms"
        if unneeded:
            detail += " (listed in CERTIFICATE_THEOREMS, but depends on none of its primitives)"
        elif name in listed:
            detail += " (a theorem of the certificates: their primitives allowed)"
        print(f"  {status}     {name}: {detail}")
        for a in sorted(axioms):
            verdict = "allowed    " if a in allowed else "primitive  " if a in primitives else "NOT ALLOWED"
            print(f"      {verdict}  {a}")
    return 1 if failed else 0


def main(argv):
    if len(argv) >= 3 and argv[1] == "scan":
        return scan(argv[2:])
    if len(argv) == 5 and argv[1] == "assumptions":
        return assumptions(argv[2], argv[3], argv[4])
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
