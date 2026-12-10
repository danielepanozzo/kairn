#!/bin/sh
# Build the probe's Rocq files against the repository's proofs/.
#
# Layout expected: this directory copied as <proofs>/upk, next to <proofs>/theories and
# <proofs>/gen (the repository's proofs/ tree), and run from <proofs>/upk with Rocq 9.0.1 and
# Flocq 4.2.2 on the PATH (`opam exec --` in the container). Usage:
#   sh build.sh lib      the five library files the probe imports (nothing else of the library)
#   sh build.sh          the probe's files, each timed
#   sh build.sh audit    Print Assumptions of the probe's main theorems (UpkAudit.v)
set -e
FLAGS="-Q ../theories Kairn -Q ../gen Kairn.Gen -Q . Upk"
if [ "$1" = "lib" ]; then
  cd ..
  for f in gen/Model.v gen/Statements.v theories/Format.v theories/Upward2RealSum.v theories/Upward2RealDefs.v; do
    echo "== $f"
    /usr/bin/time -f "   %e s" rocq compile -Q theories Kairn -Q gen Kairn.Gen "$f"
  done
  exit 0
fi
if [ "$1" = "audit" ]; then
  rocq compile $FLAGS UpkAudit.v
  exit 0
fi
for f in $(grep -E '\.v$' _CoqProject); do
  [ "$f" = "UpkAudit.v" ] && continue
  echo "== $f ($(wc -l < "$f") lines)"
  /usr/bin/time -f "   %e s" rocq compile $FLAGS "$f"
done
