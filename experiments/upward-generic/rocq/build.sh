#!/bin/sh
# Build the probe's Rocq files against the repository's proofs/ (Rocq 9.0.1, Flocq 4.2.2).
# Layout: this directory copied as <proofs>/ug, next to <proofs>/theories and <proofs>/gen, whose
# files the probe imports must be built first (make -f Makefile.rocq theories/IeeeUpward4SumLane.vo
# theories/IeeeUpward4MulLane.vo theories/IeeeUpwardKFacts.vo theories/IeeeUpward4Mul.vo
# theories/IeeeUpward4Sqr.vo theories/IeeeUpward4MulNum.vo theories/IeeeUpwardArith.vo
# gen/Upward4Statements.vo gen/Upward2Model.vo, from <proofs>). Run from <proofs>/ug:
#   sh build.sh            every file of _CoqProject in order, each timed (the proofs and the audit)
#   sh build.sh FILE.v     one file (the comparisons GenCheck*.v, after GenCheckBase.v, run so:
#                          minutes each)
set -e
FLAGS="-Q ../theories Kairn -Q ../gen Kairn.Gen -R ../third_party/mr22 Double -Q . UG"
if [ -n "$1" ]; then
  /usr/bin/time -f "   %e s %M KB" rocq compile $FLAGS "$1"
  exit 0
fi
for f in $(grep -E '\.v$' _CoqProject); do
  echo "== $f ($(wc -l < "$f") lines)"
  /usr/bin/time -f "   %e s %M KB" rocq compile $FLAGS "$f"
done
