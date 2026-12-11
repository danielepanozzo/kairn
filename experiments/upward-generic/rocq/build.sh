#!/bin/sh
# The comparisons of the generic model with the shipped ones (Rocq 9.0.1, Flocq 4.2.2). The proofs
# of the generic kernels moved into the library (proofs/theories/IeeeUpwardK*.v, UpwardKMulSums.v;
# the model is proofs/gen/UpwardKModel.v); what stays here measures, it proves nothing.
# Layout: this directory copied as <proofs>/ug, next to <proofs>/theories and <proofs>/gen, whose
# files the comparisons import must be built first (make -f Makefile.rocq gen/UpwardKModel.vo
# gen/Upward4Model.vo gen/Upward2Model.vo, from <proofs>). Run from <proofs>/ug:
#   sh build.sh            every file of _CoqProject in order, each timed (GenCheckBase.v)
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
