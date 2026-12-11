#!/bin/sh
# The runs of check_b64 behind README.md, from the repository root:
#   sh experiments/upward-generic/cpp/run_b64.sh BIN THREADS N
# BIN: the directory of check_b64 and check_b64_numbers (build.sh); N random cases per kernel, K,
# type and form. check_b64: K = 2..8, binary64 (register and two-number forms) and binary32
# (two-number form; check_b64_printed, -DUG_PRINTED: the register form too), the shipped kernels of
# K = 4 and K = 2 compared in the register form;
# check_b64_numbers: K = 2 and 4 again, the shipped kernels compared in the two-number form.
BIN=$1
T=$2
N=$3
[ -n "$BIN" ] && [ -n "$T" ] && [ -n "$N" ] || { echo "usage: run_b64.sh BIN THREADS N" >&2; exit 2; }
status=0
echo "== check_b64 $N"
"$BIN/check_b64" "$N" --threads "$T" --seed 11 || status=1
echo "== check_b64_numbers $N --k 24 --type double"
"$BIN/check_b64_numbers" "$N" --threads "$T" --seed 12 --k 24 --type double || status=1
echo "run_b64 done: status $status"
exit $status
