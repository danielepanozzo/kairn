#!/bin/sh
# The template against the description's own evaluation (crosscheck_python.py) at K = 2..8 on a few
# tiny formats: N random cases per kernel (default 200), from the repository root:
#   sh experiments/upward-generic/cpp/run_pycheck.sh BIN [N]
# BIN: the directory of check_tiny (build.sh). Prints each run's two summary lines; exits 1 on a
# mismatch.
BIN=$1
N=${2:-200}
D=experiments/upward-generic/cpp
TMP=${TMPDIR:-/tmp}/ug_pycheck.$$
status=0
for k in 2 3 4 5 6 7 8; do
    for f in "1 4" "2 5" "3 8" "4 9" "5 16"; do
        # shellcheck disable=SC2086
        "$BIN/check_tiny" dump $k $f "$N" --seed $((k * 7 + 1)) > "$TMP" || { echo "dump failed: K=$k $f"; status=1; continue; }
        python3 $D/crosscheck_python.py < "$TMP" || status=1
    done
done
rm -f "$TMP"
echo "pycheck done: status $status"
exit $status
