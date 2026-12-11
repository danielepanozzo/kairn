#!/bin/sh
# The runs of check_tiny behind README.md, from the repository root:
#   sh experiments/upward-generic/cpp/run_tiny.sh BIN THREADS PART [PROGRAM]
# BIN: the directory of check_tiny (build.sh); PROGRAM: check_tiny (the default) or
# check_tiny_printed (the printed template, step G4); PART:
#   exhaustive  every canonical state (pairs for x op y), the smallest formats at K = 3, 4, 5;
#   random      20 million random cases per kernel at K = 3..8 on five formats from p = 2 to 11
#               (reaching overflow, underflow and deep cancellation);
#   precision   the products (mul, sqr, mul_num, mul_special) at K = 3..8 and p = 1..6, two maximal
#               exponents each, 10 million random cases per kernel: the smallest precision without a
#               failure per K.
# Every run prints its counts and, for a failure, the smallest case found; the last line of each run
# says "done". Formats are given by the precision p and Flocq's maximal exponent emax (the name
# printed is fp:p:emin:qmax, emin = 3 - emax - p, qmax = emax - p).
BIN=$1
T=$2
PART=$3
[ -n "$BIN" ] && [ -n "$T" ] && [ -n "$PART" ] || { echo "usage: run_tiny.sh BIN THREADS exhaustive|random|precision [PROGRAM]" >&2; exit 2; }
PROG=${4:-check_tiny}
C="$BIN/$PROG"
run() {
    echo "== $PROG $*"
    "$C" "$@" --threads "$T"
    echo "== exit status $?"
}
case $PART in
exhaustive)
    for f in "1 2" "1 3" "1 4" "1 5" "2 3" "2 4"; do
        # shellcheck disable=SC2086
        run exhaustive 3 $f
    done
    run exhaustive 3 3 4 --zeros plus
    for f in "1 2" "1 3" "1 4" "1 5" "2 3"; do
        # shellcheck disable=SC2086
        run exhaustive 4 $f
    done
    run exhaustive 4 2 4 --zeros plus
    for f in "1 2" "1 3"; do
        # shellcheck disable=SC2086
        run exhaustive 5 $f
    done
    run exhaustive 5 1 4 --zeros plus
    run exhaustive 5 2 3 --zeros plus
    ;;
random)
    for k in 3 4 5 6 7 8; do
        for f in "2 6" "3 10" "5 16" "8 20" "11 21"; do
            # shellcheck disable=SC2086
            run random $k $f 20000000 --seed $((k * 100 + 1))
        done
    done
    ;;
precision)
    for k in 3 4 5 6 7 8; do
        for p in 1 2 3 4 5 6; do
            for e in $((p + 2)) $(((54 - p) / 2 < 20 ? (54 - p) / 2 : 20)); do
                run random $k $p $e 10000000 --kernels mul,sqr,mul_num,mul_special --seed $((k * 1000 + p * 10 + e))
            done
        done
    done
    ;;
*)
    echo "unknown part $PART" >&2
    exit 2
    ;;
esac
echo "run_tiny $PART done"
