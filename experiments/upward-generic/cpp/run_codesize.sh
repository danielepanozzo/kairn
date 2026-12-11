#!/bin/sh
# Compile time and code size of the template's kernels at K = 3..8 (codesize.cpp, the register form,
# each kernel in a function of its own; the shipped kernels of four limbs beside K = 4), and whether
# the compiler left a loop in a kernel (codesize.py). From the repository root:
#   sh experiments/upward-generic/cpp/run_codesize.sh OUT CXX [EXTRA...]
# OUT: a directory for the objects (removed by the caller).
OUT=$1
[ -n "$OUT" ] && [ -n "$2" ] || { echo "usage: run_codesize.sh OUT CXX [EXTRA...]" >&2; exit 2; }
shift
CXX=$1
shift
D=experiments/upward-generic/cpp
ARCH=
case $(uname -m) in
    x86_64|amd64) ARCH="-mavx2 -mfma" ;;
esac
mkdir -p "$OUT"
status=0
for k in 3 4 5 6 7 8; do
    SH=
    [ "$k" = 4 ] && SH=-DUG_SHIPPED
    # shellcheck disable=SC2086
    if ! /usr/bin/time -p "$CXX" "$@" -std=c++20 -O2 -frounding-math -ffp-contract=off $ARCH -Iinclude -I$D -DUG_K=$k $SH \
        -c $D/codesize.cpp -o "$OUT/cs$k.o" 2> "$OUT/time$k.txt"; then
        cat "$OUT/time$k.txt"
        status=1
        continue
    fi
    echo "K=$k: compile time $(grep '^real' "$OUT/time$k.txt" | awk '{print $2}') s (the seven kernels and their cold functions)"
    objdump -dr --no-show-raw-insn "$OUT/cs$k.o" > "$OUT/cs$k.s" || status=1
    python3 $D/codesize.py < "$OUT/cs$k.s" || status=1
done
echo "codesize done: status $status"
exit $status
