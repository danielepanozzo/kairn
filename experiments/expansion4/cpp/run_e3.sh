#!/bin/sh
# Steps E3 and E4 (README sections 10 and 11): make again the 21 certificate files of the sum add_4_4,
# proofs/theories/certs/Add44Cert_NAME.v. Untrusted: whatever this writes is checked by Rocq when the
# files compile (proofs/theories/DlCheck.v, proved sound); the build of proofs/ needs none of it.
#   run_e3.sh <work dir> [jobs]          write the certificate files into proofs/theories/certs/
#   run_e3.sh --check <work dir> [jobs]  write them into <work dir>/certs/ and compare them with the
#                                        committed ones: exit 1 if one differs (the solver and the
#                                        packer are deterministic, so the files are reproducible)
# Writes <work dir>/NAME.txt (problems), NAME.cert (the solver's certificates), NAME.pack (their
# compact form, cpp/e3pack.cpp) and summary.txt. Needs a C++17 compiler and Python 3; the solver
# takes a few minutes per goal and a few GB of memory for the largest.
set -e
check=0
if [ "$1" = "--check" ]; then check=1; shift; fi
D=$1; J=${2:-8}
[ -n "$D" ] || { echo "usage: run_e3.sh [--check] <work dir> [jobs]" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
certs="$here/../../../proofs/theories/certs"
out="$certs"
if [ "$check" = 1 ]; then out="$D/certs"; fi
mkdir -p "$D" "$out"
c++ -std=c++17 -O2 -o "$D/e3sat" "$here/e3sat.cpp"
c++ -std=c++17 -O2 -o "$D/e3pack" "$here/e3pack.cpp"
python3 "$here/../py/e3gen.py" "$D"
goals="crit5 crit10 crit12 crit13 crit15 crit19 crit22 crit24 crit25 crit26 crit28 crit29 crit30 crit31
o3_0 o3_1 o3_2 o2r_6_2 o2r_16_1 o2r_21_0 o2r_27_0"
printf '%s\n' $goals | xargs -P "$J" -I{} sh -c \
  "r=\$('$D/e3sat' '$D/{}.txt' '$D/{}.cert' 20000000 | head -1); echo \"{}: \$r\"" > "$D/summary.txt"
cat "$D/summary.txt"
for g in $goals; do "$D/e3pack" "$D/$g.txt" "$D/$g.cert" > "$D/$g.pack"; done
python3 "$here/../py/e3mkcert.py" "$D" "$out"
if [ "$check" = 1 ]; then
  if diff -r "$certs" "$out" > "$D/certs.diff"; then
    echo "the certificate files are reproduced exactly"
  else
    echo "the certificate files differ from the committed ones: $D/certs.diff"; exit 1
  fi
fi
