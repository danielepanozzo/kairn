#!/bin/sh
# Step E3 (README section 10): regenerate the 21 certificates of the sum add_4_4 and write their Rocq
# files. Untrusted: whatever this writes is checked by Rocq (rocq/E3Dl.v) when rocq/E3Chk_*.v compile.
#   run_e3.sh <work dir> [jobs]
# Writes <work dir>/NAME.txt (problems), NAME.cert (certificates), summary.txt, and rocq/certs/D_*.v and
# rocq/E3Chk_*.v. Then compile, in rocq/, the data files certs/D_*.v, then E3Chk_*.v, then E3Top.v
# (the logical name E4 as in rocq/_CoqProject; about 120 MB of data files).
set -e
D=$1; J=${2:-8}
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$D" "$here/../rocq/certs"
c++ -std=c++17 -O2 -o "$D/e3sat" "$here/e3sat.cpp"
python3 "$here/../py/e3gen.py" "$D"
goals="crit5 crit10 crit12 crit13 crit15 crit19 crit22 crit24 crit25 crit26 crit28 crit29 crit30 crit31
o3_0 o3_1 o3_2 o2r_6_2 o2r_16_1 o2r_21_0 o2r_27_0"
printf '%s\n' $goals | xargs -P "$J" -I{} sh -c \
  "r=\$('$D/e3sat' '$D/{}.txt' '$D/{}.cert' 20000000 | head -1); echo \"{}: \$r\"" > "$D/summary.txt"
cat "$D/summary.txt"
python3 "$here/../py/e3mkchk.py" "$D" "$here/../rocq" > "$D/modules.txt"
