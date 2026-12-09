#!/usr/bin/env bash
# 077 S3.5e (WI-20261127-DAPCN) — `wi_tests` under each back-out switch of `s35e-backouts.py`,
# optimized, one run per switch; `none` is the run with no switch. The sources are restored before
# the first run and after each, so a run cut off (a restart, say) is undone by the next start.
#
#   docs/measurements/060.1-section9/s35e-backouts.sh OUT [SWITCH…]   # default: none, then every switch
#
# OUT/SWITCH.log is the run's log, OUT/SWITCH.result its `test result:` line, OUT/SWITCH.failed
# the rows that failed; OUT/progress.txt says which switch is running.
set -u
OUT=${1:?usage: s35e-backouts.sh OUT [SWITCH…]}; shift
mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
HERE=$(cd "$(dirname "$0")" && pwd)
SW="$HERE/s35e-backouts.py"
cd "$HERE/../../../rustland"
python3 -I "$SW" restore
python3 -I "$SW" check || exit 1
for sw in ${@:-none R0 R1 R2 R3 R4 R6 FB LP AS CD OT UN GC TD MG ML Q8 UB}; do
  echo "$sw running $(date +%T)" >> "$OUT/progress.txt"
  if [ "$sw" != none ]; then python3 -I "$SW" "$sw" || exit 1; fi
  ANTHILL_TEST_OPT=2 scripts/test.sh -p anthill-core --test wi_tests > "$OUT/$sw.out" 2>&1
  python3 -I "$SW" restore
  sed 's/\x1b\[[0-9;]*m//g; s/(B//g' target/test-run-latest.log > "$OUT/$sw.log"
  grep -E "^\[ *[0-9]+s\] test result:" "$OUT/$sw.log" > "$OUT/$sw.result"
  grep -E "^\[ *[0-9]+s\] ---- .* stdout ----" "$OUT/$sw.log" \
    | sed 's/.*---- \(.*\) stdout ----/\1/' | sort -u > "$OUT/$sw.failed"
  grep -E "^\[ *[0-9]+s\] error(\[E[0-9]+\])?:" "$OUT/$sw.log" | head -5 > "$OUT/$sw.compile"
  echo "$sw done $(date +%T): $(cat "$OUT/$sw.result") $(wc -l < "$OUT/$sw.failed") failed" >> "$OUT/progress.txt"
done
python3 -I "$SW" check
echo "ALL DONE" >> "$OUT/progress.txt"
