#!/usr/bin/env bash
# 077 S3.5d, item 5 (WI-20261127-DAPCN) — `wi_tests` under each back-out switch of
# `s35d-base-backouts.py`, optimized, one run per switch. The sources are restored before the
# first run and after each, so a run cut off (a restart, say) is undone by the next start.
#
#   docs/measurements/060.1-section9/s35d-base-backouts.sh OUT [SWITCH…]     # default: N C L K P
#
# OUT/SWITCH.log is the run's log, OUT/SWITCH.result its `test result:` line, OUT/SWITCH.failed
# the rows that failed; OUT/progress.txt says which switch is running.
set -u
OUT=${1:?usage: s35d-base-backouts.sh OUT [SWITCH…]}; shift
mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
HERE=$(cd "$(dirname "$0")" && pwd)
SW="$HERE/s35d-base-backouts.py"
cd "$HERE/../../../rustland"
python3 -I "$SW" restore
python3 -I "$SW" check || exit 1
for sw in ${@:-N C L K P}; do
  echo "$sw running" >> "$OUT/progress.txt"
  python3 -I "$SW" "$sw" || exit 1
  ANTHILL_TEST_OPT=2 scripts/test.sh -p anthill-core --test wi_tests > "$OUT/$sw.out" 2>&1
  python3 -I "$SW" restore
  sed 's/\x1b\[[0-9;]*m//g; s/(B//g' target/test-run-latest.log > "$OUT/$sw.log"
  grep -E "^\[ *[0-9]+s\] test result:" "$OUT/$sw.log" > "$OUT/$sw.result"
  grep -E "^\[ *[0-9]+s\] ---- .* stdout ----" "$OUT/$sw.log" \
    | sed 's/.*---- \(.*\) stdout ----/\1/' | sort -u > "$OUT/$sw.failed"
  echo "$sw done: $(cat "$OUT/$sw.result")" >> "$OUT/progress.txt"
done
python3 -I "$SW" check
echo "ALL DONE" >> "$OUT/progress.txt"
