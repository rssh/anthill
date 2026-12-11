#!/usr/bin/env bash
# 077 S3b step 2 (WI-20261127-V69PS) — `wi_tests` and `anthill-core`'s unit tests under each back-out
# switch of `s3b2-backouts.py`, optimized, one run per switch; `none` is the run with the switches
# compiled in and none set. The switches read `ANTHILL_S3B2_OUT`, so one build serves every run. The
# sources are restored before the first run and on exit, so a run cut off is undone by the next start.
#
#   docs/measurements/077-s3b/s3b2-backouts.sh OUT [SWITCH…]   # default: none, then every switch
#
# S3B2_FILTER narrows each run to the rows its words name (libtest filters), and S3B2_OPT sets
# ANTHILL_TEST_OPT (default 2): `S3B2_OPT=0 S3B2_FILTER="wi_v69ps_s3b check_refutes" …` is the
# step's own rows, unoptimized, which builds in seconds where the optimized build takes minutes.
#
# OUT/SWITCH.log is the run's log, OUT/SWITCH.result its `test result:` lines, OUT/SWITCH.failed
# the rows that failed; OUT/progress.txt says which switch is running.
set -u
OUT=${1:?usage: s3b2-backouts.sh OUT [SWITCH…]}; shift
mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../../.." && pwd)
SW="$HERE/s3b2-backouts.py"
OPT=${S3B2_OPT:-2}
FILTER=${S3B2_FILTER:-}
cd "$ROOT"
python3 -I "$SW" restore || exit 1
python3 -I "$SW" apply || exit 1
trap 'cd "$ROOT" && python3 -I "$SW" restore' EXIT
cd rustland
for sw in ${@:-none T S ND UW SP BH BB NC NP WR PL CP QC QB QL WI FP BK QS R1}; do
  echo "$sw running $(date +%T)" >> "$OUT/progress.txt"
  # shellcheck disable=SC2086 # the filter's words are separate filters
  ANTHILL_S3B2_OUT=$sw ANTHILL_TEST_OPT=$OPT scripts/test.sh -p anthill-core --lib --test wi_tests \
    ${FILTER:+-- $FILTER} > "$OUT/$sw.out" 2>&1
  sed 's/\x1b\[[0-9;]*m//g; s/(B//g' target/test-run-latest.log > "$OUT/$sw.log"
  grep -E "^\[ *[0-9]+s\] test result:" "$OUT/$sw.log" > "$OUT/$sw.result"
  grep -E "^\[ *[0-9]+s\] ---- .* stdout ----" "$OUT/$sw.log" \
    | sed 's/.*---- \(.*\) stdout ----/\1/' | sort -u > "$OUT/$sw.failed"
  grep -E "^\[ *[0-9]+s\] error(\[E[0-9]+\])?:" "$OUT/$sw.log" | head -5 > "$OUT/$sw.compile"
  echo "$sw done $(date +%T): $(tr '\n' ' ' < "$OUT/$sw.result") $(wc -l < "$OUT/$sw.failed") failed" >> "$OUT/progress.txt"
done
echo "ALL DONE" >> "$OUT/progress.txt"
