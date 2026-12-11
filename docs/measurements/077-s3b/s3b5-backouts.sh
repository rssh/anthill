#!/usr/bin/env bash
# 077 S3b step 5 (WI-20261127-V69PS) — the suites under each back-out switch of `s3b5-backouts.py`,
# optimized, one run per switch; `none` is the run with the switches compiled in and none set. The
# switches read `ANTHILL_S3B5_OUT`, so one build serves every run. The sources are restored before
# the first run and on exit, so a run cut off is undone by the next start.
#
#   docs/measurements/077-s3b/s3b5-backouts.sh OUT [SWITCH…]   # default: none, then every switch
#
# A switch runs `wi_tests` and `anthill-core`'s unit tests; S, the SMT emitter's, runs `anthill-cli`'s
# `cli_tests` and `anthill-smt-gen`'s tests too, and `none` runs all of them. G fills every
# check-only column, as YFD7F measured the full bound (anthill-core over 1200 s), and runs this
# step's own rows alone unless S3B5_FILTER says otherwise. S3B5_FILTER narrows each run to the rows
# its words name (libtest filters), and S3B5_OPT sets ANTHILL_TEST_OPT (default 2).
#
# OUT/SWITCH.log is the run's log (OUT/SWITCH-cli.log for the CLI's), OUT/SWITCH.result its `test
# result:` lines, OUT/SWITCH.failed the rows that failed; OUT/progress.txt says which switch is
# running.
set -u
OUT=${1:?usage: s3b5-backouts.sh OUT [SWITCH…]}; shift
mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../../.." && pwd)
SW="$HERE/s3b5-backouts.py"
OPT=${S3B5_OPT:-2}
FILTER=${S3B5_FILTER:-}
cd "$ROOT"
python3 -I "$SW" restore || exit 1
python3 -I "$SW" apply || exit 1
trap 'cd "$ROOT" && python3 -I "$SW" restore' EXIT
cd rustland
run() { # run TAG LOGNAME ARGS… — one test.sh run, its log and verdicts
  local sw=$1 name=$2; shift 2
  # shellcheck disable=SC2086 # the filter's words are separate filters
  ANTHILL_S3B5_OUT=$sw ANTHILL_TEST_OPT=$OPT scripts/test.sh "$@" ${FILTER:+-- $FILTER} > "$OUT/$name.out" 2>&1
  sed 's/\x1b\[[0-9;]*m//g; s/(B//g' target/test-run-latest.log > "$OUT/$name.log"
  grep -E "^\[ *[0-9]+s\] test result:" "$OUT/$name.log" >> "$OUT/$sw.result"
  grep -E "^\[ *[0-9]+s\] ---- .* stdout ----" "$OUT/$name.log" \
    | sed 's/.*---- \(.*\) stdout ----/\1/' >> "$OUT/$sw.failed"
  grep -E "^\[ *[0-9]+s\] error(\[E[0-9]+\])?:" "$OUT/$name.log" | head -5 >> "$OUT/$sw.compile"
}
for sw in ${@:-none C N G E X L S}; do
  echo "$sw running $(date +%T)" >> "$OUT/progress.txt"
  : > "$OUT/$sw.result"; : > "$OUT/$sw.failed"; : > "$OUT/$sw.compile"
  if [ "$sw" = G ] && [ -z "${S3B5_FILTER:-}" ]; then FILTER=wi_v69ps_s3b5; else FILTER=${S3B5_FILTER:-}; fi
  run "$sw" "$sw" -p anthill-core --lib --test wi_tests
  if [ "$sw" = S ] || [ "$sw" = none ]; then
    run "$sw" "$sw-cli" -p anthill-cli --test cli_tests
    run "$sw" "$sw-smt" -p anthill-smt-gen
  fi
  sort -u -o "$OUT/$sw.failed" "$OUT/$sw.failed"
  echo "$sw done $(date +%T): $(tr '\n' ' ' < "$OUT/$sw.result") $(wc -l < "$OUT/$sw.failed") failed" >> "$OUT/progress.txt"
done
echo "ALL DONE" >> "$OUT/progress.txt"
