#!/usr/bin/env bash
# 077 S3b step 5 (WI-20261127-V69PS) — the workspace under the step's prototype
# (`s3b5-probe.patch`, applied to the tree first), once per mode of `ANTHILL_S3B5`:
#
#   off  an inferred concrete column gets nothing, as at the last commit;
#   W    it gets the `check` in front of the body, which waits on an unbound argument;
#   N    it gets the `check` in front, dropped where the argument is unbound.
#
# Every run writes the census, one line per inferred concrete column the rule sweep meets
# (`ANTHILL_S3B5_LOG`): its kind, the clause's relation, the column's slot, its type and the
# thread (the test) that loaded it.
#
#   docs/measurements/077-s3b/s3b5-runs.sh OUT [MODE…] [-- test.sh args…]   # default: off W N
#
# OUT/MODE.log is the run's log, OUT/MODE.result its `test result:` lines, OUT/MODE.failed the
# rows that failed, OUT/MODE.census the census; OUT/progress.txt says which mode is running.
set -u
OUT=${1:?usage: s3b5-runs.sh OUT [MODE…] [-- test.sh args…]}; shift
MODES=()
while [ $# -gt 0 ] && [ "$1" != -- ]; do MODES+=("$1"); shift; done
[ "${1:-}" = -- ] && shift
[ ${#MODES[@]} -eq 0 ] && MODES=(off W N)
mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE/../../../rustland"
for mode in "${MODES[@]}"; do
  echo "$mode running $(date +%T)" >> "$OUT/progress.txt"
  rm -f "$OUT/$mode.census"
  ANTHILL_S3B5=$mode ANTHILL_S3B5_LOG="$OUT/$mode.census" scripts/test.sh "$@" > "$OUT/$mode.out" 2>&1
  sed 's/\x1b\[[0-9;]*m//g; s/(B//g' target/test-run-latest.log > "$OUT/$mode.log"
  grep -E "^\[ *[0-9]+s\] test result:" "$OUT/$mode.log" > "$OUT/$mode.result"
  grep -E "^\[ *[0-9]+s\] ---- .* stdout ----" "$OUT/$mode.log" \
    | sed 's/.*---- \(.*\) stdout ----/\1/' | sort -u > "$OUT/$mode.failed"
  echo "$mode done $(date +%T): $(sed 's/.*test result: //' "$OUT/$mode.result" \
    | awk '{p+=$2; f+=$4; i+=$6} END {print p" passed / "f" failed / "i" ignored"}')" >> "$OUT/progress.txt"
done
echo "ALL DONE" >> "$OUT/progress.txt"
