#!/usr/bin/env bash
# 077 S3b step 6 (WI-20261127-V69PS) — the workspace under the step's prototype
# (`s3b6-probe.patch`: the census of `s3b6-census-probe.patch` and prototype A, applied to the
# tree first), once per mode of `ANTHILL_S3B6`:
#
#   off  as at the last commit;
#   A    every sort with no constructors that is no interface type and no spec gets the
#        outer-type test, at the bare sort, as its `check` and its `fill` (a sort with type
#        parameters too), and an arrow `Function`'s.
#
# Extra environment for a mode is written after it with `+`: `off+ANTHILL_S3B6_READ=1`, step 6a's
# prototype, where the type test reads a function value's type (an operation's reference by its
# signature, a closure by its parameter's and body's types) and a host handle's sort.
# Every run also writes the census (`s3b6-census.py` reads it), OUT/MODE.census.
#
#   docs/measurements/077-s3b/s3b6-runs.sh OUT [MODE…] [-- test.sh args…]   # default: off A
#
# OUT/MODE.log is the run's log, OUT/MODE.result its totals, OUT/MODE.failed the rows that
# failed; OUT/progress.txt says which mode is running.
set -u
OUT=${1:?usage: s3b6-runs.sh OUT [MODE…] [-- test.sh args…]}; shift
MODES=()
while [ $# -gt 0 ] && [ "$1" != -- ]; do MODES+=("$1"); shift; done
[ "${1:-}" = -- ] && shift
[ ${#MODES[@]} -eq 0 ] && MODES=(off A)
mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE/../../../rustland"
for spec in "${MODES[@]}"; do
  mode=${spec%%+*}
  extra=()
  rest=${spec#"$mode"}
  while [ -n "$rest" ]; do
    rest=${rest#+}
    kv=${rest%%+*}
    extra+=("$kv")
    rest=${rest#"$kv"}
  done
  name=$(echo "$spec" | tr '+=' '__')
  echo "$name running $(date +%T)" >> "$OUT/progress.txt"
  rm -f "$OUT/$name.census"
  env "${extra[@]}" ANTHILL_S3B6="$mode" ANTHILL_S3B6_LOG="$OUT/$name.census" \
    scripts/test.sh "$@" > "$OUT/$name.out" 2>&1
  sed 's/\x1b\[[0-9;]*m//g; s/(B//g' target/test-run-latest.log > "$OUT/$name.log"
  grep -E "^\[ *[0-9]+s\] test result:" "$OUT/$name.log" | sed 's/.*test result: //' \
    | awk '{p+=$2; f+=$4; i+=$6} END {print p" passed / "f" failed / "i" ignored"}' > "$OUT/$name.result"
  grep -E "^\[ *[0-9]+s\] ---- .* stdout ----" "$OUT/$name.log" \
    | sed 's/.*---- \(.*\) stdout ----/\1/' | sort -u > "$OUT/$name.failed"
  echo "$name done $(date +%T): $(cat "$OUT/$name.result")" >> "$OUT/progress.txt"
done
echo "ALL DONE" >> "$OUT/progress.txt"
