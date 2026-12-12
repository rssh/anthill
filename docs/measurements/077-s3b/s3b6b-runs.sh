#!/usr/bin/env bash
# 077 S3b step 6b (WI-20261127-V69PS) — the workspace under the step's prototype
# (`s3b6b-probe.patch`, applied to the tree first), once per mode:
#
#   off  `ANTHILL_S3B6B` unset: B off, the requires channel's fixes on;
#   xa   the fixes, the arrow's backed out (`ANTHILL_S3B6B_BACKOUT=a`: an arrow is not read as
#        the `Function` it is);
#   xr   the fixes, the effect row's backed out (`ANTHILL_S3B6B_BACKOUT=r`: a row has no
#        `TypeValue` of its own, so `{}` is answered by `Nothing`'s);
#   xar  both backed out;
#   xp   the fixes, the refusal's part finder backed out (`ANTHILL_S3B6B_BACKOUT=p`: it names a
#        former only, and not a part with no instance that is no former);
#   xc   the fixes, the caller-evidence refusal's arrow arm backed out (`ANTHILL_S3B6B_BACKOUT=c`:
#        an arrow holding a caller's type parameter is not read through);
#   B    `ANTHILL_S3B6B=1`: a function type and a marker applied (a sort with no constructors and
#        a type parameter that takes the outer-type test), each written whole with no variable,
#        are their own domain: the check is the type test at the whole type, and the evidence a
#        citation passes is the type itself.
#
# Every run also writes the census (`ANTHILL_S3B6B_LOG`, one line per site where such a type is
# given a domain: `kind \t site \t type \t test`), OUT/MODE.census.
#
#   docs/measurements/077-s3b/s3b6b-runs.sh OUT [MODE…] [-- test.sh args…]   # default: B off
#
# OUT/MODE.log is the run's log, OUT/MODE.result its totals, OUT/MODE.failed the rows that
# failed; OUT/progress.txt says which mode is running.
set -u
OUT=${1:?usage: s3b6b-runs.sh OUT [MODE…] [-- test.sh args…]}; shift
MODES=()
while [ $# -gt 0 ] && [ "$1" != -- ]; do MODES+=("$1"); shift; done
[ "${1:-}" = -- ] && shift
[ ${#MODES[@]} -eq 0 ] && MODES=(B off)
mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE/../../../rustland"
for mode in "${MODES[@]}"; do
  case "$mode" in
    off) switch=() ;;
    B) switch=(ANTHILL_S3B6B=1) ;;
    xa) switch=(ANTHILL_S3B6B_BACKOUT=a) ;;
    xr) switch=(ANTHILL_S3B6B_BACKOUT=r) ;;
    xar) switch=(ANTHILL_S3B6B_BACKOUT=ar) ;;
    xp) switch=(ANTHILL_S3B6B_BACKOUT=p) ;;
    xc) switch=(ANTHILL_S3B6B_BACKOUT=c) ;;
    *) echo "mode $mode: off, B, xa, xr, xar, xp or xc" >&2; exit 2 ;;
  esac
  echo "$mode running $(date +%T)" >> "$OUT/progress.txt"
  rm -f "$OUT/$mode.census"
  env ${switch[@]+"${switch[@]}"} ANTHILL_S3B6B_LOG="$OUT/$mode.census" \
    scripts/test.sh "$@" > "$OUT/$mode.out" 2>&1
  sed 's/\x1b\[[0-9;]*m//g; s/(B//g' target/test-run-latest.log > "$OUT/$mode.log"
  grep -E "^\[ *[0-9]+s\] test result:" "$OUT/$mode.log" | sed 's/.*test result: //' \
    | awk '{p+=$2; f+=$4; i+=$6} END {print p" passed / "f" failed / "i" ignored"}' > "$OUT/$mode.result"
  grep -E "^\[ *[0-9]+s\] ---- .* stdout ----" "$OUT/$mode.log" \
    | sed 's/.*---- \(.*\) stdout ----/\1/' | sort -u > "$OUT/$mode.failed"
  echo "$mode done $(date +%T): $(cat "$OUT/$mode.result")" >> "$OUT/progress.txt"
done
echo "ALL DONE" >> "$OUT/progress.txt"
