#!/usr/bin/env bash
# 077 S3.5d (060.1 §9 item 5, §8.23; WI-20261127-DAPCN) — the S3.5d probe's runs. The record is
# docs/design/077-s3-domains-by-head-and-typed-facts.md, "S3.5d — measured".
#
#   git apply docs/measurements/060.1-section9/s35d-probe.patch                  # the probe, on the tree
#   docs/measurements/060.1-section9/s35d-runs.sh OUT refuse
#   python3 -I docs/measurements/060.1-section9/s35d-census.py OUT/refuse.log OUT/refuse.out
#   git apply -R docs/measurements/060.1-section9/s35d-probe.patch               # back out
#
# One workspace run (`scripts/test.sh`, anthill-core at opt-level 2) per mode named. The modes are
# `ANTHILL_DAPCN_S35D`'s (`anthill-core/src/dapcn_s35d.rs`):
#   log     each route that passes a typed column's parameter read nothing is written, at load,
#           with what left it so (`op-…`: an operation body's citation; `goal-…`: a rule body's
#           goal or a query's). Nothing else changes.
#   refuse  as log, and S3.5d's class is refused at load: `op-rigid` (an operation's citation at
#           its own type parameter or its sort's, with no `SortDomain` there) and `goal-caller` (a
#           rule-body goal at a variable of the calling clause it holds no read at).
# Each hit is a line, `tag \t who \t detail`, in OUT/MODE.log, written once per process; `who` is
# the test's thread name, or the spawned binary's command line.
set -u
OUT=${1:?usage: s35d-runs.sh OUT MODE…}; shift
[ $# -gt 0 ] || { echo "usage: s35d-runs.sh OUT MODE…" >&2; exit 2; }
mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
cd "$(dirname "$0")/../../../rustland"
for m in "$@"; do
  case "$m" in
    log|refuse) ;;
    *) echo "s35d-runs.sh: $m: expected log or refuse" >&2; exit 2 ;;
  esac
  rm -f "$OUT/$m.log"
  ANTHILL_DAPCN_S35D=$m ANTHILL_DAPCN_S35D_LOG="$OUT/$m.log" scripts/test.sh > "$OUT/$m.out" 2>&1
  echo "$m exit $? $(date -Is)" >> "$OUT/runs.status"
  cp target/test-run-latest.log "$OUT/$m.run.log"
done
