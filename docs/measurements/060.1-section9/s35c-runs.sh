#!/usr/bin/env bash
# 077 S3.5c (060.1 §8.24 (i), 077 question 2 (a), WI-20261127-DAPCN) — the S3.5c probe's runs. The
# record is docs/design/077-s3-domains-by-head-and-typed-facts.md, "S3.5c — measured".
#
#   git apply docs/measurements/060.1-section9/s35c-probe.patch                  # the probe, on the tree
#   docs/measurements/060.1-section9/s35c-runs.sh OUT observe typed-doors typed-strict typed-drained
#   python3 -I docs/measurements/060.1-section9/s35c-census.py OUT/typed-doors.log  # from the repository root
#   comm -23 OUT/typed-doors.failed OUT/observe.failed                           # the rows a mode moved
#   git apply -R docs/measurements/060.1-section9/s35c-probe.patch               # back out
#
# One workspace run (`scripts/test.sh`, anthill-core at opt-level 2) per mode named. The modes are
# `ANTHILL_DAPCN_S35C`'s (`anthill-core/src/dapcn_s35c.rs` has them in full):
#   observe        a goal no typing reached, at `resolve_with_stats`, `resolve_goals_with_stats` or
#                  `resolve_goals_with_truncation` from outside the resolver, is typed as a written
#                  query on a copy; a drained query is too. Nothing else changes, but the copies
#                  intern what the store-flatness rows count (11 of them fail).
#   typed-doors    the door's goals are typed for real and the typed goals run; a refused query
#                  runs as before.
#   typed-strict   as typed-doors, but a refused query does not run: no answers, and the refusal
#                  in `ResolveStats::errors` and `faults`, the search marked incomplete.
#   typed-drained  a drained query is typed as written, keeping its drained reading where refused.
# In every mode the term `kb.simplify` is handed is typed as a host's call is, after the rewrite.
# Each call writes a line, `door caller who goals outcome type_us run_us`, to OUT/MODE.log.
set -u
OUT=${1:?usage: s35c-runs.sh OUT MODE…}; shift
[ $# -gt 0 ] || { echo "usage: s35c-runs.sh OUT MODE…" >&2; exit 2; }
mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
cd "$(dirname "$0")/../../../rustland"
for m in "$@"; do
  case "$m" in
    observe|typed-doors|typed-strict|typed-drained) ;;
    *) echo "s35c-runs.sh: $m: expected observe, typed-doors, typed-strict or typed-drained" >&2; exit 2 ;;
  esac
  rm -f "$OUT/$m.log"
  ANTHILL_DAPCN_S35C=$m ANTHILL_DAPCN_S35C_LOG="$OUT/$m.log" scripts/test.sh > "$OUT/$m.out" 2>&1
  echo "$m exit $? $(date -Is)" >> "$OUT/runs.status"
  cp target/test-run-latest.log "$OUT/$m.run.log"
  sed 's/\x1b\[[0-9;]*m//g; s/\x1b(B//g' "$OUT/$m.out" \
    | grep -E '^\[ *[0-9]+s\] test [^ ]+ \.\.\. FAILED' | awk '{print $4}' | sort -u > "$OUT/$m.failed"
done
