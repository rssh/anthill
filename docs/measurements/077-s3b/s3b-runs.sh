#!/usr/bin/env bash
# 077 S3b (WI-20261127-V69PS) — the census of what a typed column's citation passes, and of what
# runs at a typed head. The record is docs/design/077-s3b-check-member.md, "The census".
#
#   git apply docs/measurements/077-s3b/s3b-probe.patch          # the probe, on the tree
#   docs/measurements/077-s3b/s3b-runs.sh OUT census             # the workspace and the families, logging
#   docs/measurements/077-s3b/s3b-runs.sh OUT deep-fail [ARGS…]  # the deep check refusing, over test.sh ARGS
#   python3 -I docs/measurements/077-s3b/s3b-census.py OUT/hits.log
#   git apply -R docs/measurements/077-s3b/s3b-probe.patch       # back out
#
# The probe (`anthill-core/src/s3b_census.rs` and its hooks) changes no verdict unless
# `ANTHILL_077_DEEP_CHECK=fail`. With `ANTHILL_077_S3B=log` it writes to `ANTHILL_077_S3B_LOG`:
# each distinct citation of a typed column at load, trusted or plain and why (`CITE`); each typed
# column given no fill (`CITE … nofill:…`); and, per thread, what ran (`COUNT`): the guard and a
# written `domain` goal on an unbound, a ground and a partly bound value, a typed column's own fill
# and a fill inside a walk the same three ways, the typed columns a trusted slot dropped, and,
# with `ANTHILL_077_DEEP_CHECK=count`, what the deep check (077 S1 (e)) says at the guard on a
# ground value at a ground bound (`deep-holds`, `deep-refuses`, each refusal also a `CITE run`).
set -u
OUT=${1:?usage: s3b-runs.sh OUT census | deep-fail [ARGS…]}; shift
MODE=${1:?usage: s3b-runs.sh OUT census | deep-fail [ARGS…]}; shift
mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
cd "$(dirname "$0")/../../../rustland"
case "$MODE" in
  census)
    rm -f "$OUT/hits.log"
    ANTHILL_077_S3B=log ANTHILL_077_S3B_LOG="$OUT/hits.log" ANTHILL_077_DEEP_CHECK=count \
      scripts/test.sh > "$OUT/census.out" 2>&1
    echo "census exit $? $(date -Is)" >> "$OUT/runs.status"
    cp target/test-run-latest.log "$OUT/census.log"
    ANTHILL_077_S3B=log ANTHILL_077_S3B_LOG="$OUT/hits.log" ANTHILL_077_DEEP_CHECK=count \
      scripts/families.sh > "$OUT/families.out" 2>&1
    echo "families exit $? $(date -Is)" >> "$OUT/runs.status" ;;
  deep-fail)
    ANTHILL_077_S3B=log ANTHILL_077_S3B_LOG="$OUT/deep-fail-hits.log" ANTHILL_077_DEEP_CHECK=fail \
      scripts/test.sh "$@" > "$OUT/deep-fail.out" 2>&1
    echo "deep-fail exit $? $(date -Is)" >> "$OUT/runs.status"
    cp target/test-run-latest.log "$OUT/deep-fail.log" ;;
  *) echo "unknown mode $MODE" >&2; exit 2 ;;
esac
