#!/usr/bin/env bash
# 077 S3.5 (060.1 §9 item 5, WI-20261127-DAPCN) — the census probe's runs. The record is
# docs/design/077-s3-domains-by-head-and-typed-facts.md, "S3.5 — measured" and the build
# sections after it.
#
#   git apply docs/measurements/060.1-section9/s35-probe.patch              # the probe, on the tree
#   docs/measurements/060.1-section9/s35-runs.sh OUT census                 # the workspace, logging
#   docs/measurements/060.1-section9/s35-runs.sh OUT backout S P Q          # wi_tests, one per switch
#   python3 -I docs/measurements/060.1-section9/s35-partition.py OUT/hits.log    # the classes
#   python3 -I docs/measurements/060.1-section9/s35-moved.py OLD.log NEW.log     # "nothing passed" moves
#   python3 -I docs/measurements/060.1-section9/s35-routes.py OUT/hits.log [stamped,none]  # the routes
#   git apply -R docs/measurements/060.1-section9/s35-probe.patch           # back out
#
# The probe (`anthill-core/src/dapcn_s35.rs` and its hooks) changes no verdict. With
# `ANTHILL_DAPCN_S35=log` it writes each distinct hit, `tag \t scope \t test \t detail`, to
# `ANTHILL_DAPCN_S35_LOG`: each read of a type off a value (R0–R5), what the citation passed at
# each clause opened (OPEN-…), and each route a goal's typed column was given (`route`).
#
# `S35_BACKOUT` holds the switches, one letter each: S3.5a's [G] a guarded column keeps its check
# and gets no parameter read, [B] the clause binds no variable from its dictionary at the opening,
# [T] a tuple's dictionary names no components; S3.5b's [S] the routing reads no column types,
# [P] an operation's citation passes nothing at a type with no domain, [Q] a query's typed
# variables' check writes its goals' types again.
set -u
OUT=${1:?usage: s35-runs.sh OUT census | backout KEYS…}; shift
MODE=${1:?usage: s35-runs.sh OUT census | backout KEYS…}; shift
mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
cd "$(dirname "$0")/../../../rustland"
case "$MODE" in
  census)
    rm -f "$OUT/hits.log"
    ANTHILL_DAPCN_S35=log ANTHILL_DAPCN_S35_LOG="$OUT/hits.log" scripts/test.sh > "$OUT/census.out" 2>&1
    echo "census exit $? $(date -Is)" >> "$OUT/runs.status"
    cp target/test-run-latest.log "$OUT/census.log" ;;
  backout)
    for k in none "$@"; do
      S35_BACKOUT=$k ANTHILL_TEST_OPT=2 scripts/test.sh -p anthill-core --test wi_tests > "$OUT/backout-$k.out" 2>&1
      echo "backout $k exit $? $(date -Is)" >> "$OUT/runs.status"
    done ;;
  *) echo "s35-runs.sh: $MODE: expected census or backout" >&2; exit 2 ;;
esac
