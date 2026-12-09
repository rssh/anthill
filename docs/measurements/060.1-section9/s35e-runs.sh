#!/usr/bin/env bash
# 077 S3.5e (060.1 §9 item 5, WI-20261127-DAPCN) — the census of the reads of a type off a value
# that are left after S3.5a–d. The record is docs/design/077-s3-domains-by-head-and-typed-facts.md,
# "S3.5e — measured".
#
#   git apply docs/measurements/060.1-section9/s35e-probe.patch              # the probe, on the tree
#   docs/measurements/060.1-section9/s35e-runs.sh OUT census                 # the workspace and the families, logging
#   docs/measurements/060.1-section9/s35e-runs.sh OUT delete 01234 0 1 …     # anthill-core, a run per set of reads deleted
#   python3 -I docs/measurements/060.1-section9/s35e-census.py OUT/hits.log  # the classes
#   git apply -R docs/measurements/060.1-section9/s35e-probe.patch           # back out
#
# The probe (`anthill-core/src/dapcn_s35e.rs` and its hooks) changes no verdict. With
# `ANTHILL_DAPCN_S35E=log` it writes each distinct hit, `tag \t scope \t test \t detail`, to
# `ANTHILL_DAPCN_S35E_LOG`: each read of a type off a value (R0–R5), and what the citation passed
# at each clause opened (OPEN-…). It is S3.5's probe (`s35-probe.patch`) without its back-out
# switches. `ANTHILL_DAPCN_S35E_DELETE` holds the reads a run deletes, one digit each (the module's
# `delete` says what each does): [0] a fill passed nothing faults, [1] the guard holds with no pin,
# [2] the conformance check binds no variable to a type off the value, [3] a condition nothing
# pinned faults, [4] a `@[simp]` typed variable off an unstamped value declines, [5] a fill passed
# nothing faults only where its bound, walked, is still open (the plan's rule), [6] a law in a proof
# is instantiated only from the typer's stamp on what its bounded variable matched, [7] a derived
# condition at a type nothing pinned holds for a bound value, binding nothing (where [3] faults).
# The S3.5e set is `123456`, or `124567` with question 8 (a); [0] is [5] without the walk. A
# `census` run honours `ANTHILL_DAPCN_S35E_DELETE` from the environment. `ANTHILL_S35E_SHOW_LAW`
# and `ANTHILL_S35E_LAW_INT64` trace one law in a proof, run by hand with `anthill load` over the
# design doc's `lawparam` program, kept beside this file as `s35e-lawparam.anthill` (the module's doc
# says what each does).
set -u
OUT=${1:?usage: s35e-runs.sh OUT census | delete KEYS…}; shift
MODE=${1:?usage: s35e-runs.sh OUT census | delete KEYS…}; shift
mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
cd "$(dirname "$0")/../../../rustland"
case "$MODE" in
  census)
    rm -f "$OUT/hits.log"
    ANTHILL_DAPCN_S35E=log ANTHILL_DAPCN_S35E_LOG="$OUT/hits.log" scripts/test.sh > "$OUT/census.out" 2>&1
    echo "census exit $? $(date -Is)" >> "$OUT/runs.status"
    cp target/test-run-latest.log "$OUT/census.log"
    ANTHILL_DAPCN_S35E=log ANTHILL_DAPCN_S35E_LOG="$OUT/hits.log" scripts/families.sh > "$OUT/families.out" 2>&1
    echo "families exit $? $(date -Is)" >> "$OUT/runs.status" ;;
  delete)
    for k in "$@"; do
      rm -f "$OUT/hits-delete-$k.log"
      ANTHILL_DAPCN_S35E=log ANTHILL_DAPCN_S35E_LOG="$OUT/hits-delete-$k.log" ANTHILL_DAPCN_S35E_DELETE=$k \
        ANTHILL_TEST_OPT=2 scripts/test.sh -p anthill-core > "$OUT/delete-$k.out" 2>&1
      echo "delete $k exit $? $(date -Is)" >> "$OUT/runs.status"
    done ;;
  *) echo "s35e-runs.sh: $MODE: expected census or delete" >&2; exit 2 ;;
esac
