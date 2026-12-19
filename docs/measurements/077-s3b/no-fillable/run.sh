#!/usr/bin/env bash
# `Fillable` removed (077 S3b, 2026-12-19): each program's load check, then each query its
# `-- queries:` line names, counted and listed. Usage, from the repo root:
#   docs/measurements/077-s3b/no-fillable/run.sh [ANTHILL_BINARY]
set -u
A=${1:-rustland/target/debug/anthill}
D=$(dirname "$0")
for f in "$D"/*.anthill; do
  n=$(basename "$f" .anthill)
  ns=$(grep -m1 '^namespace ' "$f" | awk '{print $2}')
  echo "== $n (check)"
  out=$(timeout 300 "$A" check "$f" 2>&1 | grep -v '^✓\|^loaded\|^summary')
  printf '%s\n' "${out:-loads}" | head -4 | cut -c1-300 | sed 's/^/    /'
  for q in $(grep -m1 '^-- queries:' "$f" | sed 's/^-- queries://'); do
    echo "-- $q"
    timeout 300 "$A" query -p "$f" -i "$ns.*" "$q" 2>&1 | grep -v '^✓\|^loaded' | head -9 | cut -c1-300 | sed 's/^/    /'
  done
done
