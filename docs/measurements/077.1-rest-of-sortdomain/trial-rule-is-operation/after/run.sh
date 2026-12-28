#!/bin/bash
# Programs written after the trial, for its question 3 (2026-12-28). Run from the repository root:
#   run.sh <the trial's build of the anthill program>
# Each program is checked on today's build of the main checkout and on the trial's build. The
# trial's build stood in the trial's own checkout, which is not kept.
A=docs/measurements/077.1-rest-of-sortdomain/trial-rule-is-operation/after
TODAY=rustland/target/debug/anthill
TRIAL=${1:?give the build of the trial as the first argument}
for f in "$A"/*.anthill; do
  p=$(basename "$f" .anthill)
  for w in today trial; do
    [ "$w" = today ] && bin=$TODAY || bin=$TRIAL
    r=$("$bin" check "$f" 2>&1 | grep -v '^✓\|^loaded\|^summary' | sed 's/^error: [^ ]* //' | cut -c1-200 | head -2)
    echo "$w  $p: ${r:-loads}"
  done
done
