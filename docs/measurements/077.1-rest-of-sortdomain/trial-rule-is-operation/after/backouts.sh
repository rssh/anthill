#!/bin/bash
# The back-out measurement of WI-20261228-0SEQ1 (2026-12-28). Run from the repository root, on a
# build that has the temporary switch `typing::backout_0seq1` (taken out again before the gate).
# For each part of the change: the focused tests with that part switched off, and which fail.
# The focused tests: the new file, the files named wi_v69ps, wi_2ksaa, wi_9bkz4 and wi_bvg8m, and
# the unit test of the memo (class_memo_tests, in the library's own test program).
OUT=docs/measurements/077.1-rest-of-sortdomain/trial-rule-is-operation/after/backouts.txt
: > "$OUT"
for part in none class kind nobody seal receives itself marker member alone memo; do
  log=rustland/target/backout-0seq1-$part.out
  ( cd rustland && ANTHILL_BACKOUT_0SEQ1=$part ANTHILL_TEST_OPT=2 scripts/test.sh -p anthill-core --test wi_tests -- \
      rule_is_operation wi_v69ps wi_2ksaa wi_9bkz4 wi_bvg8m > "target/backout-0seq1-$part.out" 2>&1
    ANTHILL_BACKOUT_0SEQ1=$part ANTHILL_TEST_OPT=2 scripts/test.sh -p anthill-core --lib -- \
      class_memo_tests >> "target/backout-0seq1-$part.out" 2>&1 )
  {
    echo "== $part"
    sed 's/\x1b\[[0-9;]*m//g' "$log" | grep -a 'test result' | sed 's/^\[ *[0-9]*s\] //; s/; finished.*//'
    sed 's/\x1b\[[0-9;]*m//g' "$log" | grep -a -E '^\[ *[0-9]+s\] test .* \.\.\. FAILED' | sed 's/^\[ *[0-9]*s\] test /  /; s/ \.\.\. FAILED//' | sort
  } >> "$OUT"
done
