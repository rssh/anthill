#!/usr/bin/env bash
# 077 S3b step 6b++ — run this ticket's rows once per back-out switch (s3b6pp-backouts.py).
# From the repository root. Puts the switches in, runs, takes them out again.
set -u
python3 docs/measurements/077-s3b/s3b6pp-backouts.py apply || exit 1
trap 'python3 docs/measurements/077-s3b/s3b6pp-backouts.py revert' EXIT
cd rustland
OUT=target/s3b6pp-backouts
mkdir -p $OUT
for L in none C K O 1 E R X G H D P W; do
  if [ "$L" = none ]; then unset S3B6PP_BO; else export S3B6PP_BO=$L; fi
  scripts/test.sh -p anthill-core --test wi_tests -- wi_v69ps > $OUT/run-$L.txt 2>&1
  echo "== $L: $(sed 's/\x1b\[[0-9;]*m//g' $OUT/run-$L.txt | grep 'test result' | sed 's/^\[ *[0-9]*s\] *//')"
  sed 's/\x1b\[[0-9;]*m//g' $OUT/run-$L.txt | grep -E '^\[ *[0-9]+s\]     wi_v69ps' | sed 's/^\[ *[0-9]*s\] *//'
done
