#!/bin/bash
# Back-out runs for 077 S3b, the step after 6b++: each TEMP switch, anthill-core's wi_tests binary.
cd /home/rssh/packages/rssh/anthill/rustland || exit 1
OUT=/home/rssh/packages/rssh/anthill/docs/measurements/077-s3b/tv/backouts
for sw in NONE ANTHILL_BACKOUT_TV_SPEC ANTHILL_BACKOUT_TV_SORT ANTHILL_BACKOUT_TV_REPORT ANTHILL_BACKOUT_TV_ANY ANTHILL_BACKOUT_TV_ROWS ANTHILL_BACKOUT_SP_CARRIER; do
  if [ "$sw" = NONE ]; then
    ANTHILL_TEST_OPT=2 timeout 3000 scripts/test.sh -p anthill-core --test wi_tests > /dev/null 2>&1
  else
    env "$sw=1" ANTHILL_TEST_OPT=2 timeout 3000 scripts/test.sh -p anthill-core --test wi_tests > /dev/null 2>&1
  fi
  L=target/test-run-latest.log
  { echo "== $sw"; sed 's/\x1b\[[0-9;]*m//g; s/\x1b(B//g' $L | grep -E "test result:"; sed 's/\x1b\[[0-9;]*m//g; s/\x1b(B//g' $L | grep -E "^\[ *[0-9]+s\]     [a-z_0-9:]+$" | sed -E 's/^\[ *[0-9]+s\] +//' | sort -u; } > "$OUT/$sw.txt"
done
echo finished > "$OUT/done"
