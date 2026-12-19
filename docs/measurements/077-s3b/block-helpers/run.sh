#!/usr/bin/env bash
# A `where` block's helpers: a helper rule named as a rule of the sort (refused), the same
# program with the sort's rule renamed (loads), how a block's operations and rules are
# reached from outside, and where a helper rule can read a conditional block's condition. The
# `refused-rs-*` programs (added 2026-12-19 with the refusal of a block's helper rule) are
# blocks refused where they are admitted, each with one error. `after.txt` is the build
# before that refusal (df64891b3), without them; `after-refuse.txt` the build after it. Each program's load check, then its queries `q`, `s`, `t`. Usage, from
# the repo root:
#   docs/measurements/077-s3b/block-helpers/run.sh [ANTHILL_BINARY]
set -u
A=${1:-rustland/target/debug/anthill}
D=$(dirname "$0")
for f in helper-both:helpers helper-apart:helpers op-block:opsblock op-helper:opsblock rule-outside:ruleout \
         helper-in-sort:hp1 cond-member-reads:hp5c cond-member-reads-nobracket:hp5 cond-helper-in-block:hp2c \
         cond-helper-in-block-nobracket:hp2 cond-helper-in-sort:hp3c cond-helper-in-sort-guard:hp3 \
         cond-helper-generic:hp4 cond-helper-generic-guard:hp6 internal-rule:hp7 \
         refused-rs-call:rs refused-rs-recv:rs refused-rs-require:rs refused-rs-second:rs; do
  n=${f%%:*}; ns=${f##*:}
  echo "== $n (check)"
  out=$(timeout 300 "$A" check "$D/$n.anthill" 2>&1 | grep -v '^✓\|^loaded\|^summary')
  printf '%s\n' "${out:-loads}" | head -4 | cut -c1-300 | sed 's/^/    /'
  for q in q s t; do
    grep -q "^  rule $q(" "$D/$n.anthill" || continue
    echo "-- $q(?x)"
    timeout 300 "$A" query -p "$D/$n.anthill" -i "$ns.*" "$q(?x)" 2>&1 | grep -v '^✓\|^loaded' | head -4 | cut -c1-300 | sed 's/^/    /'
  done
done
