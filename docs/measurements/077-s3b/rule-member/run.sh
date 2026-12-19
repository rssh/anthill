#!/usr/bin/env bash
# A one-line provision: what supplies an operation member and a rule member. Each program's load
# check, then its query `q`. Usage, from the repo root:
#   docs/measurements/077-s3b/rule-member/run.sh [ANTHILL_BINARY]
set -u
A=${1:-rustland/target/debug/anthill}
D=$(dirname "$0")
for f in op-oneline:rmop op-noline:rmnoline op-both:rmboth rule-oneline:rmrule rule-block:rmblock sd-oneline:rmsd \
         rule-noown:rmnoown rule-both:rmrboth sd-both:rmsdboth rule-req:rmreq rule-cond:rmcond sd-cond:rmsdcond \
         sd-check:rmsdcheck spec-forward:rmfwd rule-cond2:rmcond2 rule-cond3:rmcond3 \
         block-own:rmblockown op-block-own:rmopblock rule-arity:rmarity block-arity:rmbarity \
         witness:rmwit sd-mixed:rmsdmixed sd-owncheck:rmsdowncheck cond-line:rmcondline \
         own-reads:rmownreads sd-own-reads:rmsdownreads fillable-line:rmflline fillable-block:rmflblock block-and-line:rmblkline; do
  n=${f%%:*}; ns=${f##*:}
  echo "== $n (check)"
  out=$(timeout 300 "$A" check "$D/$n.anthill" 2>&1 | grep -v '^✓\|^loaded\|^summary')
  printf '%s\n' "${out:-loads}" | head -4 | cut -c1-300 | sed 's/^/    /'
  # `q`, and each other query the program writes: `s`, `direct` (the rule called by name), `n`.
  for q in q s direct n; do
    grep -q "^  rule $q(" "$D/$n.anthill" || continue
    echo "-- $q(?x)"
    timeout 300 "$A" query -p "$D/$n.anthill" -i "$ns.*" "$q(?x)" 2>&1 | grep -v '^✓\|^loaded' | head -6 | cut -c1-300 | sed 's/^/    /'
  done
done
