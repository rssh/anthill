#!/usr/bin/env bash
# 077 stage S4, step 5 as built (docs/design/077-s4-plan.md, section 11): the programs of this
# folder on one build. Usage, from the repo root:
#   docs/measurements/077-s4/step5-built/run.sh [ANTHILL_BINARY]
set -u
A=${1:-rustland/target/debug/anthill}
D=$(dirname "$0")
c() { printf 'check %s\n' "$1"; out=$(timeout 300 "$A" check "$D/$1.anthill" 2>&1 | grep -v '^✓\|^loaded\|^summary' | sed "s|$D/||g"); printf '%s\n' "${out:-loads}" | sed 's/^/    /' | cut -c1-900; }
q() { f=$1; ns=$2; g=$3; shift 3; printf '%s: %s\n' "$f" "$g"; timeout 300 "$A" query "$@" -p "$D/$f.anthill" -i "$ns.*" --max-results 6 "$g" 2>&1 | sed "s|$D/||g" | sed 's/^/    /' | head -9 | cut -c1-420; }
c typed-rule-in-block
for g in 'madeInner(?i)' 'writtenInner(?i)' 'pickedInner(?i)' 'isWO(?n)'; do q typed-rule-in-block s5t "$g"; done
c line-with-condition
for g in 'anyLB(?x)' 'isLB(?n)'; do q line-with-condition s5l1 "$g"; done
c line-no-condition
for g in 'anyLB(?x)' 'isLB(?n)'; do q line-no-condition s5l2 "$g"; done
c block-no-condition
for g in 'anyWB(?x)' 'isWB(?n)'; do q block-no-condition s5b2 "$g"; done
c block-with-check
for g in 'anyWB(?x)' 'isWB(?n)'; do q block-with-check s5b3 "$g"; done
c made
for g in 'isChain(?n)' 'isPair(?n)' 'isOuter(?n)' 'isMChain(?n)' 'isBox(?n)' 'anyPair(?p)' 'anyChain(?c)'; do q made s5m "$g"; done
c unwritten-parameter
for g in 'anyHolder(?h)' 'holderHolds(?n)' 'viaGoal(?d)' 'isDuo(?n)'; do q unwritten-parameter s5u "$g"; done
c function-with-effect
q function-with-effect s5e 'anyMBox(?b)'
c function-with-effect-by-hand
printf 'check no-standard-library (--no-stdlib)\n'; out=$(timeout 300 "$A" load --no-stdlib "$D/no-standard-library.anthill" 2>&1 | grep -v '^✓\|^loaded\|^summary'); printf '%s\n' "${out:-loads}" | sed 's/^/    /' | cut -c1-400
for g in 'twoHolds(?n)' 'anyT(?x)'; do q no-standard-library s5n "$g" --no-stdlib; done
c fields-over-a-parameter
for g in 'anyTup(?x)' 'anyNTup(?x)' 'anyFn(?x)' 'anyFnEff(?x)' 'anyNest(?x)' 'anyRec(?x)' 'anyMut(?x)' 'isTup(?n)' 'isRec(?n)' 'isNest(?n)' 'isMut(?n)'; do q fields-over-a-parameter s5f "$g"; done
c order-of-values
for g in 'anyMT(?x)' 'anyWT(?x)' 'anyBT(?x)' 'anyMT(mnode(mnode(mleaf, mleaf), mleaf))' 'anyWT(wnode(wnode(wleaf, wleaf), wleaf))' 'anyMMix(?x)' 'anyWMix(?x)'; do q order-of-values s5o "$g"; done
