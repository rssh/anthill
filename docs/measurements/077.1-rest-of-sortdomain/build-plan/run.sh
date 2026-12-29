#!/usr/bin/env bash
# Prints what the build answers for the programs of this folder.
# Run from the repository root:
#   bash docs/measurements/077.1-rest-of-sortdomain/build-plan/run.sh
D=docs/measurements/077.1-rest-of-sortdomain/build-plan
B=rustland/target/debug/anthill
chk() { echo "== check $1"; "$B" check "$D/$1.anthill" 2>&1 | grep -v '^✓\|^loaded\|^summary' | cut -c1-400 | head -3; }
ask() { echo "== $1: $3"; "$B" query -p "$D/$1.anthill" -i "$2.*" --max-results "${4:-6}" "$3" 2>&1 | grep -v '^✓\|^loaded' | tail -7 | cut -c1-400; }
chk base-gets-a-value-from-an-untyped-fact
chk base-is-passed-an-untyped-value
chk handle-and-an-untyped-value
ask handle-and-an-untyped-value z5 'z5.handleFromRaw(?h)'
ask handle-and-an-untyped-value z5 'z5.passHandle()'
chk rule-that-writes-the-requirement-of-its-sort
ask rule-that-writes-the-requirement-of-its-sort z2 'z2.sizes(?r)'
chk typed-variable-at-a-sort-with-a-field-that-leaves-a-type-argument-out
ask typed-variable-at-a-sort-with-a-field-that-leaves-a-type-argument-out y1 'y1.oneBag(?b)'
ask typed-variable-at-a-sort-with-a-field-that-leaves-a-type-argument-out y1 'y1.heldBag(?b)'
chk member-of-a-required-spec-under-the-name-of-the-spec-that-requires-it
