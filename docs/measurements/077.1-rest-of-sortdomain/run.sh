#!/usr/bin/env bash
# Prints what the build answers for the programs of this folder.
# Run from the repository root:  bash docs/measurements/077.1-rest-of-sortdomain/run.sh
D=docs/measurements/077.1-rest-of-sortdomain
B=rustland/target/debug/anthill
chk() { echo "== check $1"; "$B" check "$D/$1.anthill" 2>&1 | grep -v '^✓\|^loaded\|^summary' | cut -c1-400 | head -3; }
ask() { echo "== $1: $3"; "$B" query -p "$D/$1.anthill" -i "$2.*" --max-results "${4:-6}" "$3" 2>&1 | grep -v '^✓\|^loaded' | tail -7 | cut -c1-400; }
chk bag-with-a-type-parameter
chk bag-with-a-type-parameter-type-stated
ask bag-with-a-type-parameter-type-stated p1b 'p1b.viaBoolBag(?n)'
ask bag-with-a-type-parameter-type-stated p1b 'p1b.anyBag(?b)' 4
ask bag-with-a-type-parameter-type-stated p1b 'p1b.cand(?n, ?b: Bag[Bool])'
ask bag-with-a-type-parameter-type-stated p1b 'p1b.cand(?n, ?b: Bag)'
chk list-of-bags-field-with-no-type-argument
ask list-of-bags-field-with-no-type-argument p2a 'p2a.oneKind()'
ask list-of-bags-field-with-no-type-argument p2a 'p2a.twoKinds()'
chk list-of-bags-type-parameter-written
chk list-of-bags-type-parameter-written-one-kind
ask list-of-bags-type-parameter-written-one-kind p2c 'p2c.oneKind()'
ask list-of-bags-type-parameter-written-one-kind p2c 'p2c.twoGoals()'
chk list-of-bags-rule-type-parameter-written
ask list-of-bags-rule-type-parameter-written p2e 'p2e.oneKind()'
ask list-of-bags-rule-type-parameter-written p2e 'p2e.twoGoals()'
chk list-of-bags-rule-type-parameter-written-two-kinds
chk two-kinds-in-a-sort-that-names-them
ask two-kinds-in-a-sort-that-names-them p5 'p5.twoKinds()'
ask two-kinds-in-a-sort-that-names-them p5 'p5.anyOne(?a)' 4
chk list-of-bags-type-parameter-declared-bivariant
chk mixed-elements-type-parameter-written
chk rule-head-bare-and-with-a-type-parameter
ask rule-head-bare-and-with-a-type-parameter p3 'p3.viaDup(?l)'
ask rule-head-bare-and-with-a-type-parameter p3 'p3.viaDupT(?l)'
ask rule-head-bare-and-with-a-type-parameter p3 'p3.dup(?l)'
ask rule-head-bare-and-with-a-type-parameter p3 'p3.dupT(?l)'
chk goal-that-writes-list-with-no-argument
ask goal-that-writes-list-with-no-argument p7 'p7.holdsList(?n)'
ask goal-that-writes-list-with-no-argument p7 'p7.holdsBools(?n)'
ask goal-that-writes-list-with-no-argument p7 'p7.anyList(?l)' 3
chk list-test-written-by-hand
chk opaque-sort-goal-and-column
chk opaque-sort-column-only
ask opaque-sort-column-only b2 'b2.anyHandle(?h)' 3
chk type-parameter-given-an-opaque-sort
ask type-parameter-given-an-opaque-sort b3 'b3.viaHandle(?h)' 3
chk field-of-an-opaque-sort
ask field-of-an-opaque-sort b4 'b4.anySlot(?s)' 4
ask field-of-an-opaque-sort b4 'b4.anyTagged(?t)' 4
chk cut-after-a-fill-that-gives-no-value
ask cut-after-a-fill-that-gives-no-value c1 'c1.firstBool(?b)'
ask cut-after-a-fill-that-gives-no-value c1 'c1.laterB(?b)'
ask cut-after-a-fill-that-gives-no-value c1 'c1.firstInt(?n)'
ask cut-after-a-fill-that-gives-no-value c1 'c1.later(?n)'
chk rule-that-tests-at-its-type-parameter
ask rule-that-tests-at-its-type-parameter b7 'b7.h1(?h)' 4
ask rule-that-tests-at-its-type-parameter b7 'b7.h2(?h)' 4
ask rule-that-tests-at-its-type-parameter b7 'b7.b2(?b)' 4
chk marker-sort-goal-and-column
ask marker-sort-goal-and-column b8 'b8.isBase(7)' 3
ask marker-sort-goal-and-column b8 'b8.anyBase(?b)' 3
chk marker-sort-value-from-an-untyped-fact
chk interface-type-goal
chk interface-type-column
ask interface-type-column b10 'b10.anyStream(?s)' 3
ask interface-type-column b10 'b10.anyStream([true])' 3
ask interface-type-column b10 'b10.viaListOnly(?l)' 3
ask interface-type-column b10 'b10.viaListOnly([])' 3
ask interface-type-column b10 'b10.viaList(?l)' 3
ask interface-type-column b10 'b10.viaList([])' 3
chk interface-type-value-from-an-untyped-fact
ask interface-type-value-from-an-untyped-fact b12 'b12.streamFromRaw(?s)' 4
ask interface-type-value-from-an-untyped-fact b12 'b12.viaStreamFromRaw(?l)' 4
ask interface-type-value-from-an-untyped-fact b12 'b12.listFromRaw(?l)' 4
ask interface-type-value-from-an-untyped-fact b12 'b12.viaListFromRaw(?l)' 4
chk interface-type-by-a-type-parameter
ask interface-type-by-a-type-parameter b13 'b13.viaS(?l)' 4
chk interface-type-by-a-type-parameter-no-requirement
ask interface-type-by-a-type-parameter-no-requirement b14 'b14.viaS(?l)' 4
chk value-typed-at-sortdomain
chk operation-that-returns-a-sortdomain
chk operation-that-returns-the-provider-of-a-spec-with-a-rule
chk interface-sort-that-requires-sortdomain-of-self
chk value-typed-at-additive
chk function-type-value-from-an-untyped-fact
ask function-type-value-from-an-untyped-fact f1 'f1.anyFn(?f)'
ask function-type-value-from-an-untyped-fact f1 'f1.isFn(?v)'
ask function-type-value-from-an-untyped-fact f1 'f1.fnFromRaw(?f)'
ask function-type-value-from-an-untyped-fact f1 'f1.handler(?f)'
chk marker-sort-given-to-a-type-parameter
ask marker-sort-given-to-a-type-parameter b15 'b15.viaBase(?b)'
chk rule-with-a-type-parameter-that-needs-its-fill
ask rule-with-a-type-parameter-that-needs-its-fill g1 'g1.letterWords(?w)' 14
ask rule-with-a-type-parameter-that-needs-its-fill g1 'g1.firstLetter(?l)'
chk generator-and-rule-that-takes-a-list-apart
ask generator-and-rule-that-takes-a-list-apart g2 'g2.firstFn(?f)'
ask generator-and-rule-that-takes-a-list-apart g2 'g2.fnWords(?w)'
chk same-rule-at-a-concrete-type-and-with-a-type-parameter
ask same-rule-at-a-concrete-type-and-with-a-type-parameter g4 'g4.firstDirect(?f)'
ask same-rule-at-a-concrete-type-and-with-a-type-parameter g4 'g4.firstGeneric(?f)'
chk sort-that-writes-its-own-domain
ask sort-that-writes-its-own-domain d1 'd1.isPair(?p)' 10
ask sort-that-writes-its-own-domain d1 'd1.redGreen()'
chk sort-that-writes-its-own-domain-value-outside
ask sort-that-writes-its-own-domain-value-outside d1b 'd1b.redRed()'
chk sort-with-a-type-parameter-that-writes-its-own-domain
ask sort-with-a-type-parameter-that-writes-its-own-domain d2 'd2.anyColourBox(?x)'
ask sort-with-a-type-parameter-that-writes-its-own-domain d2 'd2.anyHandleBox(?x)'
chk sort-with-two-type-parameters
ask sort-with-two-type-parameters g5 'g5.colourBool(?p)'
ask sort-with-two-type-parameters g5 'g5.colourHandle(?p)'
ask sort-with-two-type-parameters g5 'g5.viaAnyPair(?p)'
chk sort-that-requires-a-spec-of-its-type-parameter
ask sort-that-requires-a-spec-of-its-type-parameter r1 'r1.rankedColour(?r)'
chk sort-that-requires-a-spec-of-its-type-parameter-value-built
chk sort-that-requires-a-spec-of-its-type-parameter-operation-parameter
ask sort-that-requires-a-spec-of-its-type-parameter-operation-parameter r1c 'r1c.held(?r)'
ask sort-that-requires-a-spec-of-its-type-parameter-operation-parameter r1c 'r1c.fromFact(?r)'
chk sort-that-requires-a-spec-of-its-type-parameter-where-it-is-provided
ask sort-that-requires-a-spec-of-its-type-parameter-where-it-is-provided r1d 'r1d.rankedSize(?r)'
ask sort-that-requires-a-spec-of-its-type-parameter-where-it-is-provided r1d 'r1d.viaAnyRanked(?r)'
chk block-that-reads-the-fill-of-its-type-parameter
ask block-that-reads-the-fill-of-its-type-parameter k1 'k1.twoColours(?t)'
chk block-that-reads-the-fill-of-its-type-parameter-no-condition-written
chk rule-that-reads-the-fill-of-its-type-parameter
ask rule-that-reads-the-fill-of-its-type-parameter k2 'k2.twoColours(?x, ?y)'
chk set-empty-with-no-provider-named
ask set-empty-with-no-provider-named s1 's1.emptyIs(?s)'
ask set-empty-with-no-provider-named s1 's1.threeIsIn(?b)'
chk set-empty-nothing-fixes-the-element-type
