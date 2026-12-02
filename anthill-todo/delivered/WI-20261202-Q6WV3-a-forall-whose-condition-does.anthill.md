## Attributes

- id: WI-20261202-Q6WV3-a-forall-whose-condition-does
- created: 2026-12-02T11:24:08Z

- status: Delivered
- status_agent: claude
- status_at: 2026-12-02T14:50:42Z

- acceptance: cargo-test, scaland-sbt-test

## Description

A FORALL WHOSE CONDITION DOES NOT WRITE ITS BINDER READS THE BINDER AS THE BODY'S OWN. Since WI-20261202-KDHQQ (c4dc6de11) a forall is two searches: each binding the condition selects is put into the body, whose own variables are existential (§6.2, agreed with the user). The quantified variable is identified STRUCTURALLY — LogicalQuery forall_q's var slot carries only its name (build_logical_query, kb/load.rs) — so a condition that never writes the binder leaves it a body-only variable, and 'for every x' is read as 'for some x'. The bare binder (empty condition) is handled: every body variable ranges, undecided.

MEASURED 2026-12-02 with the CLI on c4dc6de11: fact item(n: 1), fact owner(n: 5, o: 7), constraint c: forall ?x: item(n: ?n) -: owner(n: ?x) loads clean, though the only owner is for 5 and nothing selects ?x.

WHAT IS ASKED. Refuse at load a quantified constraint whose condition is non-empty and writes no occurrence of its binder, naming the binder and the condition (the loader has both names at build_logical_query); or carry the binder's variable in the LogicalQuery so the guard reads it as universal. Decide which with the user; say whether some/one/lone/no get the same refusal.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh): the measured constraint is refused (or undecided), naming ?x; a forall whose condition writes its binder loads as before; every other suite as before.

## Changes

### 2026-12-02T14:50:33Z — feedback — user

Implemented 2026-12-02 (cbb1ff974). DECIDED WITH THE USER: refuse at load (not carry the binder's variable in the LogicalQuery), for all five quantifiers. LoadError::QuantifierBinderNotSelected refuses a written condition with no occurrence of its binder, naming the constraint, the binder and the condition, located at the condition; an anonymous `?` binder with a condition likewise; a binder with no condition is unchanged (undecided, KDHQQ). §6.2 states the rule.
AN OCCURRENCE is the binder's VARIABLE in the condition as converted (what the guard reads), compared by IDENTITY: name matching fails both ways (measured by /code-review) — a field a goal leaves out is filled with a variable named after the field, so owner(n: ?n) read as writing ?o; and ?_ is a shared named variable, which an anonymous ? (named _) matched. A typed variable's written type is not an occurrence (the guard reads val(?n: ?t) as val(?n)). The constraint's binder is opened over its condition and body as a quantifier's is (WI-JY1XE), so an inner quantifier cannot rebind it. IR: QuantifierBinder {Anonymous, Named{name, var}}, QuantifierCondition {goals, text, span}.
DONE: the measured constraint is refused naming ?x; a condition that writes its binder loads and is decided as before. wi_q6wv3_quantifier_binder_selected_test, 10 rows, back-outs measured in the file.
/code-review: 3 rounds, 21 findings, the in-scope ones fixed. Reported to the user, not changed (pre-existing): one/lone count answers over every goal variable, not distinct binder values; a guard a host registers (reflect KB.add_guard) passes none of the loader's form refusals.
Gate: scripts/test.sh, 36 binaries, 11479 passed / 0 failed / 24 ignored; scaland testFull 815 + 51 passed.

