## Attributes

- id: WI-20261202-Q6WV3-a-forall-whose-condition-does
- created: 2026-12-02T11:24:08Z

- status: Open
- status_agent: user
- status_at: 2026-12-02T11:24:08Z

- acceptance: cargo-test, scaland-sbt-test

## Description

A FORALL WHOSE CONDITION DOES NOT WRITE ITS BINDER READS THE BINDER AS THE BODY'S OWN. Since WI-20261202-KDHQQ (c4dc6de11) a forall is two searches: each binding the condition selects is put into the body, whose own variables are existential (§6.2, agreed with the user). The quantified variable is identified STRUCTURALLY — LogicalQuery forall_q's var slot carries only its name (build_logical_query, kb/load.rs) — so a condition that never writes the binder leaves it a body-only variable, and 'for every x' is read as 'for some x'. The bare binder (empty condition) is handled: every body variable ranges, undecided.

MEASURED 2026-12-02 with the CLI on c4dc6de11: fact item(n: 1), fact owner(n: 5, o: 7), constraint c: forall ?x: item(n: ?n) -: owner(n: ?x) loads clean, though the only owner is for 5 and nothing selects ?x.

WHAT IS ASKED. Refuse at load a quantified constraint whose condition is non-empty and writes no occurrence of its binder, naming the binder and the condition (the loader has both names at build_logical_query); or carry the binder's variable in the LogicalQuery so the guard reads it as universal. Decide which with the user; say whether some/one/lone/no get the same refusal.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh): the measured constraint is refused (or undecided), naming ?x; a forall whose condition writes its binder loads as before; every other suite as before.

