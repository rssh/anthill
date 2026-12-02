## Attributes

- id: WI-20261202-8CBB9-a-quantified-guard-knows-its
- created: 2026-12-02T15:59:17Z

- status: Open
- status_agent: user
- status_at: 2026-12-02T15:59:17Z

- acceptance: cargo-test

## Description

A QUANTIFIED GUARD KNOWS ITS BINDER ONLY BY NAME. The LogicalQuery's `var` slot carries the binder's name (a String from the loader, a Symbol from reflect), and the guards identify variables structurally. Since WI-20261202-Q6WV3 (cbb1ff974) the loader checks that a written condition writes its binder, by the variable's IDENTITY, which the parser records (QuantifierBinder) — but that identity stops at the loader. Two consequences.

(1) ONE/LONE COUNT ANSWERS, NOT BINDINGS. eval_count_guard (kb/mod.rs) deduplicates over the whole goal vector of condition ++ body, so a variable the quantifier does not bind splits the count (its doc names the gap: 'Projecting onto syms.var alone is the precise form; nothing asks for it yet'). §6.2 says the quantifiers require at least one / exactly one / at most one / zero satisfying BINDINGS. MEASURED 2026-12-02 with the CLI on cbb1ff974: fact p(x: 1, y: 10), fact p(x: 1, y: 20), fact q(x: 1), constraint c: one ?x: p(x: ?x, y: ?y) -: q(x: ?x) is reported violated, though exactly one ?x satisfies it; lone likewise. (some and no ask existence and do not move.)

(2) A GUARD A HOST REGISTERS PASSES NONE OF THE LOADER'S FORM REFUSALS. KnowledgeBase::add_guard and reflect's KB.add_guard (anthill-stl reflect/bridge.rs) register a LogicalQuery as given: a condition that does not write its binder (read as 'for some x', Q6WV3's defect), a multi-atom forall body, a nested quantifier — each refused at load for a written constraint (load_constraint_inner, unsupported_quantifier_form) and evaluated here. By reading. add_guard returns a ConstraintId and has no error channel. Refusing by the var slot's NAME is wrong both ways (Q6WV3's review measured it): it refuses a correct host guard, the guard ignoring the name, and passes an omitted field's fill, which is named after the field.

WHAT IS ASKED. Carry the binder's variable into the guard (the var slot, or one beside it), so that (1) the counting guards count distinct values of it, and (2) a quantified guard is held to the loader's form refusals on every route, where it is registered or evaluated. Decide with the user: the error channel for a host guard's refusal (add_guard returning a Result, or GuardCheck::Refused at check time), and how to state the verdicts (1) moves — violated to holding, where a variable the quantifier does not bind split the count.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh): the measured one/lone constraints hold; a counting constraint over two values of its binder is decided as before; a host guard whose condition does not write its binder is refused (or undecided), naming it; every other suite as before.

