## Attributes

- id: WI-20261205-GS9DE-rule-body-a-call-with-no-value
- created: 2026-12-05T17:03:19Z

- status: Open
- status_agent: user
- status_at: 2026-12-05T17:03:19Z

- acceptance: cargo-test

- depends_on: WI-20261204-41GH9-proposal-078-s1-providers

- tags: proposal-078

## Description

RULE BODY: A CALL WITH NO VALUE OF ITS SPEC ANSWERED AT WHAT THE ENCLOSING CALL FIXES (proposal 078 §3, the follow-up of S1's sibling fix, WI-20261204-41GH9; agreed with the user 2026-12-05). S1 made an operation body (and a const's value) type a silent spec call — a member naming its spec in its result alone, `Set.empty()` — after the enclosing call's other arguments, and hint it at the parameter's instantiation they fix (`arg_hints::is_silent_spec_call`, `silent_call_pinning_params`, `silent_spec_call_hint`, the staging in `visit.rs`): `Set.insert(Set.empty(), 1)` in an operation body is a `HashSet`. A RULE BODY does not get it. MEASURED on the S1 tree, each refused 'ambiguous dispatch of `anthill.prelude.Set.empty`: 2 instances provide `anthill.prelude.Set` (SortedSet, HashSet)': `rule r(1) :- Set.contains(Set.empty(), 1)` (goal position), `rule r(?s) :- ?s <=> Set.insert(Set.empty(), 1)`, and `rule r(?b) :- ?b <=> Set.contains(Set.insert(Set.empty(), 1), 1)`; and the explicit repair is no repair there — `rule r(1) :- Set.contains(Set.empty[T = Int64](), 1)` is refused twice, 'call-site type arguments … are not supported here' beside the same ambiguity — so a rule body has no spelling of an empty set at the interface but a call of an operation that builds one (the bracket's refusal in a rule's own term is its own rule, not this ticket's). Where the rule body's call is typed, and why the staging does not reach it, is not located; first find it. kernel-language §8.7 (*A call with no value of its spec*) says today that a rule body reads a call as written and is refused; this ticket changes that sentence. ASKED: the three sibling spellings above load and answer as their operation-body twins do (a `HashSet`, observed by its insertion order: 30, 10, 20 inserted read back 30 first), driven by a query; a rule body where nothing fixes `T` (`?s <=> Set.empty()`, no later use in the same call) stays refused, a later goal not reaching back (spec-carrier-set d10); `qcj0b`'s two rule-body rows of `set_empty_written_alone_is_refused` move, with the reason; the rule-body walk's other readers unchanged (wi1043, wi_pndtk's `a_rule_body_reads_the_call_as_written`).

