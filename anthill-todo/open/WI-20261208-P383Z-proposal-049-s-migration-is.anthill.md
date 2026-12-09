## Attributes

- id: WI-20261208-P383Z-proposal-049-s-migration-is
- created: 2026-12-08T07:10:41Z

- status: Open
- status_agent: user
- status_at: 2026-12-08T07:10:41Z

- acceptance: cargo-test, scaland-sbt-test

- tags: proposal-049

## Description

PROPOSAL 049'S MIGRATION IS NOT IMPLEMENTED AT AN EQUATION HEAD WITH A CONDITION: `lhs = rhs :- g` still heads an equation with `=`. 049 moves every equation head to `<=>` (§"simp and equational rules: radius-3 migration": `=` is the test, `<=>` the bind) and keeps `=` for body goals alone — contracts, constraints, guard tests. The migration (WI-526) and its load error (WI-888) stopped at the empty body: `is_equation`, the classification 049 names as its boundary, then required one, and no firing site read a rule with a condition (WI-888's own message: "a guarded equation is read by no firing site", per WI-20260820-8RJK8). Nothing written decides the stop. The comment at `pratt.rs`'s `EQUATION_FUNCTORS` reads it as 049's boundary, and 049 does not write it (user, 2026-12-08: "if it is not written, it is not a gap, it is a part not implemented"). WI-20260918-CKD4J moved the GUARDS to the same table (`splitFirst(?s) <=> some(?p)` binds, `=== none` tests); the heads were left. Found by 077 S3.5d (WI-20261127-DAPCN) at zz7ph's `same_weight`; filing agreed with the user 2026-12-08.

MEASURED 2026-12-08 with the CLI, on 662512cca with 077 S3.5d's uncommitted change. At a head with a condition the two spellings now differ, and nobody chose how. (1) A rewrite follows the tag alone: beside `operation twiceE(n: Int64) -> Int64 = n + n` and `operation goE() -> Int64 = twiceE(-1)`, `rule twiceE(?n) = 0 :- lt(?n, 0) @[simp]` and its `<=>` twin both rewrite (`eq(goE(), 0)` holds, 1 solution); untagged, neither does (`no solutions`: the body's `-2`). (2) A proof from Γ takes only the `=` spelling as a premise: `answers_beside_builtin` (`kb/resolve.rs`) admits an equality-headed clause by `is_guarded_eq_law`, the `eq` connective (read in the code, not run). Kernel-language §5.3: an untagged `lhs <=> rhs :- g` "is neither a premise nor a rewrite", and `?x: T` there is refused. (3) No query runs either spelling: with `fact twin(pt(1), pt(2))`, `rule pt_eq: pt(?a) = pt(?b) :- twin(pt(?a), pt(?b))` is stored as `eq(pt(x: ?#1), pt(x: ?#0)) :- twin(…)`, and `eq(pt(1), pt(2))` answers `no solutions`, where `rule same(pt(?a), pt(?b)) :- twin(pt(?a), pt(?b))` answers `same(pt(1), pt(2))` `true`. WI-139 unindexes an untagged `eq` or `unify` head, its body irrelevant (`kb/load.rs`).

WHAT READS THE `=` SPELLING TODAY, and moves with it: `KnowledgeBase::is_guarded_eq_law` and its readers — the proof from Γ (`answers_beside_builtin`, `guarded_laws_answer`), a law's routing (`typing/rule_goal_routes.rs`, WI-20261117-8J8NG, 077 S3.5b), the typed-pattern exemption (`kb/load.rs`, `TypedPatternRefusal::NotARewrite`); `is_equality_connective_functor` answering `true` for `eq` ("deliberately wider" for this shape, `pratt.rs`); kernel-language §5.3 ("A guarded `=` law is a premise…", "A law over a type variable is a lemma…" and its examples, the untagged-equation sentence). The stdlib's 18, found by grep: untagged — division.anthill:127 (`euclid_div`), eq.anthill:98 (`hash_eq`), list.anthill:202, field.anthill:172, 173, 176, stream.anthill:153, 154, 157–160, logical_stream.anthill:104, 106; `@[simp]` — indexed_seq.anthill:35, 36, map.anthill:136, 143. Rows that write the spelling move with them (22S8N's `mul_div`, 627cm's `isEmpty` among them; a census when built).

Z3 READS BOTH SPELLINGS AS ITS `=` AT A HEAD, so the migration changes nothing the prover states (MEASURED 2026-12-08, `anthill prove --dry-run`, a spec over `T` with `operation w(a: T) -> Int64` and `v`, required by a scope's `proof p by z3`): `gte(w(?a), 0) <=> true` is `(= (>= (w a) 0.0) true)`; `v(?a) = w(?a) :- gte(w(?a), 1)` is `(=> (>= (w a) 1.0) (= (v a) (w a)))`; `v(?a) <=> w(?a) :- gte(w(?a), 2)` is `(=> (>= (w a) 2.0) (= (v a) (w a)))` (`HeadShape::Equation`, `anthill-smt-gen`). A `<=>` GOAL in a condition was not lowered: `v(?a) = 0 :- w(?a) <=> 0` was left out, "the law's premise `anthill.kernel.unify` is a rule's predicate", and a proof whose body bound so was refused. The user asked for it to be `=` (2026-12-08, "z3 should also accept <=> in body as equality"), and it is, in the same working tree (the `anthill.kernel.unify` row of `SMT_BUILTINS`, `unify_goal_is_equality_test`), so a condition's spelling changes nothing the prover states either.

RELATED, outside this ticket unless decided so: kernel-language §5.3 makes a head written as the CALL `rule eq(…) :- g` an ordinary clause of `eq` that SLD tries (WI-899, WI-948); the code stores it as the `=` spelling and unindexes it (`wi948_written_connective_head_test`'s INERT row). zz7ph's `same_weight` (`anthill-cli/tests/include/wi_zz7ph_law_lowering_test.rs`) is written so, and its test calls it a law.

ASKED: implement this part of 049 (user, 2026-12-08), as WI-526 and WI-888 did at a bodyless head. `lhs = rhs :- g` is written `lhs <=> rhs :- g`. `=` there is refused at load, tagged or not, naming `<=>`. What reads the `=` spelling today reads `<=>`. The stdlib's 18, the rows and kernel-language §5.3 move with it. Controls: 22S8N's `mul_div` written `<=>` is a premise (`risky(x, 2)` proved, `risky(x, 0)` refused), and its `=` spelling is refused at load.

