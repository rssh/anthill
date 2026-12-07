## Attributes

- id: WI-20261207-BGPXB-a-rule-s-column-admits-a
- created: 2026-12-07T20:23:29Z

- status: Open
- status_agent: user
- status_at: 2026-12-07T20:23:29Z

- acceptance: cargo-test, scaland-sbt-test

- tags: typing, proposal-060.1

## Description

A RULE'S COLUMN ADMITS A CONSTRUCTION OF ANOTHER SORT, AND A TUPLE OF ANOTHER SHAPE, which the same type at an operation's parameter refuses: the goal loads, and its run answers `no solutions`, exit 0, an empty answer that reads as a refutation of a goal that is wrongly typed (found by 077 S3.5c item 6, WI-20261127-DAPCN; filing agreed with the user 2026-12-07). MEASURED at a9b8dddc7 with the CLI, over `sort Base { entity base }`, `sort Wide { sort W = ?; entity wide(w: W) }`, `sort Narrow { entity narrow(k: Int64) }`, `rule allBase(?x: Base) :- true`, `rule wideStr(?x: Wide[W = String]) :- true` and `rule f(?t: (x: Int64)) :- true`: the queries `allBase(narrow(3))`, `wideStr(narrow(3))`, `f((x: true))` and `f((y: 1))` each type, and answer `no solutions`; the rule `twin() :- <the same goal>` loads, and answers `no solutions` too. The operation twins are refused at load: `takesBase(narrow(3))` over `operation takesBase(b: Base) -> Int64`, 'type mismatch in takesBase.b (op-arg): expected Base, got Narrow'; `takesT((x: true))` and `takesT((y: 1))` over `operation takesT(t: (x: Int64)) -> Int64`, 'expected (x: Int64), got (x: Bool)' and 'expected (x: Int64), got (y: Int64)'. The same column refuses a literal (`allBase(3)`, 'type mismatch in allBase._1 (rule-column): expected Base, got Int64') and a misfit inside a construction of its own sort (`wideStr(wide(1))`, 'type mismatch in wide.w (entity-field): expected String, got Int64'; `nf([true])` at `List[T = Int64]`, 'cons.head (entity-field)'). So what passes is a construction headed by another sort's constructor, and a tuple whose field names or field types differ. The run refutes them where the head's bound is checked (wi_pw9a0: '`(x: true)` differs in its FIELD type — refuted at depth, not at the head'). Rows that assert today's answer, and move: wi_dy84v_requires_data_sort_test::a_value_of_another_sort_is_in_no_derived_domain (`allBase(narrow(3))` and `wideStr(narrow(3))` hold nothing), wi_pw9a0_rule_tvar_in_bound_test::a_variable_one_level_in_is_still_a_variable (`f((x: true))` answers 0). The reverse of WI-20261205-SQ17T, where a rule is refused and its operation twin loads. ASKED: a goal's argument is held to its relation's column as an operation's argument is held to its parameter. The four goals above are refused where they are read, in a rule body and in a query alike, naming the column ('type mismatch in allBase._1 (rule-column): expected Base, got Narrow'; 'type mismatch in f._1 (rule-column): expected (x: Int64), got (x: Bool)'). The controls `allBase(base)` and `f((x: 1))` answer `true`. A goal in a scope (under `not`, in a branch of `|`, in a quantifier's body) is read as S3.5c reads one, and nothing is refused there.

