## Attributes

- id: WI-20261129-AAGB8-a-goal-holding-a-value-at-a
- created: 2026-11-29T13:35:30Z

- status: Open
- status_agent: claude
- status_at: 2026-11-29T13:35:30Z

- acceptance: cargo-test, scaland-sbt-test

## Description

A goal holding a value at a sort with abstract values, as decode_value reads it (Instance(dict, value)), is refused by the typer: 'expected surface expression, got bottom / post-elaboration form'
WHO NEEDS IT. anthill-traces (private) checks recorded traces against a spec: it compares each step's output state with the next step's input state by anthill's own = (the goal PartialEq.eq(a, b)), and decides requires / ensures clauses over the step's values, each a goal built term to term from the values decode_value reads. Since WI-20261125-SCPW9 a value at a sort with abstract values (proposal 073 §2: a spec Sp provided by Car and Van) is read as Instance(dict, value), the pair a call takes (decided with the user, 2026-11-25). A goal holding such a pair does not type, so no step whose values hold one can be decided, and the generator cannot hold a drawn one to itself.
WHAT HAPPENS. MEASURED 2026-11-29 through anthill-traces' test binary on 70f12d945. Sp is `sort Sp operation size(s: Sp) -> Int64 end`, provided by `sort Car entity car(n: Int64) provides Sp …` and `sort Van entity van(n: Int64) provides Sp …`. p is the term decode_value reads from {"car": 1} at Sp with SpecValues::Instances (two reads give the same term), q the one it reads from {"van": 1}. The goal PartialEq.eq(p, p), built term to term and run through execute_typed_logical_query_with (a pattern_query, no typed_query around it), is refused at typing, LowerError::QueryRefused: 'type mismatch in <bottom>.expr: expected surface expression, got bottom / post-elaboration form at 0..0'. So are PartialEq.eq(p, q), and PartialEq.eq(car(n: 1), p) with car(n: 1) the plain value. The pair's first component is the dictionary decode_value builds (typing::instance_dictionary_of_read_value); which part of the term the typer refuses was not narrowed. The same pairs inside an entity's field, `entity Parked(v: Sp)` compared whole as a state is, are refused with the same message. NOT MEASURED: the same values bound to a clause's variable under a typed_query at Sp (the way anthill-traces binds a step's inputs).
WHAT IS ASKED. A goal whose arguments hold such pairs types, as a goal over the values an operation body builds does, and = over two of them is decided. What = means at a sort with abstract values (the providers' own equality where both are of one provider, unequal where of two; or something else) is anthill's to decide, and to write in the kernel language where = is.
DONE WHEN. (1) PartialEq.eq(p, p) answers true, and PartialEq.eq(p, q) false (or the decided semantics' answer), through execute_typed_logical_query_with as above and through a written query over values an operation body builds; (2) the same pairs inside a field, an entity Holder(x: Sp) compared with = as a whole; (3) a requires clause over a parameter at Sp, `x = x` or one that reads Sp.size(x), decided on a pair decode_value reads; (4) a row for each, the back-out measured and said at the rows.

