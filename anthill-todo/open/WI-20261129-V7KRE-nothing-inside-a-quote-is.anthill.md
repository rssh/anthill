## Attributes

- id: WI-20261129-V7KRE-nothing-inside-a-quote-is
- created: 2026-11-29T16:19:33Z

- status: Open
- status_agent: user
- status_at: 2026-11-29T16:19:33Z

- acceptance: cargo-test, scaland-sbt-test

- tags: proposal-068

## Description

NOTHING INSIDE A QUOTE IS COMPUTED IN AN OPERATION BODY, AND A QUOTE IS A Term TO THE TYPER (proposal 068 §1.3 as rewritten with the user 2026-11-29 on WI-20261128-XFD17: 'nothing inside a quote is evaluated, in a rule body and in an operation body alike'; 'a call held as data is the ordinary entity anthill.reflect.quoted(term: ...), a Term'; 'quote levels are what is written'). MEASURED on 62973762d, the record docs/measurements/068-1.3-term-positions/record-2026-11-29.txt, the analysis docs/design/term-positions-and-quotes.md §2: (1) an OPERATION BODY computes inside a written quote. With const K: Int64 = 5, Item(n: 5, code: quoted(term: K)) built in an operation body is Item(n: 5, code: quoted(term: 5)) (record n.r_op_const); quoted(term: Int64.add(1, 2)) becomes quoted(term: 3); and quoted(term: WorkItem) over an entity with fields is refused at load, '`WorkItem` is constructed without its fields' (fixture n). A head, a rule body and a goal keep all three as written (records n.stored, n.body_name, n.body_const, n.goal_name, n.goal_const). (2) A quote is not a Term outside a head: let x: Term = quoted(...) and const X: Term = quoted(...) are refused, 'expected Term, got quoted' (records c2, c3), so a quote held in a name cannot be passed into a Term field. (3) The printer collapses quote levels: term_to_string prints one, two and three levels of quoted(term: add(1, 2)) alike, 'add(1, 2)' (record e.printed). ACCEPTANCE (every row driven): row 1's three forms, built in an operation body, are the quote as written and equal the same written in a head; row 2's let and const load, and the value passes into a Term field as it is, not quoted again; row 3: term_to_string reads ONE level, so two levels print as the inner quote; CONTROLS: a call OUTSIDE a quote in an operation body is still computed, make_fn's shape is unchanged, a quote in a rule body unchanged; the back-out of each change reddens its row, stated at the test's site.

## Changes

### 2026-11-29T19:42:43Z — feedback — user

ADDED by WI-20261128-XFD17 (MEASURED on the XFD17 tree): a @[simp] replacement keeps a written quote of a name, so an operation body it is spliced into receives the quote, and computes inside it today: over rule r2: f2(?a) <=> Q(pattern: quoted(term: seven)) @[simp] (const seven: Int64 = 7) and operation h2(a: Int64) -> Q = f2(a), ?q <=> h2(1) gives Q(pattern: quoted(term: 7)), pinned INTERIM by wi_xfd17 an_equation_keeps_a_quoted_name_quoted. ACCEPTANCE adds: that row holds the name, not 7, and the test's INTERIM pin is moved with it.

