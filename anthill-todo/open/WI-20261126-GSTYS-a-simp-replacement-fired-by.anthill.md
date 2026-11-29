## Attributes

- id: WI-20261126-GSTYS-a-simp-replacement-fired-by
- created: 2026-11-26T06:16:21Z

- status: Open
- status_agent: user
- status_at: 2026-11-26T06:16:21Z

- acceptance: cargo-test, scaland-sbt-test

## Description

a `@[simp]` replacement fired by the resolver in a rule body binds a const's or a nullary operation's NAME, not its value: over `f(?a) <=> seven @[simp]`, `?v <=> f(1)` binds `seven`, where an operation body's `f(1)` and the rule's own `?v <=> seven` give 7
WHO NEEDS IT. A rule that asks for the value of an operation a `@[simp]` equation defines, where the replacement names a const, a bare nullary operation, or a field read on one. The same rewrite, spliced into an operation body, gives the value.
WHAT HAPPENS. MEASURED 2026-11-26 on d87be1ccc with the anthill CLI, over `sort K { const seven: Int64 = 7; operation one() -> Int64 = 1; entity box(v: Int64); operation mk() -> box = box(v: 3) }` with `import …K.{seven, one, mk}`, `operation f(a: Int64) -> Int64`, `rule r: f(?a) <=> RHS @[simp]` and `operation g() -> Int64 = f(1)`. Columns: `?v <=> g()` | FIRED `?v <=> f(1)` | DIRECT `?v <=> RHS` | `?v <=> f(1) + 0`.
  seven:    7 | seven | 7 | ?_
  K.seven:  7 | seven | 7 | ?_
  one:      1 | one   | 1 | ?_
  mk.v:     3 | ?_    | 3 | ?_
  K.one:    1 | 1     | 1 | 1
  K.mk.v:   3 | 3     | field_access(field_access(K, mk), v) | 3
  K.one(), mk().v: 1 / 3 in every column.
Read, not verified: the resolver fires the stored head's replacement term, which is converted with ConstFold::Off so that an operation body it is spliced into folds the const itself (§5.9: "The subject and replacement of an equation clause head are rewrite sides, matched against and spliced into operation bodies, which keep the symbol"). Fired in a rule body, nothing folds the const, calls the bare nullary operation's name, or reads the field off it. K.one and K.mk.v answer because the resolver reduces a dotted chain.
WHY IT MATTERS. One rewrite gives two answers by where it fires, and the rule-body one is wrong with nothing refused: `f(1) + 0` has no value, and a goal comparing f(1) with 7 fails.
WHAT IS ASKED. A replacement fired by the resolver in a rule body reads its names as the same text in that rule's value slot reads them (the DIRECT column): a const its value, a bare nullary operation its call, a field read on one the field. Then a rule's f(1) and an operation body's f(1) agree. How (folded at fire, or a goal-folded replacement kept beside the stored one) is anthill's, and the stored head keeps the symbol for the splice into operation bodies. A name in a Term field of the replacement is not folded (WI-20261126-VKDX4).
DONE WHEN. Rows driving `?v <=> f(1)` and `?v <=> f(1) + 0` answer 7 / 7 / 1 / 3 for seven, K.seven, one, mk.v, as g() does; K.one, K.one(), K.mk.v and mk().v unmoved (controls); a const in a Term field of a fired replacement still finds the fact holding its name (control); each row's back-out measured at its site.
SEEN BESIDE, not this ticket's: written directly in a rule body, `?v <=> K.mk.v` binds `field_access(field_access(K, mk), v)`, where `K.mk().v` and the one-segment `mk.v` bind 3 (the DIRECT column above).

## Changes

### 2026-11-29T19:37:49Z — feedback — user

MEASURED 2026-11-29 (found reviewing WI-20261128-XFD17; the CLI on 62973762d and on the XFD17 tree, the same on both unless said). The name is kept inside a construction's field too. Over sort K { const seven: Int64 = 7 }, import ...K.{seven}, entity QI(n: Int64), operation g(a: Int64) -> QI, rule ri: g(?a) <=> QI(n: seven) @[simp], fact heldi(q: QI(n: seven)) and operation h(a: Int64) -> QI = g(a): the fact holds QI(n: 7); FIRED ?q <=> g(1) binds QI(n: seven), ?q <=> g(1), heldi(q: ?q) answers nothing, and g(1) = QI(n: 7) FAILS, definitely; DIRECT ?q <=> QI(n: seven), and through the operation body, ?q <=> h(1), give QI(n: 7) and meet the fact. The replacement written dotted, QI(n: K.seven), is the same on the XFD17 tree; on 62973762d that file did not load (its Term-field twin refused, 'type mismatch in bj.K.reference ... a defect in the walk that built this occurrence'). MOVED by XFD17, since a field declared Term reads as any other: over entity Q(pattern: Term), rule r: f(?a) <=> Q(pattern: seven) @[simp] and fact held(q: Q(pattern: seven)), the fact now holds Q(pattern: 7) where it held the name, so ?q <=> f(1), held(q: ?q) went from 1 to nothing. This ticket's control 'a const in a Term field of a fired replacement still finds the fact holding its name' no longer holds: a name held as data is written quoted(term: seven), which a fact holds as the name seven (068 §1.3). A QUOTED NAME IN A REPLACEMENT: over rule r2: f2(?a) <=> Q(pattern: quoted(term: seven)) @[simp] and fact held2(q: Q(pattern: quoted(term: seven))), the XFD17 tree stores the replacement with the bare name, as a head, so FIRED gives Q(pattern: seven) and meets the fact (1, as on 62973762d, where both held the quote); through an operation body, ?q <=> h2(1) with h2 = f2(a), it gives Q(pattern: 7) (62973762d: Q(pattern: quoted(term: 7))). The stored quoted name is then the same term as an unquoted const, so a fold at fire would fold it too; how a replacement holds a quoted name is being decided with the user on XFD17. SEEN BESIDE, not this ticket's: a QUERY does not fire the equation at all. ?x <=> sf.g(1) answers conditionally with the residual unify(?x, g(1)), sf.heldi(q: sf.g(1)) with heldi(q: g(1)), and sf.g(1) = sf.QI(n: 7) fails definitely, where the query ?x <=> sf.h(1) gives QI(n: 7).

### 2026-11-29T19:42:41Z — feedback — user

SETTLED on XFD17 (2026-11-29): an equation's sides KEEP a written quote of a name (a fact's or a rule's head stores the bare name). Their bare names are consts for the bodies they are spliced into, so only the quote tells the name from a const: a fold at fire must fold an unquoted const and leave a quoted name. Over rule r2: f2(?a) <=> Q(pattern: quoted(term: seven)) @[simp], the fired replacement is Q(pattern: quoted(term: seven)) and still meets fact held2(q: Q(pattern: quoted(term: seven))) (1); spliced through operation h2(a) = f2(a) the body receives the quote (Q(pattern: quoted(term: 7)) until WI-20261129-V7KRE), where stripped it gave Q(pattern: 7). Row: wi_xfd17 an_equation_keeps_a_quoted_name_quoted. Acceptance adds, as a control: that row unmoved.

### 2026-11-29T20:07:06Z — feedback — user

The query side seen beside (a query does not fire the equation at all) is filed with the user as WI-20261129-EFDJ6.

