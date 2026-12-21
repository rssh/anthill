## Attributes

- id: WI-20261129-37RSR-a-term-is-never-called
- created: 2026-11-29T16:39:37Z

- status: Open
- status_agent: user
- status_at: 2026-11-29T16:39:37Z

- acceptance: cargo-test, scaland-sbt-test

- tags: proposal-068

## Description

A TERM IS NEVER CALLED IMPLICITLY: a value is run where it is read, so a piece of code taken out of a quote, or a call a fact holds, computes when an expression reads it. Proposal 068 §1.1-1.3 as rewritten with the user 2026-11-29 (WI-20261128-XFD17; docs/design/term-positions-and-quotes.md §13): 'We should not implicitly call term (it should be operation for it)'; 'we should not care, are we in quote or not'. MEASURED on 62973762d (docs/measurements/068-1.3-term-positions/): (1) over fact code(quoted(term: Int64.add(Int64.mul(2, 3), 1))), the piece ?a = mul(2, 3) taken out by code(quoted(term: Int64.add(?a, ?b))) gives term_to_string(?a) = "6" and Int64.add(?a, 0) = 6 (record pc); (2) over fact IntWrapper(x: id(7)), IntWrapper(x: ?v), ?y <=> Int64.add(?v, 1) gives 8 (record r2); (3) rule run_q(?g) :- stored_q(?g), ?g answers nothing, silently, for a stored quoted(term: id(true)) or quoted(term: not(p(n: 2))) (record gv), where execute proves them (record xq); (4) there is no operation that runs a term to a value, and none that proves a goal a term holds from a rule body. BUILD: (a) no value is run where it is read: the rule-body evaluator (kb/resolve/evaluate.rs; §1.1's strategy) evaluates the calls WRITTEN in an operand and not a variable's value, which today it cannot tell apart because σ is applied into a goal before the goal is evaluated (ED298's reason for the wrapper); (b) eval[T](t: Term) -> T, the splice as an operation (068 §1.3): it runs the code t holds once and checks at run time that the value is a T; (c) call(t: Term), a goal that proves the goal t holds, unwrapping a quote once as execute does (lower_leaf, kb/execute.rs), and a load error for a variable of type Term written alone as a goal (write call(?g)); a variable of another type written as a goal is unchanged; (d) make_fn, and a call a call returns, build the plain shape quoted(term: add(mul(2, 3), 1)) (ED298's inner quotes retire: quoted_code / quoted_parts, kb/resolve/evaluate.rs); scaland where it has the same. DECIDE with the user while building: 068 §7 item 4, what a call answers when its argument is code where a value is needed (Int64.add(?v, 1) over ?v = id(7)), refused at load where the typer sees a Term; and the type of a variable written inside a quote pattern (Term, the code it receives, or the parameter's type, as a hole that builds a quote takes a value today). ACCEPTANCE (every row driven, a back-out at each test's site): record pc gives "mul(2, 3)" and eval[Int64](?a) = 6; record r2's eval[Int64](?v) = 7, and the bare read decided by item 4; record gv's call(?g) proves the true quoted goals and not the false ones (p(n: 2), id(false), not(p(n: 1))), and a bare ?g of type Term is refused at load with the sentence; make_fn's result for nested code is the plain shape and equals the same code written in a quote; a call WRITTEN in a rule body is still computed (controls); the gate green; scaland testFull green.

## Changes

### 2026-11-29T18:07:37Z — feedback — user

From the user (2026-11-29, on XFD17's quote levels): 'eval return quoted'. eval removes ONE quote level, as a quote of a name strips one (decided on XFD17). eval[T](quoted(term: quoted(term: K))) is quoted(term: K): the inner quote is data, and evaluates to itself. eval of that is K's value. One quote level, one eval. In stored form (XFD17's rule A): the two levels written are stored as quoted(term: K), one wrapper around the name, and eval returns the name, which written in the source is quoted(term: K).

### 2026-11-29T18:07:48Z — feedback — user

From the user (2026-11-29), continuing: 'which should run another eval for other quoted'. eval does not recurse. When the code it runs yields a quote, that quote is returned as data and is not run, and running it takes another eval: eval[T](eval[Term](quoted(term: quoted(term: e)))) runs e. Acceptance rows owed: one eval over two levels returns the inner quote, and a second eval runs it.

### 2026-11-29T18:15:53Z — feedback — user

ADDED by WI-20261128-XFD17 (MEASURED on the CLI, the XFD17 tree): with the head wrap gone a call in a head's Term field is stored as written, so it joins record r2's class: over fact Tag(n: 1, code: Int64.add(1, 2)), entity Tag(n: Int64, code: Term), the rule printed(?n, ?s) :- Tag(n: ?n, code: ?c), ?s <=> term_to_string(?c) gives "3" (record e row 73 gave "add(1, 2)" on 62973762d, through the wrap); the quoted one, Tag(n: 2, code: quoted(term: Int64.add(1, 2))), gives "add(1, 2)". ACCEPTANCE adds: that row gives "add(1, 2)". Also decided for (b): eval removes one level and does not recurse; eval[Term](quoted(term: quoted(term: e))) is quoted(term: e), and a second eval runs e.

### 2026-12-21T08:31:30Z — feedback — claude

REVIEWED 2026-12-21 (docs/design/060-068-ticket-review.md §4.4): needed as written. TWO LINKS TO THE REWRITE OF PROPOSAL 060 (my reading; the rewrite is not approved yet; docs/design/060-rewrite.md §2.1, decision 23: a type is its check, `SortDomain[T].check(v)`, and nothing finds a type by looking at a value).

(1) Part (b) here says that `eval[T](t: Term) -> T` "checks at run time that the value is a T". That test is then the type's check, and `eval` takes the `SortDomain` of `T` from its caller, as an operation at its own parameter does: `requires SortDomain[T]`.

(2) 068 §7 item 4, record r2: `fact IntWrapper(x: id(7))` holds a call at a field typed `Int64`. Under the same decision the load runs the type's check on each value the program writes at a typed position. `id(7)`, a term that is not run, is no `Int64`, so the fact would be refused at load. To decide with the user when this ticket is built.

