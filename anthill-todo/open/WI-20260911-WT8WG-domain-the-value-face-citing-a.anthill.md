## Attributes

- id: WI-20260911-WT8WG-domain-the-value-face-citing-a
- created: 2026-09-11T10:03:05Z

- status: Open
- status_agent: claude
- status_at: 2026-09-12T03:35:55Z

- acceptance: cargo-test, scaland-sbt-test

- depends_on: WI-20260911-RS2G4-type-args-a-call-site-bracket, WI-20261115-YR3N7-a-typed-column-s-domain-check, WI-20261127-V69PS-proposal-077-a-spec-s-rule

## Description

DOMAIN: the VALUE face — citing a sort's domain as a relation value.

WI-743 delivers §2.2's GOAL face only: a typed relational head reads the derived
`anthill.kernel.domain_member` relation as an appended body goal, and an explicitly built
goal answers the same rows (pinned by
`wi743_finite_domain_test::an_explicit_member_goal_answers_what_the_typed_head_does`).
What it does NOT deliver is the VALUE face — `Colour.domain` cited BY NAME as a
`Relation[…]`, the way WI-714 lets a rule be cited and `takeN`/`where`-d.

THE BOUNDARY WAS STATED DELIBERATELY, not skipped: the 2026-09-11 implementation review
records that `Colour.domain` over ground facts would type as `Relation[Unit]`, not
`Relation[Colour]`, and warned against delivering the value face BY ACCIDENT through a
rule-shaped derivation, which reopens the typed-column and self-call questions. WI-743
derives CLAUSES under ONE kernel functor rather than per-sort `<Sort>.domain` relations,
so there is no `Colour.domain` name to cite at all today — the citation has to be
designed, not merely enabled.

THREE QUESTIONS TO SETTLE FIRST, none of which WI-743 answers:
  1. WHAT IS CITED. A per-sort name (`Colour.domain`) is what §2.2's prose suggests and
     what WI-714's dotted machinery already resolves, but the derivation is deliberately
     ONE clause set on one functor — that is what lets `domain_member(?h, ?T)` inside the
     `List` clause dispatch on whatever `?T` binds to. A per-sort face would be a
     projection of it, not a second definition.
  2. WHAT IT TYPES AS. `Relation[(x: Colour)]`, presumably — and for a PARAMETERISED sort
     the citation has to carry the type argument (`List[T = Letter].domain`?), which is a
     surface question 052 has not been asked.
  3. WHAT IT DOES WHEN THE DOMAIN IS INFINITE. `takeN` is fine; draining raises. That is
     WI-737's existing route and needs driving, not building.

ACCEPTANCE: `let c = Colour.domain` (or whatever (1) settles) types as a Relation over
Colour and `c.takeN(5)` answers 3 rows; the same citation over `List[T = Letter]` answers
its cap and does not hang; a full drain of an infinite domain raises
`Error[RelationFloundered]` rather than materializing a row. The GOAL face is unchanged —
`wi743_finite_domain_test` keeps its counts.

## Changes

### 2026-09-11T11:12:10Z — feedback — claude

MEASURED 2026-09-11 (session with user), on the delivered tree at 1eb89144. Nothing built; every
number below is from a probe that was then reverted.

1. THE THREE ACCEPTANCE BEHAVIOURS ALREADY WORK AT THE GOAL FACE, so this ticket is about a NAME,
not about new resolution. Hand-write the projection this ticket would derive and cite it:

    sort Colour { entity red, entity green, entity blue
                  rule dom(?x: Colour) :- true }
    operation howMany() -> Int64 effects Error = length(Colour.dom.takeN(5))

  `Colour.dom.takeN(5)` = 3; `Colour.dom.head.x` TYPES as `Colour`; the same shape over
  `List[T = Letter]` answers its cap (5 of 5) and does not hang; over `String` (no derived domain)
  the drain RAISES `Error[RelationFloundered]` — WI-737's route, driven, not built. So question (3)
  is answered: nothing to build.

2. THE TYPE MUST TRAVEL AS AN **OPERATION** TYPE ARGUMENT, and that is a measurement, not a
preference. Two channels were tested:
  * an OPERATION type parameter is readable as a VALUE in the body at run time — WI-708's channel,
    still live;
  * a SORT type parameter is NOT. `sort Box[T] { operation selfType() -> Type = Box[T = T] }` called
    as `Box[T = Letter].selfType()` returns the dangling `Box[T = Box.T]`, not `Box[T = Letter]`.
  So a per-sort derived MEMBER (rule or operation) cannot serve a parameterised sort, whatever it is
  named. This kills the cheap shape and answers questions (1) and (2) together.

3. A PER-SORT DERIVED RULE CANNOT CARRY THE TYPE EITHER, for a second, independent reason: a rule
citation's query is built from the clause HEAD alone (`eval::build_relation_value` →
`pattern_query(head(fresh cols))`), and the generated member goal is fixed at TYPING time. Bracket
type args on a citation parse and are validated (WI-839) but reach no clause. So `List[T = Letter].domain`
has no channel even if the generator were emitted.

4. THE GENERIC-OPERATION SHAPE TYPES TODAY WITH ZERO TYPER CHANGES. Declared and loaded clean:

    operation dom[T]() -> Relation[T = (x: T), E = {Error}]
    length(dom[Letter]().takeN(5))                          -- List[T = Letter]
    dom[T = List[T = Letter]]().head.x                      -- List[T = Letter]

  Both the named (`dom[T = X]()`) and positional (`dom[X]()`) spellings load. The runtime seam is the
  established `where`/`where_run`, `project`/`project_run` split: a host-backed
  `domainOfType[R](t: Type) -> Relation[T = R, E = {Error}]` taking the type as a VALUE, with
  `operation domain[T]() -> Relation[T = (x: T), E = {Error}] = domainOfType(T)` reading `T` back
  through WI-708. Measured to load clean; the builtin itself is ~20 lines over
  `build_logical_query_value("pattern_query", domain_member(?x, t))`.
  TRAP: a member of `Relation` may NOT name its type parameter `T` — it collides with the sort's own
  and is a loud load error naming 058 §4.2 rule 1.

5. NAMING IS STILL OPEN, and the spec constrains it: kernel-language.md §5.3 already says a `domain`
in a sort's scope that is not a 2-ary relation of the member shape — "a field named `domain`, an
OPERATION" — is NOT the sort's domain. So a per-sort member spelled `domain` would contradict §2.2 as
written, and `<Sort>.domain` is already taken by the hand-written 2-ary hook. Options left open:
`Relation.domain[Of = Colour]()` alone, or that plus a loader arm making `Colour.domain` /
`List[T = Letter].domain` sugar for it (today both are a loud error in a VALUE position, and the
LOGICAL position keeps the name unchanged per WI-20260901-719FJ, so the arm is purely additive).

6. A WI-743 FINDING, FOUND WHILE ANSWERING THIS TICKET'S QUESTION (2) — `bound_names_a_determinate_type`
(typing.rs) STATES ONE REASON FOR THREE ARMS AND IT FITS ONLY ONE.
  Its doc says "TWO ways it cannot, and they are one defect: the goal would carry an UNBOUND type,
  which unifies with every derived clause head and enumerates types." CENSUS, by instrumenting each
  false return: across the whole `wi743_finite_domain_test` suite only the `Term::Ref` arm ever fires —
  8 times, always `anthill.prelude.List`. The `Term::Var` arm and the nullary-`Fn` arm fire ZERO times
  there, and zero across full loads of classic-mini, github-todo and anthill-todo. And the arm that
  does fire has the OTHER failure mode: `domain_member(?w, Ref(List))` matches no derived head
  (`List[T = ?T]`) and `domain_leaf` refuses because `has_domain_member(List)` — so the goal FAILS and
  a row is LOST, which is what `a_bare_parameterised_bound_still_answers_its_bound_value` measured.
  The "enumerates types" reason belongs to the RECURSIVE arm (`List[T = List]`) alone.

7. AND THE FRESH-TYPE-VARIABLE REPAIR RE-MEASURED — the user's direction, BUILT and run rather than
inherited from WI-743's rejection. Bare parameterised sort references in the bound re-applied with
fresh vars at every depth (`List` becomes `List[T = ?fresh]`):

    clause                                        today          fresh vars
    anylist(?w: List) :- true                     1 all / 0 def  20 / 2   (cap; 200 at cap 200)
    nest(?w: List[T = List]) :- ?w <=> [[a()]]    1 / 1          20 / 1
    sig_bare(?w: List) :- ?w <=> [a()]            1 / 1          20 / 1   (178 at cap 200)
    par_bare(w: List) :- w <=> [a()]              1 / 1          20 / 1
    parm(?w: List[T = Letter]) — control          1 / 1          1 / 1

  THE SHAPE IS NOT WHAT THE RECORDED REJECTION IMPLIES, and that is the part worth keeping. It is not
  20 wrong rows. Row 0 is `definite=true, residual=[]` — THE CORRECT ANSWER, and the fresh var IS set
  from the body: `?w <=> [a()]` binds the element, the `Letter` clause head binds `?fresh := Letter`,
  decided, nothing pending. What follows is an UNDECIDED TAIL, and the residuals name its cause:

    row 1  residual=[domain_leaf(a, ?_)]
    row 2  residual=[unify(a, ho_apply[predicate = ?_, args = nil, …]), domain_leaf(?_, Term)]
    row 3  residual=[… , domain_leaf(?_, Term)]
    row 5  residual=[… , domain_leaf(?_, Term), domain_leaf(?_, Symbol), domain_leaf(?_, Term)]

  A FREE TYPE ARGUMENT MAKES EVERY DERIVED CLAUSE IN THE KB A CANDIDATE. After the right branch
  succeeds, backtracking enters the catch-all (`domain_leaf(a, ?_)`, `?T` still free → delay) and then
  every OTHER sort's derived domain — the stdlib's `Term`, `Symbol`, `String` are named in the
  residuals by their own constructors (`ho_apply`). Those alternatives do not FAIL, they PARK. The
  tail is therefore bounded by the KB's derived-domain population, not infinite: `sig_bare` — a clause
  whose body binds its one variable outright and can have AT MOST ONE row — terminates at 178
  solutions, 1 definite and 177 undecided. Under `Relation` that means `takeN(1)` is right and
  `takeN(2)` RAISES.
  RULED OUT as the cause: the catch-all's delay is not it on its own. Making `domain_leaf` return
  `Failure` instead of `delay()` for an unbound `?T` leaves the count at 20/1 — measured.

8. SO THE REPAIR THE FRESH-VAR DIRECTION NEEDS IS A GUARD ON THE DERIVED CLAUSES' **TYPE ARGUMENT** —
the type is an INPUT, not an OUTPUT — with the (in, out) mode READING it instead of choosing it: where
the value is bound and the type is free, the type is functionally determined by `value_type_term`
(WI-578, which `domain_leaf` already calls through `type_bound_verdict_view`), so it should be bound
deterministically rather than guessed by opening one choice point per derived domain. With that,
`bound_names_a_determinate_type` could shrink to one honest rule instead of three arms with one
reason. NOT IN THIS TICKET's scope — it is WI-743's — and it does NOT unblock this one either:
even with fresh variables `List.domain` cited paren-less means "lists of SOMETHING", never
`List[T = Letter]`, because of (3).

### 2026-09-11T11:18:27Z — feedback — claude

CORRECTION to items 2, 4 and 5 of the entry above, from the user (2026-09-11): "we should have no
one type argument for all, we should have zero type arguments for Colour, one for List, two for
Stream or Pair."

THE SINGLE-`[T]` OPERATION IS THE WRONG ARITY, and that is the point. `Relation.domain[Of = X]()`
takes ONE type argument whatever the sort is, because it passes the WHOLE type as that argument. The
domain of a sort takes the SORT'S OWN parameters: none for `Colour`, one for `List`, two for `Pair` /
`Stream`. Written with the receiver's own brackets that arity is right BY CONSTRUCTION and no new
naming rule is invented:

    Colour.domain                 -- Relation[(x: Colour)]
    List[T = Letter].domain       -- Relation[(x: List[T = Letter])]
    Pair[A = X, B = Y].domain     -- Relation[(x: Pair[A = X, B = Y])]

MY EARLIER CONCLUSION (item 2, "this kills the cheap shape") WAS WRONG. A sort type parameter not
reaching the body does not kill the per-sort member — it NAMES A MISSING CAPABILITY, and the
capability is general rather than anything to do with `domain`.

MEASURED 2026-09-11, the gap in both halves:

  * TYPING. A receiver bracket on a sort-member call is parsed and VALIDATED against the sort's
    declared parameters, and then IGNORED.

        sort Box[T] { entity box(v: T)
                      operation empty() -> Option[T = T] = none() }

        operation p8() -> Option[T = Letter] = Box[T = Int64].empty()   -- LOADS CLEAN
        operation p9() -> Option[T = Letter] = Box[W = Int64].empty()   -- LOUD: "`Box` has no type
                                                                        --   parameter named 'W'"

    So the bracket's VALUE is dropped: with nothing else carrying `T`, the return type's `T` is
    pinned by the EXPECTED type instead, and `Box[T = Letter].empty()` types as whatever the context
    wants. CONTROLS, both run: with an ARGUMENT carrying the parameter the pin does happen
    (`Box.mine(b)` with `b: Box[T = Letter]` is refused against a declared `Box[T = Int64]` return
    WITH NO BRACKET AT ALL — so the pin in that case is the argument's, not the bracket's), and a
    bracket CONFLICTING with such an argument is refused loudly. The bracket is therefore read where
    something else already decides, and dropped where it is the only source — which is exactly the
    nullary case a derived `domain` would be.

  * EVAL. The frame type-arg channel (WI-272/WI-708) is written ONLY for the OPERATION's own type
    params — `typing.rs`'s `set_resolved_type_args` is guarded by `if !op.type_params.is_empty()`
    and keys each entry by the op-scoped `<ns>.<op>.T`. A SORT parameter is never written, so a body
    read of it gets a dangling `Ref(Box.T)`: `Box[T = Letter].selfType()` with
    `operation selfType() -> Type = Box[T = T]` returns `Box[T = Box.T]`, measured.

058 §4.2 RULE 1 ALREADY STATES THE RULE — "a call-site bracket binds BOTH scopes" — and the loader
enforces only its COLLISION half: an operation type parameter that shadows its enclosing sort's is a
loud load error naming that rule. The BINDING half is not delivered for the sort scope, at either
level. So this is one capability with two sites, owed independently of `domain`.

WHAT THE VALUE FACE THEN IS, with that capability in hand: derive per sort, beside the
`domain_member` clause and in the `<Sort>.induction` idiom (a symbol scoped to the sort, `load.rs`'s
`emit_induction_rule`), an OPERATION

    <Sort>.domain() -> Relation[T = (x: <SelfType>), E = {Error}] = domainOfType(<SelfType>)

where `<SelfType>` is `Colour` for a non-parameterised sort and `Box[T = T]` for a parameterised one
— the same term `load::domain_self_type` already builds for the derived clause head, so the two
readings of one parameter list cannot disagree. `domainOfType(t: Type)` is the host seam (the
established `where`/`where_run`, `project`/`project_run` split), building
`pattern_query(domain_member(?x, t))` with one column `x`. It must be an OPERATION and not a rule,
for item 3's reason: a rule citation's query is built from the clause head alone and no type
argument reaches a clause.

SPEC CONSEQUENCE TO SETTLE: kernel-language.md §5.3 currently says a `domain` in a sort's scope that
is not the 2-ary member relation — "a field named `domain`, an OPERATION" — is NOT the sort's domain.
That sentence was written to exclude a USER's unrelated operation; a DERIVED `<Sort>.domain()`
operation is the value face of the very relation it describes, so the sentence needs rewording rather
than the design changing. Flagged, not decided.

### 2026-09-11T21:18:38Z — feedback — claude

IMPLEMENTATION PLAN (claude, 2026-09-11, session with user). Supersedes the two entries above
where they differ; every "today" figure below was driven on the current tree (5856c5cc) with the
built CLI, and nothing was built. The user's rule that governs the whole plan: THE AUTHOR WRITES
NO DOMAIN EXPRESSION, EVER. The author writes a sort; the loader derives its domain; a typed head
reads it (goal face, WI-743); and a citation reads it (value face, this ticket). Both faces are
generated. The operation-plus-host-builtin direction of the two entries above is DECLINED: it is
not what proposal 060 specifies (a MEMBER RELATION named `domain`), it is not what 052 cites (a
rule reference IS a `Relation`), and it needed the author to meet a builtin.

0. THE SHAPE, IN ONE EQUATION (the user's, 2026-09-11):

    Colour.domain(?x)  ==  anthill.kernel.domain_member(?x, Colour)

  The kernel relation is 2-ary and type-indexed: one clause per sort, the type as the second
  argument (WI-743). A sort's `domain` is the 1-ary PROJECTION of it at that sort, and it is a
  MEMBER RELATION of the sort, so 052 cites it by name and the whole Stream API follows:

    sort Colour { entity red  entity green  entity blue }     -- the author writes THIS
    Colour.domain            -- Relation[T = (x: Colour), E = {Error}]   (derived, not written)
    Colour.domain.takeN(5)   -- 3 rows, every one definite

  The loader derives, in the sort's own scope and at the same drain that emits the kernel
  clause, exactly the clause a typed head would have been: `domain(?x) :- true` with the bound
  `x: Colour` installed. From there NOTHING IS NEW: the typer sweep already prepends the
  conformance goal and appends the member goal to every bound clause
  (`install_typed_head_domain_goals`), and the 052 arm already resolves `Sort.rule` on a sort
  symbol to a relation value (`check_bare_ref` -> `relation_reference_type`, eval
  `build_relation_value`). MEASURED on the delivered tree with a WRITTEN twin named `dom`
  (entry of 11:12 above, item 1): `Colour.dom.takeN(5)` = 3, `Colour.dom.head.x` types as
  `Colour`. The plan makes the loader write that twin, under the name 060 gives it.

1. WHAT PROPOSAL 060 §2.2 ALREADY SPECIFIES, AND THIS PLAN KEEPS UNCHANGED:
  * derived for any sort with constructors, one clause, type as the second argument;
    finiteness decides only whether the stream ends; base constructors first, recursive
    positions first — all delivered by WI-743 and untouched here;
  * conformance goal prepended, member goal appended (untouched);
  * domain-defining, not a generator hint: both modes read a sort's domain (kept — the value
    face reads the SAME clauses through the same appended goal, so the three readers — mode
    in, mode out, citation — cannot disagree);
  * a sort with no constructors keeps §2's ladder (kept; see 3.4);
  * abstract T does not enumerate (untouched; NAR1X);
  * `Bool` (5TK6B) and two-recursive-position fairness (09E6M) stay where they are.

2. CHANGES TO PROPOSAL 060 — TO DECIDE WITH THE USER BEFORE BUILDING. Each is a text change
   plus the code that makes the text true; my recommendation is stated with each.

  (A) THE GENERATED GOALS HAVE NO SURFACE SPELLING, AND THE KERNEL DECLARES THEM IN SOURCE.
      §2.2 says "`domain(?x, T)` dispatches to a member relation T defines, named `domain`",
      and its delivery note records "one notion, two functors" (`anthill.kernel.domain` the
      conformance builtin, `anthill.kernel.domain_member` the relation). MEASURED TODAY, and
      this is the inconsistency to close: after `import anthill.kernel.*`, `domain`,
      `domain_leaf`, `find_dictionary` and `push_and` all RESOLVE from a user rule body, while
      `domain_member` "names nothing" — not by policy but by WHEN it is minted
      (`domain_member_symbol`, defined at the end of the load batch in
      `derive_domain_member_clauses`, after every body in the batch has resolved; the CLI
      loads stdlib and user files as ONE batch). And a hand-written `domain(?x, Colour)`
      goal is worse than reachable: in mode (out) it answers a conditional residual (the
      builtin cannot generate), and in mode (in) — `r(red)` — it trips
      `debug_assert!(false, "the bound operand is not a type term")` at resolve.rs:6064,
      an ABORT in a debug build and a resolver Error in release. So the writable name is the
      half that cannot generate, and it crashes.
      RECOMMENDED TEXT: "`domain_member` and the conformance goal are the compiled form of a
      typed head. Neither has a surface spelling: a source goal on either functor is a load
      error. The only surfaces are the annotation `?x: T` (input) and `<Sort>.domain`
      (output)." RECOMMENDED CODE: (i) declare `rule domain_member(?x, ?t)` body-less in
      `stdlib/anthill/kernel/kernel.anthill` — 061's declaration form, so the predicate exists
      from the stdlib's pass 1 and the derivation CONTRIBUTES CLAUSES to a declared predicate
      instead of minting a name at the drain (the user's question "why late minting"; the
      answer WI-743 gave — "a surface declaration would let code capture the name" — was not
      applied to `domain` or `domain_leaf`, so it protected nothing); delete
      `domain_member_symbol`. (ii) Refuse, at the rule-body goal resolution site
      (`undefined_rule_body_goal_message`'s neighbour in load.rs), a SOURCE goal whose functor
      is one of the three generated-only kernel functors, with a message naming the typed
      head as the spelling. A three-entry set on the KB, populated at bootstrap; the typer's
      generated nodes never pass through that site. (iii) The resolve.rs:6064 assert becomes
      unreachable from source and stays an internal invariant. ALTERNATIVE, if you prefer the
      goals writable: leave (ii) out and make 6064 a plain Error — but then 060 must say the
      goals ARE writable, and the mode-(out) residual of a written `domain(?x, T)` becomes a
      documented trap. I recommend the refusal.

  (B) THE HAND-WRITTEN OVERRIDE TAKES THE VALUE FACE'S SHAPE: 1-ARY, `domain(?x)` IN THE SORT
      BODY. §2.2 today: "a relation `domain(?x, T)` in the sort's body". With a derived 1-ary
      `<Sort>.domain`, a sort that also writes the 2-ary form would hold two arities under one
      name — 052's citation builds its query from the FIRST clause's head shape and would
      answer through whichever loaded first, and one-arity-per-predicate (WI-6WVJB) would
      later refuse it. RECOMMENDED TEXT: "Any sort may write its own domain as a 1-ary
      relation `domain(?x)` in its body; it then IS the sort's domain — the value face is that
      relation, and the kernel's `domain_member(?x, S)` forwards to it." A 2-ary `domain` in a
      sort body becomes a LOUD load error naming the 1-ary spelling (it was WI-743's own
      spelling for one day; three test fixtures write it, no corpus file does). The
      parameterised hand-written domain stays refused (unchanged). Cost: the loader hook's
      arity filter (`pos_arity: 2` -> 1), the forwarding clause (`domain_member(?x, S) :-
      S.domain(?x)`), the "second argument is neither" refusal retired, and one sweep rule (3.3).

  (C) PARAMETERISED SORTS: THE VALUE FACE IS REFUSED UNTIL WI-5G28A, LOUDLY, AT LOAD.
      `List[T = Letter].domain` needs the citation's type argument to reach the clause. A rule
      citation's query is built from the clause head alone (`build_relation_value`), and
      RS2G4 delivered the receiver-bracket binding for OPERATION members only; the rule half is
      5G28A. MEASURED TODAY: a written `rule dom(?x: Wrap[T = T]) :- true` inside
      `sort Wrap[T]` cited as `Wrap[T = Colour].dom.takeN(5)` AND as bare `Wrap.dom.takeN(5)`
      both LOAD CLEAN — the bracket is validated and dropped, the bound is a type variable so
      the sweep skips the member goal, and the citation can only flounder at the drain. That
      is a silent typing acceptance. RECOMMENDED: derive NO value face for a parameterised
      sort, and make the citation a load error that names 5G28A; add to 5G28A's acceptance
      "lifting this refusal: `List[T = Letter].domain.takeN(5)` answers 5, bare `List.domain`
      stays refused (names no element type)". The goal face for parameterised sorts is
      unchanged (WI-743's `List[T = Letter]` rows keep their counts). ALTERNATIVE: make this
      ticket depend on 5G28A and deliver both halves at once. I recommend delivering the
      non-parameterised half now: it is the whole of map-colouring, alphabet-words' `Letter`,
      tiny-sat, and 34 of the 37 all-nullary corpus sorts.

  (D) kernel-language.md §5.3's sentence "A `domain` in a sort's scope that is not a relation
      of that shape — a field named `domain`, an operation — is not the sort's domain" stays
      TRUE and is re-anchored on the 1-ary shape. Its field case is live: `guardians.Address`,
      `github-todo.FactRef` and `FactHolds` each carry a FIELD named `domain` (census: those
      three). For them the loader derives NO value face (the name is taken), records the
      reason (the `domain_member_decline_reason` idiom), and the goal face is unaffected. A
      later author who wants both renames the field. Recommended: state it in §5.3 as the one
      case where a sort has a domain and no `.domain`.

3. THE MECHANISM — four edits, each at a site that exists.

  3.1 LOADER, the value face (`derive_domain_member_clauses`, pass 2, beside the kernel
      clause). For each job that got a kernel clause (structural or forwarded), when
      `job.params.is_empty()` and `<sort_qn>.domain` is not already bound in the sort's scope
      and no hand-written domain exists: define the Goal symbol `domain` SCOPED TO THE SORT
      (copy `emit_induction_rule`'s idiom, including its comment on why the scope is the sort
      and not `<global>` — the short name registered once in `<global>` makes every later
      sort's member unreachable), assert `domain(?x) :- true` (empty body) with
      `assert_rule_debruijn_with_nodes` into `job.domain`, then
      `install_rule_type_bounds(rid, &[(x, self_type)])` — the same installer the typed-head
      path uses at load.rs:31164 — and `set_rule_head_span(rid, <the sort's declaration
      span>)`. THE SPAN IS LOAD-BEARING: the sweep anchors a body-less clause's generated goals
      on `rule_head_span` and hits `debug_assert!(false, "a type bound on a body-less clause
      with no source head span")` without one — so `DomainMemberJob` gains the sort's span,
      collected in `exit_sort_with_body` where the parsed sort is in hand. The re-load guard is
      the existing `has_domain_member` skip: one place, both clauses.
  3.2 LOADER, the override hook (decision B): arity 1; forward as `domain_member(?x, S) :-
      S.domain(?x)`; install the bound `x: S` on every clause of a hand-written `S.domain`
      (so its citation is typed like the derived one); record S in a KB set
      `sort_domain_is_written` — read by 3.3; refuse a 2-ary `domain` in a sort body with the
      migration message; keep the parameterised refusal.
  3.3 TYPER, one rule at the sweep's existing "THE SELF-CALL TRAP has no arm here" site in
      `install_typed_head_domain_goals`: a clause of `S.domain` where S is in
      `sort_domain_is_written` gets the conformance goal and NOT the member goal — a written
      domain is never generated FROM, which is the loop the loader refuses today one level up.
      The derived `domain(?x: S) :- true` is NOT in that set and keeps its member goal, which
      is its whole body. Nothing here keys on a name the typer reads; the loader's shape
      decision is what the set records.
  3.4 KERNEL SOURCE + REACHABILITY (decision A): `rule domain_member(?x, ?t)` declared in
      `kernel.anthill`; `domain_member_symbol` deleted; the three-functor refusal at the
      rule-body goal site; the parameterised-citation refusal of (C) at the 052 arm
      (`relation_reference_type`, where the cited Goal is a sort member whose sort has
      parameters — the receiver bracket is already parsed there, RS2G4). Constructor-less
      sorts (`String`, primitives, specs) derive no `.domain` and the citation is the ordinary
      unknown-member error, which is LOUD AT LOAD where a derived-but-floundering member would
      be loud only at the drain.

4. ROWS — `tests/include/wi_wt8wg_domain_value_face_test.rs`, header naming which rows fail
   per back-out (RUN each back-out, not predicted — WI-743's header guessed three of six).
   Axes: [a] the value-face derivation (3.1); [b] the bound + span on the derived clause;
   [c] the 1-ary hook and forwarding (3.2); [d] the sweep exclusion (3.3); [e] the kernel
   declaration and the three-functor refusal (3.4); [f] the parameterised refusal; [g] the
   name-collision decline.
   (1) `Colour.domain.takeN(5)` = 3 definite rows AND a return-type row: `Colour.domain.head.x`
       accepted at `Colour`, refused at `Int64` — fails [a] (no member) and [b] (untyped
       column, or a debug abort at the anchor); (2) one-constructor sort = 1; (3) a recursive
       non-parameterised sort `Nat { z, s(p: Nat) }`: `Nat.domain.takeN(4)` = 4, and the rows
       are `z`, `s(z)`, `s(s(z))`, `s(s(s(z)))` IN THAT ORDER (asserts the value face inherits
       WI-743's fairness; a count alone passes with the order reversed); (4) hand-written
       1-ary `domain` with 2 rows on a 3-constructor sort: `S.domain.takeN(5)` = 2, the typed
       head `rule pick(?x: S) :- true` = 2, and mode (in) REFUTES the third constructor —
       fails [c]; a typed hand-written clause `domain(?x: S)` loads and answers the same 2
       (does not loop) — fails [d] by non-termination, so the row runs under a solution cap;
       (5) 052 algebra over the derived face: `Colour.domain.where(lambda c -> eq(c.x, red()))`
       = 1 — shows a real `Relation`, not a special case; (6) explicit vs derived agree:
       the 060 §2.2 colouring rule's 6 rows equal a join over six `Colour.domain` citations
       filtered by the nine inequalities — or, cheaper, `wi743_finite_domain_test` keeps every
       count (the goal face is untouched; state it in the header as passing either way BY
       DESIGN); (7) a source goal `domain(?x, Colour)` / `domain_member(?x, Colour)` after
       `import anthill.kernel.*` is a LOAD ERROR naming the typed head — fails [e]; this row
       is the control for the resolve.rs:6064 abort, which is unreachable once it passes;
       (8) `List[T = Letter].domain` and bare `List.domain` are load errors naming 5G28A —
       fails [f] (loads clean today, measured); (9) a sort with a field named `domain`:
       no member derived, decline reason readable, the field still resolves as a field,
       goal face over that sort still enumerates — fails [g] by a merged-kind symbol (the
       WI-926 `define` merge); (10) `String.domain` is a load error (unknown member);
       (11) re-loading the same file into a KB does not duplicate `Colour.domain`'s clauses
       (`Colour.domain.takeN(9)` still 3). Plus the three wi743 hand-written fixtures
       rewritten to the 1-ary spelling, and `map-colouring`'s `main` gaining one line that
       cites `Colour.domain` (README sentence: the sort is the domain, and the domain is a
       value).
   Acceptance: full workspace suite green via `rustland/scripts/test.sh`; `/code-review` run
   on a restored tree; scaland: no `Relation` surface exists there (grep: nothing), so
   `sbt test` must simply stay green — nothing to port.

5. DOCS. Proposal 060 §2.2: the value-face bullet (the equation in §0, "derived, never
   written"), decisions A–D as adopted, the delivery note's "two functors" reworded as
   internal; §5.3 of kernel-language.md: the `<Sort>.domain` member beside `induction` under
   the sort's derived members, the reworded "not the sort's domain" sentence, the no-surface-
   spelling rule; `docs/design/060-implementation.md` §0 row and §7 ("The VALUE face" moves
   from NOT delivered to delivered, with the parameterised residue named 5G28A); proposal 052
   §Naming one sentence (a derived member relation is cited like any rule; OQ2's bare
   `Sort.rule` arm is what serves it) and OQ4 (a declaration/derived relation does not join
   the dispatch surface — confirmed by this: it is a rule); this ticket's acceptance line
   "a full drain of an infinite domain raises `Error[RelationFloundered]`" is CORRECTED: an
   infinite derived domain is a lazy stream and a `Relation` has no full drain (no `collect`,
   052); floundering belongs to a constructor-less sort, which under this plan has no
   `.domain` to drain.

6. NOT IN SCOPE, each with its owner: the parameterised value face (5G28A, decision C);
   `Bool.domain` (5TK6B); fairness for two recursive positions (09E6M); abstract T (NAR1X);
   the general "receiver bracket on a rule citation" binding (5G28A) — this plan only
   REFUSES it where it would otherwise be silent.

7. MEASUREMENTS THIS PLAN RESTS ON, all today, all reverted: the five-name resolution table
   in (A); the mode-(out) residual and the mode-(in) abort of a written `domain(?x, Colour)`;
   `anthill.kernel.domain_member` unreachable bare, qualified, by named import, by wildcard
   import and as a rule-body goal; `Wrap[T = Colour].dom` and `Wrap.dom` loading clean; the
   field-named-`domain` census (3 sorts); `Colour.dom.takeN(5)` = 3 typed `Colour` (entry of
   11:12, item 1, on 1eb89144); `rule_ids_by_qn` / `cites_a_relation` serving a derived
   sort-scoped Goal exactly as they serve `<Sort>.induction`.

### 2026-09-11T23:42:39Z — feedback — claude

DELIVERED (claude, 2026-09-11, session with user): the VALUE face for a sort with NO TYPE
PARAMETERS, per the user's scope call. The parameterised half is refused loudly and named
to WI-20260911-5G28A.

THE EQUATION, unchanged from the plan:

    Colour.domain(?x)  ==  anthill.kernel.domain_member(?x, Colour)

    sort Colour { entity red  entity green  entity blue }   -- the author writes THIS
    Colour.domain            -- Relation[T = (x: Colour), E = {Error}]  (derived)
    Colour.domain.takeN(5)   -- 3 rows, every one definite

DRIVEN — `tests/include/wi_wt8wg_domain_value_face_test.rs`, 17 rows, all calling the
operation and asserting the value: `Colour.domain.takeN(5)` = 3; a one-constructor sort =
1; `Nat.domain.takeN(4)` = the depths [0, 1, 2, 3] IN ORDER (the value face inherits
WI-743's fairness; a count alone passes reversed); `Colour.domain.head.x` evaluates to
`red()` AND is refused against an `Int64` return; `Colour.domain.where(λ)` = 1;
hand-written 1-ary = 2 rows at the citation AND at the typed head AND mode (in) refutes the
third constructor; the annotated hand-written clause answers 2 without looping;
`domain_member(?x, Colour)` written in a rule body = 3 definite; a written
`domain(?x, Colour)` in mode (in) holds and refutes at `Int64`; both parameterised
citations refused naming 5G28A while `List` KEEPS its derived member clause; a sort with a
`domain` FIELD gets both; `String.domain` is an unknown-member error.

DECISIONS, as the user settled them:
  (A) `domain_member` is WRITABLE — the user's call ("better yes"). NO source-goal
      refusal was added; `domain`, `domain_member` and `domain_leaf` all stay writable.
      Declared in `kernel.anthill` (061's body-less form) and pre-declared in
      `register_prelude`; the late `domain_member_symbol` mint is deleted.
      CORRECTION TO THE PLAN, measured: the SOURCE declaration is not what supplies the
      name. Backing it out fails NO row — `register_prelude` is the channel, as it is for
      `push_choice`/`and`/`or`/`cut`, and it has to be, because 36 tests build a bare
      `KnowledgeBase::new()` + `register_prelude` KB with a user sort in it. Stated in the
      test header and in both comments rather than left to be credited to the wrong guard.
      Making the goal reachable also made `resolve.rs:6064`'s `debug_assert!(false, "the
      bound operand is not a type term")` reachable from source — MEASURED as an abort.
      `builtin_type_domain` now reads a non-splice carrier through the VIEW, which is what
      `builtin_domain_leaf` already did; the generated path keeps its own arm unchanged.
  (B) a written `domain` is 1-ARY. The 2-ary spelling is a load error naming the 1-ary one;
      the "second argument is neither" refusal and the variable-spelling row are retired
      with it (three wi743 fixtures migrated; no corpus file wrote it).
  (C) parameterised → refused at load, naming 5G28A. The user confirmed the refusal.
  (D) CORRECTED BY MEASUREMENT: a FIELD named `domain` is NOT a collision. `sort Thing {
      entity Thing(domain: Colour) }` beside a relation `domain` in the same scope loads
      clean, `Thing.domain.takeN(9)` = 3, and `Thing(domain: red()).domain` still reads
      `red()` — a field is reached through its entity's field table, never through this
      symbol. So `guardians.Address` and github-todo's `FactRef`/`FactHolds` all KEEP a
      derived value face and no `_domain` fallback is needed (the user raised that
      possibility; it turned out to have nothing to fall back FROM). §5.3's live case is
      an OPERATION or a const named `domain`. The plan's row (9) predicted a merged-kind
      collision and was wrong.

TWO THINGS THE PLAN DID NOT ANTICIPATE, both found by running:
  * THE NAME MUST BE MINTED IN PASS 1, not at the derivation's drain. The clause cannot
    move earlier (the drain exists so a bare parameterised field type can be repaired), but
    a CITATION is lowered during the item walk — `try_identifier_dot_call` asks whether
    `Colour.domain` denotes anything. With the whole derivation in place and the name
    minted only at the drain, EVERY citation failed as *unknown functor*. So
    `mint_domain_value_face_name` runs from `DefinePass::exit_scope` (and the
    free-standing-entity arm), and the drain contributes the clause to it. The two are
    separate back-out axes ([a] withholds the clause, [f] the name) and neither is
    redundant.
  * THE SELF-CALL TRAP MOVED TO THE TYPER. At the 2-ary spelling the self-annotation was
    redundant, so WI-743 could refuse it for free; at the 1-ary spelling
    `rule domain(?x: S) :- …` is the natural thing to write. The sweep now gives a clause
    of a WRITTEN `S.domain` the conformance goal and NOT the member goal.

`/code-review` (high) RAISED SIX; THREE WERE REAL, ONE WAS REAL BY A DIFFERENT MECHANISM,
TWO DISSOLVED. Each was MEASURED before being believed, and each repair has its own row:
  * THE MINT SHADOWED THE KERNEL GOAL — the serious one, and my defect. `define` inserts
    the SHORT name into the scope's `locals`, and `resolve_in_scope` reads locals before
    imports, so a minted `domain` sat in front of `anthill.kernel.domain` for every rule
    body written INSIDE that sort. MEASURED: `rule mine(?x) :- domain(?x, Colour)` written
    in `sort Colour` was a LOAD ERROR — which is the opposite of the writability the user
    asked for. Now `define_qualified_only` (WI-422's API, for this exact leak); the
    citation is a qualified lookup and loses nothing. Row:
    `the_minted_name_does_not_shadow_the_kernel_goal`.
  * A `domain` AT AN UNRECOGNISED ARITY DECLINED IN SILENCE. The ladder knows 1-ary and
    2-ary; a bare nullary or 3-ary one fell through to a bare `return`. MEASURED: a 3-ary
    `domain` loaded clean, the goal face answered the sort's 3 rows, and BOTH decline
    records were `None` — invisible in every count. Now recorded with the arity found and
    the spelling expected. Row: `a_domain_at_an_unrecognised_arity_declines_readably`.
  * `rule_defines_sort_domain` DID NOT CANONICALISE while its caller's other half
    (`sort_domain_is_written`) did, so a sort ALIAS could pass one test and fail the
    other — the self-call exclusion skipped, and the loop it exists to cut closed through
    the forwarding clause. One `canonical_sort_sym` call.
  * THE WRITTEN-BOUND FINDING WAS REAL BUT NOT AS STATED, and this is the part worth
    keeping. The reviewer predicted a bound carrying a type variable would HOLD
    unconditionally. Driven with `?x` bound first (so the unbound-value delay could not
    stand in), it REFUTED: 0 rows, against a ground control at 1 definite and a wrong-type
    control at 0. Also wrong — WI-067 says an open variable gets no verdict, refutation
    included — and it is MY regression, since that shape was a loud abort before this
    ticket. Repaired with a carrier-neutral `view_has_type_variable` beside the new arm
    rather than by widening `type_is_undetermined`, whose `Value::Term` arm WI-743's own
    review measured as load-bearing. Row:
    `a_written_bound_carrying_a_type_variable_suspends`, with both controls.
  * The `by_qualified_name`-vs-`locals` guard asymmetry DISSOLVED with the
    qualified-only mint: `define_qualified_only` is idempotent on the qualified name,
    which is the question the guard already asked.
  * The §5.3 staleness check came back clean — it already says `domain(?x)`, and the
    remaining "2-ary" mentions are the KERNEL relation, correctly.

NINE BACK-OUTS, each RUN over both files and recorded in the test header:
[a] the derived clause → 6; [b] its BOUND → 5 (and the count moves: 1 row, not 3);
[b2] its SPAN → the BINARY ABORTS, 0/33 (the sweep's own debug_assert); [c] the 1-ary hook
→ 2, one per file; [d] the sweep exclusion → exactly 1; [e] the source declaration → 0,
stated above; [f] the pass-1 mint → 6, the same rows by a different mechanism; [g] the
carrier-neutral read → 1, an abort; [h] the parameterised diagnostic → 1 (still refused,
message lost).

THIS TICKET'S OWN ACCEPTANCE LINE IS CORRECTED. "A full drain of an infinite domain raises
`Error[RelationFloundered]`" has no referent: an infinite derived domain is a lazy stream
and a `Relation` has no full drain (no `collect`, 052). Floundering belongs to a
constructor-less sort — which under this design has no `.domain` to drain at all, so its
citation is an unknown-member error at LOAD.

DOCS: kernel-language.md §5.3 (the value face, the parameterised refusal, the reworded
"not the sort's domain" sentence, the 2-ary→1-ary written form) and the derived-members
list beside `induction`; proposal 060 §2.2 (the equation, decisions A–D, the 1-ary written
form, the never-generated-from rule); docs/design/060-implementation.md §0 row and a new
§7.1; proposal 052 §Naming plus OQ2 settled in the affirmative (a derived member relation
is reached ONLY through the bare-qualified arm). The plan named an "OQ4" about the dispatch
surface — no such open question exists in 052; nothing was invented in its place.
`examples/classic-mini/map-colouring` now cites `Colour.domain` in `main` and the README
says why.

SCALAND: no domain derivation exists there (grep: nothing), so there was nothing to port;
its tests DO parse `stdlib/`, so the kernel declaration had to parse under fastparse too.

NOT IN SCOPE, each with its owner: the parameterised value face and the general
receiver-bracket-on-a-rule-citation binding (5G28A); `Bool` (5TK6B); two-recursive-position
fairness (09E6M); abstract T (NAR1X).

### 2026-09-12T03:35:40Z — feedback — claude

BACK TO OPEN (user's call, 2026-09-11). The NON-PARAMETERISED half is landed and committed
(f834389c); what keeps this ticket open is its OWN acceptance line, one clause of which this
delivery does not meet and cannot meet as written:

    "the same citation over `List[T = Letter]` answers its cap and does not hang"

That is not merely undone. This delivery installs a LOAD ERROR for it, naming
WI-20260911-5G28A. So filing the ticket Delivered would have recorded an acceptance clause
the shipped code refuses — the shape this project's own rule warns about, where a ticket reads
as done and its stated criterion is unmet. I had corrected only the THIRD acceptance clause
(the `Error[RelationFloundered]` drain, which has no referent: an infinite derived domain is a
lazy stream and a `Relation` has no full drain) and passed over this one.

WHAT IS DONE, and stays done — commit f834389c, no need to redo it:
  * `<Sort>.domain` derived for a sort with NO type parameters: `Colour.domain.takeN(5)` = 3
    definite, `Unit` = 1, `Nat.domain.takeN(4)` = depths [0,1,2,3] IN ORDER,
    `Colour.domain.where(λ)` = 1, `Colour.domain.head.x` evaluates to `red()` and is refused
    against an `Int64` return.
  * the name minted in pass 1 (`define_qualified_only`), the clause at the derivation's drain,
    with the bound and the sort's head span installed on it;
  * a written `domain` is 1-ARY and IS the value face; the 2-ary spelling is a load error
    naming it; a clause of a written `S.domain` is never generated FROM (the self-call
    exclusion moved loader -> typer);
  * `anthill.kernel.domain_member` writable — declared in `kernel.anthill`, pre-declared in
    `register_prelude`, the drain-time mint deleted; `builtin_type_domain` reads a
    source-written type operand through the VIEW instead of aborting, and withholds a verdict
    when that operand carries a type variable;
  * 17 driving rows in `wi_wt8wg_domain_value_face_test.rs` over nine RUN back-out axes;
    wi743's three 2-ary fixtures migrated; docs (spec §5.3 + the derived-members list,
    proposal 060 §2.2, 060-implementation §0 and a new §7.1, proposal 052 §Naming + OQ2);
    map-colouring cites `Colour.domain`. Suite 36 binaries / 6913 passed / 0 failed.

WHAT REMAINS, and it is exactly one thing: LIFT THE REFUSAL.
  `List[T = Letter].domain.takeN(5)` must answer, and bare `List.domain` must stay refused
  (it names no element type). The mechanism is NOT in this ticket — a rule citation's query is
  built from the clause HEAD alone (`eval::build_relation_value`), so a receiver bracket
  reaches no clause; WI-20260911-RS2G4 delivered that binding for OPERATION members only, and
  the rule half is WI-20260911-5G28A, which already carries both rows in its acceptance
  (its lines "ROWS ADDED TO ACCEPTANCE (a)/(b)"). So this ticket is BLOCKED on 5G28A rather
  than holding work of its own.

WHEN 5G28A LANDS, the whole of what is left here is:
  (1) delete the refusal at `typing::domain_value_face_refusal`'s parameterised arm and the
      `!job.params.is_empty()` early return in `load::emit_domain_value_face` — the derivation
      below it already builds the right `self_type` (`List[T = ?T]`, from `domain_self_type`);
  (2) drop the 5G28A sentence from kernel-language.md §5.3, proposal 060 §2.2 and
      docs/design/060-implementation.md §7.1;
  (3) turn `a_parameterised_sorts_citation_names_its_owner` from a refusal row into an
      answering one, keeping bare `List.domain` refused as its control.

### 2026-11-02T16:47:15Z — feedback — user

RESTATED (user, 2026-11-02; written by claude): THE VALUE FACE IS SUPERSEDED, SO WHAT IS LEFT HERE IS RETIRING IT. Decided closing proposal 060 §2.3's open item: `<Sort>.domain` is superseded by `SortDomain[T].fill` and keeps no name as a surface. It names a SORT, so it cannot reach an abstract `T` (a caller's rigid `X`, a sort's parameter), and a value cannot stand in for the name: a value carries no type, and the one computed from it names only what its constructors name (`[]` is `List[T = ?t]`). Record: proposal 060 §2.3's decided item; docs/design/060-implementation.md §7.3, "DECIDED 2026-11-02 — `<Sort>.domain` is superseded by `SortDomain[T].fill`".

WHAT THE 2026-09-12 ENTRY LEFT IS DONE AND MOOT. SHED7 step 1 lifted the parameterised refusal (`wi_wt8wg_domain_value_face_test::a_parameterised_sorts_value_face_is_cited_through_its_bracket`: `List[T = Letter].domain.takeN(5)` = 5, bare `List.domain` refused naming the bracket), so 5G28A no longer blocks this ticket. The stale "load error naming 5G28A" text is corrected in proposal 060 §2.2 and 060-implementation §0, §7 and §7.1 (2026-11-02); kernel-language.md §5.3 (~line 2940) still says it and goes with item 4.

THE WORK NOW:
1. The citation of `<Sort>.domain` deprecated or refused — decided at the work, with the user.
2. `examples/classic-mini/map-colouring`'s `main` (`Colour.domain.takeN(9)`) and the `wi_wt8wg_domain_value_face_test` rows moved to typed rules. A domain as a value is a typed rule cited by name (`rule colours(?x: Colour) :- true`, `colours.takeN(5)`); the domain of a type variable is `rule el(?x: T) :- true` in `sort Wrap[T]`, cited as `Wrap[T = X].el` under `requires SortDomain[T = X]`.
3. A sort that defines its own domain provides `SortDomain`'s `fill` — `S provides SortDomain[T = S]` with `rule fill(?x) :- …` — in place of `domain(?x)` written in its body, and the written relation is migrated to it. NOT BUILT: the loader takes a written domain only from a 1-ary relation `<Sort>.domain` in the sort's own scope (`load::derive_sort_domains`, recorded as `SortDomainKind::Written`).
4. kernel-language.md §5.3's value-face, parameterised-face and written-domain paragraphs rewritten, beside SHED7's pending rewrite of its `domain_member` paragraphs, and proposed to the user before editing.
The per-sort relation stays, as the internal target a `SortDomain` dictionary lands on (`SortDomainEntry::fill`).

DEPENDS ON WI-20260925-SHED7, for item 3: an author-written implementation of `fill` is proposal 067's ("one an author writes", §1), which SHED7 tracks and its step 1 did not build. The older edge, RS2G4, is Delivered.

### 2026-11-15T17:40:25Z — feedback — claude

DEPENDS ON WI-20261115-YR3N7 (user, 2026-11-15: "We should build right architecture at first. If WT8WG builds inefficient code, it should be changed"). Retiring the surface does not retire the derived per-sort relation (060-implementation §7.3, 2026-11-02, item 3: it stays as the target a SortDomain dictionary lands on), and that relation is where a check generated instead of checking: YR3N7 derives it one clause per constructor, the constructor in the head (proposal 060 §2.3, "The head decides the mode"). Item 3's provision is written in the same shape: S provides SortDomain[T = S] with one rule fill(<case>) per case, its case in the head — a hand-written fill whose body is a disjunction proposes each case to a bound value in turn. The 060 §2.3 and 060-implementation §7.3 texts that print the provision say so since 2026-11-15.

### 2026-11-15T20:20:21Z — feedback — claude

DEPENDENCY ON WI-20260925-SHED7 DROPPED (user, 2026-11-15: "review dependency and it is now not needed - drop it"). It was recorded 2026-11-02 for item 3, an author-written implementation of fill, as one SHED7 tracks; SHED7's open steps — 067 §5 q3 (the monoid's home) and §4 (MiniSat over a collection builder, through fromList) — build no author-written provision, and this ticket's work list builds item 2's provision itself. It keeps WI-20261115-YR3N7 (the shape that provision is written in) and the delivered RS2G4. Item 2's provision must carry its conditions to its member clauses: fill_goal's Written arm routes the SortDomain read alone and hands every other read __unrouted (060-implementation §7.3, DECIDED 2026-11-15, to verify (b)).

### 2026-11-27T12:14:45Z — feedback — claude

SESSION OF 2026-11-27 (claude with the user). NOTHING BUILT HERE. What was decided, and why the ticket waits.

ITEM 1 DECIDED (user): Colour.domain becomes an ORDINARY NAME. The loader mints no <Sort>.domain and derives no face clause; a citation is the ordinary unknown name, as Bool.domain already is (5TK6B). Not yet done; independent of what follows.

THE SORTDOMAIN QUESTION OPENED UP. Item 3 (a sort's own domain as a SortDomain provision) led to measuring how a domain is reached today, and to two findings: (a) TWO SOURCES — the per-sort table (KnowledgeBase::sort_domains), which a typed column, a citation and apply_domain read, and the SortDomain provision rows, which only a written requires SortDomain reads — that DISAGREE where a provision is written: W provides SortDomain[T = Colour] answered 1 colour through a requires slot, 3 through a typed column, none at W's own column; (b) the general path refuses its own form: rule r[A](?w: List[T = A]) :- SortDomain[T = A] cited at A = Colour is refused (the demand gate counts no rule guard; then a self-contradicting message). Also found: a Relation value used as a goal (?p(?x) with ?p from an operation returning a Relation) loads and answers NOTHING, silently — no ticket; and the fill-only generation by rounds costs QUADRATICALLY where a type has one member per size (Nat: 4220 steps for 40 answers against 238 depth-first).

PROPOSAL 077 DRAFTED with the user and pushed on branch wt8wg-proposal-077 (docs/proposals/077-rule-members-and-domain-provisions.md): a sort's domain is an ordinary SortDomain provision, the per-sort table retired, the general requirement machinery taught the three things the table was built around (no provider search, open conditions, rows for every sort). Decided there by the user: a rule in a provision has EXACTLY the semantics of a rule in a sort; in principle a rule and an operation returning a Relation are one thing, and the spec member is spelled as a declared rule (easier to maintain); an author's rule under the derived rule's name is refused at load. Open there: rounds (a special generation of fill rules — the user's objection) and a few smaller questions.

ORDER (user): 077 WAITS ON PROPOSAL 076. Domain-heavy programs are not written because typed rules are too slow (YR3N7, WI-20261124-YFD7F, 076), so the search machine comes first; 077 is designed after 076's Stage A, with YFD7F's dictionary channel and the fairness question. And YFD7F FIRST (user): claimed, its approach (a) — the trusted dictionary — written up on that ticket for review.

WHAT IS LEFT HERE: item 1 (above) and item 2 (the citations of <Sort>.domain moved to typed rules: map-colouring, and the wt8wg, shed7, wi743, g8e02, 5tk6b, 5g28a rows), both independent and decided; items 3 and 4 wait on 077.

### 2026-11-27T18:27:17Z — feedback — user

REVIEW OF 2026-11-27 (user, the 060 / 060.1 / SortDomain tickets): the 2026-11-27 entry above is out of date in two places. (1) Proposal 077 is MERGED to main (86a76c6cf; docs/proposals/077-rule-members-and-domain-provisions.md) and its branch wt8wg-proposal-077 deleted. (2) Its §2 was corrected the same day: a provision is an ANONYMOUS SORT whose rules are its own — not rules of the providing sort — so the decision recorded above, 'an author's rule under the derived rule's name is refused at load', is WITHDRAWN (077 open question 7): S.fill is no name of S, and an author's rule fill in S collides with nothing. Also added to 077 that day: §9, anthill.kernel.domain moved into SortDomain as the member check; §5.2 (open conditions) marked superseded by proposal 060.1 §9 (draft; WI-20261127-DAPCN: a rule's types known at load). Items 1 (Colour.domain an ordinary name) and 2 (its citations moved to typed rules) are unaffected, decided and buildable now; items 3 and 4 wait on 077, which waits on 076.

### 2026-12-27T00:33:33Z — feedback — claude

FOUND BY WI-20261127-V69PS, stage S5 (2026-12-26), FOR ITEM 3; not decided. Since V69PS a sort writes its own domain as `fill`: in a `provides SortDomain[…] where … end` block, or as its own `rule fill` under a `provides SortDomain[…]` line. A program that still writes the old form loads with no message, and its rule is not the sort's domain. Over `sort Hue` with `hr`, `hg`, `hb`, the line `provides SortDomain[T = Hue]` and `rule domain(?x) :- ?x <=> hr` in the sort's body, the typed column `rule anyH(?x: Hue) :- true` gives `hr`, `hg` and `hb` (measured 2026-12-27 on the tree of V69PS, and on the build of f03836356; docs/measurements/077-s4/s5-text/domain-written-as-a-rule-named-domain.anthill). A rule named `domain` in a sort's body is an ordinary rule of the sort. Whether the load says anything to such a program (a refusal, a warning, nothing) is for this ticket, with the user. Record: docs/design/077-s4-plan.md, 16.9, "Found beside it, not asked".

