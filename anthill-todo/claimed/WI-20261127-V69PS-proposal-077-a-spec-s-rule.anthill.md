## Attributes

- id: WI-20261127-V69PS-proposal-077-a-spec-s-rule
- created: 2026-11-27T22:40:56Z

- status: Claimed
- status_agent: claude
- status_at: 2026-12-02T20:37:08Z

- acceptance: cargo-test, scaland-sbt-test

- depends_on: WI-20261127-AGR9S-resolver-the-continuation-is

- tags: proposal-077, typing

## Description

Proposal 077: a spec's rule member is implemented by a provision, and a sort's domain is an ordinary SortDomain provision -- stages S1-S5, S1 first
WHAT. docs/proposals/077-rule-members-and-domain-provisions.md (draft with the user 2026-11-27; its open questions decided 2026-11-27/28, commit 553b4523b). A spec may declare a RULE member and a provision implements it with clauses written in its where block, conditional or not; a provision is an anonymous sort and its rules are that sort's (section 2). A goal at a spec's rule member through a dictionary is dispatched by the resolver to the provider's clauses, in place (section 3; apply_domain generalised). A sort's domain is then an ordinary provision the loader derives and an author could write (List provides SortDomain[T = List[T = T]] :- SortDomain[T = T] where rule fill(nil) :- true ... end), a typed column is a requirement (section 4), and the per-sort table goes (section 6: sort_domains, SortDomainEntry, fill_derive::FINITE_PRIMITIVES, __domain_sub, domain_evidence_of_type). SortDomain gains the member check beside fill (section 9), and anthill.kernel.domain stops being a name a program writes.

WHY (077's measured rows, 2026-11-27). The table and the provision rows disagree where a provision is written (1 / 3 / none on three paths); the general path refuses its own form (rule declaredSD[A](?w: List[T = A]) :- SortDomain[T = A], ...); a hand-written domain cannot read its element's domain; anthill.kernel.domain is shallow and carries no instance (Wrap[T = Bool].isT(true) answers nothing).

DECIDED, AND BINDING ON THE STAGES. Question 8: a trusted call runs nothing; a call that is not trusted runs the deep check in front of its body and the fill after it. Questions 9 and 4: every type gets a derived provision, per sort or per type shape (tuple, function type); the outer-type test with no dictionary is dropped. Question 5: a domain is written on its carrier only; sort W ... provides SortDomain[T = Colour] is refused at load. Question 10: the member is named check. Question 3 (taken as agreed, not confirmed): coherence by carrier is SortDomain's alone. From 060.1 section 8.18: the dictionary is always passed and trusted wraps it, so has[X](v: X) needs requires SortDomain[T = X]. Section 5.2 (open conditions) is NOT built: 060.1 section 9's S3-S4 land with this ticket's S3 instead.

STAGES (077 section 8). S1 MEASURE, nothing built: (a) the cost of SortDomain rows for every sort, optimized build; (c) a census of short-name collisions in SortOpsTable between an operation and a would-be rule member; (d) how TypeValue reaches a tuple and a function type today -- reuse its derivation if it is per shape; (e) the rows the deep check in front of a body moves. S2 rule members in a provision's where block (tree-sitter and fastparse), dispatch in the resolver, the derivation emitting provisions read into the old table so no answer moves. S3 lookup by head, rows for every sort, typed columns through the requirement machinery -- together with WI-20261127-DAPCN's S3-S4. S3b check derived beside fill, the deep check in front of a call that is not trusted. S4 the table deleted, primitives in stdlib source, hand-written domains as provisions. S5 the kernel-language text (sections 5.3, 8.7), 060 section 2.3, 066 section 3, 067 section 3 -- agreed with the user first.

PREREQUISITE OF S3b, inside this ticket: WI-20261124-YFD7F's evidence rule extended to the inside calls it leaves on the plain dictionary -- a citation from an operation body, a clause holding a cut, a goal under not or a quantifier, a construction with a variable -- so the deep check's second walk is left at a true entry only.

ORDER (077's status line): after 076 Stage A (WI-20261127-AGR9S); S1-S2 after DAPCN's S1-S2; S3 with DAPCN's S3-S4; S4-S5 last. 076 Stage D's @[fair] on Fillable.fill needs this ticket's S2. WI-20260911-WT8WG's items 3 and 4 are this ticket's S4 and S5.

DONE WHEN. S1 reported first and the plan revised with the user on it. Then, each stage's rows DRIVING the capability with back-outs measured at their site: a written provides SortDomain[...] where rule fill(...) ... end loads and answers (S2); the witness row answers one count on every path and declaredSD loads and answers (S3); Wrap[T = Bool].isT(true) answers 1, noDict[X]() without requires SortDomain[T = X] is refused at load, cons(head: 5, tail: "junk") is refused by a check-only column (S3b); Box written as a provision answers 4 / 2 / 3 at Colour / One / Box[T = One] (S4); kernel-language text agreed before S5 lands; full workspace via rustland/scripts/test.sh, families, scaland testFull.

## Changes

### 2026-11-27T22:48:58Z — feedback — claude

Question 3 of proposal 077 is DECIDED (user, 2026-11-28), no longer 'taken as agreed, not confirmed' as the description says: coherence by carrier is SortDomain's alone, stated in the spec text; a declaration any spec may write waits for a second spec that needs it.

### 2026-12-02T20:54:27Z — feedback — user

S1 MEASURED (2026-12-02, on cc818a4bd; nothing built): docs/measurements/077-section8/s1-2026-12-02.txt, its probes as patches beside it. (a) SortDomain and Fillable rows for every sort cost ~5% of a load on the release CLI, min of 9 - the stdlib's load 370.8 -> 390.1 ms, github-todo's 60.6 -> 64.5, anthill-todo's 614.1 -> 641.3 - in type_check_sorts and check_provider_requires; the demand gate's own 3.6-6.7 ms goes with it; the 115 ms debug figure does not stand. (b) not measured: 060.1 section 9 supersedes 5.2. (c) a rule member filed by short name collides in 9 sorts, all in examples/guardians (an operation check), none in the stdlib or anthill-todo; the member table keyed by spec member is needed. (d) a tuple's instances (SortDomain, Fillable, TypeValue, PartialEq, Eq, Hash) are synthesized at the goal by tuple_instance, found by head, no row filed - open question 4's per-shape provision is that; an arrow has no instance (a column typed by an arrow flounders). (e) the deep check in front of a typed head's body moves no anthill-core row (12139/0/9): today's guard already reads a well-formed value's whole type, and a value whose parts disagree cannot be built by a program, so the check guards the host's entry alone. FOR THE USER: section 5.3 - rows for every sort eagerly, or filed lazily per carrier.

### 2026-12-02T21:03:59Z — feedback — user

DECIDED (user, 2026-12-02): 077 section 5.3 - the SortDomain and Fillable rows are derived EAGERLY for every sort (S1: ~5% of a load on the release CLI; the demand gate's own cost goes with it); no lazy filing. Written into 077 section 5.3. S2 started: its plan is being drawn from the code.

### 2026-12-03T04:13:12Z — feedback — user

DECIDED (user, 2026-12-03): a rule head written in a provision's where block always names the block's own rule - not looked up outside the block, so a carrier's own rule fill and an imported Fillable.fill take none of its clauses; the one difference from a sort is that a block's clause never adds to a relation outside it; bodies resolve as in a sort. Written into 077 section 2. S2's plan, its ten defaults and this decision: docs/design/077-s2-rule-members.md. Next: S2a (parsing).

### 2026-12-03T10:15:26Z — feedback — user

S2b BUILT AND REVIEWED (2026-12-03): a SortDomain block's fill is its carrier's domain, conditional or not. A block's rules are the block's own (the converter names them name#Spec, fill#SortDomain); the loader admits a SortDomain block on its own carrier (Loader::admit_block_rule); derive_sort_domains takes its fill as the written domain, at the conditions its provision writes - read off the provision's row in the order written, the typer's layout (sort_domain_block_conditions); a typer pass after the typed-head goals (typing/block_members.rs) writes SortDomain[T = P].fill(x) at condition k as a derived clause reads it. Rows (wi_v69ps_provision_rule_members_test): Colour's block answers 2 values, not the derivation's 3; Nat's recursive block in order; Box answers 4 / 2 / 3 at Colour / One / Box[T = One] at a typed column and 2 / 4 through countAt's requirement; Pair's conditions read in written order; a derived Holder through the block; Opt's unconditional block on a parameterised carrier; 16 refusals, one error each. Gate 13227 / 0 / 26; families green; the two-step control clean; the node-carrier (25) and fresh-load (6) failures are pre-existing, the same tests failing by name on HEAD 00beca82b. Left until S2c: a condition goal under not or a disjunction, a block helper reading a condition (both refused as unread). Next: S2c, the member table and the dispatch (docs/design/077-s2-rule-members.md, RESUME).

### 2026-12-03T11:01:28Z — feedback — user

S2c FIRST SLICE BUILT AND REVIEWED (2026-12-03): a spec's rule member is read through its requirement's dictionary - under Pick[T = A], Pick.pick(?x) runs the relation the provider's block writes; under SortDomain[T = A], SortDomain.fill(?x) runs the provider's domain (before, both loaded and answered nothing). A KB table rule_members, (provider, spec, member) -> relation, filed at the drain from the blocks the loader queues; a builtin apply_member(D, Spec, member, args...) lowered in the resolver beside apply_domain; the typer weaving a covered member goal; a block of any spec loads, held to every rule member its spec declares. Refused, one error each: a member left unwritten, a second block of a spec at a provider, a member goal no requirement covers, one two requirements cover, fill under a Fillable requirement, a block of a spec with no type parameter, a member goal in a directional equation's side or guard. Rows: wi_v69ps_provision_rule_members_test (a_rule_member_is_read_through_its_requirements_dictionary; eight refusals). Gate 13228 / 0 / 26; families green. Next: S2c's second slice, a conditional block of any spec (docs/design/077-s2-rule-members.md).

### 2026-12-03T12:43:19Z — feedback — user

S2c SECOND SLICE BUILT AND REVIEWED (2026-12-03): a conditional block of any spec reads its conditions - Pick[T = T].pick(?v) in Box's Pick block is read through slot k of the block's own dictionary (apply_member reading __domain_sub), a SortDomain condition's fill by apply_domain, conditions in the order the provision writes them; S2b's SortDomain blocks read through the same pass. FOUND building it, in S2b's committed 18a6819c9: a conditional block's own recursion (fill(?t) on a list's tail, pick(?l) on a tree's children) carried no dictionary, so its read built one from the value's type, element unknown - the list answered lcons(h: red, t: lcons(h: ?_, t: lnil)), the tree raised. Fixed: a call of the block's own member is read through the clause's own dictionary, at any depth (a goal under a disjunction or not too); a helper of a conditional block that calls a member relation is refused. Rows: a_conditional_block_of_any_spec_reads_its_conditions, a_conditional_blocks_recursion_reads_its_own_dictionary, four refusals. Gate 13253 / 0 / 26; families green. Left: a helper that reads the block's dictionary; a written block's generation by size. Next: 077 S3, with DAPCN's S3-S4.

### 2026-12-03T13:35:10Z — feedback — user

077 S3's PLAN DRAWN (2026-12-03) with WI-20261127-DAPCN's S3-S4: docs/design/077-s3-domains-by-head-and-typed-facts.md, five slices S3.1-S3.5, three questions decided by the user the same day (060.1 8.13, 8.24, 8.25). This ticket's part: S3.1 - the demand gate goes (rows for every sort, decided 2026-12-02), SortDomain[T = B] resolved by B's head, a SortDomain provision not at its provider's own type refused (question 5; the je2mt, cxr5b and hwd8a witness rows move into a block on the carrier), SortDomain[T = Colour].fill(?x) at a concrete type outside a block opened; row 2 (declaredSD) measured refused twice on HEAD; row 1 becomes: the witness refused, a domain written on its carrier one count on every path. S3.3 carries 077 section 4 (typed columns through the requirement machinery). Next: S3.1, its open gate measured first.

### 2026-12-03T19:05:13Z — feedback — user

077 S3.1 BUILT (2026-12-03, uncommitted): the demand gate is gone - every sort with a domain gets its SortDomain and Fillable rows; a SortDomain written off its carrier is refused at load (LoadError::SortDomainOffItsCarrier, one located error, nothing filed; an arrow told it has no sort); a rule's guard is built where its goal's bracket fixes the type (the clause typing reads the bracket on guarded parameters too; 077 row 2, declaredSD, loads and answers [red] and the three hues, through a typed query too); a spec's rule member at a concrete bracket reads a dictionary built at load (typing::lower_concrete_member_goals: apply_domain / apply_member). No separate lookup by head: one SortDomain provision per carrier by construction (a witness refused, a block on the carrier stops the derived row), so the search finds the one. Rows: wi_v69ps_s3_domain_by_head_test; every back-out measured at the rows (docs/design/077-s3-domains-by-head-and-typed-facts.md, S3.1 - built). Review (/code-review high) fixed three: a written query's bracket misfit loaded (regression; refused again for a query's goal), a SortDomain block written through an alias of its carrier dropped in silence, an arrow's advice. Left: 077 row 2 as 077 wrote it (?w <=> [?] with no fill) answers a conditional [?_] until S3.3. Next: S3.2.

### 2026-12-04T11:44:47Z — feedback — user

077 S3.3 BUILT (2026-12-04, uncommitted; with WI-20261127-DAPCN, 060.1 §9 items 4 and 6): 077 §4's typed column passes its SortDomain at every citation — the column's dictionary built at load from one parameter read per type variable, passed by the citation (a concrete type's, the caller's own, an operation's requires, an absence at every instance). A SortDomain guard is the domain the column fills through: 077's row 2 as 077 wrote it (?w <=> [?], no fill) answers the three colours, where it answered one conditional [?_]. A construction leaving a parameter open now fixes the ones its fields write, for a guard too (S2's eqAt(ok(value: 5)) built, refused before). Record: docs/design/077-s3-domains-by-head-and-typed-facts.md, 'S3.3 — built'. Gate 13284 / 0 / 26. Next: S3.4, S3.5.

### 2026-12-05T04:05:58Z — feedback — user

DECIDED (user, 2026-12-05), asked during S3.4: SortDomain at an interface type (a spec its providers implement, such as Set) checks DEEP, and its fill WAITS. check at Set[T = X] holds for a value whose sort provides Set; the value is checked by that sort's own domain at the type the provision maps Set[T = X] to (HashSet[T = X]), built from the passed SortDomain[T = X], so the elements are checked too. fill on an unbound value generates nothing (a later load may add a provider; two providers hold one set in two forms). Written into 077 question 9 (refined) and 060.1 section 9 item 4; built in S3b. MEASURED on eee2ed315 (nothing built): Set has no SortDomain (fill_derive derives one only for a sort with constructors or a primitive). Over rule inSet(?s: Set[T = Int64]) :- true, a HashSet value answers NOTHING, a silent wrong answer: the same value at a HashSet[T = Int64] column and at an untyped column answers, and at the citation's parameter (anySet[X = Int64]) it answers nothing too. The unbound query inSet(?s) is refused ('needs a value whose sort provides Set'). SortDomain[T = Set[T = Int64]].fill(?x) is refused at load ('no provider answers'), its advice naming a witness sort, which S3.1 refuses: stale since S3.1, for S3b to fix with the provision. Probe: scratchpad s34/setdom/setctl.anthill (not kept).

### 2026-12-05T19:07:11Z — feedback — user

077 S3.4 BUILT (2026-12-05; with WI-20261127-DAPCN, 060.1 §8.13 and §9 items 4 and 6): a relation of facts is selected by type. A fact of a parametrized relation is filed under the key its own type gives (`__fact_type(…)`, one step after its arity); a goal writes the type its clause fixes, carried in its citation marker, and the search matches by it. A goal that fixes no type is refused (§8.13), and so is one at a clause parameter no SortDomain reaches (§9 item 6). With it, a rule is held to what an operation is held to (user, 2026-12-05, "full parity"): a declared type parameter is rigid in the body, an equation's and a `===` head's in its condition; a guard's variables and a bound's are quantified where the caller passes the value; a guard supplies its spec; a bound an equation's match leaves unfilled waits for the guard in the resolver and is not applied at load. A later load that files again the facts an earlier clause selects types that clause again, and is refused where the clause's body was built with its providers (LoadError::ChangesEarlierFactSelection, raised again by every later load). Record: docs/design/077-s3-domains-by-head-and-typed-facts.md, "S3.4 — built" and "S3.4 — a rule held to what an operation is held to". Five older gaps filed as WI-20261205-SQ17T, two failing controls as WI-20261205-ZJNDG. Gate 13 341 / 0 / 26. Next: S3.5.

### 2026-12-21T08:31:27Z — feedback — claude

REVIEWED 2026-12-21 AGAINST THE REWRITE OF PROPOSAL 060 (docs/design/060-068-ticket-review.md §3.5; the rewrite is docs/design/060-draft.md, its decisions docs/design/060-rewrite.md §2.1; not approved yet). Step 6c.1 is built and not committed.

THE REST OF STEP 6c WAITS ON THAT TEXT. It is the check in front of a typed rule's body (question 8 in the description: "a call that is not trusted runs the deep check in front of its body and the fill after it"). Under the rewrite's decisions 1, 6 and 7 the program writes that check, the caller proves what it passes, and nothing runs a check in front of a body. If the text is approved, the rest of 6c is not built here. The draft lists six changes to proposal 077 that go with it (the end of docs/design/060-draft.md; not applied).

THE BUILD of the rewrite is WI-20261221-KRBX3, and it waits on this ticket (agreed with the user 2026-12-21). Stage S4 here (the table of domains removed; the primitive types' domains in the standard library; a domain written by hand as a provision) does not depend on the rewrite (my reading). Stage S5, the text, does in part: what it says of the check in front of a body is written once, in that ticket's last stage.

### 2026-12-22T00:00:29Z — feedback — claude

2026-12-21. Reviewed against the rewrite of proposal 060 (docs/design/077-review-after-060.md).

STAGE S3b IS CLOSED HERE WITH WHAT IS BUILT: steps 1, 2, 3, 4, 5, 6a, 6b and 6c.1. Step 6c.1 is committed and pushed.

NOT BUILT IN THIS TICKET: the rest of step 6c (`Set`, `Stream`, `Map` checked through the value's provider) and the domains of step 6d. Under the rewrite a type needs a `check` that runs only where an untyped value comes to a variable of that type (060-rewrite.md, decision 38). They are built when a program needs one.

STEP 6e GOES: a column with no written type has no type (decision 8). STEP 6f, the removal of the kernel's type test, is stage S4 of WI-20261221-KRBX3. Steps 3, 4 and 5 stay as built until that ticket replaces them.

THE TWO FIXES OF STEP 6d THAT ARE TYPING AT LOAD STAY HERE: a column whose type is written with a type constructor (`Concat`, `Without`) is read as the type it reduces to, and a column at a type with a higher-kinded parameter keeps the constructor written there bare.

The description's line that calls open question 8 "DECIDED, AND BINDING ON THE STAGES" is replaced by the rewrite of 060 (decisions 7 and 38).

THE NEXT STEP IS S4: the per-sort table is deleted, and the primitive types' domains are written in the standard library. It does not wait on the rewrite: it changes where a domain comes from, and not when a test runs.

### 2026-12-23T14:32:40Z — feedback — claude

2026-12-23. REVIEWED AGAIN, AFTER THE TEXT OF PROPOSAL 060 WAS APPROVED AND WRITTEN (docs/design/060-077-ticket-review.md §3). The thirteen changes to proposal 077 that go with that text are written into 077. The two notes of 2026-12-21 hold as written. Two things are added.

STAGE S5, THE TEXT. The description lists "060 section 2.3, 066 section 3, 067 section 3". 060 has no section 2.3 now: `SortDomain` is 077's, and the old text of 060 is kept in docs/design/060-before-the-rewrite.md. Proposal 067 is withdrawn. So S5 is docs/kernel-language.md §5.3 and §8.7, and 066 §3. What kernel-language says of a typed column's test and of its `fill` is written in the last stage of WI-20261221-KRBX3, as the note of 2026-12-21 says.

STAGE S4, THE DOMAINS OF THE PRIMITIVE TYPES. 077 §1 writes `Int64`'s `fill` as `rule fill(?x) :- domain(?x, Int64)`, a test that waits for a value. The note that 077 §1 has since today says that such a `fill` gives no value and leaves no test waiting. S4 is built before the rewrite is, so it writes the `fill` that today's build needs, and stage S4 of WI-20261221-KRBX3 changes it. The plan of S4 says which form it writes.

### 2026-12-25T13:36:03Z — feedback — claude

RESUME (2026-12-25, at a session shutdown that the user asked for: "can we prepare to session shutdowm?"). Where this ticket stands, what is asked and not answered, what to read first and the first steps are at the top of docs/design/077-s4-plan.md, section "RESUME". In short. DONE, committed and pushed: stage S4 (steps 2, 3, 5 and 6) and the cache of provider layouts. IN PROGRESS, not on main: the two fixes of step 6d that are typing at load (a column written with `Concat` or `Without`; a column at `HK[F = Option]`). Both are written and build; no test is written, and nothing of the suites, the review or the gate was run. They are kept as docs/measurements/077-s4/step6d-typing/wip-step6d.patch, against 3e52a097f, with RESUME.md beside it. The user: "ok,  commit and push fixes.  What's next?" -- so they are committed and pushed once finished, reviewed and gated. STARTED: stage S5, the text (section 16 of the plan): eleven pieces listed, piece 1 asked and not answered, nothing applied to docs/kernel-language.md. By this ticket's notes of 2026-12-21 and 2026-12-23 only one part of S5 waits for the last stage of WI-20261221-KRBX3: what kernel-language says of a typed column's test and of its `fill`. OPEN, for the proposal that WI-20261225-C0GK0 starts with: whether a sort like `Additive` has a `SortDomain` (proposal 077, open question 9, says that every type has one; this ticket's step list says "A spec gets none"; the build gives it none). The ticket stays claimed: the session stops, not the stage.

