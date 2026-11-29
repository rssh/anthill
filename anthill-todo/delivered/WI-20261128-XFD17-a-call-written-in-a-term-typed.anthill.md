## Attributes

- id: WI-20261128-XFD17-a-call-written-in-a-term-typed
- created: 2026-11-28T21:19:12Z

- status: Delivered
- status_agent: claude
- status_at: 2026-11-29T20:08:22Z

- acceptance: cargo-test, scaland-sbt-test

- tags: proposal-068

## Description

A call written in a `Term`-typed field of a FACT HEAD and the same term written in a rule-body goal or a query never match: `fact held(w: Witness(goal: not(true)))` over `entity Witness(goal: Term)` is stored as `Witness(goal: quoted(term: not(true)))` (proposal 068 §1.3, amendment WI-20261102-ED298), while `rule e1 :- held(w: Witness(goal: not(true)))` builds the bare `not(true)` and answers NOTHING, silently (found 2026-11-28 delivering WI-20261127-ZMT3F).

MEASURED on the CLI, the same on d16c5ce60 and on the ZMT3F tree:
  1 `rule e1 :- held(w: Witness(goal: not(true)))` — no solutions.
  2 the query `u.held(w: u.Witness(goal: not(true)))` — no solutions.
  3 a user operation: `fact held(w: Witness(goal: id(true)))` with `operation id(b: Bool) -> Bool = b`, and `rule e4 :- held(w: Witness(goal: id(true)))` — no solutions.
  4 `rule e2(?w) :- held(w: ?w)` answers `Witness(goal: quoted(term: not(true)))` — the stored form.
CONTROLS, matching: a predicate `Witness(goal: r)` over `fact r`, and a literal `Witness(goal: true)`, in the same field.

The two sides follow two readings: 068 §1.3's amendment stores a call in a head's `Term` field as `quoted(…)`, and says a slot declared `Term` is a quote context in a pattern head only, a construction in a body computing its fields; the loader's rule-body walk keeps a body's `Term` field as written (`in_quoted_term`, `Loader::entity_field_is_quoted`; ZMT3F's `computed_slot_boolean` reads the same flag), and the query walk converts it `ConstFold::Off` (`query_child_fold`).

DECIDE at the work (spec first): does a body goal and a query pattern quote a call in a `Term` field as the head does (one term for one spelling), or compute it (068's 'a construction in a body computes its fields'), or is the head's quoting the one to change? Either way not silent.

ACCEPTANCE (every row driven): rows 1-3 answer (or are refused at load with the sentence the decision picks); row 4's stored form is what the decision says; the controls unchanged; a back-out reddens rows 1-3.

## Changes

### 2026-11-29T03:43:44Z — feedback — user

DECISION MOVED to docs/design/term-positions-and-quotes.md (2026-11-29, with the user; under discussion, nothing decided; proposal 068 §1.3 is amended when it is decided). Discussed, the rows are one cell of three questions: what a Term position reads in each place (a head wraps a call, a rule-body goal computes it, a query keeps it as written; an entity name stays a name everywhere, a const everywhere but an operation body), what a quote can do (it does not run as a rule-body goal; a @[simp] rule never fires on a quote held as data; an operation body computes inside a written quoted(...); a hole takes a value, not code; levels collapse), and what depends on today's reading (census: the head wrap only by two test files; names kept as names by anthill-todo's mapping, the loader's DeclarationMeta, sql-store). Candidates A (a pattern quotes), B (explicit only), C (every Term position quotes). Record: docs/measurements/068-1.3-term-positions/. This ticket waits on that decision.

### 2026-11-29T15:27:45Z — feedback — user

DECIDED with the user 2026-11-29 (docs/design/term-positions-and-quotes.md §8, §11): candidate D with D-3. A head is data, stored and matched as written, never computed and never wrapped (ED298's head wrap retires); a connective in a head is data. A goal's argument is a value, computed before the match as 068 §1 has it and as it is today. quoted(...) is a wrapper, an ordinary entity whose content is never computed; it holds a call as data where the call would otherwise run. Left to confirm before 068 §1.3 is amended: (1) names in a Term field: no special reading suggested, the name as data written quoted(term: WorkItem); (2) a head holding a call of an operation with a body, host implementation, builtin or defining @[simp] equation is refused at load, an abstract operation's call loads as a symbolic term, an equation head is exempt; (3) a stored quote run as a goal runs, as execute runs one. Acceptance under it: the not(true) rows answer (data on both sides); the id(true) fact is refused at load, and written quoted in the fact and in the goal it answers; the back-out of (2) lets it load and answer nothing.

### 2026-11-29T15:39:51Z — feedback — user

DECIDED with the user 2026-11-29 (design doc §11 point 2): no load error for a head that holds an operation's call, ground or over a variable, and no lint. Such a head is a LAW about the operation: an implementation or an override is to be proven to comply with it (the user's aim; the proof of compliance is a separate feature), a law over a family of types is written once in the spec (record fam), and rules the abstract interpreter generates hold such heads. A goal computes the call and does not meet the head (record sv), so XFD17's unquoted id(true) goal answers nothing by the rule; code held as data is written quoted(...) in the fact and in the goal. Acceptance revised in §11: the not(true) rows answer; the quoted id(true) rows answer; row 4 stores what is written; the back-out is row 4 (restoring the head wrap stores the wrapper again).

### 2026-11-29T15:41:55Z — feedback — user

DECIDED with the user 2026-11-29 (design doc §11 point 1): a name in a Term field has no special reading. A const is its value, in a head and a goal alike; a bare entity name is its construction (refused when fields are missing, as anywhere else); a name held as data is written quoted(term: WorkItem). KDMQS's const rule and B8ESG's Term-field exemption retire. Migration: anthill-todo's nine mapping facts, the loader-built DeclarationMeta rows, about five const test files, sql-store declaring Quoted.

### 2026-11-29T15:48:13Z — feedback — user

DECIDED with the user 2026-11-29 (design doc §11 point 3): a variable written as a goal (rule run(?g) :- stored(?g), ?g) proves the goal its value holds, Prolog's call/1. A quote is unwrapped once and its goal proved, as execute does: execute does not compute code nested inside a quote, a quote inside the goal stays data (lower_leaf). Measured: execute answers quoted p(n: 1) and id(true), and not quoted p(n: 2), id(false) or not(p(n: 1)) (record xq); today a variable goal runs bare stored goals but answers nothing for a quote (record gv). All points decided; proposal 068 §1.3 is amended with the rule.

### 2026-11-29T16:18:54Z — feedback — user

SCOPE (2026-11-29, filed with the user after proposal 068 was rewritten): this ticket implements 068 §1.3's 'a head is data', 'a field or a parameter declared Term reads as any other' and 'a query reads as a rule body does', and §1.3's 'a variable written as a goal proves the goal its value holds' (small, so inline here). CODE: drop the head wrap (the loader's quoted_code_term at a head, kb/load.rs), the Term-field readings (in_quoted_term on the rule-body walk, Loader::entity_field_is_quoted, the query walk's ConstFold::Off in query_child_fold, B8ESG's Term-field exemption in the naming check); a variable goal whose value is a quote is unwrapped once and proved as execute proves one (kb/resolve.rs; lower_leaf in kb/execute.rs is the reference). Scaland: isQuotedField (Loader.scala, KnowledgeBase.scala). MIGRATE: anthill-todo's document mapping (functor: WorkItem and four more entities, nine facts) to functor: quoted(term: WorkItem); the loader-built DeclarationMeta rows; examples/sql-store declares entity Quoted(lang: String, text: String); the anthill-todo test projects naming retired stores in ExtentBinding(store: ...); the test files the census names (make_fn_rule_body_term_test, wi_cbrd2_typed_execute_test, wi_kdmqs_const_data_slot_test, declared_field_type_readers_test, wi_byj0x_simp_rhs_dotted_member_test, wi_dv7dp_declaration_meta_test, wi_g9ea9_meta_block_token_test, wi_5mmgp_query_refutation_test) and wi_zmt3f_computed_slot_connective_test's Term-field row (?r <=> Witness(goal: not(true)) becomes Witness(goal: false)). Folds WI-20261126-VKDX4. SPEC: kernel-language §4.2's and §6.3's Term lines, §6.6's 'a field declared Term (a quote) keeps the reified goal', the naming check's Term exemption, the paragraph on a call held as data. ACCEPTANCE: the design doc §11's rows (the not(true) rows answer with no quote; the quoted id(true) rows answer; an unquoted id(true) fact loads as a law its goal does not meet; row 4 stores what is written; the back-out is row 4, where restoring the head wrap stores the wrapper again); record gv's quoted rows (a true quoted goal answers, a false one does not); the controls unchanged; the census (quote-probe.patch) taken again finds no Term-field reader left.

### 2026-11-29T16:20:43Z — feedback — user

DECIDED with the user 2026-11-29: the FIRST commit of this ticket's work is a mechanical rename of the code's identifiers for 068's BLOCKED state (proposal 068 renamed SUSPENDED to BLOCKED, 'blocked by a variable', since proposal 076 uses suspend for a deferred branch). In scope, about 100 lines in about 8 files of anthill-core: Wait::Suspended { blockers, cause }, EvalError::Suspended, suspended_on_blockers, suspend_and_push, Outcome::Suspend, and the ::Suspend outcomes. NOT renamed: the effect Suspend (async/coroutine, kernel-language's effect rows) and 076's terms. Scaland has none of these names. The rename is its own commit, before the behaviour change, and is gated with the rest of the ticket.

### 2026-11-29T16:38:47Z — feedback — user

SCOPE CHANGED (2026-11-29, decided with the user; design doc §13, 068 §1.1-1.3 and §7 item 4 rewritten): A TERM IS NEVER CALLED IMPLICITLY; only an operation runs one (eval[T] for a value, call or execute for a goal), and a quote holds what is written, with no inner quotes. For this ticket: (1) the head wrap goes with nothing in its place, so a written quote in a head is stored as written, the same as in a body; the inner-call normalization decided earlier the same day is reversed; (2) running a variable goal's quote moves OUT of this ticket to the engine ticket, which also refuses a bare Term variable written as a goal (write call(?g)). What stays here: a head is data, a field or a parameter declared Term reads as any other, a query reads as a rule body, scaland, the migrations and the kernel-language passages. Acceptance: §11's rows without record gv's (the engine ticket's); the back-out is row 4.

### 2026-11-29T17:00:04Z — feedback — user

DECIDED with the user 2026-11-29 (option A): a quote of a bare NAME is the name itself. quoted(term: tagged) builds tagged, quoted(term: K) the name K (not its value), quoted(term: WorkItem) the name WorkItem; only a call, and any other non-name content, keeps the quoted(...) wrapper, so a quote of a quote keeps its levels. Why: a field declared Term no longer keeps a name, and reflection facts store a declaration's name bare (DeclarationMeta(name: ...); reflect.anthill: 'bind it by a join, or pass the name in through a fact'), so without this no spelling of a name as data matched the stored one (tests DV7DP, Z73FX, G9EA9: fact Subject(key: 0, name: tagged) + DeclarationMeta(name: ?s ...)). Matches §0 of the design doc: a quote matters only for a call; quoting data changes nothing. Rejected: (B) reflection stores names quoted, with SortInfo / MemberInfo joins following; (C) names through a Symbol field (needs Q7's reading of every bare name).

### 2026-11-29T18:15:40Z — feedback — user

DECIDED with the user 2026-11-29 (068 §1.3, design doc 'One level only'): a quote of a name strips ONE level, the name's own, asked of what is WRITTEN inside the quote: quoted(term: quoted(term: K)) is quoted(term: K), so a pattern held(w: Witness(goal: quoted(term: ?c))) reads ?c = K from a fact written with two levels ('it should match quoted(quoted(term: K))'). A fact written with one level holds the bare K, read bare. eval removes one level likewise and does not recurse (WI-20261129-37RSR). The first build collapsed two levels to K, the rule asked of the converted content (the walk runs inside out); fixed by Loader::quote_written_inside, and the query walk keeps a quote as a rule body does, the term view seeing through a quote of a name. Row: wi_xfd17 a_quote_of_a_quote_keeps_one_level (back-out: quote_written_inside answering false stores Witness(goal: K)). INTERIM until WI-20261129-37RSR, MEASURED on the CLI: over fact Tag(n: 1, code: Int64.add(1, 2)) in a field declared Term, term_to_string(?c) of the stored law gives "3" (record e row 73 gave "add(1, 2)" through the head wrap); a call a fact holds computes when an expression reads it, as record r2's IntWrapper(x: id(7)) did before; 37RSR's (a) removes it.

### 2026-11-29T19:42:45Z — feedback — user

FOUND in review 2026-11-29, measured on the CLI against 62973762d (docs: design doc §14 'As built'): the first build stripped a quote of a name in an equation's sides too, where a bare name is a const kept for the body it is spliced into, so f2(?a) <=> Q(pattern: quoted(term: seven)) @[simp] spliced into an operation body gave Q(pattern: 7) and no later fix could tell the name from the const. Now the rule applies only where a bare name would be data too: a slot that reads a const as its value (a fact's or a rule's head), or inside another quote; an equation's sides keep the quote, and the fired replacement still meets the fact (row an_equation_keeps_a_quoted_name_quoted). MOVED, recorded on WI-20261126-GSTYS: over rule r: f(?a) <=> Q(pattern: seven) @[simp] with Q's field declared Term, ?q <=> f(1), held(q: ?q) went from 1 to nothing, the fact now holding 7 and the fired replacement still the name (GSTYS's bug, as in any other field). Also moved: that equation written with K.seven, refused on 62973762d with 'a defect in the walk that built this occurrence', loads.

