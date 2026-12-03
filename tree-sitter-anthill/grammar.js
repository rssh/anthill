/// Tree-sitter grammar for the Anthill kernel language.
///
/// The kernel has 4 constructs: namespace, sort, rule, operation.
/// Sugar adds: entity, fact, constraint, operation/rule blocks.
///
/// All keywords except `true`/`false` are soft (context-dependent).
/// See: docs/kernel-language.md

module.exports = grammar({
  name: 'anthill',

  extras: $ => [
    /\s/,
    $.line_comment,
    $.block_comment,
  ],

  word: $ => $._identifier_token,

  reserved: {
    // Only true/false are always reserved
    global: $ => ['true', 'false'],
    // In identifier positions, nothing is reserved
    none: $ => [],
  },

  supertypes: $ => [
    $._declaration,
    $._term,
    $._type,
  ],

  conflicts: $ => [
    // (removed: rule_declaration vs rule_entry and operation_declaration vs
    // operation_entry conflicts — brace-less rule/operation blocks dropped in
    // WI-497, so a block no longer shares a prefix with a single declaration)
    // (removed: abstract_sort vs sort_with_body conflict — `= ?` disambiguates)
    // After operation clauses, `requires` could be another clause or a standalone declaration
    [$.operation_declaration],
    // Proposal 069 §1.4: a `default` after a parameter declaration (`sort T = ?`,
    // `effects E = ?`) is either that parameter's default tail or the leading
    // modifier of the next item's `default provides X` (WI-862). The token after
    // `default` decides — `provides` is no type — so GLR explores both.
    [$.abstract_sort],
    [$.effects_sort_item],
    [$.variable_term],
    [$.variable_term, $.fn_term],
    // `?x.m` is field_access; `?x.m(...)` extends it into a fn_term. Explore
    // both branches, pick by whether `(` follows. WI-312: field_access lives in
    // the factored `_non_name_atom_term` subrule, so the conflict is declared
    // there (it subsumes the former `[$._atom_term, $.fn_term]` declaration).
    [$._non_name_atom_term, $.fn_term],
    // WI-20260829-BAD3V: a `[` after a `field_access` is either this term's end
    // (the `[` opening the next rule entry's `collection_literal`, in a `rule { … }`
    // block) or the opening of a `dot_application` bracket on a dot CALLEE
    // (`?x.m[T = Int](y)`). Nothing local decides it — the separator is the `(`
    // after the `]`, which is two reductions away — so GLR explores both and keeps
    // whichever continuation parses. Measured still required after
    // WI-20260915-G9EA9 took the `meta_block` out of this competition (`@[`).
    [$._non_name_atom_term, $.dot_application],
    // `!` in goal position is either a standalone `cut` goal or the leading
    // operator of a `prefix_term` (`! <atom>`, prefix negation) via `_prefix_op`.
    // They share the `!` token; GLR explores both and keeps whichever
    // continuation parses (WI-568).
    [$.cut, $._prefix_op],
    // WI-1131: inside a tuple literal, a `,` after the leading element can either
    // close a ONE-element form (`(a: 1,)`, `(1,)`) or continue into the 2+ form
    // (`(a: 1, b: 2)`) — shift the `,` as part of a 1-element production, or reduce
    // the element to `_fn_arg` first. Nothing local decides it; GLR explores both
    // and keeps whichever continuation parses.
    [$.tuple_literal, $._fn_arg],
  ],

  rules: {

    // =========================================================
    // Top-level
    // =========================================================

    source_file: $ => repeat($._top_level),

    _top_level: $ => choice(
      $._declaration,
    ),

    // =========================================================
    // Kernel declarations
    // =========================================================

    // WI-853: `import` is admitted HERE as well as inside a namespace / sort
    // body. A file's top level IS a scope — the `<global>` one every top-level
    // `sort` / `fact` / `rule` is defined in — and an import is how names enter
    // a scope; admitting the declarations but not the import that feeds them was
    // an asymmetry with no rule behind it. It is what makes `anthill query -i`
    // work: the flag supplies an import to the query's `<global>` scope, and
    // there is no namespace to put it in.
    _declaration: $ => choice(
      $.namespace_declaration,
      $.import_clause,
      $.abstract_sort,
      $.sort_with_body,
      $.sort_var_binder,
      $.sort_bracket_binder,
      $.enum_declaration,
      $.rule_declaration,
      $.operation_declaration,
      $.const_declaration,
      $.requires_declaration,
      // Sugar
      $.entity_declaration,
      $.fact_declaration,
      $.constraint_declaration,
      $.operation_block,
      $.rule_block,
      $.describe_declaration,
      // Proof + provides (proposal 025)
      $.proof_declaration,
      $.provides_block,
    ),

    // =========================================================
    // Namespace
    // =========================================================

    namespace_declaration: $ => seq(
      repeat(field('description', $.description_block)),
      'namespace',
      field('name', $.name),
      $._body_namespace,
    ),

    import_clause: $ => seq(
      'import',
      $.import_path,
    ),

    // Dedicated import path rule: a flat sequence of dot-separated segments.
    // The segment type after each '.' determines the import kind:
    //   - all identifiers     → plain import (e.g., import anthill.prelude.List)
    //   - last is {names}     → selective   (e.g., import anthill.prelude.{List, Option})
    //   - last is *           → wildcard    (e.g., import anthill.prelude.*)
    //
    // No ambiguity: '.' is always consumed by the repeat, and the segment
    // after '.' is unambiguously identifier, '*', or '{...}'.
    import_path: $ => seq(
      $.identifier,
      repeat(seq('.', $._import_segment)),
    ),

    _import_segment: $ => choice(
      $.identifier,
      $.wildcard_import,
      $.selective_import,
    ),

    wildcard_import: $ => '*',

    selective_import: $ => seq('{', commaSep1($.identifier), '}'),

    // Sort bindings accept two forms:
    //   - `name = value`      — named binding (`T = Int`, `n = 3`)
    //   - any common-type-expr — positional (`Function[Int, Int]`,
    //     `Function[(Int, Int), Int]`, `Effect{?r}` via variable_term, `3`)
    // The binding value is a `_common_type_expr` (see below), not a bare
    // `_type`: a type-argument slot may hold a value (constant, or a value
    // standing in a type position). The loader classifies name/projection
    // values as `denoted` vs `sort_ref` via scope+SymbolKind (WI-302).
    sort_binding: $ => choice(
      seq(field('param', $.name), '=', field('type', $._common_type_expr)),
      field('type', $._common_type_expr),
    ),

    // commonTypeExpr: what may appear as a type argument.
    //   - `_type`        — the type forms (names, applications, tuples,
    //                      arrows, variables); covers names/projections that
    //                      stand for values too (loader decides via SymbolKind).
    //   - literals       — a constant standing in a type position
    //                      (`Vector[Int, 3]`, `Fin[8]`); always a value.
    // Literals are unambiguous here (no `_type` form derives a literal), so
    // this widening is conflict-free. Calls (`Modify[f(x)]`) are reduce-tier
    // and deferred until the typer has a reduction hook.
    _common_type_expr: $ => choice(
      $._type,
      $._type_literal,
      // WI-375: a WRITTEN effect-row in a type-argument value slot —
      // `Stream[E = {}]` / `Stream[E = {Modify[c]}]`. `{`-prefixed ⇒ disjoint
      // from every `_type`, so admitting it here is conflict-free.
      $.effect_row,
    ),

    // A constant standing in a type position. Stated ONCE because two places
    // admit it — a type ARGUMENT (`_common_type_expr` above) and a named-tuple
    // type COMPONENT (`denoted_field_decl`, WI-763) — and they must admit the
    // same set: both lower through `convert_type`'s literal arm to
    // `TypeExpr::Denoted`, the only channel a compile-time value reaches type
    // position through (there are no singleton types).
    _type_literal: $ => choice(
      $.integer_literal,
      $.bigint_literal,
      $.float_literal,
      $.string_literal,
      $.boolean_literal,
    ),

    // WI-375 (proposal 045 §2): a braced effect-row written in the
    // `sort_binding` value slot. A NAMED node (not an inline `seq`) so the
    // converter can recognize the braces — an inline alternative drops them in
    // the CST, conflating `{X}` with `X` and the empty `{}` with a missing
    // value. The empty row `{}` is included (`commaSep`, not `commaSep1`). The
    // loader classifies row-vs-set-literal by the bound param's kind; only the
    // effect-row use is wired (the effect-SET-as-type-argument is unbuilt).
    effect_row: $ => seq('{', commaSep($._effect_type), '}'),

    _body_namespace: $ => choice(
      seq('{', repeat($._namespace_content), '}'),
      seq(repeat($._namespace_content), 'end', optional($.name)),
    ),

    _namespace_content: $ => choice(
      $.namespace_declaration,
      $.abstract_sort,
      $.sort_with_body,
      $.sort_var_binder,
      $.sort_bracket_binder,
      $.enum_declaration,
      $.rule_declaration,
      $.operation_declaration,
      $.const_declaration,
      $.requires_declaration,
      $.entity_declaration,
      $.fact_declaration,
      $.constraint_declaration,
      $.operation_block,
      $.rule_block,
      $.describe_declaration,
      $.import_clause,
      $.proof_declaration,
      $.provides_block,
      // WI-1000 (proposal 059 R3). A `namespace X` written at the address of a
      // sort `X` is a SECONDARY ENTRY to that sort's own scope, and R3 makes the
      // spec claim `provides Spec[X]` its ALLOWED spelling while refusing the
      // `fact Spec[X]` one — a `fact` there cannot be told from an ordinary fact
      // over a parameterized data sort. Admitted only in `_sort_content` before
      // this, that made the allowed spelling UNWRITABLE in the one place R3 calls
      // the point of the mechanism. The grammar cannot tell a secondary entry from
      // an ordinary namespace (that is an address question, not a text one), so it
      // admits the clause here and the LOADER classifies: written where no sort
      // occupies the address, it is refused naming the namespace.
      $.provides_clause,
    ),

    _body_sort: $ => choice(
      seq('{', repeat($._sort_content), '}'),
      seq(repeat($._sort_content), 'end', optional($.name)),
    ),

    _sort_content: $ => choice(
      $.namespace_declaration,
      $.abstract_sort,
      $.sort_with_body,
      $.sort_var_binder,
      $.sort_bracket_binder,
      $.effects_sort_item,
      $.enum_declaration,
      $.rule_declaration,
      $.operation_declaration,
      $.const_declaration,
      $.requires_declaration,
      $.entity_declaration,
      $.fact_declaration,
      $.constraint_declaration,
      $.operation_block,
      $.rule_block,
      $.describe_declaration,
      $.import_clause,
      $.proof_declaration,
      $.provides_clause,
    ),

    // =========================================================
    // Sort (abstract and defined)
    // =========================================================

    // Proposal 069 §1.4: `sort T = ? default Int64` declares a parameter with a
    // default. The tail is parsed after any definition; the converter admits it only
    // where the definition declares a parameter (`?` or a named variable), so `sort T
    // = Int64 default X` is refused at the default rather than read as an alias.
    abstract_sort: $ => seq(
      repeat(field('description', $.description_block)),
      optional($.visibility),
      'sort',
      field('name', $.name),
      '=',
      field('definition', $._type),
      optional($._parameter_default),
      optional($.meta_block),
    ),

    // The `default` tail of a parameter declaration (proposal 069 §1.4). Its value is a
    // type argument's (`_common_type_expr`), so an effect row (`effects E = ? default
    // {}`) and a value in a type are written as they are in a binding.
    _parameter_default: $ => seq('default', field('default', $._common_type_expr)),

    sort_with_body: $ => seq(
      repeat(field('description', $.description_block)),
      optional($.visibility),
      'sort',
      field('name', $.name),
      // WI-451 (§5.4): operation-style enclosing type-param list AFTER the name
      // — `sort CpsMonad[F[T]]`. Each param is a NON-RIGID type variable; a
      // higher-kinded param carries its own bracketed member (`F[T]`). Like an
      // `operation_type_param_list` in position, but a param may be HK (`F[T]`),
      // which that flat list cannot express. Convert desugars it into marked
      // body items.
      optional($.sort_type_param_list),
      $._body_sort,
      optional($.meta_block),
    ),

    // WI-451 (§5.4 non-rigid type-variable marker). A sort's type-parameter
    // binders, after the name, op-style: `[F[T], A, B]`. A param is either SIMPLE
    // (`A`, desugars to `sort A = ?`) or HIGHER-KINDED (`F[T]`, a binder that
    // itself carries a bracketed member — the one shape the flat
    // `operation_type_param_list` lacks). Recursive: the member list reuses this
    // rule. A param may declare a default after `=` (proposal 069 §1.4: `sort
    // Box[T = Int64]`, `sort AsymmetricPair[T1, T2 = T1]`), which desugars to the
    // statement form's `default` tail.
    sort_type_param_list: $ => seq(
      '[',
      commaSep1($.sort_type_param),
      ']',
    ),

    sort_type_param: $ => seq(
      field('name', $.identifier),
      optional($.sort_type_param_list),
      optional(seq('=', field('default', $._common_type_expr))),
    ),

    // WI-454 (§5.4 surface sugar): PER-STATEMENT non-rigid type-variable binder
    // synonyms of the WI-451 enclosing-list param. `sort ?X` reuses the `?x`
    // logical-var marker as the binder name; `sort [X]` is the standalone bracket
    // binder. Both fit NEITHER `abstract_sort` (needs `= type`) NOR
    // `sort_with_body` (needs a body AND a plain `name`, not a `?`-marker / a
    // leading `[`), so they get their own productions. The token after `sort`
    // disambiguates: a plain `name` → abstract_sort / sort_with_body, a `variable`
    // (`?X`) → here, a leading `[` → the bracket binder. A structured binder
    // carries members in a BRACE body (`sort ?F { sort ?T }` / `sort [F] { sort
    // [T] }`) — brace-only on purpose: an optional `end`-form body would create a
    // dangling-`end` ambiguity (bare binder + parent `end` vs an empty own body).
    // Convert desugars all four to the SAME IR the enclosing-list form produces.
    sort_var_binder: $ => seq(
      repeat(field('description', $.description_block)),
      optional($.visibility),
      'sort',
      field('marker', $.variable),
      optional($.sort_binder_body),
      optional($.meta_block),
    ),

    sort_bracket_binder: $ => seq(
      repeat(field('description', $.description_block)),
      optional($.visibility),
      'sort',
      '[',
      field('name', $.identifier),
      ']',
      optional($.sort_binder_body),
      optional($.meta_block),
    ),

    // A structured binder's members are themselves type-variable binders ONLY
    // (`sort ?T` / `sort [T]`, possibly nested HK) — exactly mirroring the enclosing
    // HK member list `F[T, …]` (`sort_type_param_list = [ commaSep1(sort_type_param) ]`).
    // `repeat1` (not `repeat`) so an empty `sort [F] {}` is a loud parse error rather
    // than a degenerate zero-member HK carrier; admitting arbitrary `_sort_content`
    // (ops / entities / facts) would let a type parameter silently carry real
    // declarations the enclosing form cannot express.
    sort_binder_body: $ => seq(
      '{',
      repeat1(choice($.sort_var_binder, $.sort_bracket_binder)),
      '}',
    ),

    // WI-320 / proposal 045: effects-keyword sugar for an effect-row
    // variable at sort-item position. Mandatory `=` form:
    //   - `effects E = ?`    (explicit `?`)  — anonymous row variable
    //   - `effects E = X`    (bound)         — row variable bound to X
    //
    // Desugars at convert time to the pair
    //   `sort E = ?` (or `= X`)  +  `requires EffectsRuntime[Effects = E]`
    //
    // The `=` is mandatory to disambiguate from `effects_clause` (an
    // operation-clause variant) — both productions can begin `effects E`,
    // and a bare-form `effects_sort_item` collides with `effects_clause`
    // inside `operation_declaration`'s `repeat($.operation_clause)`. With
    // `=` required, the two productions are unambiguous at every position.
    // The cost: migration sites write `effects E = ?` rather than
    // `effects E` — a few extra characters, fully explicit about the row
    // variable's `?` kind.
    effects_sort_item: $ => seq(
      repeat(field('description', $.description_block)),
      optional($.visibility),
      'effects',
      field('name', $.name),
      '=',
      field('definition', $._type),
      optional($._parameter_default),
      optional($.meta_block),
    ),

    enum_declaration: $ => seq(
      repeat(field('description', $.description_block)),
      optional($.visibility),
      'enum',
      field('name', $.name),
      $._body_enum,
      optional($.meta_block),
    ),

    _body_enum: $ => choice(
      seq('{', repeat($._enum_content), '}'),
      seq(repeat($._enum_content), 'end', optional($.name)),
    ),

    _enum_content: $ => choice(
      $.abstract_sort,
      $.effects_sort_item,
      $.requires_declaration,
      $.entity_declaration,
      $.operation_declaration,
      $.operation_block,
      $.fact_declaration,
      $.constraint_declaration,
      $.rule_declaration,
      $.rule_block,
      $.describe_declaration,
      $.import_clause,
      $.proof_declaration,
      $.provides_clause,
    ),

    constructor: $ => seq(
      'entity',
      field('name', $.name),
      optional(seq('(', commaSep1($.field_decl), ')')),
    ),

    field_decl: $ => seq(
      field('name', $.identifier),
      ':',
      field('type', $._type),
    ),

    // =========================================================
    // Rule
    // =========================================================

    // A rule has body (premises after `:-`) and optional conclusion
    // (after `-:`). Without `-:`, the rule is "violation-shape" —
    // a refutation target whose body must be unsat for the proof to
    // discharge. With `-:`, the rule is a positive theorem of the
    // form `∀ vars. premises ⇒ conclusion`. Z3 discharge negates the
    // conclusion (`assert (not (and conclusion)); check-sat`); the
    // `using` clause's lift step emits the implication directly.
    //
    // The two arrows `:-` and `-:` are mirror surface forms of the same
    // implication operator (see proposal 032). Exactly one of them
    // appears per rule (or neither, for a fact); the dual-arrow form
    // `head :- body -: conclusion` no longer exists.
    //
    // Heads are comma-separated for conjunctive multi-head sugar:
    // `H1, H2 :- B` desugars at load time to two Horn rules sharing
    // body B. `⊥` may appear only as a sole head (denial); it cannot
    // be mixed with positive heads.
    rule_declaration: $ => seq(
      repeat(field('description', $.description_block)),
      'rule',
      optional(seq(field('label', $.name), ':')),
      choice(
        seq(field('heads', $.rule_heads), ':-', field('body', $.rule_body)),
        seq(field('body', $.rule_body), '-:', field('heads', $.rule_heads)),
        field('heads', $.rule_heads),
      ),
      optional($.meta_block),
    ),

    rule_heads: $ => choice(
      '⊥',
      commaSep1($._goal),
    ),

    rule_body: $ => commaSep1($._goal),

    // A goal: the cut control primitive `!`, the goal-position `let ?v = expr`
    // binding (proposal 049), or a regular `_term`. Shared by `rule_heads` and
    // `rule_body` so their comma-lists parse identically (no GLR split between
    // heads and body). Both `let_binding` and `cut` are meaningful only in a
    // body; the converter lowers a body `let` to `?v <=> expr` (unify) and a
    // body `!` to a `cut` goal, and rejects either in head position (loud).
    _goal: $ => choice($.cut, $.let_binding, $.require_goal, $._term),

    // Proposal 060.1 §8.6: a rule's requirement written with the `require` keyword —
    // `require WeakOrd[A]`, the guard `WeakOrd[A]` itself, and `require up: WeakOrd[A]`,
    // the same requirement under a name the body calls through (`up.compare(…)`) and a
    // citation's bracket binds (`cmpN[up = down](…)`). The keyword is contextual: only
    // at a goal's start, so a term `require[…]` elsewhere (`?d = require[X]`) stays an
    // application, and `require[X]` written as a goal reads as the keyword before a
    // one-element list, which the converter takes as that form.
    require_goal: $ => prec.right(seq(
      'require',
      optional(seq(field('binder', $.identifier), ':')),
      field('requirement', $._term),
    )),

    // Cut (`!`) — kernel control primitive (proposal 033.1 / WI-568). A standalone
    // `!` goal that commits to the current rule invocation. Distinct from the
    // prefix `!`/`not` operator (`prefix_term`), which is `! <atom>`: a `!` with
    // no following operand is a cut, a `!` applied to an atom is negation. The
    // two overlap on the leading `!` token, so they are declared as a GLR
    // conflict (`[$.cut, $.prefix_term]`) and resolved by lookahead — only the
    // production whose continuation parses survives.
    cut: $ => '!',

    // Goal-position `let ?v = expr` (proposal 049): directed binding sugar, distinct from
    // the expression-position `let_chain` (which carries a continuation body).
    let_binding: $ => seq(
      'let', field('var', $.variable_term),
      '=', field('value', $._term),
    ),

    // =========================================================
    // Operation
    // =========================================================

    operation_declaration: $ => seq(
      repeat(field('description', $.description_block)),
      optional($.visibility),
      'operation',
      field('name', $.name),
      optional($.operation_type_param_list),
      '(',
      optional(commaSep1($.param)),
      ')',
      '->',
      field('return_type', $._type),
      repeat($.operation_clause),
      optional(seq('=', choice(
        seq('{', field('body', $._expr_body), '}'),
        field('body', $._expr_body),
      ))),
      optional($.meta_block),
    ),

    // Distinct CST node from `sort_binding` even though tokens coincide —
    // this declares operation-local logical variables, not bindings of
    // sort parameters at an instantiation site.
    operation_type_param_list: $ => seq(
      '[',
      commaSep1($.operation_type_param),
      ']',
    ),

    // Proposal 069 §1.3 (stage 2, WI-20261023-GBH5F): `[T = Int64]` declares the type a
    // call takes for `T` where its inference leaves `T` unbound. WI-850 kept the field
    // parsed but refused it at the converter until the default had a reader. Its value is
    // a type argument's (`_common_type_expr`), as a sort parameter's default is, so a row
    // parameter's is written `{}` (user, 2026-10-24); `[T = ?]` is the bare `T`.
    //
    // Proposal 074 stage 8 (§6, H2): a parameter may be HIGHER-KINDED, with the sort's
    // spelling — `lift[F[T]](x: Int64) -> F[T = Int64]`; the member list only counts the
    // constructor's parameters, which a sort at it lines up by order (H4).
    operation_type_param: $ => seq(
      field('name', $.identifier),
      optional($.sort_type_param_list),
      optional(seq('=', field('default', $._common_type_expr))),
    ),

    // WI-727 (proposal 056): an optional leading `...` marks a VARIADIC CAPTURE
    // parameter — a trailing param that collects every named argument not matched
    // to a declared parameter into a single named-tuple record (`fix[R](p, ...args:
    // R)`). A single FUSED lexer token (`token('...')`, like the distribute-dot
    // `.(`) so it diverges at the lexer from `.` / `.(` / `A.B` and stays
    // conflict-free. "At most one, trailing" is enforced in the loader, not the
    // grammar.
    //
    // Proposal 069 §1.1: `low: Int64 = 0` declares the value a call takes for a
    // parameter it leaves out. Its value is an argument's (`_expr_body`, as a named
    // argument's), whose own body cannot consume the comma that ends the parameter.
    param: $ => seq(
      optional(field('rest', token('...'))),
      field('name', $.identifier),
      ':',
      field('type', $._type),
      optional(seq('=', field('default', $._expr_body))),
    ),

    operation_clause: $ => choice(
      $.requires_clause,
      $.ensures_clause,
      $.effects_clause,
    ),

    // WI-20260915-G9EA9 retired WI-087's `meta [..]` operation clause. The keyword
    // existed only because a bare `[...]` after the return type was grabbed as
    // return-type application args (`-> Vec3[...]`); the `@[` token that opens every
    // `meta_block` cannot continue a type, so an operation's block trails the
    // declaration like every other declaration's.

    // =========================================================
    // Const (proposal 039 — term-level named constants, WI-084)
    // =========================================================

    // A named, typed value. Carrier-independent and monomorphic BY DESIGN — no
    // params, no type-params, no effects clause: the declared type is MANDATORY
    // (`: Type` is part of the name's contract), the body OPTIONAL (`= expr`;
    // absent for a host-supplied value whose source is a registered reflect fn).
    // Modeled on `operation_declaration`'s description / visibility / optional-
    // braced-body shape and slotted into the same `_namespace_content` /
    // `_sort_content` positions. `const` is a soft keyword (only in this leading
    // declaration position), per §2.5.
    const_declaration: $ => seq(
      repeat(field('description', $.description_block)),
      optional($.visibility),
      'const',
      field('name', $.name),
      ':',
      field('type', $._type),
      optional(seq('=', choice(
        seq('{', field('value', $._expr_body), '}'),
        field('value', $._expr_body),
      ))),
      optional($.meta_block),
    ),

    // WI-840 (proposal 058 §4.7): the sort/namespace-scoped `requires`, with an
    // OPTIONAL binder naming the requirement slot (`requires O: Ord[T]`). A NAMED
    // slot is a type PARAMETER of the enclosing sort — addressable in type position
    // (`SortedSet[T = String, O = ByLength]`), so the chosen witness is part of the
    // sort's type identity; an ANONYMOUS one stays a constraint, solved and not
    // recorded. The binder is `identifier` (single-segment) and not `name`: it
    // DECLARES a parameter, it does not reference one, so a dotted spelling has no
    // meaning here — and the single-token binder keeps `requires <type>` (whose
    // `_type` may itself begin with a dotted `name`) decidable on the `:` lookahead.
    //
    //
    // Proposal 062: the same keyword with a PARENTHESISED goal, `requires
    // is_entity_of(Trust, TrustLevel)`, is a goal over the sort's type parameters that
    // every instance of the sort must satisfy. A goal is not a requirement: it names no
    // spec, so the converter makes it an item of its own and it never reaches the
    // requirement relation. The goal is a call of a relation by its name — a `fn_term`,
    // as a rule body writes it — and the two forms part on the token after the name:
    // `(` is the goal, anything else the type. A negation, `requires not(…)`, is a goal
    // too: `not` starts no type. A goal takes no binder.
    //
    // The callee is a NAME, not every `fn_term` callee: a dotted callee off a bracket
    // (`Box[V = T].holds(x)`) shares its prefix with the type member `Box[V = T].V`, and
    // a parenthesised object with a tuple type, and neither is worth a declared conflict.
    requires_declaration: $ => seq(
      'requires',
      choice(
        seq(
          optional(seq(field('binder', $.identifier), ':')),
          field('type', $._type),
        ),
        field('goal', choice(alias($._requires_goal_call, $.fn_term), $.prefix_term)),
      ),
    ),
    _requires_goal_call: $ => seq(
      field('name', choice($.name, $.absolute_name)),
      '(',
      commaSep($._fn_arg),
      ')',
    ),

    // WI-448: a trailing `requires` after an operation's return type is the
    // operation's clause (op-scoped), NOT a standalone `requires_declaration`
    // (which is sort/namespace-scoped). Both begin with the `requires` token,
    // so the GLR conflict `[$.operation_declaration]` (above) explores both
    // parses. Their costs are otherwise equal, and a comment (line or block)
    // preceding the operation tips the tie toward the standalone declaration —
    // silently re-scoping the clause's names (e.g. op-type-params) to the
    // enclosing namespace. `prec.dynamic` breaks the tie deterministically
    // toward the op-clause, matching the comment-free behavior regardless of
    // any preceding comment.
    // (`ensures` has no standalone form, so it needs no bias.)
    requires_clause: $ => prec.dynamic(1, seq('requires', $.requires_body)),
    // WI-840: an op-scoped `requires` list is OVERLOADED — one comma list carries
    // both spec requirements (`requires Eq[T]`, WI-448) and VALUE preconditions
    // (`requires neq(b, 0)`, WI-539) — and the §4.7 binder attaches only to the
    // TYPE flavor, so it must be admissible at any position of that same list
    // (`requires plus: Monoid[T], neq(b, 0)` and the reverse both parse).
    //
    // Its own production rather than an extra `_goal` alternative: `_goal` is
    // shared by `rule_body` / `rule_heads` / constraint and quantifier bodies,
    // where a `name: Type` item would be accepted and then have nowhere to go —
    // a silent drop of exactly the WI-839 class. `requires_body` is otherwise
    // `rule_body` verbatim, so a binder-free clause converts identically.
    requires_body: $ => commaSep1(choice($.requires_binder, $._goal)),

    // A NAMED requirement slot inside an op-scoped `requires` list. The binder
    // becomes an operation type PARAMETER (§4.7), so `f[plus = AddM](…)` selects
    // through the ordinary call-site bracket channel with no further grammar.
    requires_binder: $ => seq(
      field('binder', $.identifier),
      ':',
      field('type', $._type),
    ),

    ensures_clause: $ => seq('ensures', $.rule_body),
    effects_clause: $ => seq('effects', $._effect_set),

    // Effect set — single effect type or braced list. Shared between
    // `effects_clause` (operation declarations) and the arrow-type
    // `@` annotation.
    //
    // The single-effect form rejects type variants that begin with `(`
    // (tuple_type, arrow_type) — neither is meaningful as an effect.
    // Accepting them would let a malformed clause like
    // `effects (Modify self)` (a common typo for `Modify[self]`)
    // consume the `(` as the start of an arrow/tuple type and cascade
    // error recovery across the enclosing sort body. With `(` rejected
    // up-front the parser fails at the bad token and resyncs at the
    // next clause keyword.
    // WI-440: `commaSep` (not `commaSep1`) so the explicit closed-empty row
    // `{}` parses — previously `@ {}` failed the braced form and error-
    // recovered into a zero-width `simple_type` (an empty-name unresolved-
    // symbol warning downstream, with the annotation silently dropped).
    _effect_set: $ => choice(
      $._effect_type,                                   // single: E
      seq('{', commaSep($._effect_type), '}'),          // braced: {A, B} / {}
    ),

    // WI-327: extended `_effect_type` admits the proposal-045 surface
    // algebra — explicit `+E` presence, `-E` absence (lacks-constraint,
    // v1b consumer), and `merge(E1, …, En)` union (sugar for the braced
    // set form, allowing nested effect-expressions).
    _effect_type: $ => choice(
      $._spec_instantiation,
      $.effect_presence,
      $.effect_absence,
      $.effect_merge,
      $.guarded_effect,
      $.paren_guarded_effect,
    ),

    // `+E` — explicit presence. Sugar; the bare `E` form already defaults
    // to presence. Allowed on a simple effect (not on `merge(...)` —
    // doesn't compose meaningfully).
    effect_presence: $ => seq('+', field('effect', $._simple_effect)),

    // `-E` — absence / lacks-constraint. v1a parses + lowers to
    // `absent(E)`; v1b consumes via [`unify_effect_rows`]' `_a_absent`
    // slot.
    effect_absence: $ => seq('-', field('effect', $._simple_effect)),

    // `merge(E1, …, En)` — union of effect expressions. Lowers
    // identically to the braced-set form `{E1, …, En}` (each element
    // canonicalized into the same `effects_rows` merge chain). Allows
    // nesting (e.g. `merge(+A, -B, rho)`).
    effect_merge: $ => seq(
      'merge',
      '(',
      commaSep1(field('effect', $._effect_type)),
      ')',
    ),

    // WI-478 (proposal 048 §"Grammar delta"): a guarded effect-row element
    // `E :- guard` — present iff the guard is not refuted at the call site
    // (discharge is WI-067; this phase only parses + loads it). The `:- guard`
    // binds the SINGLE preceding effect, per-element, not the row.
    //
    // Bare form: the guard is a single goal `$._term`, so the row `,` stays the
    // OUTER separator (`{ A, E :- p }` is two elements, not `E` guarded by the
    // conjunction `p, …`). A conjunctive guard must use the parenthesized form.
    guarded_effect: $ => seq(
      field('effect', $._simple_effect),
      ':-',
      field('guard', $._term),
    ),

    // Parenthesized form: the `:-` body is a full Horn `rule_body` delimited by
    // `)`, so a conjunctive guard `( E :- p, q )` is expressible. The parens are
    // an ELEMENT delimiter, not a guard wrapper. The MANDATORY `:-` preserves
    // the `_effect_set` `(`-typo protection (the `effects (Modify self)` typo):
    // a bare `( E )` with no `:-` is still not admitted, so the typo fails at
    // the missing `:-` rather than consuming `(` as an arrow/tuple type.
    paren_guarded_effect: $ => seq(
      '(',
      field('effect', $._simple_effect),
      ':-',
      field('guard', $.rule_body),
      ')',
    ),

    // Simple effect — without the WI-327 composite forms. Used as the
    // RHS of `+` and `-` (the prefix operators don't recurse into
    // composite forms; `+merge(…)` is ill-formed).
    _simple_effect: $ => choice(
      $.simple_type,
      $.application,
      $.variable_term,
    ),

    // =========================================================
    // Sugar: entity, fact, constraint
    // =========================================================

    entity_declaration: $ => seq(
      repeat(field('description', $.description_block)),
      optional($.visibility),
      'entity',
      field('name', $.name),
      optional(seq('(', commaSep1($.field_decl), ')')),
      optional($.meta_block),
    ),

    fact_declaration: $ => seq(
      repeat(field('description', $.description_block)),
      'fact',
      field('term', $._term),
      optional($.meta_block),
    ),

    constraint_declaration: $ => seq(
      repeat(field('description', $.description_block)),
      'constraint',
      optional(seq(field('label', $.name), ':')),
      field('head', $._constraint_body),
      optional($.meta_block),
    ),

    _constraint_body: $ => choice(
      $.quantified_constraint,
      $.aggregation_constraint,
      seq($.rule_body, optional(choice(
        seq(':-', field('guard', $.rule_body)),
        seq('-:', field('conclusion', $.rule_body)),
      ))),
    ),

    quantified_constraint: $ => prec.right(seq(
      field('quantifier', $.quantifier_keyword),
      choice(
        // Explicit condition: forall ?x: condition -: body
        seq(field('var', $.variable), ':', field('condition', $.rule_body), '-:', field('body', $._constraint_body)),
        // Bare variable (condition is the body itself): forall ?x -: body
        seq(field('var', $.variable), '-:', field('body', $._constraint_body)),
      ),
    )),

    quantifier_keyword: $ => choice('forall', 'some', 'one', 'lone', 'no'),

    aggregation_constraint: $ => seq(
      field('aggregate', $.aggregate_keyword),
      '(',
      field('var', $.variable),
      ':',
      field('condition', $.rule_body),
      '-:',
      field('body', $.rule_body),
      ')',
      field('op', $.comparison_op),
      field('bound', $._term),
    ),

    aggregate_keyword: $ => choice('count', 'sum', 'min', 'max'),

    comparison_op: $ => choice('<=', '>=', '<', '>', '=', '!='),

    // =========================================================
    // Description blocks
    // =========================================================

    description_block: $ => token(seq('{<', /[^>]*(?:>[^}][^>]*)*/, '>}')),

    // WI-1075: a citation target is a REFERENCE, so it takes the absolute spelling
    // too. Every position that could reach the old implicit absolute rung must be
    // able to spell `..a.b.c`, or retiring that rung silently removes a reading
    // rather than renaming it — measured, `describe myroot.inner.helper` under a
    // shadowing `sort myroot` stopped loading with no spelling that worked.
    describe_declaration: $ => prec.right(seq(
      'describe',
      field('target', $._ref_name),
      repeat1(field('content', $.description_block)),
    )),

    // =========================================================
    // Proof construct (proposal 025)
    // =========================================================
    //
    // proof <rule-name>
    //   by derivation                     -- kernel SLD search
    //   by z3(timeout: 5000, logic: "LRA") -- external solver
    //   by test(runs: 1000)               -- test runner
    //   query "(assert ...)"              -- explicit external query
    //     mapping { add -> +, eq -> = }
    //   :- hint1, hint2                   -- guided derivation hints
    // end

    // Two body shapes:
    //
    //   * Single-tactic: `proof X [using Y...] by <tactic> [body] end`
    //     — one tactic discharges the whole rule.
    //   * Structured (proposal 031): `proof X (rule h_i: ... by t_i)+
    //     [using ... by t] end` — sequence of step rules followed by an
    //     optional concluding `using ... by ...` clause that discharges
    //     the enclosing lemma's head under accumulated hypotheses.
    proof_declaration: $ => seq(
      repeat(field('description', $.description_block)),
      'proof',
      field('target', $._ref_name),
      choice(
        seq(
          optional(seq('using', field('using', $.proof_using_list))),
          optional(seq('by', field('strategy', $.proof_strategy))),
          optional($._proof_body),
        ),
        seq(
          repeat1(field('step', $.proof_step)),
          optional(field('conclude', $.proof_concluding_clause)),
        ),
      ),
      'end',
      optional($.name),
    ),

    // A step inside a structured proof body. Same shape as a top-level
    // rule_declaration (single-arrow per proposal 032) plus optional
    // `using` and a mandatory `by <tactic>`.
    proof_step: $ => seq(
      'rule',
      optional(seq(field('label', $.name), ':')),
      choice(
        seq(field('heads', $.rule_heads), ':-', field('body', $.rule_body)),
        seq(field('body', $.rule_body), '-:', field('heads', $.rule_heads)),
        field('heads', $.rule_heads),
      ),
      optional($.meta_block),
      optional(seq('using', field('using', $.proof_using_list))),
      'by',
      field('tactic', $.proof_strategy),
    ),

    // The trailing `[using ...] by <tactic>` clause that discharges the
    // enclosing lemma's head under accumulated step hypotheses.
    proof_concluding_clause: $ => seq(
      optional(seq('using', field('using', $.proof_using_list))),
      'by',
      field('tactic', $.proof_strategy),
    ),

    // Comma-separated list of previously-proved lemma names that the
    // prove driver should cite as hypotheses when discharging this
    // proof. Each name resolves to a rule QN; smt-gen renders the
    // cited rule's body and splices it into the SMT preamble as
    // `(assert …)` clauses (via `ProofConfig.assumptions`).
    //
    //   proof safety_min_distance
    //     using reachability_band, distance_at_step
    //     by z3(logic: "QF_NRA")
    //   end
    proof_using_list: $ => seq(
      $.name,
      repeat(seq(',', $.name)),
    ),

    proof_strategy: $ => choice(
      field('name', $.identifier),
      seq(field('name', $.identifier), '(', commaSep1($._fn_arg), ')'),
    ),

    _proof_body: $ => choice(
      seq(':-', field('hints', $.rule_body)),
      seq(
        'query', field('query', $.string_literal),
        optional(seq('mapping', field('mapping', $.mapping_block))),
      ),
    ),

    mapping_block: $ => seq(
      '{',
      commaSep1($.mapping_entry),
      optional(','),
      '}',
    ),

    // mapping rhs is a free string token (e.g. `+`, `=`, `Int`) — to keep
    // it simple we accept either a name or a string_literal. The SOURCE is an
    // anthill name and so takes the absolute spelling (WI-1075); the TARGET is the
    // solver's symbol, which anthill's path rules do not reach.
    mapping_entry: $ => seq(
      field('source', $._ref_name),
      '->',
      field('target', choice($.name, $.string_literal)),
    ),

    // =========================================================
    // Provides construct (proposal 025)
    // =========================================================
    //
    // Inside a sort body — declares spec satisfaction:
    //   provides Stack[T = Int]
    //
    // Standalone block — delivers work:
    //   provides Stack[T = Int]
    //     language anthill
    //     rule push(?s, ?x) = cons(head: ?x, tail: ?s)
    //     proof push_pop by derivation end
    //   end
    //
    //   provides Stack[T = Int]
    //     language rust
    //     artifact "src/stack.rs"
    //     carrier { T: i64 }
    //     namespace_map { Stack: "crate::stack" }
    //     operation_map { push: "stack_push" }
    //   end
    //
    // WI-876: `operation_map` is the OPERATION-level peer of `carrier` — `carrier`
    // says which host TYPE realizes a sort, `operation_map` says which host
    // FUNCTION realizes one of that carrier's operations. Its absence is the
    // reason `Ordered.compare`'s host implementation had to be keyed on the SPEC
    // op, where it shadowed every carrier that could not be a host scalar.

    // WI-869 (proposal 058 §3.8, §4): the `:- goals` tail scopes a provision's
    // conditions to THAT provision. A sort's `requires` chain is shared by every
    // provision it makes, so a provider of two floors of one tower could not
    // condition them at two strengths — `Pair` provides `PartialEq` where its
    // components merely have the partial one and `Eq` only where they have the
    // lawful one, and one chain must pick.
    //
    // The tail is a list of SPEC INSTANTIATIONS, not `rule_body` goals: every
    // condition is `Spec[…]` over the sort's own parameters, which is what a
    // dictionary slot can hold. Admitting `_goal` would accept `neq(b, 0)` here and
    // then have nowhere to put it — the WI-839 silent-drop class, and the same
    // reason `requires_body` is its own production.
    //
    // And BOTH the spec and its conditions are `_spec_instantiation`, not `_type`: an
    // arrow or a tuple names no spec, so neither can ever be one, and admitting them is
    // not merely useless — a trailing `:-` after `_type`'s arrow-with-effect-row arm is
    // a real surface collision, because `guarded_effect` already claims `:-` after an
    // effect (`(A) -> B @ E :- guard`), which surfaces as an unresolvable GLR fork of
    // `_effect_type` against `_simple_effect`. Narrowing makes the illegal state
    // unrepresentable AND keeps the parser conflict-free.
    // WI-862 (proposal 058 §3.6, §4): `default provides X[…]` — ONE LEADING
    // MODIFIER, the `visibility` (`internal`/`public`) pattern, desugaring in the
    // loader to the `DefaultProvider` row 058 §3.6 already arbitrates.
    //
    // LEADING, and a keyword rather than an annotation, for two measured reasons.
    // A trailing `[default]` puts a bracket list immediately after a BRACKETED
    // type, which is a GLR tie against the spec's own type arguments; and `@[simp]`
    // — the annotation precedent — follows a rule BODY, never a type.
    //
    // THE MODIFIER SET IS `default` ALONE, and `coherent` is deliberately NOT in
    // it: a modifier attaches where its relation's KEY lives (058 §4), and
    // `Coherent` is keyed per SPEC, so its sugar rides the spec's own declaration
    // (`coherent sort X … end`, the `enum sort` precedent) and arrives with the
    // deferred `Coherent` re-homing. On a provision it would let a provider
    // foreclose coexistence for a spec and carrier it does not own — the mirror of
    // the no-displacement rule — so there is nothing here for it to mean.
    provides_clause: $ => seq(
      optional(field('default', 'default')),
      'provides',
      field('spec', $._spec_instantiation),
      optional(seq(':-', field('conditions', $.provides_conditions))),
      optional(field('members', $.provides_members)),
    ),

    provides_conditions: $ => commaSep1(choice($._spec_instantiation, $.slot_condition)),

    // WI-20261130-C77F3: a condition on a NAMED requirement slot's witness —
    // `provides Set[T = T] :- O: Ord[T]` holds where the provider the type binds at
    // `O` provides `Ord[T]`. The binder spelling of `requires O: WeakOrd[T]`, read as
    // a question about the slot rather than a declaration of one. A plain condition
    // (`:- Ord[T]`) asks about `T` and cannot say it: the provider a type binds at a
    // named slot is not a type any other spelling reaches. Its own node, beside the
    // plain one rather than wrapping it, so every condition written before it keeps
    // its tree.
    slot_condition: $ => seq(
      field('slot', $.identifier),
      ':',
      field('spec', $._spec_instantiation),
    ),

    // Proposal 066 (WI-20260919-1Z3E7): a provision's MEMBER block. A provision's
    // `:- goals` are in scope for exactly the operations written here, so a member
    // reads its conditions without restating them (it conforms to the spec's signature
    // unchanged) and no other body of the carrier can. `where` opens it because a bare
    // `provides X :- g … end` would leave `end` closing either the block or the sort.
    // The two body forms of a sort body. Operations (066 §3) and, since proposal 077 §1–§2
    // (WI-20261127-V69PS S2), RULES: a provision is an anonymous sort, and a rule written in its
    // block is a rule of that sort — `provides SortDomain[T = Colour] where rule fill(red) :- true
    // end`. Which relation a head names is the loader's question (077 §2: always the block's own).
    provides_members: $ => seq(
      'where',
      choice(
        seq('{', repeat($._provides_member), '}'),
        seq(repeat($._provides_member), 'end'),
      ),
    ),

    _provides_member: $ => choice($.operation_declaration, $.rule_declaration),

    provides_block: $ => seq(
      repeat(field('description', $.description_block)),
      'provides',
      field('spec', $._type),
      'language', field('language', $.identifier),
      repeat($._provides_content),
      'end',
      optional($.name),
    ),

    // WI-862 (058 §4): `provides_clause` is admitted HERE too, and it had to be.
    //
    // A `provides <Carrier> language rust … end` block (proposal 038) opens the
    // CARRIER's scope, so a spec claim written in it is a provision of that carrier —
    // the loader files it exactly as it files one written in `sort <Carrier> … end`,
    // which is why the deprecation warning fires on it. Without this production the
    // retirement would have had one spelling to move to in a sort body and NONE in a
    // binding block, i.e. it would have deprecated the only text that worked there.
    // MEASURED: migrating the 21 `fact` rows in `anthill-stl/anthill/*.anthill` without
    // it is a syntax error at every one.
    //
    // No new ambiguity: `provides_block` is NOT in this set, so the `provides` prefix
    // has one continuation here — and the block-vs-clause fork the prefix does create in
    // `_namespace_content` is one the parser already resolves.
    _provides_content: $ => choice(
      $.rule_declaration,
      $.proof_declaration,
      $.fact_declaration,
      $.provides_clause,
      $.rule_block,
      $.artifact_clause,
      $.carrier_clause,
      $.namespace_map_clause,
      $.operation_map_clause,
      $.const_map_clause,
    ),

    artifact_clause: $ => seq('artifact', field('path', $.string_literal)),
    carrier_clause: $ => seq('carrier', field('bindings', $.bindings)),
    namespace_map_clause: $ => seq('namespace_map', field('bindings', $.bindings)),
    operation_map_clause: $ => seq('operation_map', field('bindings', $.bindings)),
    // WI-889: the CONST-level peer of `operation_map` — `operation_map` says which
    // host FUNCTION realizes a carrier's operation, `const_map` says which host
    // expression realizes a carrier's bodyless `const` (the Float IEEE specials
    // `infinity`/`negativeInfinity`/`nan`). A `const` is not an operation, so it has
    // no place in `operation_map`, whose reader refuses a non-operation by design.
    const_map_clause: $ => seq('const_map', field('bindings', $.bindings)),

    // =========================================================
    // Sugar: operation block, rule block
    // =========================================================

    operation_block: $ => seq(
      'operation',
      '{', repeat($.operation_entry), '}',
    ),

    // WI-1070: the leading `description` repeat is the SAME field
    // `operation_declaration` carries — an entry is an operation, and §4.1's
    // description block attaches to the declaration it precedes. Without it the
    // block form could not even be written (a syntax error at the `{<`), which is
    // why the entry form is the one row of the WI-1070 suite that fails as a PARSE
    // error rather than as a missing fact.
    operation_entry: $ => seq(
      repeat(field('description', $.description_block)),
      optional($.visibility),
      field('name', $.name),
      optional($.operation_type_param_list),
      '(',
      optional(commaSep1($.param)),
      ')',
      '->',
      field('return_type', $._type),
      repeat($.operation_clause),
      optional(seq('=', choice(
        seq('{', field('body', $._expr_body), '}'),
        field('body', $._expr_body),
      ))),
      optional($.meta_block),
    ),

    rule_block: $ => seq(
      'rule',
      '{', repeat($.rule_entry), '}',
    ),

    // WI-893 needed a declared conflict and `prec.dynamic` here: entries are
    // juxtaposed, so a bare `[` after an entry's heads read either as this entry's
    // block or as the NEXT entry's `collection_literal` head, and a preceding comment
    // once tipped it into a junk rule with the `@[simp]` equation INERT. Since
    // WI-20260915-G9EA9 a block opens with the `@[` token, which no term begins with,
    // so the two readings no longer share a first token.
    rule_entry: $ => seq(
      optional(seq(field('label', $.name), ':')),
      choice(
        seq(field('heads', $.rule_heads), ':-', field('body', $.rule_body)),
        seq(field('body', $.rule_body), '-:', field('heads', $.rule_heads)),
        field('heads', $.rule_heads),
      ),
      optional($.meta_block),
    ),

    // =========================================================
    // Stage 0: project
    // =========================================================

    // =========================================================
    // Metadata
    // =========================================================

    // WI-20260915-G9EA9: `@[` is ONE token. A bare `[` competed with type arguments
    // (`sort Ids = List [M]` loaded as `List[M]`), with the next rule entry's
    // collection-literal head (WI-893) and with a dot-callee bracket (BAD3V), and
    // each competition lost a block silently. No effect form after an arrow's `@`
    // begins with `[`, so `@[` never continues an effect; `@ [` with a space is a
    // syntax error rather than a second spelling.
    meta_block: $ => seq(
      '@[',
      commaSep1($.meta_entry),
      ']',
    ),

    // Open-keyed: any Name optionally followed by `: Term`. Well-known
    // keys (trust, agent, timestamp, iteration, source, supersedes,
    // and the WI-139 rule-attribute flags simp/hint) have kernel
    // semantics; `unfold` is refused by the loader (WI-906); additional
    // keys are project-defined.
    //
    // Flag form: `@[simp]` is shorthand for `@[simp: true]` — the
    // converter sees a missing value and defaults to Term::Bottom,
    // and `meta_has_flag` only checks key presence regardless of
    // value, so the two forms are interchangeable for predicate
    // queries.
    meta_entry: $ => seq(
      field('key', $.name),
      optional(seq(':', field('value', $._term))),
    ),

    trust_level: $ => choice(
      'proved',
      'verified',
      $.tested_n,
      'empirical',
      'proposed',
      'stale',
      'axiom',
      'decision',
    ),

    tested_n: $ => /tested-[0-9]+/,

    // =========================================================
    // Visibility
    // =========================================================

    visibility: $ => choice('internal', 'public'),

    // =========================================================
    // Terms
    // =========================================================

    _term: $ => choice(
      $._atom_term,
      $.infix_term,
    ),

    // Atomic terms: everything except infix_term. Used as operands in
    // infix_term and prefix_term to force flat chains.
    // WI-311: the bare-reference atom is `$.name` (was `$.identifier`), so a
    // dotted application base (`scala.prelude.List[Int]`) and a qualified ref
    // share one production.
    // WI-312: factored into `_non_name_atom_term` (the dot-receivable atoms)
    // plus the low-prec `name`. A bare/dotted identifier path is now a `name`
    // node in term position too, so `p.x` / `a.b.c` / `Foo.bar` are `name`
    // (not field_access); the loader classifies ref / qualified / projection
    // via SymbolKind. `field_access` is reserved for a `_non_name_atom_term`
    // receiver (`?x.y`, `42.foo()`, `[1,2].map(f)`, `(e).y`, `Map[…].empty`).
    // WI-1075: `..a.b.c` is the ABSOLUTE spelling — a reference position only.
    // Deliberately NOT in `_non_name_atom_term`: an absolute path is a whole
    // name, so it is never a dot RECEIVER (`..a.b.c.d` is one path, not a
    // projection off `..a.b.c`).
    _atom_term: $ => choice(
      $._non_name_atom_term,
      prec(-1, $.name),
      prec(-1, $.absolute_name),
    ),

    // Every atom whose head is not a bare/dotted `name` path. This is exactly
    // the set a `field_access` object (dot receiver) may take; keeping it as a
    // shared rule guarantees the receiver set never drifts from `_atom_term`
    // when a new atom kind is added.
    _non_name_atom_term: $ => choice(
      $.string_literal,
      $.integer_literal,
      $.bigint_literal,
      $.float_literal,
      $.boolean_literal,
      $.variable_term,
      $.fn_term,
      $.application,
      $.set_literal,
      $.collection_literal,
      $.tuple_literal,
      $.nested_implication,
      $.bounded_quantification,
      $.paren_expr,
      $.ref_term,
      $.prefix_term,
      $.field_access,
      $.distributive_projection,
    ),

    // Nested implication inside a forall binder, used as a body goal.
    // (forall(?h, ?rest), Q(?h), Q(?rest) -: P(cons(head: ?h, tail: ?rest)))
    // Used by the auto-generated induction principles in proposal 025
    // for the inductive-step case of recursive constructors.
    nested_implication: $ => seq(
      '(',
      'forall',
      '(',
      commaSep1(field('binder', $.variable)),
      ')',
      ',',
      field('antecedents', $.rule_body),
      '-:',
      field('consequent', $.rule_body),
      ')',
    ),

    // Bounded quantification over a collection's elements, used as a body goal
    // (WI-027). `(forall ?x in xs: P(?x))` succeeds iff P holds for EVERY element
    // of the list `xs` (a finite conjunction); `(some ?x in xs: P(?x))` succeeds
    // iff P holds for at least ONE element (a finite disjunction). The binder is
    // instantiated to each concrete element at resolution time — it eliminates a
    // hand-written recursive list walk. Parenthesised so the comma-separated body
    // does not bleed into the enclosing rule-body conjunction (like
    // `nested_implication`). DISTINCT from the unbounded Harrop `forall` above,
    // which skolemises its binder rather than ranging over a collection.
    bounded_quantification: $ => seq(
      '(',
      field('quantifier', choice('forall', 'some')),
      field('binder', $.variable),
      'in',
      field('collection', $._term),
      ':',
      field('body', $.rule_body),
      ')',
    ),

    // Field access: ?x.y, expr.field — dot projection.
    // Desugars to field_access(object, field) in the converter.
    // Highest precedence, left-associative: ?x.y.z → (?x.y).z
    // WI-312: the object is a `_non_name_atom_term` (any atom except a bare
    // `name`). A bare/dotted identifier path (`p.x`, `a.b.c`, `Foo.bar`) is a
    // `name` node everywhere — both type and term position — so `field_access`
    // is reserved for value receivers (`?x.y`, `42.foo()`, `[1,2].map(f)`,
    // `(e).y`) and the qualified-companion case (`Map[K=…].empty`, an
    // `application` receiver). The converter folds a multi-segment standalone
    // `name` into the same `field_access(object, Ident(field))` builtin, so the
    // loader sees an unchanged term and still classifies the path (projection
    // vs qualified-ref vs application) via SymbolKind.
    field_access: $ => prec.left(10, seq(
      field('object', $._non_name_atom_term),
      '.',
      field('field', $.identifier),
    )),

    // WI-639: distributive dot projection `x.(m1, …, mn)` — distribute the
    // receiver `x` over a member list, generalizing WI-638's single-field
    // `x.f`. Desugars (in convert.rs) to the ORDERED/NAMED tuple
    // `(m1: x.m1, …, mn: x.mn)`: each member is a plain dot-member (WI-638
    // field access), resolved against `x`'s type at TYPING — so a member is
    // never a value-position scope symbol, and both keep (`x.(f1, f2)`) and
    // rename (`x.(a: f1)`) are safe. The result is the named tuple at every arity —
    // a single member is `(m: x.m)`, not the bare access it used to collapse to
    // (WI-20260818-YQB1Y). That is a CONVERT-time decision; the grammar is unchanged.
    // Expression/call members (`x.(count(), y)`) are deferred (052 OQ3).
    //
    // The opener is a SINGLE `.(` token (`token(seq('.', '('))`), not `.`
    // then `(`. `.(` is otherwise-free syntax that never occurs adjacently
    // elsewhere (field access is `x.ident`, companion calls are `X.member`),
    // so fusing it into one token is what keeps this conflict-free: the `name`
    // rule's dotted continuation uses a plain `.`, so `Ring.one` (`.` + ident)
    // and `t.(x, y)` (the `.(` token) diverge at the LEXER — no reduce/shift
    // against `name`, and no precedence fight. That in turn lets the object be
    // `_atom_term` (INCLUDING a bare/dotted `name` receiver `t.(…)` /
    // `a.b.(…)`, which — unlike single-field `t.x` — has no name-folding
    // fallback), and lets `prec.left(10)` mirror `field_access` so the prefix/
    // infix/chaining ecosystem (`!x.(a,b)`, `x.(a,b).c`) behaves identically.
    // (`.(` with interior whitespace — `x. (a,b)` — is not this token; write
    // it tight.)
    distributive_projection: $ => prec.left(10, seq(
      field('object', $._atom_term),
      token(seq('.', '(')),
      commaSep1($.projection_member),
      optional(','),
      ')',
    )),

    // One member of a distributive projection: a bare member auto-labels
    // (the identifier is BOTH the result key and the dot-member), or `a: f`
    // renames (label `a`, dot-member `f`). Both forms expose a `member`
    // field (the source dot-member); the rename adds a `label` field.
    projection_member: $ => choice(
      field('member', $.identifier),
      seq(field('label', $.identifier), ':', field('member', $.identifier)),
    ),

    // Variable with optional inline description(s): ?x {< text >}?
    // If descriptions are present, the variable term must end with '?'.
    variable_term: $ => choice(
      $.variable,
      seq(
        $.variable,
        repeat1(field('description', $.description_block)),
        '?'
      ),
    ),

    // ? = anonymous variable (each occurrence distinct, like _ in Prolog)
    // ?name = named variable (shared within scope)
    // Single token: ?name must be written without whitespace.
    variable: $ => token(seq('?', optional(/[a-zA-Z_][a-zA-Z0-9_-]*/))),

    // The functor excludes the fully-dotted `name` rule so that
    // bare `p.x` in argument position reduces to field_access
    // instead of being eaten as a nested fn_term name. The `(`
    // after field_access is the disambiguator with $._atom_term.
    // For `Name[bindings]` callees, the same trailing-token rule
    // splits: `(` → typed call, `.` → sort companion, neither → bare
    // instantiation term.
    fn_term: $ => seq(
      field('name', choice(
        $.name,
        $.absolute_name,
        $.field_access,
        $.variable,
        $.application,
        $.dot_application,
      )),
      '(',
      commaSep(choice($._fn_arg, $.rest_arg)),
      ')',
    ),

    // WI-1129 (proposal 056 §2.3) — the RULE-HEAD REST PATTERN: `rule fix(?r,
    // ...?args) <=> fix_of(?r, ?args) @[simp]`. The variadic-capture peer of the
    // `param` rule's `...args: R` marker, on the OTHER dispatch face — where the
    // operation face hands the callee a record VALUE (whose component types erase
    // the arguments, kernel spec §4.5 "no singleton types"), this binds the
    // leftover named arguments as one record OCCURRENCE a `@[simp]` macro reads as
    // SYNTAX, labels and all.
    //
    // The SAME fused `token('...')` the `param` rule carries, so it diverges at the
    // lexer from `.` / `.(` / `A.B` exactly as the distribute-dot does. Admitted on
    // `fn_term` alone rather than inside `_fn_arg` — `_fn_arg` is shared with
    // `tuple_literal` and the spec-rule arg list, neither of which has a residue to
    // capture; a rule head IS a `fn_term`, so this is the narrowest position that
    // reaches it. WHERE a `...` is legal within a call is not a grammar question
    // (a rule head and an operation-body call are the same `fn_term`), so the
    // converter refuses every non-head position (`claim_rule_head_captures`).
    rest_arg: $ => seq(token('...'), field('var', $.variable_term)),

    // A lambda may appear directly as a call argument:
    // `map(xs, lambda x -> f(x))`. The lambda body is an `_expr_body`
    // (infix_term / fn_term / etc.), none of which can consume the
    // argument-separating comma, so `commaSep($._fn_arg)` still delimits
    // arguments cleanly even though `lambda_expr` is `prec.right`.
    _fn_arg: $ => choice(
      $._positional_fn_arg,
      $.named_arg,
    ),

    // The `_fn_arg` alternatives that are NOT `named_arg` — factored out so
    // `tuple_literal`'s one-positional arm (WI-1131) covers exactly the same set
    // and cannot drift from it. Spelling that arm as `$._term` was narrower than
    // the argument grammar by two forms, and the two it missed (`(?x: T,)`,
    // `(lambda y -> y,)`) fell back into the very error-recovered `missing \`name\``
    // the arm exists to eliminate. Excluding `named_arg` is what keeps the arm
    // from overlapping the one-NAMED arm on `(a: 1,)`.
    // WI-20260829-YBBC3: the alternative is `_expr_body`, not `_term` — a COMPOUND
    // EXPRESSION (`match` / `if` / `let` / `lambda` / `proof`) is admissible in every
    // DELIMITED value position, not only as an operation body. `f(if c then a else b)`
    // is ordinary code; before this it was a syntax error and parenthesizing did not
    // help, because `paren_expr` wrapped a `_term` too.
    //
    // THE DELIMITER IS WHAT MAKES IT UNAMBIGUOUS, and that is the whole rule: every
    // compound form is `prec.right` and extends as far right as it can, so it is
    // admissible exactly where a `,` or a closing bracket stops it. None of the
    // compound bodies is a `_term` that could consume the argument-separating comma
    // (`f(match x case a -> 1, y)` is `f` of two arguments, the second `y`), which is
    // the argument that already licensed a bare `lambda` here — this generalizes it to
    // the family rather than keeping one member privileged.
    //
    // NOT widened to the positions with no delimiter: an infix operand (but for a
    // `lambda_expr` after an operator, see `infix_term`) and a dot receiver are
    // `_atom_term`, and a `set_literal` element stays a `_term` because
    // `{ a, b }` is already the block/goal-list spelling and admitting `_expr_body`
    // there is a real `rule { _term • , }` conflict (MEASURED). Those reach the
    // compound forms through `paren_expr`, which now wraps an `_expr_body`.
    _positional_fn_arg: $ => choice(
      $._expr_body,
      $.typed_var_arg,
    ),

    // WI-582: a type-annotated variable argument, e.g. `add(?x: Numeric, 0)`
    // in a rule LHS (`add(?x: T, 0)` with `T` introduced by a head `[T]`). The
    // annotation is a typed-rule-pattern bound: the loader STRIPS it from the
    // head and installs it as a `Type` constraint on the variable, so the head
    // term stays structurally `add(?x, 0)` and the discrimination tree indexes
    // it identically to the untyped form (carrier-neutral — the bound rides off
    // the structural key). Distinct from `named_arg` (`id: value`), whose name
    // is a plain `identifier`, never a `?var`; and `:` is not an operator
    // (`operator_symbol` excludes it), so a `?x` followed by `:` is
    // unambiguously a typed arg, never a continuing infix term.
    typed_var_arg: $ => seq(
      field('var', $.variable_term),
      ':',
      field('type', $._type),
    ),

    named_arg: $ => seq(
      field('name', $.identifier),
      ':',
      // A compound expression is admissible as a named-arg value too, on the same
      // terms as a positional one (`_positional_fn_arg`): the value's own body
      // cannot consume the argument-separating comma, so `f(k: lambda x -> g(x),
      // j: 2)` and `f(k: if c then 1 else 2, j: 3)` stay unambiguous.
      field('value', $._expr_body),
    ),

    // Set literal: {x, y, z} desugars to add(add(add(empty(), x), y), z).
    // {} desugars to empty().
    // No ambiguity: bare {…} = set literal, Name{…} = application.
    // prec(-2) so block-level { (rule/operation blocks, sort/namespace bodies)
    // takes precedence when ambiguous.
    set_literal: $ => prec(-2, seq('{', commaSep($._term), '}')),

    // Collection literal: [x, y, z] (head-tail `[x, y | rest]` removed, WI-560).
    // Bare [...] = collection literal, Name[...] = application (disambiguated by leading Name).
    // prec(-2) like set_literal/tuple_literal to avoid conflicts with block-level constructs.
    collection_literal: $ => prec(-2, choice(
      seq('[', ']'),                                                          // empty
      // Elements are `_expr_body` (WI-20260829-YBBC3): `[if c then 1 else 2, 3]`.
      // The `,` / `]` delimit each one exactly as a call's argument list does.
      seq('[', commaSep1($._expr_body), ']'),                                 // elements
      // Head-tail `[h | t]` removed (WI-560): it was an unused, parse-only
      // surface with no end-to-end semantics; list destructuring uses the
      // explicit `cons(?h, ?t)` constructor. A first-class collection
      // deconstruction syntax is tracked separately (see WI todo).
    )),

    // Tuple literal: (1, 2) or (x: 1, y: 2) or () for unit.
    // Uses _fn_arg to allow both positional and named args;
    // all-or-nothing naming enforced in the converter.
    // prec(-2) to avoid conflict with parenthesized expressions.
    //
    // ARITY ONE IS NAMED-ONLY (WI-1131), and the asymmetry is the whole point:
    // `(1)` MUST stay `paren_expr` — grouping — so a single POSITIONAL element
    // has no tuple spelling and the comma is what tells the two apart. A single
    // NAMED element carries no such ambiguity: `a: 1` is not a `_term`, so
    // `(a: 1)` can never be read as a parenthesized expression, and the 2+
    // requirement was over-broad there — it made the type `(a: Int64)`, which
    // has always been writable, a parameter no caller could construct an
    // argument for. Contrast `tuple_type`, whose single-component arm IS fully
    // general (`(A)` is refused at conversion, not by the grammar) because in
    // TYPE position there is no grouping reading to protect.
    //
    // The `prec(-2)` is per-alternative, NOT on the `choice`, and that is
    // load-bearing: it is what keeps `()` and the 2+ form losing to `paren_expr` /
    // block constructs, and the two one-element arms have no such rival to lose to
    // (both require a token — `:` or `,` — that no competing reading admits there).
    // Left on the wrapper it also out-ranked, at -2 against the default 0, the
    // `named_arg`/`_positional_fn_arg` -> `_fn_arg` reduction the 2+ arm needs, silently
    // resolving each one-element arm away in favour of the 2+ arm and leaving
    // `(a: 1,)` and `(1,)` error-recovered wrecks. Hoisted off them the actions are
    // equal, the choice is a declared conflict, and GLR decides it by what follows.
    //
    // The 1-POSITIONAL arm parses a form the language does not have: it is admitted
    // ONLY so `convert.rs` can refuse it at the literal's own span with a message
    // naming the real rule (`TUPLE_ARITY_ONE_IS_NAMED_ONLY`) — the WI-763
    // parse-permissive / convert-strict style already used for `(A)` in `tuple_type`.
    // Left to the grammar it error-recovered into the 2+ arm and reported a MISSING
    // node, or, when the element was named, a positional/named MIX that was not there.
    tuple_literal: $ => choice(
      prec(-2, seq('(', ')')),                                                      // unit
      seq('(', $.named_arg, optional(','), ')'),                                    // 1 named element
      seq('(', $._positional_fn_arg, ',', ')'),                                     // 1 positional: refused at conversion
      prec(-2, seq('(', $._fn_arg, ',', commaSep1($._fn_arg), optional(','), ')')), // 2+ elements
    ),

    ref_term: $ => seq('Ref', '(', $._ref_name, ')'),

    // Operator token: any sequence of operator chars (maximal munch).
    // prec(-1) ensures keywords and other tokens take priority.
    // Note: `!` is excluded — it is a dedicated prefix token. `!=` and `!==`
    // are explicit anonymous tokens in `_infix_op`; the lexer's longest match
    // takes `!==` over `!=`.
    operator_symbol: $ => token(prec(-1, /[+\-*/%^|&=<>~]+/)),

    // Flat infix: all operators at one grammar level, Pratt resolver handles precedence.
    //
    // An operand after an operator may be a `lambda_expr` (kernel-language §4.8):
    // `?f <=> lambda () -> e`. Without it `lambda` is not the keyword there (a soft
    // keyword, §2.5), and `lambda ()` read as a call to a name under the `->` operator
    // (WI-20261015-C9802). A lambda extends as far right as it can, so it is the last
    // operand: `?f <=> lambda x -> x + 1` is `?f <=> (lambda x -> (x + 1))`, and in a
    // rule body the `,` ends it. After a `requires`/`ensures` clause `=` is lexed as the
    // body separator, so `requires x > 0 = lambda y -> y` keeps `lambda y -> y` as the
    // body. MEASURED: 4199 parse states before, 5019 after; admitting it only after the
    // last operator is 5273. The other compound forms stay parenthesized here.
    infix_term: $ => prec(1, seq(
      $._atom_term,
      repeat1(seq($._infix_op, choice($._atom_term, $.lambda_expr))),
    )),

    _infix_op: $ => choice(
      $.operator_symbol,                    // symbolic: +, ->, >=, ...
      '!=',                                 // explicit (since ! not in operator_symbol)
      '!==',                                // structural inequality, the negation of `===`
      '@',                                  // effect annotation on arrows
      'or', 'and', 'mod', 'div',            // word operators
    ),

    // Parenthesized expression: (a) = a. Grouping only, no tuple.
    // Distinguished from tuple_literal by absence of comma.
    //
    // WI-20260829-YBBC3: the inside is an `_expr_body`, so parentheses are the
    // UNIVERSAL ESCAPE into the compound forms from a position that only takes an
    // atom — `(if c then a else b).foo()`, `1 + (if c then a else b)`, `match (if c
    // then x else y) case …`. Wrapping a `_term` was why parenthesizing a `match` did
    // not rescue it from an argument slot either; both halves of that bug were this
    // one rule. `convert.rs`'s `paren_expr` arm dispatches the inner node as an
    // `ExprBody` to match.
    paren_expr: $ => seq('(', $._expr_body, ')'),

    // Prefix operators: restricted to specific tokens that cannot
    // start an _infix_op, avoiding ambiguity in flat chains.
    //
    // WI-529 note: prefix `-` (→ `neg`) is intentionally NOT here. `-` is both
    // `operator_symbol` (binary `sub`) AND the leading sign of a negative
    // `integer_literal`/`float_literal` (`/-?[0-9]+/`), so adding it as a prefix op
    // collides with negative-literal lexing (it broke `eq(state.seq, -1)` in the lf1
    // spec). Prefix negation of a NON-LITERAL is written `neg(x)`; negative literals
    // (`-1`, `-0.45`) and `neg(...)` already cover the need. Unifying `-x` syntax with
    // negative-literal lexing is a separate grammar task.
    prefix_term: $ => seq($._prefix_op, $._atom_term),

    _prefix_op: $ => choice('!', 'not'),

    // =========================================================
    // Expressions (operation bodies)
    // =========================================================

    _expr_body: $ => choice(
      $.match_expr,
      $.if_expr,
      $.let_chain,
      $.lambda_expr,
      $.proof_statement,
      $._term,
    ),

    match_expr: $ => prec.right(seq(
      'match', field('scrutinee', $._term),
      repeat1($.match_branch),
    )),

    match_branch: $ => seq(
      'case', field('pattern', $._pattern),
      optional(seq('|', field('guard', $._term))),
      '->', field('body', $._expr_body),
    ),

    if_expr: $ => prec.right(seq(
      'if', field('condition', $._term),
      'then', field('then', $._expr_body),
      'else', field('else', $._expr_body),
    )),

    // Block-style let: let x = value \n body (no 'in' keyword).
    // Optional `: type` annotation between pattern and `=` (proposal 035
    // form (1)): supplies an expected-type hint to the typer for the
    // value position. The annotation also fixes the bound variable's
    // type for the body, so subsequent uses can disambiguate against it
    // (e.g. `Map.empty()` -> Map[K = String, V = Int] from the LHS).
    let_chain: $ => prec.right(seq(
      'let', field('pattern', $._pattern),
      optional(seq(':', field('type', $._type))),
      '=', field('value', $._expr_body),
      field('body', $._expr_body),
    )),

    // A lambda binds exactly ONE parameter, which is a full `_pattern`.
    // Multiple parameters are expressed by destructuring a (named) tuple:
    // `lambda (a, b) -> add(a, b)`. This is deliberate, not a limitation —
    // a single pattern binder avoids comma ambiguity when a lambda is passed
    // as a function argument (`map(lambda x -> x + 1, xs)`): the tuple parens
    // delimit the parameter, so the top-level commas unambiguously separate
    // the enclosing call's arguments. See proposal 018 §Lambda.
    lambda_expr: $ => prec.right(seq(
      'lambda', field('param', $._pattern),
      '->', field('body', $._expr_body),
    )),

    // An in-body / control-flow proof (proposal 025 §"In-body and
    // control-flow proofs", WI-538). The existing `proof` clauses
    // (`target` name, optional `using`, optional `by <strategy>`) in
    // statement position, followed by a continuation `_expr_body` — the
    // `let x = v <body>` sequencing precedent. NOT a new proof *kind*:
    // it reuses `proof_using_list` / `proof_strategy` verbatim.
    //
    // `target` is always a NAME (parse-time): a rule reference in the
    // short form (`proof recip_pos by derivation end …`, goal = that
    // rule's head, seeded from Γ), or a citation handle when `conclude`
    // is present. The goal-when-there-is-no-rule is the optional
    // `conclude <_term>` clause — an inline proposition such as
    // `conclude neq(b, 0)` over a local parameter, which has no rule to
    // name. `conclude` takes a full `_term`, so an id-only goal
    // (`conclude p`) is unambiguous: it sits in the `conclude` slot and
    // is never confused with targeting a rule named `p`.
    proof_statement: $ => prec.right(seq(
      'proof', field('target', $._ref_name),
      optional(seq('using', field('using', $.proof_using_list))),
      optional(seq('by', field('strategy', $.proof_strategy))),
      optional(seq('conclude', field('conclude', $._term))),
      'end',
      field('body', $._expr_body),
    )),

    // =========================================================
    // Patterns
    // =========================================================

    _pattern: $ => choice(
      $.pattern_constructor,
      $.pattern_tuple,
      $.pattern_literal,
      $.pattern_wildcard,
      $.pattern_var,
      $.pattern_typed,
      $.pattern_paren,
    ),

    // Parenthesized pattern: pure grouping, `(p)` = `p` — a single
    // parenthesized element is NOT a 1-tuple (`lambda (x) -> body`
    // binds one variable). The converter unwraps to the inner
    // pattern. See WI-620.
    pattern_paren: $ => seq('(', field('pattern', $._pattern), ')'),

    // A single parenthesized type-annotated binder, e.g.
    // `lambda (x: Int64) -> x`. The parens are required (a bare `x: T`
    // would clash with the `->` separator / the let-level `: type`), and a
    // single element is NOT a tuple — it lowers to the same typed
    // `pattern_var` the typer reads via the var's `type_ann` slot. A
    // dedicated NAMED node (rather than an inline `seq('(', ...)`) so a
    // lambda's `param` field resolves to exactly one node. See WI-517.
    pattern_typed: $ => seq('(', $.typed_binder, ')'),

    pattern_wildcard: $ => prec(2, '_'),

    pattern_var: $ => $.identifier,

    pattern_literal: $ => choice(
      $.string_literal,
      $.integer_literal,
      $.bigint_literal,
      $.float_literal,
      $.boolean_literal,
    ),

    pattern_constructor: $ => seq(
      field('name', $.name),
      '(',
      commaSep($._pattern_arg),
      ')',
    ),

    // Pattern argument: positional or named (name: pattern)
    _pattern_arg: $ => choice(
      $.named_pattern_field,
      $._pattern,
    ),

    named_pattern_field: $ => seq(
      field('field_name', $.identifier),
      ':',
      field('field_pattern', $._pattern),
    ),

    pattern_tuple: $ => choice(
      seq('(', ')'),
      seq('(', $._tuple_pattern_elem, ',', commaSep1($._tuple_pattern_elem), ')'),
    ),

    // A tuple-pattern element is a plain pattern or a type-annotated
    // binder (`lambda (acc: A, elem: B) -> add(acc, elem)`). The typed
    // form pins/documents each parameter's type without an expected
    // arrow context. See WI-517.
    _tuple_pattern_elem: $ => choice(
      $._pattern,
      $.typed_binder,
    ),

    // `name: Type` — a binder carrying its declared type. Distinct from
    // `named_pattern_field` (`field: subpattern`, used only inside
    // constructor patterns) and from `field_decl` (entity/arrow params).
    // Lowers to a `pattern_var` whose `type_ann` constrains inference.
    typed_binder: $ => seq(
      field('name', $.identifier),
      ':',
      field('type', $._type),
    ),

    // =========================================================
    // Types
    // =========================================================

    _type: $ => choice(
      $._spec_instantiation,
      $.tuple_type,
      $.arrow_type,
      $.type_member,
    ),

    // A type member read off a bracket, `Box[V = Int64].V`: the member of the sort at the
    // parameters the bracket binds (kernel-language.md §5.4). Without a bracket the member
    // is a dotted `name` (`Box.V`); only the applied form needs a node of its own.
    type_member: $ => seq(
      field('object', $.application),
      '.',
      field('member', $.identifier),
    ),

    // The forms that can NAME A SPEC: a bare name, an applied one, or a type variable.
    // One owner, because three positions want exactly this set — `provides`' spec and
    // its `:- goals` conditions (WI-869), and the first three arms of `_type` and
    // `_effect_type`, which spelled it out a third and fourth time. A new spec-position
    // form added to one copy and not the others is a silent omission.
    //
    // NOT used for `provides_block`'s spec or for `requires_declaration`'s type,
    // deliberately: both would be correct restrictions by this same argument, but the
    // house style is parse-permissive / convert-strict (WI-763 — "a located 'not a
    // type' beats a bare syntax error"), and neither has a conflict forcing the
    // narrowing. `provides_clause` does.
    _spec_instantiation: $ => choice(
      $.simple_type,
      $.application,
      $.variable_term,
    ),

    // Arrow type: (A) -> B  or  (a: A, b: B) -> C  or  () -> A
    //   or  (A) -> B @ E         (single effect)
    //   or  (A) -> B @ {E1, E2}  (effect set, mirrors operation `effects`)
    //
    // WI-766: the parameter list IS a `tuple_type` — there is no separate
    // `arrow_params`. A parameter list and a tuple type are the same surface, and
    // giving them two productions is what used to make `( name : Type )` ambiguous:
    // the parser had to pick a production at the `)`, one token before the `->`
    // that distinguishes them, which is outside LR(1) and forced a declared GLR
    // conflict. Sharing ONE production defers the choice entirely — `( … )` reduces
    // to `tuple_type` unconditionally, and a following `->` is then an ordinary
    // shift. MEASURED against the two-production form with its conflict: 3514 parse
    // states vs 3523, a parser.c smaller than the pre-WI-766 baseline, and ZERO
    // forks on every shape (the conflict version added 24 forked steps corpus-wide).
    //
    // What this moves rather than removes: a bare `(A)` now PARSES, as a
    // one-positional-component tuple. It is not a type (spec §4.5), and
    // `convert_tuple_type` rejects it with a located message — the same
    // parse-permissive / convert-strict split WI-763 chose for a literal in an
    // arrow parameter, where a located "not a type" beats a bare syntax error.
    arrow_type: $ => prec.right(seq(
      field('params', $.tuple_type),
      '->',
      field('return_type', $._type),
      optional(seq('@', field('effect', $._effect_set))),
    )),

    // A parenthesised type list. This is BOTH the tuple type and (per
    // `arrow_type`) an arrow's parameter list — one production, so nothing has to
    // be decided at the `)`.
    //
    // The single-component arm is therefore fully general: `(A)`, `(a: A)` and
    // `(a: "x")` all reduce here. WI-763's separately-`prec`'d denoted arm is gone
    // with the ambiguity that motivated it — with one production there is no rival
    // reading to out-rank, so no precedence is needed and none is scoped.
    //
    // Two of these are not TYPES, and both are refused with a located message
    // rather than by the grammar (see `convert_tuple_type` / `convert_arrow_type`):
    // a lone positional `(A)` is grouping-shaped and means nothing in type
    // position, and a denoted component is a value where a parameter needs a type.
    tuple_type: $ => choice(
      seq('(', ')'),
      seq('(', $._tuple_type_arg, ')'),
      seq('(', $._tuple_type_arg, ',', commaSep1($._tuple_type_arg), optional(','), ')'),
    ),

    // A component of a `tuple_type`, and so of an arrow parameter list too — they
    // are the same production since WI-766, which is why this symbol no longer has
    // to be shared deliberately: there is only one consumer.
    //
    // WI-763: `denoted_field_decl` rides here, and is refused in an arrow param at
    // CONVERSION (a param's `: T` is a type and a literal is not one) rather than
    // by the grammar — a located "not a type" beats a bare syntax error. Note what
    // is NOT widened: `field_decl` itself, which entity constructors use, so
    // `entity person(name: "foo")` stays a parse error.
    _tuple_type_arg: $ => choice($._type, $.field_decl, $.denoted_field_decl),

    // WI-763: `person: "name"` — a named-tuple TYPE component whose component
    // is a CONSTANT standing in type position. The motivating case is a
    // projection's keep spec: `Project[T = …, Keep = (person: "name", years:
    // "age")]` maps each RESULT key to its SOURCE column's name, and a name
    // reaches type position only as a denoted (WI-732 / WI-759 — there are no
    // singleton types). Its own production rather than a widened `field_decl`
    // RHS, so the two are disjoint on the token after `:`.
    denoted_field_decl: $ => seq(
      field('name', $.identifier),
      ':',
      field('type', $._type_literal),
    ),

    simple_type: $ => choice($.name, $.absolute_name),

    // WI-311: unified type/term application — `Name[bindings]`. Merges the
    // former parameterized_type (type position) and instantiation_term (term
    // position) into one node; the converter classifies type-vs-term by
    // position, the loader by SymbolKind. The base is the dotted `$.name` so
    // fully-qualified parameterized types parse (`scala.prelude.List[Int]`).
    // No precedence: it carried a prec(1) to shift into this bracket rather than
    // reduce the name and read `[…]` as a trailing `meta_block`. Since
    // WI-20260915-G9EA9 a block opens with `@[`, and generation reports no conflict
    // without it.
    // WI-20260902-JB6RS — the bracket may be EMPTY: `Foo[]` is the type `Foo` written as
    // data, where a constructor's bare name is its instance (kernel-language.md §4.4).
    // In a type position it is `Foo` itself.
    application: $ => seq(
      field('name', choice($.name, $.absolute_name)),
      '[',
      commaSep($.sort_binding),
      ']',
    ),

    // WI-20260829-BAD3V — the SAME bracket on a DOT callee, `recv.m[T = X](args)`.
    // `application`'s base is a `name`, so before this the bracket was admitted
    // exactly where the receiver chain was a pure NAME PATH — i.e. exactly where the
    // call is NOT a dot call but a qualified one (`Iterable.map[Dst = …](xs, f)`).
    // Every value-receiver dot REFUSED it: `?xs.map[Dst = …](f)` (first hop, variable
    // receiver), `[1,2].map[…](f)`, and every chained hop `xs.map(f).map[…](g)` —
    // whose callee is a `field_access`, not a `name`. Parenthesising did not rescue it
    // (`(xs.map(f)).map[…](g)`): the `field_access` builds fine over a `paren_expr`,
    // and the `[` is what has nowhere to go.
    //
    // A SEPARATE PRODUCTION, NOT A WIDENED `application` BASE, and only in `fn_term`'s
    // callee slot. BOTH HALVES MEASURED, by building the widened form:
    //   * It does not GENERATE. `application` is reachable from `_type`, so admitting a
    //     `field_access` base ripples into TYPE positions: three further GLR conflicts
    //     had to be declared before `tree-sitter generate` succeeded, two with nothing
    //     to do with dots (`_spec_instantiation` at `requires (?x, …)`, `_type_literal`
    //     at `requires (k: "s", …)`).
    //   * With those added, `?x.m [simp]` — the block's spelling at the time — read as
    //     `application(field_access(?x, m), sort_binding(simple_type(simp)))`: the
    //     attribute EATEN as a positional binding and the equation INERT.
    // Here the bracket must be followed by the call's `(`. That requirement is what kept
    // the block out while a block was a bare `[…]`; since WI-20260915-G9EA9 it opens with
    // `@[`, which this bracket cannot begin, so `?x.m @[simp]` is a block on every
    // continuation. Corpus rows "Dot rule head keeps its meta block" and "Dot fact head
    // keeps its meta block". What the `(` still decides is the JUXTAPOSED case, where a
    // FOLLOWING rule entry supplies it across a newline: `?x.m [T = Int64]` then `(a, b)`
    // is ONE entry, `(a, b)` becoming the call's arguments, and both that reading and the
    // three-entry one refuse the program — so nothing that loads depends on the choice.
    //
    // NOTE the corpus alone cannot separate the two DESIGNS: it stayed 214/214 green
    // under the widened one. `wi_bad3v_dot_type_arg_bracket_test` is what fails.
    //
    // NOT admitted OUTSIDE a call (`?x.field[T = Int]` stays a syntax error): a bare
    // bracket on a field projection has no reading.
    //
    // The CONVERTER, not the grammar, decides what the bracket means — see
    // `push_fn_term`: on a QUALIFIED callee (`Map[K = String].empty[T = Int]()`) it is
    // the call's type arguments, the channel `application` already feeds; on a VALUE
    // receiver it is REFUSED with a located error, because `Expr::DotApply` carries no
    // `type_args` field (a dot is bracket-less by construction — the WI-842 argument
    // the typer's tier-1 reasoning rests on).
    dot_application: $ => seq(
      field('name', $.field_access),
      '[',
      commaSep1($.sort_binding),
      ']',
    ),

    // =========================================================
    // Bindings (for tool params etc.)
    // =========================================================

    bindings: $ => seq(
      '{',
      commaSep1(seq($.identifier, ':', $._term)),
      '}',
    ),

    // =========================================================
    // Names and identifiers
    // =========================================================

    name: $ => prec.left(sep1(reserved('none', $.identifier), '.')),

    // WI-1075 — the ABSOLUTE path spelling. `a.b.c` is resolved through the
    // scope chain (bind the head where the reference is written, resolve the
    // rest under it, and a miss under that head is LOUD); `..a.b.c` goes
    // straight to the root, the channel `import` already uses, so nothing can
    // shadow it. The two readings used to share one spelling, which meant the
    // same rung was both the escape hatch for a shadowed FQN and a silent
    // re-root of a relative path.
    //
    // WHY `..` — THE SEPARATOR, DOUBLED. Anthill's path separator is `.`, so a
    // marker built from it rhymes with the paths it marks, the way Rust's
    // `::a::b` is its own `::` separator with an empty first segment. A borrowed
    // `..` would read as a foreign glyph in a dot-path language, and measured, it
    // also perturbs tree-sitter's error RECOVERY wherever `:` is live (it broke
    // wi852's fixture); `..` does not. A bare leading `.` rhymes best of all but
    // would permanently foreclose leading-dot method chaining (`expr` newline
    // `.map(f)`), since `.map` at a term start would parse as an absolute path.
    //
    // It is a marker, not an identifier, so it burns no name and cannot itself be
    // shadowed — unlike Scala's `_root_` or a reserved `_global`, either of which
    // a legal declaration could take, making every path under it mean the hatch.
    // The top-level scope's own name took the same lesson in WI-987: it is
    // `<global>`, which `_identifier_token` cannot produce either.
    // Verified free: `..` appears in this grammar nowhere else, and `...` (the
    // WI-727 variadic capture) stays distinct because this head token requires an
    // identifier character immediately after the two dots.
    //
    // A DECLARATION cannot spell one: `namespace`, `sort`, `operation`, … all
    // take `$.name`, and only the reference positions take this rule. `namespace
    // ..a.b` is therefore a parse error rather than a namespace whose first
    // segment is punctuation.
    // WI-1075: what a REFERENCE position takes — a relative path or an absolute
    // one. Declarations take bare `$.name`, which is what keeps `namespace ..a.b`
    // a parse error. Hidden (`_`-prefixed) so the CST shape at each site is
    // unchanged: the child is still a `name` or an `absolute_name`.
    _ref_name: $ => choice($.name, $.absolute_name),

    absolute_name: $ => prec.left(seq(
      alias($._absolute_head, $.identifier),
      repeat(seq('.', reserved('none', $.identifier))),
    )),

    // The marker and the head segment are ONE token, so a marked path's HEAD
    // SEGMENT carries the marker in its own text (`..outer`) and the whole path
    // is a flat identifier list — the same shape `name` has, which is what lets
    // every downstream reader (the parse converter's segment scan, the loader's
    // `field_access_dotted_name`) spell it as one string with nothing new to
    // learn. It also refuses `.. a.b` with a space, the rule `?name` already has.
    //
    // It does NOT restore tree-sitter's pre-marker error RECOVERY. Measured, on
    // `fact mk(x:` (wi852's fixture): before the marker, recovery kept `fact mk`
    // and put the ERROR at the `(`; with `..` reachable from a term start it
    // reports the whole line, glued or not, and with a prefix-disjoint marker
    // (`@@`) it does not. So the drift is the `:`/`..` overlap in the recovery
    // search, not the rule's shape, and it is not something `token`, `prec`, or
    // `token(prec(…))` moves — all three measured. `parse::parse` no longer
    // walks a root ERROR's children (WI-1075), so what is left of the drift is
    // the reported COLUMN on that one fixture.
    _absolute_head: $ => token(seq('..', /[a-zA-Z_][a-zA-Z0-9_-]*/)),

    identifier: $ => reserved('none', $._identifier_token),

    _identifier_token: $ => /[a-zA-Z_][a-zA-Z0-9_-]*/,

    // =========================================================
    // Literals
    // =========================================================

    string_literal: $ => /"([^"\\]|\\.)*"/,
    integer_literal: $ => /-?[0-9]+/,
    // WI-20261109-5VM2G: a BigInt constant is written with the suffix `n` (`0n`, `-7n`),
    // and is a BigInt whatever its size; an unsuffixed integer is an Int64, and one too
    // large for it is refused by the converter rather than read as a BigInt.
    bigint_literal: $ => /-?[0-9]+n/,
    float_literal: $ => /-?[0-9]+\.[0-9]+/,
    boolean_literal: $ => choice('true', 'false'),
    duration_literal: $ => /[0-9]+(?:ms|s|m|h|d)/,

    // =========================================================
    // Comments
    // =========================================================

    line_comment: $ => /--[^\n]*/,

    block_comment: $ => seq(
      '{-',
      /[^-]*(-+[^}\-][^-]*)*/,
      '-}',
    ),
  },
});

// =========================================================
// Helper functions
// =========================================================

function commaSep(rule) {
  return optional(commaSep1(rule));
}

function commaSep1(rule) {
  return seq(rule, repeat(seq(',', rule)));
}

function sep1(rule, separator) {
  return seq(rule, repeat(seq(separator, rule)));
}
