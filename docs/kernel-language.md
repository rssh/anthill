# Kernel Language Specification

The kernel language is the minimal formal language of the anthill knowledge base. It defines four constructs that the reasoning engine understands natively — everything else in the anthill is built on top of these as entity types in standard namespaces.

This specification is **self-contained**: it can be implemented without reference to the high-level design document ([metasystem-design-draft.md](../metasystem-design-draft.md)), which provides motivation and vision but is not formal.

## 1. Design Principles

1. **Minimal kernel.** Four constructs: `namespace`, `sort`, `rule`, `operation`. The kernel is deliberately small — analogous to the kernel of a proof assistant (Lean, Coq) that is small, trusted, and verifies proofs, while tactics (large, untrusted) find them. `entity` is syntactic sugar (see §6).

2. **Rule is THE knowledge primitive.** All knowledge in the KB is expressed as rules (Horn clauses). `fact` and `constraint` have a rule/denial logical reading. This unifies ground assertions, derived knowledge, and integrity constraints at the language-model level; the current execution boundary for constraints is narrower (§6.2, §8.4).

3. **Algebraic specification.** The kernel is in the tradition of algebraic specification languages (OBJ, CafeOBJ, Maude): a namespace declares sorts (unspecified, type aliases, or defined types), operations (typed behavioral specs with contracts), and rules (laws).

4. **Partial formalization.** Any named declaration can have one or more **description blocks** (`{< >}`) — free-form text preserved as KB facts. Each block is stored as its own indexed `anthill.reflect.DescriptionInfo` fact. Combined with anonymous variables (`?`), this allows a spectrum from fully informal to fully formal within the same language. A fact, an unlabeled constraint and an unlabeled rule that stores a **clause** are described under the label they are given (§4.1); a body-less rule **declaration** under the predicate it declares.

5. **Everything carries metadata.** Every fact has provenance (who, when, trust level, iteration). Trust is attached to facts, not to agents.

## 2. Lexical Conventions

### 2.1 Encoding

Source files are **UTF-8**.

### 2.2 Comments

```
-- single line comment (to end of line)
{- multi-line
   comment -}
```

Comments nest: `{- outer {- inner -} still outer -}`.

### 2.3 Identifiers and Names

```
Identifier   ::= (Letter | '_') (Letter | Digit | '-' | '_')*
               | '"' [^"]+ '"'                        -- quoted identifier (unimplemented)

Name         ::= Identifier                           -- simple: "transfer"
               | Name '.' Identifier                  -- qualified: banking.accounts.transfer

AbsoluteName ::= '..' Name                            -- absolute: ..banking.accounts.transfer
```

The first alternative is exactly what both implementations tokenize
(`[a-zA-Z_][a-zA-Z0-9_-]*` — `tree-sitter-anthill/grammar.js`'s
`_identifier_token`, scaland's `Tokens.identToken`); a **leading `_` is
admitted**, which is what makes §8.6's *The top-level scope* argument load-bearing.

Quoted identifiers would allow arbitrary strings as names: `"my weird name"`.
**Neither implementation parses one**, and adding one would re-open the
collision §8.6 closes — see that section before doing so.

A `Name` is resolved **relative** to where it is written; `..` asks for the
**root** instead, and is admitted only in *reference* positions — a term, a type,
a citation — never in a declaration (§8.6). `..` is a marker rather than an
identifier, so it names nothing and can itself never be shadowed.

### 2.4 Literals

**Primitive literals** (the five built-in types):

```
StringLit   ::= '"' (StringChar | Escape)* '"'
StringChar  ::= any character except '"' and '\'
Escape      ::= '\"' | '\\' | '\n' | '\r' | '\t'
              | '\u{' HexDigit{1,6} '}'              -- a Unicode scalar value
IntLit      ::= '-'? Digit+                          -- Int64
BigIntLit   ::= '-'? Digit+ 'n'                      -- BigInt: 0n, -7n
FloatLit    ::= '-'? Digit+ '.' Digit+
BoolLit     ::= 'true' | 'false'
```

**A literal's type is its spelling** (WI-20261109-5VM2G). `7` is an `Int64` and `7n` a
`BigInt`, whatever their size; an `IntLit` too large for an `Int64` is refused ("integer
literal 99999999999999999999 overflows Int64; write 99999999999999999999n for a BigInt"),
not read as a `BigInt`. A `BigInt` printed as a literal carries its suffix, so it reads back
as the `BigInt` it printed. The suffix is what lets a guard compare a `BigInt` with a
constant of its own type — `effects { Error[DivisionByZero] :- PartialEq.eq(b, 0n) }`; the
`Int64` literal `0` there is refused, as every comparison of two types is (§5.4).

`\u{…}` names a character by its code point in hex — `"\u{1b}"` is ESC — and must name
a Unicode scalar value (no surrogate, nothing above `10FFFF`). Any other escape is an
error, as is a malformed `\u`: `"\q"` does not read as `"q"`. A string printed as a
literal — a query answer, a persisted fact — uses the same escapes, spelling every
control character other than `\n` `\r` `\t` as `\u{…}`, so the text reads back as the
string it printed and a control character in data never reaches a terminal raw.

`Float` has no literal for its IEEE specials; they are the consts `Float.infinity`,
`Float.negativeInfinity` and `Float.nan`, and a printed one is spelled by that name. The
name reads back as the Float it names: a const in a clause's data slot is its value
(§5.9), so a persisted `+∞` reloads as `+∞` (WI-20261001-KDMQS).

**Compound literal sugar** (desugars to `Fn` terms using prelude constructors):

```
DurationLit ::= IntLit ('ms' | 's' | 'm' | 'h' | 'd')   -- 5m → Duration(5, "m")
ListLit     ::= '[' Term (',' Term)* ']'                  -- [a, b] → cons(a, cons(b, nil))
```

### 2.5 Keywords

All keywords are **context-dependent** (soft), following the Scala 3 approach: a word is a keyword only in a syntactic position where it is expected; elsewhere it is an ordinary identifier. Only `true` and `false` are reserved. One NAME is reserved beside them: no declaration may be called `Self`, which is the enclosing sort at its own parameters wherever a type is read (§5.2).

| Context | Soft keywords |
|---------|--------------|
| Top level / namespace body | `namespace`, `sort`, `rule`, `operation`, `requires`, `entity`, `fact`, `constraint` |
| Namespace header | `import`, `end` |
| Visibility (prefix) | `internal`, `public` |
| Operation | `requires`, `ensures`, `effects` |
| Rule | `:-` (operator, not keyword) |
| Infix operators (word) | `or`, `and`, `mod`, `div` |
| Infix operators (symbol) | `@` (effect annotation on `->`) |
| Prefix operators (word) | `not` |
| Metadata | `trust`, `agent`, `iteration`, `source`, `supersedes` |
| Trust levels | `proved`, `verified`, `tested`, `empirical`, `proposed`, `stale`, `axiom`, `decision` |
| Block delimiters | `end` (only after a block body) |

### 2.6 Whitespace

Whitespace (spaces, tabs, newlines) separates tokens but is not significant for parsing. No indentation sensitivity.

## 3. Block Delimiters

All compound constructs support two styles:

```
Body[F] ::= '{' F '}'    -- brace-delimited
           | F 'end'      -- end-marker-delimited
```

Both styles are interchangeable. A file may mix styles freely.

## 4. Terms

Terms are the building blocks of all knowledge. They appear inside rules, constraints, operation contracts, entity fields, and metadata.

```
Term ::= Const(type, value)            -- ground value: 42 : Int64, "hello" : String
       | Var(type, name)               -- unification variable: ?x : Int64
       | Fn(name, args: [Term])        -- compound: account(?id, ?owner, ?bal)
       | Ref(Name)                     -- reference to named entity: banking.Money
       | Quoted(language, source)      -- verbatim host-language fragment (see §4.2)
```

### 4.1 Description Blocks

Description blocks (`{< >}`) attach human-readable text to declarations. Unlike comments (`--`, `{- -}`), description blocks are **structural** — they are preserved as `anthill.reflect.DescriptionInfo` facts in the KB. Multiple description blocks can be attached to the same target; each block is stored as its own fact, ordered by an index argument.

```
-- Inline description on an abstract sort:
{< The element type >}
sort T = ?

-- Multiple description blocks on a sort with body:
{< Core banking entity >} {< See RFC-042 for rationale >}
sort Account
  entity account(id: AccountId, balance: Money)
end

-- Standalone describe declaration (appends to existing descriptions):
describe Eq.T {<
  The type that supports equality comparison.
  Must be a concrete type, not a type constructor.
>}

-- Inline description on a variable in any term position (trailing ? closes):
rule test: foo(?x {< the x value >} ?)
constraint positive: gt(?amount {< must be non-negative >} ?, 0)

-- Multiple description blocks on a variable:
operation withdraw(amount: ?T {< monetary type >} {< must support subtraction >} ?) -> ?T
```

Description blocks can appear in three positions:

1. **Before a declaration keyword** (`sort`, `operation`, `const`, `rule`, `fact`, `entity`, `constraint`, `namespace`) — describes the declaration that follows. For an `operation` this holds in BOTH spellings — the standalone `operation NAME(…)` and an entry of an `operation { … }` block — and the description attaches to the entry it precedes, not to the block.

   **Every rule that stores a clause, every fact and every constraint has a label** (WI-20261121-MVQP8). One written without — a `fact` always is — gets the label it would have if one were written: the name of the predicate its head states, `-`, and an 8-character hash of its content, `pos-K3M9Q2XA`. An equation is named by its subject, a quantified constraint by its innermost consequent; a head that states no predicate (an operator, a variable, `⊥`, an aggregation) by its kind, `rule-…`, `fact-…`, `constraint-…`. The hash is of the clause's **canonical form** — its kind, then its tokens with comments and description blocks left out and each variable renamed by its first occurrence — so another clause never changes a label, renaming a variable or reformatting leaves it, and `fact p(1)` and `rule p(1) :- true`, one clause, share one; changing what the clause says changes it.

   A generated label is an ordinary name (an identifier may hold `-`) and is in every respect a written one: it is defined in its scope, it is the target of the clause's blocks, `describe` and `using` reach it, a constraint is reported by it (§6.2), and a multi-head rule takes its first head's. A message that names a clause by its label says where the clause is written. **A clause the loader derives has a label too** (WI-20261121-G8E02, proposal 075). It has no text to generate one from, so its label is the name of what derived it. An induction principle's one clause is labeled `<Sort>.induction` (`IntList.induction`), and a sort domain's own clause `<Sort>.domain`: the principle's and the domain's own names. A domain's case for a constructor is labeled with the domain's name, `-` and the constructor's (`IntList.domain-i_cons`). A bodied operation's defining rule is `<op>__defeq`, and a constraint's goals clause `<label>-goals`. Any other clause the loader derives is a row about a declaration: a reflect row (`SortInfo`, `EntityInfo`), a provision, or an operation's equation. It is labeled as a fact written without a label is, by the predicate's name, `-` and a hash of the row, under the declaration it is about (`IntList.SortInfo-K3M9Q2XA`). Only the principle's and the domain's labels are names a program can write. Every other derived label is made for its one clause: a proof prints it, and no written name resolves to it. So every clause the loader stores has a label, and a proof names each clause it uses by it (§8.3, *The proof of a goal*). A fact a program asserts while it runs is not the loader's and has none. A body-less rule **declaration** (proposal 061, §5.3) stores no clause and takes no label — a label on one is refused, because a declaration stores no clause for a citation to cite — and its target is the predicate symbol it brings into existence, a `DescriptionInfo.target` of exactly the kind a `sort` or an `operation` gets.
2. **After `describe Name`** — standalone, can reference any named symbol. Appends to existing descriptions.
3. **After a variable (`?` or `?name`), closed by trailing `?`** — describes what the variable represents in that rule, constraint, fact, or operation contract. The trailing `?` delimiter disambiguates variable descriptions from declaration descriptions.

Multiple `{< >}` blocks on the same target each emit a separate fact with an increasing index, preserving declaration order. The `describe` construct emits additional `DescriptionInfo` facts for its target, enabling incremental annotation across files (the index counter is per file, so declaration order is encoded within a file, not across files).

Descriptions are stored as `anthill.reflect.DescriptionInfo(target, content, index)` facts — one fact per block, with a 0-based per-target `index`. For variables, the target is the variable's term in the KB; for a declaration, it is the declaration's qualified symbol term. A labeled rule's target is its citation label, so a multi-head rule still emits once; a labeled constraint's label is likewise a `Constraint` symbol in its declaring scope. A generated label is its clause's target, as a written one is (`shop.big-MXPH78PX`). A body-less rule's target is the **predicate** it declares — the same symbol a call site names and a standalone `describe` reaches, so the two spellings share one target and one index counter.

| Purpose | Syntax | Structural? |
|---------|--------|-------------|
| Commenting out code | `--` (line), `{- -}` (block) | No — discarded by parser |
| Description / documentation | `{< >}` (description block) | Yes — preserved as KB facts |

### 4.2 Quoted Terms

`Quoted(language, source)` embeds host-language fragments verbatim. A `Quoted` term IS formal — just in a different language. Host-language embeddings can interpret it.

```
Quoted("scala", "case class Account(id: Long, balance: BigDecimal)")
```

### 4.3 Primitive Types

The kernel has only four primitive types for `Const` values:

| Type | Values |
|------|--------|
| `String` | `"hello"`, `"src/main/scala"` |
| `Int64` | `0`, `42`, `-1` |
| `Float` | `3.14`, `-0.5` |
| `Bool` | `true`, `false` |

**Everything else is a compound type** — defined via `sort` and `operation` in the `anthill.prelude` standard namespace (see §4.4). Literal syntax for compound types is sugar:

| Literal | Desugars to |
|---------|------------|
| `5m` | `Duration(5, "m")` |
| `30s` | `Duration(30, "s")` |
| `[a, b, c]` | `ListLiteral(a, b, c)` — lowered to the `List` `cons`/`nil` spine unless a declared type names another collection (§4.6) |
| `{a, b, c}` | `SetLiteral(a, b, c)` — built by typing through the provider of `Set` its element type selects: `HashSet` where the element type provides `Hash`; refused at load where none does |

### 4.4 The Prelude Namespaces

Common compound types are defined in standard prelude sorts using the kernel's own constructs. **Parametric types are sorts with unspecified sub-sorts** — instantiated via **inline type expressions** `Name[bindings]`. **Sum types are sorts with entity constructors** — `sort S { entity C₁(...), entity C₂(...) }` enumerates constructors (see §5.2).

> **Canonical source:** The prelude definitions below are extracted from `stdlib/anthill/prelude/`. Those `.anthill` files are the canonical source; this section is for reference.

```
-- Duration: a non-parametric prelude sort
sort anthill.prelude.Duration {
  entity Duration(amount: Int64, unit: String)         -- duration(5, "m")
}

-- Timestamp: a non-parametric prelude sort
sort anthill.prelude.Timestamp {
  entity Timestamp(value: String)
}

-- List: a parametric sort (T is the unspecified sort parameter)
sort anthill.prelude.List
  sort T = ?                                         -- type parameter (unspecified)
  entity nil                                         -- empty list
  entity cons(head: T, tail: Self)                   -- cons cell

  operation length(l: Self) -> Int64 =
    match l
      case nil() -> 0
      case cons(_, xs) -> add(1, length(xs))
  -- WI-580: the operation BODY is the single source of truth. Its equational
  -- (`<=>`) and relational (Prolog-style) views are DERIVED from the body on
  -- demand — a ground call folds via the eval bridge; a non-ground occurrence
  -- (a relational `length(?l) <=> ?n` or a bare `member(?x, ?l)` goal) is served
  -- by the SLD one-step body-unfold, NOT by hand-written duplicate rules. See
  -- docs/design/abstract-interpreter-and-rules.md §3.3.
end

-- Option: a parametric sort
sort anthill.prelude.Option
  sort T = ?                                         -- type parameter (unspecified)
  entity none                                        -- absent
  entity some(value: T)                              -- present
end
```

**`some`-coercion (WI-408).** A value of type `T` supplied for an
`Option[T]` slot — an entity field or an operation argument — is implicitly
wrapped in `some(...)`, so the value is properly `Option`-typed at runtime
(the first slice of the implicit-conversion framework; the general framework
is deferred). The insertion happens once per boundary: in the typer for
operation-body constructors and calls (a synthesized `some(...)` node), and
in the loader for term-world content asserted before the typing pass —
fact fields and rule-body entity atoms, so a bare pattern (`depends_on:
cons(...)`) matches the wrapped facts. A variable in the slot binds the
whole `Option` value and is never wrapped; a value already headed by
`some`/`none` is left alone; a bare value under a *nested*
`Option[Option[T]]` is rejected (one wrap is inserted, never a guessed
double-wrap). The canonical in-KB term form of `some` is the named
`some(value: v)`; a source-written positional `some(v)` is canonicalized at
load.

```
-- PartialEq: equality
sort anthill.prelude.PartialEq
  sort T = ?
  operation eq(a: T, b: T) -> Bool                          -- =
  operation neq(a: T, b: T) -> Bool = Bool.not(eq(a, b))    -- !=
end

-- The ordering tower is THREE floors (library proposal 007, WI-1109), because
-- "total" and "antisymmetric" are two questions and `Ord` used to answer both:
--   PartialOrd  gt/lt/gte/lte; NO totality (a NaN operand answers false). Float.
--   WeakOrd     `compare`; TOTAL, and CONGRUENT w.r.t. Eq (eq(a,b) => compare=0).
--               Its kernel may be strictly COARSER than Eq, so it partitions the
--               carrier into classes — a comparator chosen by a key lives here.
--   Ord         adds ONLY the converse law (compare=0 => eq), so the kernel IS Eq.
--               No new operation, the way Eq adds only reflexivity over PartialEq.
-- One-to-one with C++20 <compare>: partial_ordering / weak_ordering / strong_ordering.
-- `Ord provides WeakOrd[T = T]` and that ONE clause is its whole content (WI-1110):
-- a carrier writes one provision, the lower floor is DERIVED, and the same clause
-- puts a WeakOrd dictionary inside an Ord one so an `Ord`-constrained body can reach
-- `compare`. `WeakOrd`'s own `requires Eq[T]` / `requires PartialOrd[T]` reach the
-- carrier through it, which is why `Ord` restates neither. See §5.1's
-- "`requires` and `provides` are both chain entries".
-- (ILLUSTRATIVE — the snippet keeps `gt`/`lt`/`gte`/`lte` inline for brevity. The
-- shipped `WeakOrd` declares `compare` and INHERITS those four from `PartialOrd`,
-- which is load-bearing rather than tidy: declaring them on both specs would give a
-- carrier providing both two `sort_ops` entries for one short name, and which wins
-- is HashMap-iteration order. See `stdlib/anthill/prelude/ordered.anthill`.)
sort anthill.prelude.WeakOrd
  sort T = ?
  requires Eq[T]
  requires PartialOrd[T]

  operation {
    gt(a: T, b: T) -> Bool          -- >
    gte(a: T, b: T) -> Bool         -- >=
    lt(a: T, b: T) -> Bool          -- <
    lte(a: T, b: T) -> Bool         -- <=
  }

  rule {
    lt(?a, ?b)  <=> gt(?b, ?a)                    -- oriented rewrites: `<=>`
    lte(?a, ?b) <=> gte(?b, ?a)
    gte(?a, ?b) <=> not(lt(?a, ?b))
    antisymmetric: ⊥ :- gt(?a, ?b), gt(?b, ?a)    -- constraint (a body test): stays `=`/`:-`
  }
end

-- Additive: the `+` / `-` SYNTAX CATEGORY — the operations those operators mint, and
-- nothing else. A carrier claims it when it genuinely adds (money, durations, offsets,
-- vectors) without owing a multiplication it does not have.
sort anthill.prelude.Additive
  sort T = ?

  operation {
    add(a: T, b: T) -> T           -- +
    sub(a: T, b: T) -> T           -- - (binary)
    neg(a: T) -> T                 -- - (prefix)
    zero() -> T                    -- additive identity
  }

  rule {
    add_comm:  add(?a, ?b) <=> add(?b, ?a)                     -- laws are equational heads: `<=>`
    add_assoc: add(add(?a, ?b), ?c) <=> add(?a, add(?b, ?c))   -- symmetric; citable both ways via `using`
    add_identity: add(?a, zero) <=> ?a
  }
end

-- Numeric: the arithmetic BUNDLE — every category at once, plus the comparison surface.
-- It declares NO operation: it reaches them by `provides`, so one `provides Numeric[T = C]`
-- gives a primitive arithmetic carrier `+ - *` and the comparisons in one row.
sort anthill.prelude.Numeric
  sort T = ?
  requires PartialOrd[T]          -- IEEE Float is Numeric but only PARTIALLY ordered

  provides Additive[T = T]
  provides Multiplicative[T = T]
end
```

**Infix and prefix operators** desugar to an application of a named operation — `a + b` to `Additive.add(a, b)`, `!a` to `not(a)`, etc. The full operator table is in §6.6. The prelude sorts above define the operations these operators desugar to; the operators are available when the corresponding sort is required (e.g. `requires Additive[T = Money]` for `+`, or `requires Numeric[T = Money]` for the whole arithmetic bundle). Three targets are **position-directed** — `not` / `or` / `and`, so `!`, `|` and `&`. Each is a resolver primitive over reified `Term` goals in a rule-body goal position (`anthill.kernel.not` negation-as-failure, `anthill.kernel.or` disjunction, `anthill.kernel.and` conjunction) and a dispatched `Bool` operation as a value expression (`Bool.not` / `Bool.or` / `Bool.and`) — an operation body, and a rule body's or a query's computed slot, an operand of `=` or `<=>` among them — see §6.6.

**An operator names its operation ABSOLUTELY, so it is not the same thing as writing the bare name** (WI-20260825-KD9SW). Eleven operators — `+ - * / %` and `= != < <= > >=` — desugar to the *address* of the spec operation they mean (`..anthill.prelude.Additive.add` and so on), not to the short name. (`parse::pratt` carries a twelfth entry, prefix `-` → `Additive.neg`, for the same reason the other eleven are there; §6.6 explains why no surface form reaches it — a prefix `-` on a non-literal collides with negative-literal lexing and is not provided, so negation of a value is written `neg(x)`.) The three boolean connectives `| & !` do the same (WI-20260825-P9Y67), differing only in **what** they address: a resolver primitive (`..anthill.kernel.or`), not a spec operation, because a connective dispatches on no carrier and there is no spec for it to be split out of. Their **value** reading is unaffected — the position routing of §6.6 runs on the resolved symbol, so an address at the goal spelling reaches `Bool.or` in an operation body exactly as the short name did. They differ from the eleven in one further way, and it is smaller than it looks (WI-20260826-XED22): their implicit-tier entries are **gone** as well, so a written bare `or(…)` / `and(…)` needs an import like any other name. A written bare `not(…)` needs none — not because of the tier, but because `not` is a **prefix operator**, so `not(x)` is minted with the address and never runs the name ladder at all. The consequences are worth stating plainly, because this is the one place where the sugar is not a source-level rewrite:

- **An operator cannot be captured.** A declaration or import that binds `add` in the enclosing scope changes what a written `add(a, b)` means and leaves `a + b` alone. Before this, `import myapp.Money.{add}` silently retargeted every `+` in the file.
- **It costs no polymorphism.** The address names the *spec* operation, which is what dispatches, so a carrier providing `Additive[T = Money]` still answers `money(700) + money(25)` through its own `add`.
- **Refactoring `a + b` to `add(a, b)` is therefore not always meaning-preserving**, and the reverse likewise. Where the bare name is in scope as something else, the two answer differently and nothing diagnoses it. Writing the operation's own name — imported, or qualified as `Additive.add(a, b)` — is the spelling that says what is meant.
- **A written bare name still resolves by scope**, so a file that calls one of these operations by name imports it (`import anthill.prelude.PartialOrd.{gt}`). There is no implicit tier behind them any more; the operator needs none because it carries its address.

**Instantiation** — via inline type expressions (`Name[bindings]`):

```
entity Project(
  name   : String,
  tools  : List[T = String],
  modules: Option[T = Module]
)

operation lookup(key: String) -> Option[T = Account]
```

The inline form `List[T=Int64]` refers to the sort `List` with unspecified sort parameter `T` bound to `Int64`. This is the Maude view mechanism expressed as a type expression.

**Grammar:**

```
Type ::= RefName                                        -- simple type reference (§2.3: Name or ::Name)
       | RefName '[' [SortBinding (',' SortBinding)*] ']' -- inline instantiation; as a TYPE `Foo[]` is `Foo` — as data they differ (§4.4)
       | RefName '[' [SortBinding (',' SortBinding)*] ']' '.' Identifier -- type member: Box[V = Int64].V (§5.4)
       | VariableTerm                                 -- logical variable: ?, ?T, ?T {< desc >}+ ?
       | TupleType                                    -- tuple type: (Int64, String), (a: Int64, b: String), ()
       | ArrowType                                    -- arrow type (function sort)

ArrowType ::= TupleType '->' Type                        -- pure function
            | TupleType '->' Type '@' Type               -- effectful function

-- The parameter list IS a TupleType (WI-766) -- one production, so `->` never
-- has to be predicted at the closing paren.
```

**Arrow types** describe function-sorted values. `(A) -> B` is the sort of pure functions from `A` to `B`. The parameter list is always parenthesized, disambiguating `->` in type position from `->` in operation return type position. Parameters can be named (using the same syntax as named tuple elements):

```
(Int64) -> String                         -- unary function
(A, B) -> C                             -- binary function
() -> A                                 -- thunk (nullary)
(acc: A, elem: B) -> A                  -- named parameters
(A) -> B @ Modifies(S)                  -- effectful function
(A) -> B @ (Modifies(S), Errors(Err))   -- multiple effects
```

Arrow sorts associate to the right: `(A) -> (B) -> C` is `(A) -> ((B) -> C)`.

**A UNIVERSALLY QUANTIFIED type has no production here, and that is deliberate** (WI-1083).
`∀A. (x: A) -> A` is a type the language *has* — it is what a type-parameterized operation's
name denotes when it is used as a function value — but nothing writes one: every binder in
anthill attaches to a **declaration** (`operation map[Dst, EffP](…)`, `sort [F] { … }`,
`sort T = ?`), never to a free-floating type. A bare `[A]` prefix could not be the spelling in
any case: types are terms, so a leading bare `[…]` is the collection literal of §4.6, and the
form would need a keyword like every other binder the language has. The quantified form is
therefore **inferred, never written**: it is minted where an operation first becomes a value
(§5.4, "as a FUNCTION VALUE") and eliminated at the reference that names it. Its structural
form is `TypeExtractor.PolyType(binders, context, body)` — `binders` a list of the bound
**variables** (so `id` links each to its occurrences in `body`, per §8.1's rule that a variable's
identity is its `id` and not its name), `context` the constraints those binders must satisfy, and
`body` the arrow they quantify. It is **∀ by construction** and stores no quantifier: the
polarity rule of §8.1 already makes the quantifier a function of *position*, so a per-binder one
could disagree with the position it sat in; and the existential needs no binder node at all,
being implied by the return position at a declaration and already opened to a `Skolem` at a use.

**`context` is `∀a. C a => t`** (WI-20260904-50B2K): each element is a spec application over the
binders (`Additive[T = ?a]`), and the empty list is the plain ∀. It is a **separate slot, not a
per-binder bound** — a binder is `TypeParam ::= Name ['=' Type]` (§5.4) and has no spelling for `T: Additive`
— and it does not give a **sort's** written `requires` a second owner, because the types that
carry one have no declaration to write it at: a lambda's inferred ∀ is the whole record of what
its binders demand. It is discharged at the **∀-elimination**, where the binders become concrete
and the constraint becomes answerable: each application hands the lambda the dictionary at the
type it gives the binder, as a call supplies an operation's `requires` — the enclosing
declaration's own where its `requires` covers that type, a provider's otherwise, and a load error
where none or two answer. Under `requires Store[State = Other]`, `let f = lambda x ->
Store.peek(x)` applied as `f(buf(v: 7))` reaches the provider at `Buf`; a lambda handed on
unapplied takes its dictionary where it is referenced. Full rationale on the `PolyType`
declaration in `stdlib/anthill/prelude/sort.anthill`.

**Every arrow is a `Function`** (proposal 002). `(p₁: T₁, …, pₙ: Tₙ) -> R @ E` is
`Function[A = (p₁: T₁, …, pₙ: Tₙ), B = R, E = E]`: the parameter list is the tuple `A`, and an
arrow carries no parameter count. So `(a: A, b: B) -> R` and `((a: A, b: B)) -> R` are one type,
and `(Int64, Int64) -> Int64` is `Function[A = (Int64, Int64), B = Int64]`. One parameter is not
a one-component tuple: `(p: T) -> R` is `Function[A = T, B = R]`, so the binder name of
`(v: Int64) -> Int64` is no part of its type, and `() -> R` is `Function[A = (), B = R]`. The
parameter list is a tuple type, so its labels are distinct (§4.5): `(a: Int64, a: Int64) -> Int64`
is refused where it is written.

**Two matches relate tuples, and they are different.**

* The **tuple match** relates a value of one tuple type to an expected tuple type: by name, with
  width and permutation (§4.5). `(name: "x", age: 7)` meets `(age: Int64)`.
* The **application match** relates the arguments of an application to its **target**, the tuple
  of the function applied: a positional argument meets the component at its position, a named
  argument the component with its label, and each component is met once. A call's arguments meet
  an operation's parameters so (§5.4). Over `f: (x: Int64, y: Int64) -> Int64`, `f(7, y: 1)` gives
  `x = 7` and `y = 1`.

`(Int64, Int64)` reaches `(a: Int64, b: Int64)` by the application match, by position, and does
not meet it by the tuple match, which relates no named tuple to a positional one (§4.5).

**One tuple is always the argument list.** `f((x₁, …, xₙ))` is the application `f(x₁, …, xₙ)`,
and so is `f(t)` for any one argument `t` whose type is a tuple: its components are the
arguments, named where the tuple names them. This holds for a call through a function value and
for a call of an operation by its name alike (§5.4). Over `r(t: (Int64, Int64), n: Int64 = 100)`,
`r((1, 2))` gives `t = 1` and `n = 2`, and is refused at `t`; naming the parameter,
`r(t: (1, 2))`, passes the tuple as `t`.

**Applying a function value checks its arguments** by the application match against its `A`, so
a wrong-typed value in any position is a **load error**, not a run-time trap. Where `A` is not a
tuple, the one argument is `A`. The call-side conversions of any other argument position apply,
notably the `Option` some-coercion (a bare `T` supplied for a declared `Option[T]` is wrapped). At
load the application is converted to its tupled form, `f(7, 1)` over `(x: Int64, y: Int64) -> R`
to `f((x: 7, y: 1))`: the conversion needs `A`'s labels, which the run time does not have.

**A lambda's binder names name its arguments** where its own value is applied. Its tuple has no
labels (below), but a named argument of a call of the lambda's value meets the binder of that
name, as it would meet the component of that label: over `let g = lambda (a, b) -> a`,
`g(a: 1, b: 2)`, `g((a: 1, b: 2))` and `g((b: 2, a: 1))` each give 1, and `g(c: 1, b: 2)` is
refused at `c`. The names are no part of the type. Wherever the value meets another function type
it does so as the positional tuple it is, so `let f = lambda (a: Int64, b: Int64) -> a + b` then
`List.foldLeft([1, 2, 3], 0, f)` gives 6, and through a parameter of a function type it is that
type's labels, not the binders', that a call names. A binder that is no single name (`_`, a
literal, a nested pattern) names nothing, and only a positional argument reaches it.

The same check reaches a callback whose declared type is still **polymorphic**
(`apply2[T](f: (x: T, y: T) -> R, …)`). A component type is deferred only while it is
*genuinely* polymorphic — a variable the call has already pinned is **resolved and then
decided**, including one pinned by a *sibling* argument, so `both[X](f: (x: X) -> R, g: (x: X) ->
R)` refuses a `g` that contradicts the `X` its `f` fixed (WI-1084 for the result position, WI-1085
for the parameter; the same rule that makes two `List[T = X]` arguments agree, WI-836). How many
components `A` has is decided regardless, since instantiation does not change it.

**A callable where a function type is expected.** An operation or a lambda stands where
`Function[A, B]` is expected when the expected `A` reaches the callable's own tuple by the
application match: the slot will apply it so. An operation's tuple is its parameters:
`two(a: Int64, b: Int64)` has `(a: Int64, b: Int64)`. A lambda's tuple is its pattern's:
`lambda (a: Int64, b: Int64) -> …` has `(Int64, Int64)`, with no labels (its binder names name
its arguments only in a call of its own value, above). A callable of one
parameter, or of one binder, has that parameter's type. When the two tuples carry the same
labels, the components meet by label; otherwise the labels are mapped by position, the first to
the first. Over `take(f: (x: Int64, y: Int64) -> Int64) -> Int64 = f(7, 1)`,
`impl(y: Int64, x: Int64) -> Int64 = x` carries the same labels, so `take(impl)` gives `impl`
`x = 7` and returns 7; `impl2(z: Int64, x: Int64) -> Int64 = x` does not, so `x` maps to `z` and
`y` to `x`, and `take(impl2)` returns 1. A lambda of several binders is therefore mapped by
position: `List.foldLeft([1, 2, 3], 0, lambda (a: Int64, b: Int64) -> a + b)` hands `foldLeft`'s
`acc` to `a` and its `x` to `b`.

A callable of **one** parameter, written where the function type is expected, takes the whole
tuple as that parameter's value, and to it the tuple is data: a component its tuple lacks is
dropped, as the tuple match drops it. So
`lambda (p: (age: Int64)) -> p.age` stands where `A = (age: Int64, name: String)`, and over
`age_of(p: (age: Int64)) -> Int64`, `age_of(person)` with `person = (name: "x", age: 7)` returns
7. A callable of several parameters refuses a component that meets none of them, as a call
refuses an argument with no parameter (§5.4).

No parameter count stands beside the tuple: the callable's tuple says it. `lambda (a, b, c) -> …`
has the three-component tuple `(_, _, _)`, so given to
`take2(f: Function[A = (Int64, Int64), B = Int64])` it is refused by the application match, two
arguments meeting three components, and an operation of three parameters is refused the same way.
A callable of one parameter has its parameter's type for its tuple, which `A` meets whole. Where
`A` is not yet known (a rigid type parameter), the match waits for it.

The run time makes the same match where the callable takes the tuple: an operation of several
parameters takes them from its components, by label or by position as above, and a lambda hands
the tuple to its pattern (§4.7).

**A function value at another function type.** A value whose type is a function type meets
another function type only where the two tuples have the same components and agree on which is
which: they carry the same labels in the same order, or one of them is positional (its labels the
synthetic `_1.._n`) and the two are mapped by position. Any other pair is refused, labels in
another order and unrelated labels alike, since the mapping the value's callable takes was fixed
where it became a value (WI-1088). With `inner(g: (x: Int64, y: Int64) -> Int64)`, `inner(f)`
stands for `f: (x: Int64, y: Int64) -> Int64` and for `f: (Int64, Int64) -> Int64`, and is refused
for `f: (y: Int64, x: Int64) -> Int64` and for `f: (p: Int64, q: Int64) -> Int64`, while `inner`
given an operation or a lambda written at the slot meets it as above. A function value drops
nothing: its type does not say how many parameters its callable has, so a value of type
`(age: Int64, name: String) -> Int64` does not stand where `A = (age: Int64, name: String,
id: Int64)`, whichever callable it holds, and a value of type `((age: Int64)) -> Int64` does not
stand where `A = (age: Int64, name: String)`, though `age_of` written there does.

> An arrow records its own parameters beside its type: one formed from a lambda or an operation,
> and one written in any type position that names one of them in its row or as a projection's
> receiver (`mk() -> (x: Cell[V = Int64]) -> Unit @ {Modify[x]}`). A row label naming one (`Modify[k]` of
> `lambda (k: Cell[V = Int64]) -> put(k, 5)`) is that parameter, by its position, wherever the
> value goes (the callback row check below). Two arrows are compared with their parameters
> matched by position, so the names are no part of the type: `(v: A) -> R` and `(w: A) -> R` are
> one type, and so are `(k: Cell[V = Int64]) -> Unit @ {Modify[k]}` and
> `(j: Cell[V = Int64]) -> Unit @ {Modify[j]}`, while a label naming a value in scope,
> `{Modify[d]}`, is another row. The binder name of a function of one parameter is no label, so
> `f(v: 1)` over `f: (v: Int64) -> R` is refused. A parameter type or the result may project
> another parameter of the same arrow, in either order, as an operation's may: `(x: Box, y: x.E)
> -> x.E`, `lambda (y: x.E, x: Box) -> y`. An application reads such a projection at the argument
> that parameter takes, so `f(box(v: 1), 7)` takes `y: Int64` and answers `Int64`; a cycle,
> `(x: y.E, y: x.E) -> R`, is refused. A parameter is named there only as a projection's
> receiver: a bare name in a parameter type or the result is a type, so `(a: a) -> a` under a
> type parameter `a` takes and answers that type. An arrow written inside another sees its
> parameters too, and an application re-keys a label of its result to the argument's place, as a
> call of an operation returning a callback does: `g(c)` over `g: (k: Cell[V = Int64]) -> (u:
> Unit) -> Unit @ {Modify[k]}` answers a function writing `c`. A callback's parameter named
> `result` is refused, as an operation's is.

The `@` token annotates effects on the arrow, consistent with the term-level Pratt operator where `a -> b @ c` desugars to `arrow_effect(a, b, c)`. A pure arrow `(A) -> B` desugars to `arrow(params..., B)` in the KB; an effectful arrow `(A) -> B @ E` desugars to `arrow_effect(params..., B, E)`.

The braced annotation `@ {…}` admits the proposal-045 row algebra: bare labels (present), an explicit row variable (`?` anonymous, `?r` named, or a declared row binder `E` — an **open** row, §5.5), and `-e` absence atoms (`lacks` constraints). `@ {}` is the explicit closed-empty (pure) row, identical to no annotation. An absence-only annotation (`@ -Modify[x]`) is a **closed** row carrying the lacks constraint; the co-finite "anything except `e`" is written with an explicit open base — `@ {?, -Modify[x]}` or `@ {Eff, -Modify[x]}` (WI-440 row-openness decision: an implicit fresh tail would be unnameable by the enclosing operation, which must declare the row it incurs when applying the callback). A callback parameter's row is checked at each call site against the argument operation's declared row, with the callback's binder places aligned to the argument's own parameters by the mapping the argument meets the slot with (above): by label where the two tuples carry the same labels, by position otherwise (`Modify[c]` on the first parameter of `(c: Cell, d: Cell)` matches `Modify[x]`/`-Modify[x]` on the first of `(x: Cell, y: Cell)`); an unresolved place in a `-…` absence label is a load-blocking error (the constraint would be vacuous). **An absence over a row VARIABLE** (`-R` — written, or spliced from `-s.E` over a row whose tail is a variable, `E = {Error[Foo], R}`) denies that whole row, not a label (WI-20260929-0RP29, user decision 2026-10-01): a row holding `R` itself violates it — `{R, -R}` is uninhabitable as `{e, -e}` is, and a callback raising `R` is refused where `-R` is required — and beside a RIGID `R` (the enclosing operation's own row, unknown where the check runs) neither a label nor another rigid row variable can be shown outside it (`{Error[Foo]}` or `{Q}` where `{EffP, -R}` is required), so each is refused — unless the callback's own row lacks `R`. An **unwritten** row is such a row as well: inside `use(s: Strm[T = Int64], …)` the stream's row is the projection `s.E` — `use`'s own, unknown there — so an absence over it (`-s.E`) is held exactly as `-R` is. A callback typed by the enclosing operation STATES it — `g: (x: Int64) -> Bool @ {Q, -R}`, `@ {Error[Foo], -s.E}` — and that type holds the operation's own callers to it (an instantiation making `Q` and `R` overlap is `{e, -e}`, refused at that call); the refusal names this repair. The rule holds of every callback argument however it is written — an operation, a lambda, a parameter, a name bound by a `let` or a pattern, a field (`h.f`), a call's result — and under a call-site bracket as without one; a label an absence denies, and a closed row, are judged of each alike. The ALIGNMENT is read off the argument's type, whatever the value came through: a label naming one of the parameters the type records (above) is read at that parameter's position, so a lambda taken out of a tuple, by a pattern or out of a list is aligned as the lambda written at the call is. A label naming a value in scope names that value. A label left naming a binder out of its scope that the type does not record — an enclosing lambda's, named by a lambda it returned and applied to an argument that names no place, or a part of a parameter the lambda destructures — is refused where the declared row speaks of one of its own binders in the same effect. A row variable of the argument's row is judged as well. The declared row is read as the call fixes it: a row parameter of the called operation is what the call's bracket says, or what the arguments determine, and one that neither fixes takes the callback's own row. No row variable takes a label over the callback's own parameter, which names nothing outside the arrow: a callback writing its own parameter is refused at a slot whose row does not name that parameter, `run(q, lambda (z) -> put(z, 5))` over `f: (k: Cell[V = Int64]) -> Int64 @ {EffP}`, and at a constructor's field whose row is the sort's row parameter, `box(g: lambda (z) -> put(z, 5))` over `entity box(g: (z: Cell[V = Int64]) -> Int64 @ {EB})`, whatever binds `EB` afterwards. What is left in the declared row is labels and row parameters of the enclosing operation. Such a parameter stands for a row chosen by the enclosing operation's own caller, unknown where the check runs, so nothing but the parameter itself can be shown to lie inside it: a callback raising `R` conforms to a declared row that holds `R`, whatever stands beside it, and a label the declared row does not write, another row parameter `Q`, or a write to the callback's own parameter where the row names none is refused. The caller says the row whole (`run[EffP = {R, Error[Foo]}](…)`). What the callback's row lacks does not exempt what it presents. The row a call tests is the row as that call reads it: an absence spliced from a projection denies what the argument's row holds, so `@ {EffP, -s.E}` at `EffP = {Error[Foo]}` over a stream raising `Error[Foo]` is `{e, -e}`. An operation's OWN row holding and lacking one row parameter (`effects {Q, -Q}`) is refused at its declaration, as `{e, -e}` is. The constraint is a lacks constraint, not a row difference: nothing subtracts `R` from `Q`. Read as a label, the variable matched none and `-R` constrained nothing.

The arrow sort `(A) -> B` is equivalent to `Function[A, B, E = {}]` from stdlib — the empty effect row, written. The effectful arrow `(A) -> B @ E` is equivalent to `Function[A, B, E]`. `Function` declares its row `effects E = ? default {}`, so a `Function[A, B]` that leaves `E` unwritten takes the default and is the pure arrow too, in every position — a parameter, a return, an annotation, a rule's bound, an alias — and a callable raising anything is refused there. `Function[A, B, ?]` is the effect-polymorphic spelling: the explicit `?` keeps the row open (§8.1). `Function` is the unified sort for all callable values — pure and effectful. Effect subtyping applies: a pure function can be passed where an effectful function is expected (`Function[A, B, E = {}] <: Function[A, B, E]` for any `E`).

Import and instantiation are separate concepts: `import` makes names visible, inline `Name[bindings]` instantiates sort parameters. They are not bundled together.

**Instantiation as term:** The `Name[bindings]` syntax is valid both in type position and in term position. In term position, it is a sort instantiation as a first-class value — a term like any other, so it can be asserted, queried and bound:

```
-- An ORDINARY fact whose head is a sort instantiation: it enters the rule index and a
-- goal `Eq[T = ?q]` answers from it.
fact Eq[T = Int64]
```

The goal is written with the bracket too. `Eq(T: ?q)` is an APPLICATION, and `Eq` names no constructor, predicate or operation, so it is a load error rather than the type (*A name has a reading in each context*, below). It used to answer from the fact, because the two surfaces built one term (WI-20260902-JB6RS).

This follows the "types are terms" principle: sort instantiations are knowledge, expressible as facts.

*It is not a spec claim.* "Int64 satisfies Eq" is a PROVISION and is written `provides Eq[T = Int64]` — in `Int64`'s own body, or in a `namespace Int64 … end` secondary entry at its address. The two were one construct until WI-20260917-S8JYF retired the `fact` spelling of a provision (058 §4); see §5.1.

**Entity instances and sort membership:** An entity constructor applied to arguments produces a term that inhabits the enclosing sort. For example, given `sort Modify { sort T = ? entity Modify(target: T) }`, the term `Modify(store)` is an instance of sort `Modify[T = typeof(store)]`. This means entity instances can appear in sort binding positions — `Modify[store]` is `Modify` instantiated with target `store`:

```
-- Sort-level: Modify parameterized with any target, written in `Modify`'s own body
provides Effect[T = Modify[?]]

-- Value-level: Modify applied to a specific parameter
operation persist(store: Store, fact: Term, meta: Meta) -> FactId
  effects {Modify[store], Error}   -- store will be mutated; operation can fail
```

Because types are terms, a type expression may contain logical variables and concrete value terms directly: the KB's unification machinery handles abstract bindings (`Modify[?]`) and concrete ones (`Modify[store]`) uniformly, with no separate type-variable mechanism. This is the precise content of "types are terms" — the type sublanguage (the `Type` grammar above) is the *normal-form* fragment of terms (names, parameterized applications, tuples, arrows) plus logical variables, over which sort membership and `refines` are decided structurally.

A type argument may also be a **value** rather than a sort — `Modify[store]` indexes the `Modify` effect type by the value `store` (proposal 027.1: `Modify[c]` on a parameter, `Modify[result]` on a return, `Modify[result.a]` per projection). This is *value-dependent* typing: the value is carried as `TypeExtractor.Denoted(value: <occurrence>)` so it is recognised as a value indexing the type, not a sort reference (WI-302; WI-361). The grammar already admits the surface forms (names and field projections in `[...]`); `Denoted` is the structural form that keeps the value distinct from a bare sort reference (`Ref(S)`).

**A name has a reading in each context, and the context's own comes first** (WI-20260902-JB6RS; user, 2026-10-17). Every place a term is written is a **type context** or a **data context**:
- A **type context** is a type annotation (`x: T`, `-> T`, a field's or a const's type), a binding inside a bracket (`List[T = …]`, `Vector[Int64, N]`, `Modify[c]`), and the spec of a `requires` or `provides`.
- A **data context** is everywhere else: a logical position and a data slot of a clause (§8.3, §5.9), and an operation body's expression.

A name has a **type reading** when it names a sort or a type parameter, and every constructor has one, because a constructor is a sort in its own right (§6.3). A name has a **data reading** when it names a constructor (its instance), a parameter, a local, a field path, a const, or an operation. The context's own reading is taken when the name has one. The other is taken only when the name has none:

| the name | in a type context | in a data context |
|---|---|---|
| a sort with no constructor or operation of its name (`Int64`, `Shape`, `Cell`) | the type | the type, as a value (proposal 055) |
| a constructor, nested or standalone (`red`, `Untrusted`, `Foo`, `WorkItem`) | its type (`Text[L = Untrusted]`) | its instance: `Foo` is `Foo()` |
| a sort that shares its name with an operation (`Positive` beside `operation Positive(x)`) | its type (`requires Positive[T = A]`) | the operation |
| a parameter, a local, a const (`c`, `N`) | the value (`Modify[c]`, `Vector[Int64, N]`) | the value |

A value stands in a type only as an argument of a bracket. An annotation whose whole type is a value — an operation's name (`x: Buf.tag`), a rule's, a const's (`x: c`), a parameter's — names no type, and is refused.

So a bare name's reading is decided by its context and by what it names, and by nothing else: not by the slot's expected type, not by which head a bracket follows, and not by how many fields a constructor declares. In a data context, dropping `()` changes nothing: `p(Foo)` is `p(Foo())`. A constructor that takes fields, written bare there, is its application with every field fresh — the pattern `account()` in a clause (§8.3), and an incomplete construction, refused, in an operation body.

**Only a BARE name falls back.** A written surface decides by itself. `S(…)` is an application in either context, so it needs a constructor, predicate or operation named `S`: `Shape()` over a sort with no entity `Shape`, and `Eq(T: ?q)` over a spec, are load errors, not the type. `S[…]` is a type in either context.

**A constructor's type, written as data, takes the bracket.** In a data context a constructor's bare name is its instance, so its type is written `Foo[]` — the bracket with no bindings — as `Foo[X = Int64]` writes it with bindings: `facts_of(kb(), WorkItem[])`, `covers: [Alpha831[]]`. A sort whose name has no data reading — no constructor and no operation of that name — needs no bracket (`facts_of(kb(), Cell)`).

**A sort that shares its name with an operation has the two readings a constructor has** (WI-20261022-7EXEY; user, 2026-10-22). One scope may declare both — `sort Positive { sort T = ?  operation sign(x: T) -> Int64 }` beside `operation Positive(x: Int64) -> Bool` (WI-751). The sort is the name's type reading and the operation its data reading, and each context takes its own: `requires Positive[T = A]` is the spec requirement and `requires Positive(x)` the operation's call, `-> Positive` is the sort, and a bare `Positive` in a data context is the operation (`apply(Positive, 3)` passes its function value). The type written as data takes the bracket, `Positive[]`, and is the term the type contexts build, never the operation's. A bracket's binding is a type context too, so `Box[V = Positive]` binds the type — except at an **operation slot** of the bracket's sort, which binds the operation (`Combiner[T = A, combine = Positive]`): the slot decides, as at a provision's binding (WI-974). Both hold in either declaration order. The sort and the operation are one name and two declarations, and neither's body reads the other's names bare: a rule in the sort's body does not see the operation's parameters (§8.6), and the operation reads the sort's members by the sort's name (`Positive.sign`), as any declaration beside the sort does. Reflect's `kind` reports `Sort` for the type and `Operation` for the name, whichever was written first. *Not yet:* the reflect facts that describe the sort's own declaration (`SortInfo`, a provision's spec in `SortProvidesInfo`, `SortRequiresInfo`, …) name it by the plain symbol, so `kind` of one reports `Operation` (WI-20261022-2PZB7). Before, the pair had one identity: `Positive[T = A]` was stored as the call `Positive(T: A)`, and WI-974 refused the bracketed requirement rather than let it be read as one.

**A type written as data and an instance are never one term.** The reading is decided where the term is built, and the term keeps it: a type written as data is carried as a type value — on the data side, what `Denoted` is on the type side — and an instance as the application it is. Their labels are never what separates them. Over `sort Foo { sort X = ?  entity Foo(X: X) }`, `fact held(Foo[X = Int64])` is not found by `:- held(Foo(X: ?v))`, and over a fieldless `entity Bar`, `fact p(Bar())` is not found by `:- p(Bar[])`. Two spellings of ONE type are one term: `Foo[Int64]` is `Foo[X = Int64]`, the positional binding taking the sort's next unfilled parameter (§5.1). In a fact, a rule's head and a rule's body alike it is a value of `Type`, and a field takes it as a parameter takes an argument: under `entity num(i: Int64)`, `fact num(i: Box)` is refused, `expected Int64, got Type (Box)`, as `num(i: Box)` is in an operation body.

This is distinct from *constructing* a `Type` by a computation. An operation call that returns a `Type` (e.g. building `List[T = apply_subst(env, t)]` — the term-backed `Fn{List, named}`, WI-361) is ordinary expression code that constructs the type term directly — it is not type-annotation syntax and does not use, or need, the `[...]` instantiation sugar.

Additional types are introduced via `sort` declarations (unspecified, type alias, or defined) in any namespace.

### 4.5 Tuples and Parenthesized Expressions

**Parenthesized expressions** `(a)` are grouping — `(a) = a`. They are valid wherever a term is expected.

**Tuple sorts** are structurally-typed anonymous products. There is one concept: **named tuples**. Every element has a name. Positional syntax is sugar for auto-generated names `_1`, `_2`, `_3`, ...

A tuple type is the sort `NamedTuple` applied to its components, one parameter per label, in order; it is written only as tuple syntax, and no sort provides `NamedTuple`. Its `PartialEq` and `Eq` are derived from its components' (§8.3), and so are its `TypeValue` (§5.4) and its `SortDomain` (§5.3), which is not written: a `provides SortDomain[T = (Colour, Colour)]` is a load error. A type pattern at a tuple admits by the tuple's `<:` (§5.4). A `PartialEq` a sort writes at a tuple type answers there in place of the derived one, and the tuple's `Eq` is then not derived: `W provides PartialEq[T = (Int64, String)]` is the instance at `(Int64, String)`, and `Eq` there is written beside it.

The auto-generated names are **one-based and canonical**: a component at source index `i` is named exactly `_<i+1>`, with no leading zeros. Every other `_`-prefixed identifier is an ordinary **user** label — `_0` (outside the range), `_01` (not the string `_1`), `_b`, and a `_2` written at a position other than the second. A user label keeps its position, is reachable only by that name, and is never re-slotted positionally; a synthetic one is erased when the tuple is printed back to surface syntax, since positional syntax is how it was written. (WI-786/WI-790.)

**Component ORDER is part of a tuple's type identity** (WI-788), *alongside*
component names. A component is identified by its **name and its position**
together: two tuple types are related **slot by slot**, with the names required to
agree at each slot. So a **permutation is never admitted**, at any position
(argument, return, parameter, component) — `(a: Int64, b: String)` and
`(b: String, a: Int64)` are different types because the positions disagree, and
`(a: Int64, b: String)` and `(Int64, String)` are different types because the
names disagree (proposal 004 rule 4 — no subtyping between named and positional).

Numbering a tuple's components `_1.._n` by definition order is a useful way to
*see* that position is part of identity, but it is **not a normalization** —
nothing rewrites a named tuple into positional form. Read literally it would erase
names and make `(a: A)` the same type as `(_1: A)`, which rule 4 refuses. Both
coordinates are checked; neither is discarded.

Order is identity because a tuple's components are read *positionally* wherever
names are unavailable or not what is being asked: an application's positional arguments
meet its target's components by position (the application match, §4.4), and unification asks whether two tuples are
the same type, which a reordering changes. Where a *consumer* reads by name, order
does not participate — that is `<:`, and the two must not be conflated.

Both of a tuple's readers are name-keyed. Component **access** always was
(§Field access, mode 3); **destructuring** became so in WI-803
(§"Destructuring binds by LABEL"). Before that it read by slot, and the
disagreement was the source of a whole family of silent wrong answers — a binder
bound to one component while the type checker had typed it from another. Note
that the read discipline could not have gated the *relation*: a value flows
through a `Function[A, B]` *parameter* to a consumer chosen at a different call
site than the one relating it to `A`, so the site admitting a permutation cannot
know which reader it will meet. Making every reader name-keyed is what removes
the question.

**Width subtyping is name-keyed**: `S <: T` requires every component `n : T_n` of
`T` to appear in `S` with `S_n <: T_n`, and `S`'s extra components — dropped from
*anywhere*, not only the end — are simply not observed. So `(A: TA, B: TB, C: TC)
<: (A: TA, C: TC)`. Order plays no part in `<:`; it belongs to *identity*, and the
two are different relations.

**Permutation is a subtyping rule too** (WI-803): `(b: String, a: Int64) <:
(a: Int64, b: String)`. Every consumer of a value typed `(a: Int64, b: String)`
asks for its components by *name*, and a value carrying both answers regardless of
the order it wrote them in. This is the same principle as width — `<:` is
name-keyed throughout — and it is *not* in tension with order being identity,
because they are different relations. Conflating them is the mistake to avoid: it
is what made an earlier rule refuse `(A, B, C) <: (A, C)`, a correct program.

This holds because **destructuring binds by label**, not by slot
(§"Destructuring binds by LABEL"). Until it did, a permutation admitted by `<:`
handed a destructuring binder a component the checker had typed from a different
field — an operation declared `-> Int64` returning a `String` with no error at
load or run time (WI-788) — and the rule was held back for that reason alone. The
defect was in the reader; the relation was right.

```
-- Tuple types (in type position)
TupleType ::= '(' ')'                                              -- unit
            | '(' TupleTypeArg ')'                                 -- 1 element (named, as a type)
            | '(' TupleTypeArg ',' TupleTypeArg (',' TupleTypeArg)* [','] ')'  -- 2+ elements

TupleTypeArg ::= Type | Name ':' Type | Name ':' Literal

-- Tuple literals (in term position)
TupleLiteral ::= '(' ')'                                           -- unit value
               | '(' Name ':' Term [','] ')'                       -- 1 element (NAMED only)
               | '(' FnArg ',' FnArg (',' FnArg)* [','] ')'        -- 2+ elements
```

**Disambiguation (term position):** `Name(...)` preceded by a name is function application. Otherwise the FIRST element decides. A leading `name :` makes `( … )` a tuple at any arity — `a: 1` is not a term, so `(a: 1)` has no parenthesized-expression reading to compete with. A leading *term* makes it a tuple only when a comma and another element follow: `(a)` is grouping, `(a, b)` is a tuple.

**Arity one is named-only** (WI-1131), and the asymmetry is forced, not an omission. `(1)` must stay grouping, so a lone *positional* component has no spelling and a trailing comma cannot conjure one: `(1,)` is refused, with a message naming this rule rather than a syntax error. A lone *named* component is a tuple literal, with or without the trailing comma.

The trailing comma is the one place a reader — and the parser — must look past the comma: `(a: 1,)` closes a one-element tuple while `(a: 1, b: 2)` continues a two-element one, and nothing at the comma itself separates them. Everything else here is decided by the token after `(`.

**Disambiguation (type position)** needs no lookahead either, because a parenthesized type list is *one* construct: `TupleType` is also an arrow's parameter list (WI-766). `( … )` is read as a tuple type unconditionally, and a following `->` simply makes it the parameter list of an arrow. Nothing has to be decided at the `)`.

Which readings are *valid* is then a separate question from how they parse, and two forms parse but are not types:

- A bare `(A)` is a parameter list (`(A) -> B`) but **not** a type. A single parenthesized type is neither grouping nor a 1-tuple; written where a type is expected it is an error.
- A denoted component is a tuple component but **not** a parameter: `(a: "x") -> B` is an error, since a parameter's declared type is a type and a literal is not one.

Both are reported where they occur, with the offending construct named — a located error rather than a syntax error, which is the reason the grammar admits them at all.

A one-component tuple type must therefore name its component: `(a: A)` is a 1-tuple, and the name is what carries the field label, so the named form is the only one that says something a bare `A` does not.

That type has an arity-matching literal: `(a: 1)` is a one-component tuple *value* and conforms to `(a: Int64)` directly, so a parameter declared `(a: A)` can be given an argument written at the call site. A one-component tuple type is thus inhabited two ways — by its own literal, and by width subtyping from a wider tuple (`(a: 1, b: 2)` conforms to `(a: Int64)` as well).

The surface is still not symmetric between types and terms, but only in the direction the disambiguation rule forces: a bare `(A)` parses in type position and is refused as a type, while a bare `(1)` in term position *is* a valid term — grouping — and so cannot also be a 1-tuple.

**Denoted components** (`Name ':' Literal`, WI-763) — a component may be a *constant standing in type position*, which lowers to a `denoted` exactly as a literal type **argument** does (`Vector[Int64, 3]`; see "value-in-type" below). This is what makes a projection's keep spec writable: `Project[T = (name: String, age: Int64), Keep = (person: "name", years: "age")]` maps each result key to its source column's *name*, and a name reaches type position only as a denoted, since there are no singleton types. One asymmetry follows from the surface grammar rather than from the type system, and is deliberate:

- A literal is **not** admissible where a component is always a type: an entity field declaration (`entity person(name: "foo")`) or an arrow parameter (`(a: "x") -> B`) is an error.

**All-or-nothing naming:** either all elements have explicit names or none do. Mixing `(a: Int64, String)` is an error.

**Distinct component names** (WI-805): a named tuple's component names must be
distinct. This is the same rule already stated for a projection's result keys
(§Distributive projection, "Distinct keys") and for a call's named arguments, for the
same reason: both of a tuple's readers resolve a name to its **first** match, so a
second component under an already-used name is reachable by neither its name nor its
position, and its declared type is never checked against anything. Measured before the
rule existed, on a clean load: `(a: 1, b: 2, a: 3)` conformed to `(b: Int64, a: Int64)`
with the `a: 3` column unreadable.

It is checked wherever a tuple is **built from names the author wrote** — three places,
each reporting a located error naming the repeated label:

- the **literal**, `(a: 1, b: 2, a: 3)`;
- the **type**, `(a: Int64, a: String)`, and an arrow's parameter list with it,
  `(a: Int64, a: Int64) -> Int64`, which is the tuple `A` of a `Function` (§4.4);
- a **variadic capture**'s leftover named arguments, `cap(1, a: 2, a: "ess")`, which
  become a tuple without ever being written as one.

Note this is not the same guarantee as making every reader agree on *which*
occurrence to take (WI-803, which resolved a disagreement between the conformance
relation and `t.a`): agreeing on which component to read leaves the unread one still
unreadable. Refusing the duplicate where it is built is what makes the question
unreachable.

The rule is scoped to a **tuple**, not to every parenthesized name list: whether an
operation's or a lambda's repeated parameter names are refused is a separate question
about shadowing, and it would have to answer for entity fields too. Synthetic `_N`
labels are generated from each component's own index and cannot collide; a user
`_`-prefixed label (`_b`, `_0`, a `_2` off its slot) is an ordinary name and is
compared as one.

**Desugaring:** Positional tuples desugar to named tuples with `_N` names:

| Surface syntax | Desugared form |
|---|---|
| `(A, B)` | `(_1: A, _2: B)` |
| `(1, "hello")` | `(_1: 1, _2: "hello")` |
| `()` | `()` (unit, no fields) |

**`Unit` is the tuple of no components.** The prelude declares `sort Unit = ()`, so `()` and `Unit` written as types are one type, and the literal `()` is its one value wherever it is written: an operation body, a fact, a goal, a rule's own term. Over `entity u(v: Unit, n: Int64)`, `fact u(v: (), n: 4)` loads and the goal `u(v: (), n: ?r)` answers `4`.

**Representation:** Tuple literals are represented as `TupleLiteral(...)` terms with named args, analogous to `SetLiteral(...)` for sets. The `TupleLiteral` entity is defined in `anthill.reflect`.

**Examples:**

```
-- Multi-value return
operation divmod(a: Int64, b: Int64) -> (Int64, Int64)

-- Named multi-value return
operation divmod(a: Int64, b: Int64) -> (quotient: Int64, remainder: Int64)

-- Tuple in rules
rule swap((?x, ?y)) <=> (?y, ?x)

-- Unit
()
```

### 4.6 Collection Literals

**Collection literals** use bracket syntax for constructing ordered sequences.

```
-- Collection literals (in term position)
CollectionLiteral ::= '[' ']'                                           -- empty
                    | '[' Term (',' Term)* ']'                          -- elements
```

**Construction:** `[a, b, c]` is represented as `ListLiteral(a, b, c)` in the untyped term language. The loader rewrites it to `List`'s constructors ahead of typing, so a rule can destructure a literal: `[a, b, c]` becomes the `cons`/`nil` spine, and `[]` becomes `nil`. A literal is never built as another collection.

**`[…]` IS THE `List` LITERAL, AND A POSITION THAT NAMES NOTHING IS A `List` POSITION.** A declared type decides only when it *names* a different collection: in a position declared `Set[T = X]` (or any other concrete non-`List` collection type, including a collection *of* lists such as `Set[T = List[T = X]]`) the literal is left as written, and the position refuses it as a type mismatch, since a `[…]` is a `List`. Everywhere else it is the `cons`/`nil` spine, and that covers three cases, not one:

- an entity field declared `List[T = X]`, or an `Option` around one — where the literal is the `Option`'s payload, desugared and then wrapped in `some(…)`;
- a position that declares **no type at all**: an operation-call argument, a rule head, a plain relation's fact head, a bare `?xs = [1, 2]`;
- a position whose declared type is a **type parameter** (`entity Box(v: T)`, and `Option.some(value: T)`, through which every bare `some([…])` passes). A `T` says the position is generic; that is the same information an absent declaration carries, and is not a rival collection.

The last two are the rule's default rather than gaps in it: those positions have no naming declaration to consult and never will. Reading their silence as "some other collection" made `contains([7], 9)` answer, `rule digits: [1, 2, 3]` undestructurable, and every such literal a silently wrong answer rather than a diagnostic.

**A DECLARED ELEMENT TYPE CHECKS THE LITERAL; IT DOES NOT REPLACE IT** (WI-20260826-7JDWY). A position declares an element type when its expected type is headed by **the literal's own collection** — `List` for a `[…]`, `Set` for a `{…}`; the `T` of that type is then the literal's element type *and* every element is checked against it with the ordinary subtype relation, reported at the offending **element's** own span and position (`type mismatch in list.element 3 (collection-element): expected Int64, got String`). The declaring positions are an operation's return, an annotated `let`, an element of an enclosing literal, and an argument or field slot — of an operation, of a constructor, or of a function value's arrow — whose element type holds no type parameter the call instantiates. The slot is read as the call has it: as the signature writes it, with what the call's own bracket or receiver fixes. A parameter is one the call instantiates when it is written: the callee's own, or its sort's. One the slot leaves unwritten — `Sp` bare, or `Sp[T = ?]` — is not: nothing names it, so nothing ties one element's instance to another's, and each element is checked against `Sp` on its own. `List[T = Sp[T = X]]` over the operation's own `[X]` is another type, one `X` for the whole list. With `Car` and `Van` both providing `Sp`, `total([car(n: 1), van(n: 2)])` at `total(xs: List[T = Sp])` takes `Sp` as the literal's element type and checks both elements against it, though the two have no join of their own, and `total([car(n: 1), 5])` is refused at the second element, `expected Sp, got Int64`. A slot whose element type is a parameter the call instantiates — the callee's own `cnt[A](xs: List[T = A])`, `List.append(xs: Self, ys: Self)`, a field `xs: List[T = V]` of a constructor of a sort with parameter `V` — declares nothing: the literal joins its elements and the call instantiates the parameter from that join beside its other arguments (§8.1). So `cnt([car(n: 1), van(n: 2)])` is refused, and `cnt[A = Sp]([car(n: 1), van(n: 2)])`, whose bracket fixes `A`, declares `Sp`; so does `Box[V = Sp].box(xs: […])`, whose receiver fixes `V`, while `box(xs: […])` at a declared `Box[V = Sp]` joins: the arguments instantiate `V`, and the literal's join is what this one contributes. A slot whose element type still holds such a parameter declares it all the same where it names a constructor or is callable (`List[T = Function[A = A, B = B]]`), which is what lets a bare operation name inside a literal find the arrow to lift against. It used to be taken on trust: `operation mk() -> List[T = Int64] = ["x"]` loaded clean and `List.head(mk())` answered `Str("x")` out of a slot the signature types `Int64`.

The declaration remains the answer rather than a join over the elements, which is what lets `-> List[T = Colour] = [red(v: 1), blue(v: 2)]` type at the parent while `-> List[T = Colour.red] = [blue(v: 1)]` is refused naming `blue`. The **head** test is what keeps the blame in the right place: another sort's `T` is not an element type, so `-> Option[T = List[T = Int64]] = [1]` is refused naming the containers (`expected Option[T = List[T = Int64]], got List[T = Int64]`) and not an element. A **rival** collection is the same case — a `[…]` is always `List`-typed, so a `Set[T = X]` position declares nothing about its elements and `-> Set[T = Int64] = [1, 2]` is the container mismatch it looks like. A bare value where the declaration says `Option[T]` is **reported**, not silently wrapped — a decision rather than a limitation: inserting the `some(…)` coercion other positions insert would be a new capability, while reporting replaces a program that loaded and left the element bare at runtime. A position declaring **nothing** takes the **join** of the elements' own types (WI-20260829-WBXGX) — the same `if`/`match` arm join, so one relation answers "several expressions, one type" wherever it is asked — and the first element with no join is refused at its own span, tagged `collection-element-join` so a reader can tell a computed element type from a written one. It used to be the **first** element's, with the rest unchecked, which showed as an order-dependence: `[1, "a"]` loaded in a `List[T = Int64]` slot and `["a", 1]` did not.

A `cons`/`nil` spine is the literal it is lowered from, and a position that declares the element type checks a written spine as it checks the literal: each `head` against the element type, each `tail` against the list. `total(cons(car(n: 1), cons(van(n: 2), nil)))` takes `Sp` as its element type, as `total([car(n: 1), van(n: 2)])` does, and `total(cons(car(n: 1), cons(5, nil)))` is refused at the `5`, `cons.head: expected Sp, got Int64`.

**Only the bracket surface is this literal.** `[a, b]` and a `ListLiteral(a, b)` written by name build the identical term once the name resolves, so the rule above is keyed on the **surface the author wrote**, not on the functor: a `ListLiteral` written by name — positionally *or* with named arguments (`ListLiteral(elements: …)`) — is the reflect entity, and is never lowered, in any position. (The same shape, and the same remedy, as `Box[T = Int64]` vs `Box(value: 1)`: only the surface separates them, so the parser records it.) That by-name spelling is what a rule writes to match a list-literal occurrence's term twin through `occurrence_term`, and it is the only spelling that survives being written back to a file.

**Printed form.** A flat `ListLiteral` and a ground `cons`/`nil` spine both render as `[a, b]`, and deliberately so: the printed form is a *surface*, and the persistence layer's content-keyed retract matches an on-disk fact — parsed, not yet lowered — against a loaded head, so its key must be invariant under the lowering this section describes. Nothing can separate the two terms there in any case: a `[a, b]` left flat by a rival-collection declaration and a written `ListLiteral(a, b)` are one hash-consed term. Text *written back* to a file answers the other question — it must load to the term it came from — so a fact carrying a flat `ListLiteral` is persisted **by name**, which no position lowers.

**A declared type is in force for the whole load.** Where a declared type *does* decide, it decides alone — never by which file the declaration is in, where in that file it stands, or the order the files were handed to the loader. The same holds for every other decision the loader makes from a declared field type: the `some(…)` wrap of a bare value in an `Option`-typed field, and the `none()` fill of an omitted one. Enforced by lowering every entity's field types before any file's terms are converted (`Loader::declare_field_types`; the field NAMES are settled one phase earlier still, in the definition scan). The rule has to be stated because its violation is SILENT: a field type not yet known is indistinguishable from a position that declares nothing, so a `Set`-typed field whose declaration arrived late would take the `List` default and read as a decision.

**Destructuring:** there is **no** head-tail literal sugar. To destructure a list, match the `cons`/`nil` constructors directly (`cons(head: ?h, tail: ?t)` in a rule head, or `case cons(h, t) -> …` in a `match`). A literal in a pattern is the `List` spine as well, so it matches a `List` and nothing else. (An earlier `[h | t]` *literal* surface existed at parse level only, with no end-to-end semantics, and was removed.)

**Disambiguation:** Bare `[` starts a collection literal. `Name[` starts an instantiation term (`Eq[Int64]`) or parameterized type (`List[T = Int64]`). No lookahead needed — the presence of a leading `Name` disambiguates.

**Representation:** Collection literals are represented as `ListLiteral(...)` terms, analogous to `SetLiteral(...)` for sets and `TupleLiteral(...)` for tuples. The `ListLiteral` entity is defined in `anthill.reflect`.

**Examples:**

```
-- Empty collection
rule empty_list: []

-- Integer list
rule digits: [1, 2, 3]

-- List destructuring via the cons/nil constructors
rule first(cons(head: ?h, tail: ?_)) <=> ?h
```

### 4.7 Lambda

**Lambda expressions** construct anonymous functions — values of arrow sort `(P) -> R` (with effects `(P) -> R @ {E}` when the body is effectful).

```
LambdaExpr ::= 'lambda' Pattern '->' Expr
```

A lambda binds **exactly one** pattern. Multiple parameters are expressed by destructuring a tuple (`lambda (a, b) -> …`); a nullary thunk binds the empty tuple (`lambda () -> …`). This single-pattern rule is deliberate, not a limitation: it avoids comma ambiguity when a lambda is passed as a call argument (`map(lambda x -> f(x), xs)`) — the tuple parens delimit the parameter, so the enclosing call's commas separate arguments unambiguously.

The `lambda` keyword is **required**. A keyword-less `(x, acc) -> body` (or `x -> body`, or the effectful `x -> body @ E` form) is not a lambda — the infix `->` builds an arrow-*type* term, whose left-hand names would be read as value references, not binders. The loader diagnoses the typo by **provenance** (WI-605/WI-618): the parser marks each `->`/`@` operator term it desugars, so a desugared infix arrow is distinguished *exactly* from a written call to a functor the user happened to name `arrow` — the call keeps its meaning and its own diagnostics. In an operation/const-body expression position, any marked arrow is rejected with a targeted error suggesting the `lambda` keyword. In logic/data positions — rule heads and bodies, fact arguments, constraints, `requires`/`ensures` clauses, query patterns — an arrow *type* is a legitimate term (types are terms), so a marked arrow is rejected only when it carries a binder-looking leaf (a lowercase or `_`-led name) that resolves to nothing in scope: a real arrow type's leaves (sorts, type parameters, rule type-variables, parameter/`result` places) resolve, and its logical variables are written `?x`, not bare names. Known accepted gap: a typo whose binder names all coincide with in-scope names (or are written uppercase) still loads as inert arrow data.

A lambda's type is the arrow sort `(P) -> R`: `P` is the parameter pattern's type, `R` the body's type, and any effects the body performs annotate the arrow (`@ {E}`). A lambda captures its enclosing bindings (a closure).

**Applying a lambda.** A lambda is applied as every function value is (§4.4): the arguments of the application are one tuple, checked against the lambda's `A`, and the lambda hands that tuple to its pattern. A two-binder callback is called `f(3, 10)` or `f((3, 10))`, which are one application, and a nullary thunk is forced as `t()`. The pattern destructures the tuple by label (§6.7, "Destructuring binds by LABEL"), the labels being those of the type the lambda stands at: at `(x: Int64, y: Int64) -> R`, `lambda (a, b)` binds `a` to `x` and `b` to `y`. So a lambda and a named operation are **interchangeable as function values**: the same call site applies either.

A lambda binder may carry an **optional `: Type` annotation**, written in parens: a single binder `lambda (x: T) -> …`, or per-element in a tuple `lambda (a: A, b: B) -> …` (WI-517). The parens are required — a bare `lambda x: T -> …` would clash with the `->` separator. The annotation pins the binder's type, and the annotations are the lambda's own tuple (§4.4), so a lambda can be written **without** an expected-type context and so foldLeft-style callbacks can document their parameters: `let h = lambda (s: Int64, b: Int64) -> s + b` is `(Int64, Int64) -> Int64`, and `h("a", 1)` is refused at load, at `"a"`. When an expected arrow type is also available at the use site, the lambda meets it as any callable does (§4.4, "A callable where a function type is expected"), so an annotation that contradicts the component its binder is mapped to is refused there, for one binder or one of several alike: `apply2(lambda (a: Int64, b: String) -> a)` over `apply2(f: (a: Int64, b: Int64) -> Int64)` is a load error. A binder written without an annotation infers its type from the expected arrow at the use site (the HOF parameter's declared type, the operation's return type, etc.).

A **`let` binding** may carry the same `: Type` annotation, and on **any** pattern — `let x: Int64 = …`, `let (a, b): (a: Int64, b: String) = …`, and `let _: T = …`, which asserts the value's type and binds nothing. The annotation supplies the expected type for the value and fixes the bound names' types for the continuation, so a later use can disambiguate against it. A slot the annotation leaves out, or writes `?`, is the value's to say (`let t: Box = b` and `let t: Box[T = ?] = b` bind `t` at `b`'s `T`): the annotation states what it writes and no more. A slot neither says — the value is a call that fixed none of it — is closed at the name (§5.4): `let e = Bag.empty()` and `let e: Bag = Bag.empty()` bind `e` at `Bag[T = e.T]`, and in a covariant position at the bottom type — `let xs = nil` binds `xs` at `List[T = Nothing]`. It is **one** annotation channel with the lambda binder's, not a parallel one: `let (x: T) = …` and `let x: T = …` write the same slot on the same pattern, so writing **both** (`let (x: T1): T2 = …`) is rejected — the two types name one slot and there is nowhere to put the loser (WI-819). A per-element binder annotation inside a destructuring is a different slot on a different (sub-)pattern, so `let (a: A, b): T = …` is fine.

**Examples:**

```
lambda x -> x                              -- identity (type inferred at use site)
lambda x -> add(x, 1)                      -- single parameter
lambda (x) -> add(x, 1)                    -- same: parens are grouping, not a 1-tuple
lambda (a, b) -> add(a, b)                 -- tuple destructuring (two parameters)
lambda () -> compute()                     -- nullary thunk: type () -> R

lambda (x: Int64) -> add(x, 1)             -- annotated single binder (parens required)
lambda (acc: Int64, elem: Int64) -> add(acc, elem)   -- annotated tuple binders

-- annotation lets a lambda stand on its own, with no expected-type context:
let f = lambda (x: Int64) -> add(x, 1)

-- as a closure in an operation body:
operation make_adder(x: Int64) -> (Int64) -> Int64 = lambda y -> add(x, y)

-- as a call argument:
map(xs, lambda x -> add(x, 1))
```

The parameter pattern is a bare variable (`x`), a single parenthesized typed binder (`(x: T)`), a tuple destructuring (`(a, b)` or `(a: A, b: B)`, two or more binders), or the empty tuple (`()`) for a nullary thunk; the nullary form has arrow type `() -> R`. Parentheses around a single pattern are pure grouping — in **any** pattern position (lambda parameter, `match` case, `let`): `lambda (x) -> …` binds the same single variable as `lambda x -> …`, and `case (p) -> …` matches the same as `case p -> …`. A single parenthesized element is **not** a 1-tuple (WI-620).

### 4.8 Executable expression bodies

An operation or concrete `const` may carry an Anthill expression after `=`.  The
body may be written directly or enclosed in braces; the braces delimit the one
expression and do not introduce a second sequencing construct.  Sequencing is a
right-nested `let` chain.  This is the implemented surface of proposal 018.

```
BodyExpr   ::= Expr | '{' Expr '}'
Expr       ::= Term
             | MatchExpr
             | IfExpr
             | LetExpr
             | LambdaExpr
             | ProofStatement

MatchExpr  ::= 'match' Term MatchBranch+
MatchBranch ::= 'case' Pattern ['|' Term] '->' Expr
IfExpr     ::= 'if' Term 'then' Expr 'else' Expr
LetExpr    ::= 'let' Pattern [':' Type] '=' Expr Expr

Pattern    ::= Identifier                         -- binder
             | '_'                                -- wildcard
             | Literal
             | Name '(' [PatternArg (',' PatternArg)*] ')'
             | '(' ')'                            -- unit/empty-tuple pattern
             | '(' Pattern ')'                    -- grouping, not a 1-tuple
             | '(' PatternElem ',' PatternElem
                   (',' PatternElem)* ')'          -- tuple destructuring
             | '(' Identifier ':' Type ')'        -- typed single binder
PatternArg ::= Pattern | Identifier ':' Pattern   -- constructor field pattern
PatternElem ::= Pattern | Identifier ':' Type     -- typed tuple binder
```

**Where an `Expr` may be written.** The compound forms — `MatchExpr`, `IfExpr`,
`LetExpr`, `LambdaExpr`, `ProofStatement` — are not `Term`s, and the difference is
positional rather than a matter of kind.  Each extends as far to the **right** as it
can, so each is admissible exactly where something **ends** it: a `,` or a closing
bracket.  Those are the **delimited value positions** — a call argument, a
named-argument value, a tuple component, and a **list** element:

```
takes_int(if c then a else b)               -- call argument
pair_up(match r case row(x) -> x, 3)        -- the `,` ends the arm list
pair_up(a: if c then a else b, b: 3)        -- named-argument value
[if c then 1 else 2, match r case row(x) -> x]   -- list elements
```

Everywhere else a `Term` is expected — an infix operand, a dot receiver, a `match`
scrutinee, an `if` condition, a **set** element — an `Expr` must be **parenthesized**;
`( Expr )` is grouping and admits the whole `Expr`, not only a `Term`.

```
1 + (if c then a else b)                    -- infix operand
(match r case row(x) -> r).a_of()           -- dot receiver
match (if c then r else s) case row(x) -> x -- scrutinee
{(if c then a else b), 3}                   -- set element
```

A lambda is the one exception: after an infix operator it needs no parentheses, and its
body is the rest of the chain, which a `,` or a closing bracket ends.  Before an operator
and as the operand of `not` it is parenthesized like the other forms.  After a `requires`
or `ensures` clause `=` still opens the operation body.

```
?f <=> lambda x -> x + 1, apply(?f, ?r)     -- the lambda `x -> x + 1`; the `,` ends it
operation h(x: Int64) -> (Int64) -> Int64 requires x > 0 = lambda y -> y + x   -- the body
```

Where a lambda is not admissible `lambda` is a name (§2.5); a `lambda` written there that
names nothing is refused, naming the parentheses.

A **set** literal's elements are `Term`s and not `Expr`s, unlike a list's, because
`{ a, b }` is already the braced-body and rule-goal-list spelling; the parenthesized
form above is how a compound expression reaches one.  (WI-20260829-YBBC3; before it
the compound forms were admissible only where a *body* was expected, and parentheses
did not help.)

**A rule term is not a value position, and an `Expr` written in one does not behave
like one.**  A rule head, a rule-body goal and a `fact` argument are the same call
syntax as an operation-body call, so the delimited positions above admit an `Expr`
there too — but a rule data position is not evaluated (§5.3, *Naming one from
elsewhere*): the form lowers to its `anthill.reflect.Expr` term, and today the same
text written in a `fact` and in a goal does **not** unify, so the goal answers nothing
and nothing is reported.  That silence is tracked by **WI-20260829-8VGRW**, which also
owns the question of whether the surface spelling should be admitted at a rule data
position at all or only the explicit `Expr.…` constructor.  Until it is settled, write
expression syntax in a rule through `anthill.reflect.Expr` (which is what a `@[simp]`
macro reads — proposal 056), not by writing the surface form.

**The `if` CONDITION and a `match` arm GUARD are `Bool` positions.**  Both are
ordinary value expressions — anything admissible in a value position may be written
there, a nominal type value included (§4.4) — and both are checked against `Bool`
where the type is decidable, so `if Cell then …` and `case x | Cell -> …` are refused
as `expected Bool, got Type (Cell)` rather than loading and being decided at run time.
The check is the one an argument gets against a declared parameter, so what is admitted
here and what is admitted at an argument slot cannot drift apart.  A **goal-shaped**
condition is therefore not a second spelling of a Boolean one: `if warm(c) then …` over a
rule `warm` is refused, naming `Relation[…]` — which is the message evaluation gave it
before, one phase later and without a span.  So is a value at a **rigid type parameter**
(`operation f[T](c: T) = if c then …`), for the reason §8.1 gives for a body that pins a
parameter its signature quantified; the repair is to write the parameter `c: Bool`.
(WI-20260824-Q0093 — before it neither slot had a destination check of any kind:
`if "x" then …`, `if 1 then …` and `case x | "y" -> …` all loaded clean.)

There is no `end` belonging to `match`: each `case` arm's body is an `Expr`, and
the surrounding declaration/body delimiter ends the last arm.  A guard after
`|` is checked only for that arm.  Patterns bind lexically in their arm or
continuation; a repeated source name at a later binder is a distinct binding.

**A variable read as a value is the binder of its name, and one nothing binds is
refused at load.**  In an operation body, a parameter's default and a const's value,
`?x` reads what `x` reads: the parameter, or the `let`, `lambda` or `match` binder,
named `x` in scope (a default sees the parameters before it, a const nothing).  An
anonymous `?`, and a `?y` that no binder names, would have no value when the body
runs, so the operation or const is refused, naming the variable.  A `?` that is not
read as a value is untouched: a type position (a call's or a dot's bracket, an
annotation, a pattern), a type value's argument, which is a slot left open (§8.1,
`Boom[Reason = ?]`), a call argument a `@[simp]` rewrite discards (`ite(true, 4, ?)`),
and an in-body proof's `conclude` proposition (§5.10).  The judgment is made on the
body as it runs, after its rewrites.  A parameter the signature writes inline is read
through its `TypeValue` slot (§5.4), and a type parameter is read by its name — `T`,
not `?T`.  (WI-20261020-VQPRP — before it each such read loaded clean and died
`unknown operation: _` where the body ran.)

**A guard runs, and a false one falls through to the next arm.** An arm is taken
when its pattern matches *and* its guard holds; the guard is evaluated after the
pattern matches and before the body is entered, under the arm's own pattern
bindings — which are what a guard reads, and which are discarded when it declines,
so they never reach a later arm.  A false guard resumes the scan at the **next**
arm; running out of arms because every guard declined is the same exhaustion as no
pattern matching and raises the same `Error[MatchFailed]`, never a silent fall
into the last arm.  Because the guard decides at run time, a guarded arm **covers
nothing** for exhaustiveness — the same reading a written `: T` annotation gets —
so `case red | g -> …  case green -> …` over an `enum` of the two is refused as
non-exhaustive, naming `red`.  The guard's effect
row is part of the match's, so a guard that raises does so *as* the match.
(WI-20260907-0QV5A — before it the evaluator never read a guard at all: it selected
the first arm whose PATTERN matched, so `match n case x | eq(x, 1) -> "one" case _
-> "other"` answered `"one"` for every `n`, on a program that loaded clean.  Three
readers agreed with that and are now aligned instead: the SLD case split
(`folded_call_match`) declines a guarded match rather than enumerating the arm
unconditionally, the exhaustiveness check is the rule stated above, and the
cpp17-stl backend **refuses** a guarded arm rather than emitting its tag check
alone.)

`let p: T = value continuation` gives `value` the expected type `T` and makes
the pattern's bindings available only in `continuation`.  The annotation is one
slot: a type on the whole pattern and a type on that same single binder may not
both be written.  Per-element annotations inside a tuple pattern are distinct
slots and may coexist with a whole-pattern annotation.

Operation bodies and const bodies use this same grammar.  A const adds the
purity and bounded-folding rules of §5.9; using the same expression syntax does
not make an effectful expression legal in a const.  In-body `ProofStatement` is
specified with the other proof forms in §5.10.

Design record: [proposal 018](proposals/018-expressions-and-operation-implementation.md).

## 5. Kernel Constructs

Four constructs the reasoning engine understands natively — §5.1–§5.4. The
sections after them cover what attaches to those four (effects and operation
attributes), followed by the `const`, proof, and realization declarations that
use the kernel but are neither additional native constructs nor §6 sugar.

### 5.1 Namespace

The unit of encapsulation and independent evolution. A namespace scopes sorts, entities, operations, and rules. Namespaces can be nested.

Dotted names desugar to nested namespaces. When any declaration (`sort`, `namespace`, `entity`, `operation`) uses a dotted name, each dot-separated prefix segment becomes an implicit namespace — a namespace created as part of a qualified name — if one does not already exist. The item itself is defined by its last segment (short name) in the innermost scope.

```
-- This declaration:
sort anthill.prelude.List { ... }

-- desugars to:
namespace anthill {              -- implicit, created if not present
  namespace prelude {            -- implicit, created if not present
    sort List { ... }            -- short_name = "List", qualified_name = "anthill.prelude.List"
  }
}
```

Implicit namespaces merge with explicit ones — declared with `namespace` — of the same qualified name: together they are one namespace. This means:
- Siblings share a scope: `sort ns.A` and `sort ns.B` in separate files both live in the implicit `ns` namespace and can reference each other without imports.
- Wildcard imports work naturally: `import anthill.prelude.*` imports all items defined in the `anthill.prelude` scope — that scope's own items, not those of the `anthill` around it (§8.6, WI-1089).
- Explicit `namespace anthill { ... }` and implicit `anthill` (from `sort anthill.prelude.X`) merge into one scope.
- **Merging shares definitions, not imports (WI-995).** Two files writing one address contribute their declarations to one scope — that is what the first bullet says — but each file's `import` lines resolve names only in that file. See "An import is file-local" in §Namespaces and imports.

**Qualified names.** Every defined symbol has a `short_name` (last segment) and a `qualified_name` (full path from the global scope). Items nested inside a sort or namespace body have their qualified name constructed by prepending the enclosing scope's qualified path. For example, `operation eq` inside `sort anthill.prelude.Eq` gets `qualified_name = "anthill.prelude.Eq.eq"`. The `by_qualified_name` index serves as a global registry of fully-qualified paths, while scope-aware resolution (`resolve_in_scope`) uses short names and parent scope chains.

A diagnostic that reports which scope a name was resolved in names it by this
**qualified** name — see *How a diagnostic names a scope* in §8.6.

```
Namespace ::= DescriptionBlock*
              'namespace' Name
              Body[NamespaceContent*]

Import ::= 'import' ImportPath
ImportPath ::= Name                               -- import a specific name
             | Name '.' '{' NameList '}'           -- selective: specific names from a namespace
             | Name '.' '*'                        -- wildcard: everything from a namespace

NameList    ::= Name (',' Name)*
SortBinding ::= Name '=' Type                   -- named: binds a specific sort parameter to a type
              | Type                             -- positional: binds to the next unfilled sort parameter
              | VariableTerm                     -- anonymous/named variable: Modify[?], Modify[?r]
```

When a sort binding omits the `Name =` part, it is a **positional** binding — the value is bound to the next unfilled sort parameter in declaration order. Declaration order is source order: a sort's parameters are counted in the order its body writes them (`sort K = ?` above `sort V = ?` makes `K` the first parameter and `V` the second), and the positional arguments of an application are taken in the order they are written — the first to the first unfilled parameter, the next to the next. Named (`Name = Type`) and positional bindings can be mixed, in either order — the examples write the positional ones first, and a positional written after a name is read as the paragraph below the examples says:

```
-- Positional bindings (bound to sort parameters in declaration order):
List[Int64]                -- List[T = Int64] — Int64 binds to first param T
Map[String, Int64]         -- Map[K = String, V = Int64] — positional for both

-- Named bindings (explicit parameter name):
List[T = Int64]            -- explicit: T binds to Int64
Numeric[T = Money]       -- explicit: T binds to Money

-- Mixed: positional first, then named
Bifunctor[String, B = Int64]   -- A = String (positional), B = Int64 (named)

-- Positional with type variables (common in parametric sort bodies):
requires Eq[T]           -- Eq[T = T] — T positionally binds to first param
sort C = SPair[B, A]     -- SPair[A = B, B = A] — positional, swaps params
```

Note that `Eq[T]` inside a scope where `T` is a sort parameter works because `T` is positionally bound to `Eq`'s first parameter — which happens to be named `T`. This is a positional coincidence, not name-based punning.

**"The next unfilled parameter" means not bound BY NAME, in every position** (WI-20260923-N3W68). A positional written after a name skips the parameter that name bound — `Spec2[T = C, String]` is `Spec2[T = C, U = String]` — and the rule is the same wherever the application is written: a type, a binding value inside a clause, a sort's `provides` / `requires` clause, an operation's `requires`, a goal of a rule body or a query (`:- Marker[Car]` is `:- Marker[T = Car]`). In those positions a positional left with no unfilled parameter is refused (`… is over-applied`), at load and in a query where it is read — except on a spec that declares **no** type parameters, where a positional is the instance's **carrier**. One position reads a leftover positional as the carrier on any spec, and is not refused: an operation's `ensures` names its existential carrier first (`-> C ensures KVStore[C, K = String, V = String]`, WI-402). (Until WI-20260923-N3W68 the `provides` / `requires` clause lowering paired by raw index — binding `T` twice in the example above — and an over-applied clause loaded with the extra argument silently dropped.)

The head of a type application is a sort or a constructor of one. Type arguments bind the type parameters of a sort: the sort applied, or — when the head is a constructor — the sort that declares it, since a constructor has no parameters of its own (§8.2: `Option.some[T = Int64]`, and positionally `Option.some[Int64]`). Both spellings are read by the rules above, against that sort's parameters in its declaration order. Any other head — an operation, a namespace, a constant, a parameter — takes no type argument: in a type, and in a binding value inside a clause, applying one to it is a load error where it is written. In those two positions an argument that binds nothing — a name the sort does not declare, a parameter bound twice, a positional with no unfilled parameter left — is refused for a constructor head exactly as for a sort head, and is not part of the type that is then built.

A sort binding can also be a **logical variable** (`?` or `?name`). This is used to express existential quantification over type parameters — "for any instantiation":

```
-- Modify[?] means "Modify instantiated with any target type"
provides Effect[T = Modify[?]]   -- Modify is an effect kind, for any target

-- Named variable binds across the term:
rule CanModify[?r] :- Effect[T = Modify[?r]]   -- extract modifiable resources
```

Binding across the term is *all* the name buys. In an operation signature it is what §8.1's return rule reads to tell a bound universal from an unbound existential (WI-1078): a variable a declaration uses in a parameter, an `[A]` binder or a `requires` bound is instantiated by the caller, while one used only in the return is opened at each use — the same verdict the anonymous `?` gets there.

Import makes names from another namespace visible in the current scope as local aliases. It does **not** add the imported sort's scope as a parent — importing `Eq` does not make `eq`/`neq` directly accessible (WI-1089; the resolution rule is §8.6, *Import forms*). To access a sort's contents, use `requires Eq[T]` (sort composition) or wildcard import. Sort parameters remain unspecified — they are instantiated separately via inline type expressions (`Name[bindings]`), not at import time.

Three import forms:

```
-- Import a specific name from a namespace:
import anthill.prelude.List                   -- imports "List" from anthill.prelude

-- Import selected items from a namespace:
import anthill.prelude.{List, Option}         -- imports "List" and "Option" from anthill.prelude

-- Import everything from a namespace:
import anthill.prelude.*                      -- imports all visible names from anthill.prelude
```

**Where an import may be written.** Anywhere a declaration may be: in a namespace
body, in a sort body, or at a file's **top level**, outside any namespace. The
import enters the scope it is written in, and a file's top level is the global
scope — the same one a top-level `sort` / `fact` / `rule` is defined in.

**An import is file-local (WI-995).** It resolves names only in the **file that
lists it**, at every scope including the global one. A scope is an *address*, and
two files may write one address (`namespace demo` in each, or the file top level);
before this rule they shared one import table, so a file could silently change what
a bare name meant in a file it had never seen — whole-program non-locality reachable
with two ordinary namespaces. Each file now imports what its own text names.

This is the one place an import differs from a **definition**, and the difference is
deliberate: a top-level `sort S` is still visible KB-wide, because a definition adds
a name to the *program*, while an import only chooses what one file's *text* may call
it. It follows that an import is **not a re-export** — `import a.b.{n}` requires `b`
to *declare* `n`, not merely to have imported it — so name the declaring scope
(`import anthill.prelude.Additive.{sub}`, not `…Int64.{sub}`, which has `sub` only
because `int64.anthill` imported it there).

**A resolution with no file** — a query pattern, or a host-supplied name — reads only
imports that belong to no file: the implicit prelude (empty since WI-909, so this half is
now vacuous), and those supplied by the
**invocation** (`anthill query -i <name>`). A program file's imports do not reach it,
having no file to be local to.

**Visibility** is a prefix modifier on declarations. Names are **visible by
default**; the modifiers adjust that (full algorithm in §8.6):

```
Visibility ::= 'internal'    -- hidden from outside the declaring scope
             | 'public'      -- visible everywhere, even without import
```

A name is visible to importers and requirers unless marked `internal`. See §8.6
for the complete name-resolution algorithm. (The `export` statement and `export`
visibility prefix, formerly no-ops, were removed in WI-291.)

**Namespace content** — what can appear inside a namespace:

```
NamespaceContent ::= Import                        -- statements can appear anywhere in the body
                   | Sort | Rule | Operation      -- Sort: sorts-with-body or type aliases (not unspecified)
                   | RequiresDecl                -- sort-level constraint (see §5.2)
                   | Entity                      -- sugar (desugars to single-constructor Sort, see §6.3)
                   | Fact | Constraint           -- sugar (desugars to Rule, see §6.1, §6.2)
                   | OperationBlock | RuleBlock  -- sugar (desugars to individual declarations, see §6.4)
                   | Describe                    -- description block (see §4.1)
                   | Proof | ProvidesClause      -- see §7.3, §8.7; a ProvidesClause needs a sort at the address
                   | ProvidesBlock               -- host realization (see §10.2)
                   | Namespace                   -- nested namespaces
```

**A `namespace X` at the address of a sort `X` is a SECONDARY ENTRY to that
sort's scope** — not a separate module attached to it. `SymbolTable::define`
merges the two declarations onto one symbol (§8.6), so what the block declares
enters `X`'s own scope, is scoped by `X`'s type parameters, and may back `X`'s
spec claims. It is the only way to add a member to a type whose declaration one
does not own, and it is legal before, beside or after the type's declaration, in
the same file or another.

A scope has one or more **entries** — the texts that declare into it. What makes
an address an entry address is that **a sort occupies it**, which is the one
question an implementation asks (`has_kind(X, Sort)` — a *set* of categories, not
a first one; WI-956), and every declaration that puts a type there satisfies it.

- **Main entry** — the declaration that *defines* the type: its constructors, its
  type parameters and its requirements. **At most one exists** — that is R1, §5.2.
  An address may have none, and then no type is there. `sort X … end`,
  `enum X … end` and `entity X(…)` are the shapes that carry a definition
  *inside*, and a fieldless `entity X` is one of them.

  **A body-less type alias `sort X = T` is one too, in effect, and 059
  §Definitions leaves it open on purpose.** Its definition sits after the `=`
  rather than inside a body, so it is not an entry by that reading — but the
  address it lands on carries a sort, and every rule keyed on the address treats
  it accordingly. Measured, with the controls: `sort Path = String` beside
  `namespace Path { operation len(p: Path) -> Int64 = 7 }` loads and
  `Path.len("x")` answers, with the loader's own diagnostic calling `len` "a
  member of sort `Path`"; the same block with a **body-less** `len`, or with a
  `fact`, is refused as a secondary entry's content; and both controls — the same
  block with no alias at that address — load. So a `namespace` at an alias's
  address IS a secondary entry today. What is *not* settled is whether it should
  be, and R1 has not followed the classification there (§5.2). One content rule is
  already specific to it: a `provides` clause there is refused (see the table
  below).
- **Secondary entry** — a `namespace X` at an address that **has** a main entry.
  It *adds to* `X`'s scope and defines nothing about the type. Any number may
  exist.
- **Ordinary namespace** — a `namespace X` at an address with **no** main entry:
  every namespace in the language until a sort shares its address. It declares a
  module, not members of a type, and **nothing in the entry rules below reaches
  it** — a rule, an `entity`, a nested sort are as legal there as they have ever
  been. (§5.2's capture rule is likewise asked only of declarations in a *sort*
  scope.)
- **Entry identity is by FILE.** All `namespace X` text at one address *within
  one file* is ONE secondary entry; the same text in a second file is a second
  one. A file holding both the type's declaration and a `namespace X` block holds
  two entries, main and secondary. The file is the unit because the entry-keyed
  rules below guard against a predicate assembled by two parties that never
  agreed on it, and two blocks in one file are one author making one edit — and
  because it is the unit `import` already uses (§8.6, WI-995). It is also the
  only checkable one: two blocks at one address compute the same qualified name
  and reuse the same symbol, so no per-block identity exists to group by.
- **Member of `X`** — a name declared in `X`'s scope by any entry, main or
  secondary alike. Reachable bare from within that scope and from outside through
  `import X.{…}`. **`internal` is per SCOPE, not per entry** (§8.6): an `internal`
  member is visible to every entry of `X` and to nothing outside it, so a secondary
  entry in another file reads the main entry's `internal` members and the main entry
  reads an entry's (measured, WI-1003). It hides a member from callers, not from
  whoever writes a `namespace X`.
- **Dispatch surface of `X`** — the members reachable as `receiver.name(…)`. Its
  elements are exactly the **operations**: a `const` is a member and is not on the
  surface, in the main entry as much as in a secondary one, and neither is a
  predicate declaration (§5.3).

**The two are told apart by the ADDRESS, never by the text**, and never by an
import: `namespace X` is written identically either way, and what decides is
whether a sort occupies `X`. A `namespace ns.ext.Rec` is not an entry to
`ns.data.Rec` however it is imported. *Main* and *secondary* name roles and not
order — a secondary entry may be written first, in the same file or another, and
the text the loader happens to reach first decides nothing (WI-979 for the
classification, WI-994 for variant visibility).

**So the classification is a WHOLE-PROGRAM property, and the uncomfortable
consequence belongs on the record: a namespace becomes a secondary entry because
someone ELSE declared a sort at its address.** Written alone, `namespace Utils {
fact q(1) }` is an ordinary namespace and its fact is legal; let another file
declare `sort Utils` at that address and the same text is a secondary entry, where
the table below refuses every `fact` (measured, in exactly that two-file pair).
Nothing local to the namespace changed. It is the same
property dispatch and dictionary layout already have — both are defined over
every loaded file (§8.7) — stated here in the classification itself. A module
boundary is what would let a package refuse entries to its own addresses from
outside; the language has none, and proposal 059 §*Where this leads* records that
the `requires` refusal, the orphan spec claim and this flip are one question and
not three.

**What a secondary entry may contain — members and spec claims, never identity**
(proposal 059 R3; enforced by `SecondaryEntryPass`, `kb/load.rs`). The list is
DEFAULT-DENY, so an unclassified production is refused rather than silently
admitted:

| in a secondary entry | |
|---|---|
| an `operation`, or an `operation { … }` block | **allowed, and it must have a runnable Anthill body.** An entry adds a complete new member; a body-less declaration reserves an implementation slot for a builtin or a host `operation_map`, which is a main entry's to reserve. Asked of the declaration as written — a `@[simp]` equation is not a body, and no `operation_map` or builtin makes one appear. A body-less operation in a MAIN entry stays legal, as the host carriers require — and a secondary entry never FILLS one: that declaration is the one declaration of the name, so repeating it with a body is a second declaration under one symbol and is refused as a duplicate (§8.7 *One name, one operation*), before host backing is even relevant |
| a `const` | allowed, **and it must have a defining value** — the same clause as the operation above, for the same reason: a value-less `const` reserves a host slot for a `const_map` entry (§10.2), the const-level peer of `operation_map`. A value-less `const` in a MAIN entry stays legal, as `Float.infinity` / `nan` require |
| a nested `sort` / `enum` with a body, or a type alias `sort A = T` | allowed: each declares a new type at its own address (`X.A`), so it is that type's main entry and the restrictions do not recurse into it |
| a nested `namespace` | allowed, and not recursed into: it is an ordinary namespace at `X.Inner` |
| `provides Spec[…]`, and a host `provides Spec language L … end` block | allowed. The block's INTERIOR is classified by this same table — realization clauses only — **except at a type ALIAS's address**: `provides Spec[…]` in a `namespace A` over `sort A = T` is **refused**, naming `T` (WI-20260924-FS8M3). A clause names its provider by where it is written, and an alias is no sort dispatch searches, so it was filed about `A` and never found. It is not read through to `T` either: for an alias that applies its target (`sort A = Box[E = Int64]`) that would claim the provision for every `Box`. Write it in `T`'s own entry. The entry's other members are unaffected |
| a `proof`, or a standalone `describe` | allowed **iff its target is declared in this same entry**. A proof writes its verdict back onto the target declaration and a `describe` writes a description onto it, so neither may reach a declaration another entry owns. A **contract** target `op.ensures` / `op.requires` (§7, proposal 025) is its OPERATION's: it is admitted exactly when `op` is declared in this entry (WI-1003) |
| the entry's own header block, `{< … >} namespace X … end` | **refused** — a `namespace` block's own description is emitted against the symbol at its address, which here is the TYPE `X`, a declaration the main entry owns: the foreign-target `describe` above, by another production (WI-1003). A block carried by a declaration the entry makes — an operation's, a const's — is that declaration's and is unaffected |
| an `entity`, or a type-parameter binder (`sort T = ?`, `sort ?T`, `sort [T]`, `sort [F] { … }`) | **refused** — a constructor and a type parameter are the type's identity, and identity is declared once (§5.2, §6.3) |
| a sort-level `requires` | **refused** — a requirement constrains every CALLER of the type's operations, and an entry may not add an obligation to a type's users. The qualified call `Spec.op(x)` needs no clause |
| a `rule`, or a `rule { … }` block entry | **allowed iff BOTH: (1) its head INTRODUCES — the head resolves to nothing in the finished program (§8.6's ladder as a head reads it, §5.3, asked before any head is minted) — and (2) ONE ENTRY OWNS THE PREDICATE, every clause that LANDS on that predicate being written in this same entry — a `fact` counts, since `fact H` *is* `rule H :- true` (§6.1).** A clause lands where its head's functor RESOLVES, which is not always the scope it is written *at*: a qualified head (`fact Rec.p(2)` / `rule Rec.p(2) :- true` in the main entry) introduces nothing and still lands its clause on `Rec.p`; a host `provides Rec language L … end` block's clauses resolve in the SPEC's scope (§10.2) however far from `Rec` the block itself is written. A LABELED multi-head rule (`rule law: p(2), q(1) :- B`) desugars to one stored clause per head (§5.3), so it is judged HEAD BY HEAD: allowed iff each head would be allowed as the single-head rule `Hᵢ :- B`, and refused when any one would not (WI-20260908-NE0E4). A clause may also reach the predicate through a SELECTIVE PREDICATE IMPORT (`import X.Rec.{p}`), which resolves like any other reference. A clause in an ENCLOSING namespace does not land inward — nothing resolves inward on its own — but an `import X.Rec.*` written there makes the name resolve inward and it lands like any other. **Written either way, it is the same clause** (WI-20260821-RDGQC): a `fact` head declares its predicate at the scope it is written in, exactly as the `rule H :- true` spelling of it does, so an enclosing `fact p(2)` beside a `Rec` that declares `p` is two scopes introducing one name and is refused by §"A rule-introduced functor is scoped where it is written". The two spellings used to differ here — a fact head declared nothing, fell to one global intern, and so became a separate predicate by accident where the `rule` spelling collided — which made one clause into two programs depending on the keyword. POSITION is not the property; RESOLVING is. **Whose entry a clause belongs to is a question about the TEXT it sits in**, not about the scope it resolves in: the type's own declaration (the main entry, nested `sort` bodies included) or a `namespace` block at its address. An ordinary `namespace Rec.Helper` is neither, though its name begins with the type's. A definition of something new displaces nothing; a clause that JOINS an existing predicate is non-monotone and can falsify a statement already proved. Condition (1) also excludes, without a clause of its own, a dot rule and an operator rule (whose functor is the desugar's `dot_apply` / `add`) and a qualified head — none of which introduces anything, so no `@[simp]` equation written here can ever rewrite a call the entry does not own; a multi-head rule with one such head is refused naming it. A multi-head rule the loader refuses for its shape — no body (§5.3) — stores nothing and is not judged here: that refusal is the whole report. Two `namespace X` blocks in ONE file are ONE entry and compose freely |
| a body-less `rule p(…)` — 061's predicate DECLARATION | **refused** — a declaration is what lets clauses in other files and other scopes land on one predicate, which is the spread condition (2) forbids an entry; inside one entry the clauses declare the predicate themselves |
| a `rule` inside a `provides Spec language L … end` block | **refused whatever its head** — the block's clauses load into the SPEC's scope, not the entry's, so one written there is a clause of another type's predicate and condition (2) can never hold |
| any `fact` | **refused** — a secondary entry adds MEMBERS and SPEC CLAIMS, and a `fact` is neither. Every spec claim an entry can make is written `provides Spec[…]` — including one whose carrier is some OTHER sort, which is a witness claim and so genuinely about this sort (it supplies the dictionary). The refusal predates the retirement and its *reason* has changed with it: it used to be default-deny against a `fact Spec[X]` that could not be told from an ordinary fact over a parameterized DATA sort, and there is now nothing to tell apart, a `fact` being an ordinary fact wherever it stands. What the retirement removed is the escape the row used to offer — `fact Spec[Carrier]` one level out is no longer a spec claim either, and an entry at the carrier's own address is the spelling at an address a type occupies but its declaration does not. An ordinary assertion with a fresh head is written as the rule it desugars to, `rule h :- true`, which the row above admits |
| any `constraint` | **refused** — a constraint has NO head: it introduces nothing and can only take answers away, so it can never meet the condition that admits a rule, and its guard is over the whole knowledge base rather than a member added to the type |

A `proof` / `describe` target may be written bare or qualified against
the entry's own address (`describe Rec.g` inside `namespace Rec`); a nested sort's
member is another entry's, that sort being the main entry of its own type.

**Only what the entry declares at its OWN address is classified.** A dotted
declaration name declares into the namespace its prefix names — `operation
Inner.helper` in a secondary entry to `Rec` declares `Rec.Inner.helper`, a member
of the ordinary namespace `Rec.Inner` — so nothing above reaches it, and the
dotted spelling and the nested-`namespace` spelling of one declaration get one
verdict. The exception is a dotted `sort <p>.T = ?`, which still registers `T` as
a type parameter of the enclosing sort and so stays refused.

Both rule conditions are decided in the scan: (1) is the §8.6 ladder answer read
before any head is minted, which is what makes it independent of declaration
order (§5.3, proposal 061); (2) groups a predicate's clauses on `(scope, name)`
and asks whether every one of them was written in this entry, the main entry
counting as its own group. That census takes in **rule heads and `fact` heads
alike** — a fact is a clause, so a `fact` in the main entry and a rule in a
secondary entry compose one predicate, and counting only rule heads admitted
exactly the non-monotone change the rule exists to refuse. A fact head is itself
*unscoped* (§5.3), so only one written **at that scope** joins: one in an
enclosing namespace does not, and is not counted. Neither was computable until those two answers existed, which is
why an earlier implementation banned rules here outright.

**What this does NOT close.** A rule extending a predicate declared elsewhere is
non-monotone *wherever* it is written — an ordinary nested namespace does the
same, and so does the sort's own body. What is closed is the route a secondary
entry opens: adding a clause to a type whose declaration one does not own.

**A `provides` clause names its PROVIDER by WHERE it is written, and its CARRIER
by its bindings** — two questions, and the provision records both (WI-1069). The
provider is the enclosing sort, or a secondary entry at that sort's address; it
is whose member set becomes the dictionary. The **carrier** is what `Self` denotes
for the values the provision is for (§5.2), a substituted sort, and which one
depends on whether such a value is a dictionary (WI-20261122-CXR5B,
[`spec-carrier-set.md`](design/spec-carrier-set.md)):

- For a spec **with a dictionary** — no operation of it takes a value of type `Self`
  — the carrier is the SPEC at the provision's bindings of all its type-vars:
  `sort Set provides Eq[T = Self]` is at `Eq[T = Set]`, and `sort MyBag provides
  Bag2[T = Int64, C = Self]` is at `Bag2[T = Int64, C = MyBag]` whichever of `T` and
  `C` is declared first. An operation binding (`eq = setEq`) is no part of it.
- For a **self-representing** spec — some operation of it takes a value of type
  `Self`, whatever else it takes — the values are the provider's, and the carrier is
  the PROVIDER at its own type-vars: `sort List provides Stream[T = T, E = {}]` is at
  `List[T = T]`, and the spec's type-vars are read off it (`Stream.T` is `List`'s
  `T`, `E` is `{}`).

A provision is its **provider's own** where the provider is the head of its carrier —
every provision of a self-representing spec — or the head of one of the carrier's
bindings, every binding counting: `Set`'s and `MyBag`'s above, and `Num provides
Coll[C = Foo, Elem = Self]`. Otherwise it is a **witness** — `sort ListOrd provides
Ord[T = List[T = E]]` is at `Ord[T = List[T = E]]`, which `ListOrd` heads no part of:
`ListOrd` supplies the `Ord` dictionary *for* `List` — which is the shape proposal 058
§3.6's defaults, `DefaultProvider` and witness dispatch are all built on. A
self-representing spec has no witness. One owner decides both questions
(`typing::provision_carrier`), and the reflect relations (`provision_carrier`,
`own_provision`, `self_provides`, `default_provider`) and 058 §3.6's default rows read
it, so they cannot disagree about where a provision is or whose it is.

**Dispatch still reads one parameter.** Which argument of a call selects the
provision, the witness leg of the coherence grouping, the supply route a witness's
members are filed under, the member checks and the refusal of a provision naming no
carrier (below) read ONE type-var of the spec, the one read off its operations
(below), not the carrier. The two agree where an operation takes the one type-var a
spec declares, directly or as the head of an application (`Monad.flatMap(m: M[A], …)`
takes `M`, so `BoxM provides Monad[M = Box]` is a witness at `Box`), and where none
does but a parameter's type mentions it, inside an application, an arrow or a tuple
(`count(xs: List[T = T])`, so `W provides Sp[T = Other]` is a witness at `Other`, and
`Sp.count([w(n: 1)])` is refused; WI-20261126-8F38F). They part where no parameter
mentions it (`Eq`, `SortDomain`): these readers then see no parameter and read a witness
as its provider's own. Among the provisions at that parameter, what
a call fixes chooses (§5.4), and one provider's provisions are told apart by their
binding of every type-var (§8.7). What a call then runs is read at every type-var it
fixes: a witness's member or a provision's binding filed at that parameter answers only
where a provision answering the call supplies it, so `Sp.count([w(n: 1)], 1)` beside `W
provides Sp[A = Other, B = Int64]` is refused (WI-20261126-QG6ZR). Moving these readers to
the type-vars an operation's signature mentions is WI-20261122-CXR5B's.

A witness supplies a requirement, conditions and all. `MappedStreamFinite provides
FiniteCollection[C = MappedStream[…], …]` under its own `requires FiniteCollection[C =
Source, …]` is a conditional instance, and a requirement of `FiniteCollection` at a mapped
stream is supplied by resolving it there, the resolution dispatch performs:

```anthill
operation total(c: FiniteCollection.C) -> Int64 effects FiniteCollection.E = size(c)
```

takes `xs.map(f)` over a `List` and refuses a mapped stream over an infinite generator,
naming the requirement. A witness does not make the sort it provides for a value of the
spec: a parameter typed `c: FiniteCollection` takes neither a mapped stream nor a list
(§8.2).

A provision may be reached through a chain, with its bindings. `List` reaches `Iterable`
through `List provides Stream` and `Stream provides Iterable`, and a requirement
`Iterable[C = P, Element = Row]` at `P = List[T = Row]` is supplied by composing the two:
`Element` composes to `List.T`, which this instance binds to `Row`, and `E` to the `{}`
that `List provides Stream[T, {}]` writes. The same requirement at another element than
the list walks is refused. For sorts that are their own carriers the same
composition answers the subtype question: where `Walk` and `Mid` receive on themselves,
`Mid provides Walk[Element = Item]` and `Deep provides Mid[Item = D]`, a `Deep[D = Row]`
is a `Walk[Element = Row]`.

In a composed provision the binding of the parameter the spec's operations receive on is
the providing sort's own type. `Stream provides Iterable[C = Self, …]` binds `C` to
`Stream` itself, and
composing that through `List provides Stream` substitutes the intermediate's parameters
and leaves the self-reference standing. `C` is what `Iterable.iterator(c: C)` receives,
and on a `List` that is the list, so a requirement written `Iterable[C = List[T = Row]]`
is supplied by the provision `List` reaches through `Stream`.

**The self-reference written with its slots BINDS them** (WI-20261001-80ZV8). `C = Self` is
`C = Stream[T = T, E = E]`, and a provision written so answers for every carrier, as the
bare `C = Stream` does: the goal's carrier is read AT the spec through its own provision —
a `List[T = Row]` is a `Stream[T = Row, E = {}]`, a parameterless carrier is the spec at
what it writes — and the provision's `T` and `E` are bound from that reading, where the
bare spelling compared nothing and left them to be recovered separately. `C` stays the
value's own type. Written with its slots the provision used to answer for a literal
`Stream[…]` alone, so every carrier lost the spec (measured on the stdlib: eleven load
errors from this one line, the hand-written form and `Self` alike). A value typed by a sort
that is its own carrier — the tail a combinator re-wraps, `rest : Stream[T, E]` — is its
own carrier at its own arguments: a wrapper field `source: Source` fed that tail takes
`Source = Stream[T, E]`, the whole type, and the wrapper's `requires Iterable[C = Source,
Element = T, E = ES]` is supplied by `Stream`'s own provision at it.

**`requires` and `provides` are BOTH chain entries, and they differ only in where the
dictionary comes from** (WI-1110). `requires A[T]` says the `A` dictionary is **passed
in** — an inbound slot the caller fills. A **spec's** `provides A[T]` says it is **built
from self**: "hold one of me and you can obtain an `A`", which is what `B <: A` means
operationally. Both put a slot in the sort's dictionary chain, both lend the target's
names to the sort's scope (§8.6), and both are discharged by resolving the spec at the
goal's bindings; the difference is that a `provides` slot is answered by the provider's
own **derived** row rather than by the caller. So a spec that forwards writes ONE clause,
not a `requires` beside a `provides` — `Ord provides WeakOrd[T = T]` is the whole of
`Ord`, and `WeakOrd`'s requirements reach the carrier through it. The derived row holds
where the provision it is derived from does (WI-20261121-TV0PA): `Box provides Eq[Self] :-
Eq[T]` derives `Box provides PartialEq[Self] :- Eq[T]`, one clause for each clause of the
provision, with its goals — a witness's provision as a carrier's. It carries the
provision's **operation bindings** with it, each to the floor that declares the operation
(WI-20261126-DHB0C, decided 2026-11-26): `W provides Eq[T = Other, eq = W.oeq]` derives `W
provides PartialEq[T = Other, eq = W.oeq]`, `eq` being `PartialEq`'s, so binding it on either
line is one program. The derived row dropped it before, and the load was refused "no `eq`
answers it: none is written". One provider's rows of one spec at one application are one
dictionary, so the binding written on `Eq` beside a `provides PartialEq[T = Other]` that binds
none answers there, the same `eq` written on both is one binding, and two different ones are
the tie two bindings of one operation always are. A carrier that writes the
lower floor keeps its own clause, as `Pair` does, whose floors hold under different
conditions. A spec's `provides` written with a condition is no conversion and derives
nothing.

**"At the goal's bindings" means at the RECEIVER's own type arguments** (WI-20260828-EKWDC),
and for a self-receiver spec that is not the same as at the provision's head. A
`provides` head names only the parameters the target spec is about, so a chain entry
constraining any *other* parameter of the carrier has nothing in the head to instantiate
it: a sort with parameters `Source` and `T` that declares `requires Iterable[C = Source,
…]` under `provides Stream[T = T, …]` names a parameter the head does not write. It comes
from the type arguments the receiver's own type carries — a `Stream` op called on that
sort at `Source = List[T = Int64]` resolves `Iterable[C = List[T = Int64], …]`. Reading
it off the declaration instead yields a sub-goal about a *parameter* (`Iterable[C =
Source]`), which nothing provides, so a fully ground receiver is refused. The receiver's arguments **fill** rather than override: where
the head did pin a parameter, the head's binding is what the goal demanded and stands.

Where the carrier reaches the spec only **through a chain** (`Relation provides
LogicalStream provides Stream`), the sort whose `requires` must be discharged is not the
receiver's own, and its parameters are ones the receiver's type never mentions. There the
connection is the carrier's **provision**: `X provides Mid[Src = Heavy, Out = Out]` maps
the intermediate's parameters to types written in `X`'s own parameter space, and
instantiating those at the receiver's arguments carries them across the hop — composed
once per hop, first path winning where several reach the same provider. At zero hops that
composition is the identity, so one rule covers both.

**A CARRIER's `provides` and a SPEC's are two clauses with one keyword.** A carrier's is
a fact about the world (`Int64 provides Ord[T = Int64]`, `Set provides Eq[T = Set]`,
`Stream provides Iterable[C = Self, …]`) and belongs in the searchable provider
relation. A spec's is a **conversion** and belongs only in the chain: nothing has type
`Ord`, so offering `Ord` as a candidate answer to a `WeakOrd` goal can never resolve —
it merely adds a candidate that the cycle detector must reject, on every ordering goal in
every program, and closes a cycle if the same edge is also written `requires`. The two
are told apart by the row: a provision is a conversion when it is a **parameter
forwarding** — every binding sends a target parameter to one of the subject's own type
parameters — **and** the target is a constraint on something rather than a thing in its
own right **and** the subject supplies none of the target's operations. All three are
needed. A **parametric witness** (`sort AnyM { sort E = ?; provides Monoid[T = E];
operation combine(a: E, b: E) … }`) is a forwarding by shape and *is* a dictionary,
because it carries the operations. A **self-representing** target is a thing rather than
a constraint, so `LogicalStream provides Stream[T = T, E = E]` is the membership claim "a
LogicalStream is a Stream" and a call of `Stream.splitFirst` on a `Relation` is answered
through it. And a target with a parameter a call dispatches on (the next paragraph
settles which) must have it among the forwarded ones — a row forwarding only the
element parameters says nothing about the carrier and converts nothing.

**The forwarding need not be name-for-name** (WI-1111). `provides Sp[X = A]` renames and
`provides Sp[X = B, Y = A]` permutes; both say exactly what `provides Sp[X = X]` says,
written with different letters, and the derived row **translates** the carrier's bindings
through the map rather than copying them. A binding to a **concrete** sort is not a
forwarding and translating nothing is what makes it a claim about the world.

**A derived row is a conversion when the edge it was derived through is one.** A tower
two conversions deep (`Top provides Mid[T = T]`, `Mid provides Low[T = T]`) materializes
`Top provides Low[T = T]`, whose carrier is itself a spec; it is not an answer to a `Low`
goal, because `Top` already holds a `Low` dictionary inside its `Mid` slot, and the
tower's real carriers get their own derived rows in the same pass.

**Which parameter dispatch reads is read off the operations** (WI-1076), because
nothing in the surface language says: no keyword declares a sort to be a spec. The
rule as implemented is *the first declared type parameter that some declared
operation takes as a parameter* — `Iterable.iterator(c: C)` makes it `C`, and a
value-directed call reads its argument there. It is the one parameter the readers
named in the paragraph on dispatch above still read; where a provision IS, its
carrier, reads every binding. A spec **none** of whose operations takes any of its
type parameters has no such parameter — except a spec with a dictionary of ONE type-var
that a parameter's type mentions, whose parameter it is: for one type-var its binding is
also where whose provision it is is read, so the two readings cannot part. Over several,
a mention names none (`Bag provides Pc2[C = Bag, Element = Int64]` beside `both2(xs:
List[T = Element])` would be a witness at `Int64`). A self-representing one dispatches on its
receiver's own sort: `Stream`'s operations all receive on `Stream` itself and its `T`
appears only in return and callback types, so `sort List provides Stream[T, {}]` is at
`List[T = T]`, and `List` `self_provides` `Stream`. A spec with a dictionary has its
provisions at their carriers all the same, and a call says which by a bracket or a
binding: under `sort Tag { sort T = ?  operation name() -> Int64 }`, `sort P1 provides
Tag[T = Box[T = Int64]]` is at `Tag[T = Box[T = Int64]]`, and a `default` on it answers
`Tag.name[T = Box[T = Int64]]()`. A provision that leaves the one type-var of such a spec
unbound (`provides Tag`) is at its provider, `Tag[T = P1]`, and the rule below does not
ask it to bind `T`; a type-var left out of a spec of several is any.

**A written `provides` clause binds each type-var an operation of its spec takes a value
of** (WI-20260913-KXNEX; WI-20261122-CXR5B, decision 3), and one that does not is a **load
error**. An operation takes a type-var a parameter is typed at, or that heads a parameter's
type (`m: M[A]`); a type-var only a result mentions may be left out. A `?` written there
binds nothing, as leaving it out does (§5.2), so over `op(t: T, x: K)` both `provides
Sp[T = Int64]` and `provides Sp[T = Int64, K = ?]` are refused, whatever the member. Every
such type-var is read, not the first declared: over `Bag2 { put(c: C, x: T) }`, `provides
Bag2[C = Self]` is refused naming `T` in either declaration order. By the rule above a
clause leaving out the parameter dispatch reads names no carrier dispatch can read, and
the consequence was silent: `sort LiveLlm { operation complete(self: LiveLlm, …); provides Llm[E =
{External}] }` loaded clean, and `llm.complete(p)` on a `LiveLlm` value failed
`OperationBodyMissing` at the first call — against a sort that implements the
operation. The reason it could load is that the two readers of a provision
disagree about exactly this shape: the typer's reading is keyed on the PROVIDER
and accepted it, while dispatch's is keyed on the CARRIER and found nothing, and
the one function both ask answers `None` either way. The rule removes the shape
rather than reconciling the readings. It is decided at the declaration, needs no
call site, and the repair it prescribes is one binding (`C = <provider>`); a
DEFAULT of the carrier parameter to the enclosing sort was weighed and rejected,
because a provision that dispatches somewhere the author did not write is the
same silence in the other direction.

Three shapes stay legal and each for its own reason: a spec with **no** such
parameter — the paragraph above — whose bare provision is at its provider
(`sort GithubForge provides Forge`, `Forge` taking a `Self` value); a **witness**, which binds the carrier
explicitly and is the very thing the rule demands; and a carrier written as a view
of the provider's **own type parameter** (`provides Ord[T = List[T = E]]`), which
is a binding an author wrote, so the question is whether the parameter is bound at
all and never whether it is bound to a bare sort. DERIVED rows — the conversions
and the composed `Eq`/`NonEq` classifications — are not written clauses and are
not asked. Enforced by `check_provision_names_carrier`, over the loader's registry
of written clauses rather than the provision relation, so the rule cannot drift
into the rows the loader itself derives.

**"Takes" is the rule, not an approximation of one** (WI-1077), for the parameter
dispatch reads. An operation takes a type-var a parameter is typed at, or that heads a
parameter's type (`m: M[A]`, a higher-kinded type-var). A narrower reading is imaginable — whether an operation **receives
on** a parameter rather than merely **accepting** it — and the two part company in two
shapes: a spec that takes its own element somewhere (`Set.insert(s: Set, x: T)`,
`Map.put(m: Map, key: K, value: V)`), and a spec that declares its element *first* and
accepts it (`sort Holder { sort Element = ?; sort C = ?; operation has(c: C, e:
Element) }`). In both, the earlier-declared *element* answers, and the readers of that
one parameter file the provision at it. Where the provision IS does not move with it:
`Holder`'s carrier binds both (`Holder[Element = Int64, C = Box]`), and `Set` and `Map`,
taking `Self` values, are self-representing, their provisions at their providers.

No new surface narrows it: a marker (`sort C = ? carrier`) or a `spec` keyword would say
which parameter is the carrier, and neither is being added; inferring it from a wider
operation shape was tried and **refuses a program that loads**, because a spec may
declare both a carrier parameter and a self-receiving operation, and gating on
self-representation threw its explicit binding away. What retires the one parameter is
WI-20261122-CXR5B: a call reading the type-vars its operation's signature mentions, as
a provision's carrier already reads all of them. Until then, where the reuse is
*accidental*, the repair is the **declaration**: `LogicalStream.pure` reused the sort's element for a value it merely
lifts and now takes its own (`pure[A](x: A) -> LogicalStream[A, {}]`). Where it is
*intended* — `insert` really does take the sort's element — the dispatch readers' filing
at the element is what the rule says.

**An operation that lifts a value must relate its result to its ARGUMENT**, not to
the sort's parameter, and where one does not the repair is the declaration rather
than the inference. `LogicalStream.pure` read `pure(x: T) -> LogicalStream`,
reusing the sort's element parameter for a value it merely injects; written
`pure[A](x: A) -> LogicalStream[A, {}]` the ambiguity does not arise. The bare
return was losing information on its own account: by the expansion rule above it
means `LogicalStream[T = ?, E = ?]` with a *fresh* variable, so `pure(1)` produced
a stream whose element type was unconstrained and lifting an `Int64` into a
`String`-element stream was accepted (measured). Either spelling states the
relation — an operation type parameter (`pure[A](x: A)`) or a shared logical
variable (`pure(x: ?A) -> LogicalStream[?A, {}]`), the latter needing nothing
beyond §4.4.

**A NULLARY producer is the opposite case**: with no argument to relate to, the sort's
own parameter, fixed afresh by each call, *is* the polymorphism and no parameter of the
operation's own is wanted. `List.empty() -> Self` is a `List` whose `T` the call's bracket
or expected type fixes and which is left open where neither does (§8.1), and the same
`empty()` serves `List[T = Int64]` and `List[T = String]` in one program (measured). An operation
type parameter would be wrong here for the reason §5.6 gives — it is the caller's
to instantiate, and a call pinning it from nothing is the loud `got unconstrained`.
A bottom-typed result (`List[Nothing]`, leaning on `Covariant(sort: List, param:
T)`) would be the subsumption-based alternative; the kernel uses unification, which
needs no variance for this case — inside an expression. Where the value is bound to a
name and nothing has fixed the slot, there is nothing left to unify with, and the
alternative is what the name takes (§5.4): `let xs = List.empty()` is a
`List[T = Nothing]`.

For a self-representing spec **a witness cannot exist**: its provision's carrier is its
provider, and dispatch is directed by the receiver value's own sort, so a sort claiming
such a spec is claiming to *be* one. Taking the first parameter unconditionally once
filed seven stdlib provisions at the type variable `T` and left the defaults substrate
(§3.6) with no inferred row for any of them, while provider admissibility — which joined
on `SortProvidesInfo(sort_ref:)`, the provider, not the dispatch carrier — kept working,
which is why it stayed silent. (Admissibility still asks the provider-keyed question
first and falls back to the dispatch carrier, so a witness is reachable from a value
position too.)

**`provides` IS THE ONE SPELLING OF A PROVISION, AND A `fact` IS AN ORDINARY FACT**
(WI-20260917-S8JYF, completing 058 §4's retirement at both levels). A provision names
its PROVIDER by where it is written and its CARRIER by its bindings, so it is written
in the carrier's own `sort`/`enum` body, or — where the carrier has no body to write it
in (a `sort X = ?` alias, §6.3's free-standing `entity X(…)`, a type declared in
another file) — in a `namespace X … end` SECONDARY ENTRY at its address (059 R2/R3). A
`provides` clause is admitted inside a proposal-038 `provides <Carrier> language <L> …
end` binding block too, since that block opens the carrier's scope. That scope governs
the block's rule and fact heads as well as their clauses (WI-20260821-TTHRK): a head
that introduces `p` declares `<Carrier>.p`, and a head that already resolves joins what
the carrier can see. The block's surrounding namespace is its textual location, not the
scope of the realization it contains.

*What the `fact` spelling used to be.* Inside a sort body `fact Spec[…]` recorded the
same PROVISION `provides Spec[…]` records; at an address no type occupied it derived
its carrier from a binding VALUE, which was the only way to claim a provision for a
carrier declared elsewhere. Both readings are gone, and with them the language's one
construct whose meaning depended on its container. The secondary entry is what replaced
the second one: `namespace Carrier … provides Spec[…] … end` emits byte-identically to
what `fact Spec[Carrier]` emitted, and it says the carrier by ADDRESS rather than by
derivation — so the swap is not a bare keyword rename, and text that kept a positional
carrier after the keyword would record a different provision.

**A `fact` is never a provision.** A `fact Spec[…]` was a provision only when `Spec`
RESOLVED to a sort; with the spec unimported, the identical text minted an ordinary
fact-only predicate, emitting no provision and no warning. The author who means a
provision writes `provides`, which refuses an unresolved spec loudly.

**A clause is not headed by a sort's type application.** `fact WeakOrd[T = Red]` and
`rule WeakOrd[T = Red] :- …` are load errors naming `provides WeakOrd[…]`: an instance of a
sort is a provision, and the goal `WeakOrd[T = Red]` holds where type checking finds one
(§5.3), so a clause stating it would be read by nothing. So is the bare sort, `fact
WeakOrd`, which is `WeakOrd[T = ?]`. A sort with constructors provides itself, so the
clause states nothing more, and its refusal names a relation's argument instead: a sort
written as data there is not a head, `fact holds(WeakOrd[T = Red])`.

**A bracketed head on a relation is refused.** A bracket on an operation or a relation
writes its type arguments (§5.4), so `fact myrel[T = Red]` declares nothing a relation
has: a column is written `fact myrel(T: Red)`, and a type parameter `rule myrel[T](…)`.
The same text is what a missing import leaves of a sort's bracket, `fact Spec[T = Red]`
with `Spec` not in scope, and it is refused there too, saying no sort of the name is in
scope.

*Four readers were keyed on the `fact` spelling alone*, each found by migrating the
tree and measuring, not by reading. They are why the retirement is a change to READERS
and not only to the loader:

- `region_sorts` / `is_modifiable_sort` scanned raw `Modifiable[T = …]` facts, so
  `is_modifiable(Cell)` answered **false** on a migrated tree — a wrong answer, not an
  error. WI-862 made them read both channels; the retirement drops the raw-fact leg,
  since an ordinary fact claims nothing.
- Rust codegen rendered an in-sort claim as a supertrait bound from the `fact` arm
  only, silently dropping `trait NonMonotonicStore: Store`. It reads `provides` now,
  and reads a secondary entry's claims as the entry sort's own.
- A namespace-level `fact` became the `impl <Trait> for <Carrier>` marker, taking the
  carrier from its brackets. The marker comes from the secondary entry's address.
- A `requires` clause mixing a value precondition with a spec requirement
  (`requires neq(a, 0), lo: Ord[T = Int64]`) was classified by its `conjunction`
  head as wholly a value precondition and PROVED from Γ. It only ever passed because
  `fact Ord[T = Int64]` made the spec conjunct resolvable as an ordinary goal; the
  clause is split into conjuncts before classification now, which is what the
  paragraph above ("never proved from Γ") always said.

*A fact is still a rule with an empty body (§5.3), so it still enters the rule index* —
and that is the one thing the retirement genuinely costs. The goal `Spec(T: ?q)`
answered under the `fact` spelling and does not answer under `provides`. Where some
rule resolves `Spec[…]` as a GOAL, **keep the fact and write the provision beside it**:
the two were never the same statement, and only one of them was a provision.

**A provision may mark itself the default: `default provides Spec[…]`** (WI-862,
058 §3.6/§4). One leading modifier, the `internal`/`public` pattern, desugaring in
the loader to the `DefaultProvider` row the defaults substrate already arbitrates —
so the inline mark and the by-reference `fact DefaultProvider(spec: …, provider: …)`
are ONE statement, deduplicated, and colliding marks are refused by the same
`one_default` check whichever spelling wrote them. The carrier is not written and
must not be: it is derived from this very provision, so a conditional provision's
mark lands at the carrier the provision wrote. `default` is a modifier in that one
position and stays an ordinary identifier everywhere else. The modifier set is
`default` alone — a modifier attaches where its relation's key lives, and `Coherent`
is keyed per SPEC, so its sugar belongs on the spec's own declaration and is not
admitted on a provision. This paragraph states the **spelling**; what a default
*means* at dispatch — at most one per carrier, `one_default`'s arbitration, and the
rung a bracket-less call takes — is §8.7 *Instance coherence*.

**A sort with constructors is a DATA sort, and nothing joins one** (WI-407/WI-1106;
proposal 074 §2, stage 5). Written `sort` or `enum` alike, it is closed. A `provides`
clause naming one is **refused at load**, naming the spec, the provider it would have let
widen, and both repairs; and so is a sort's `requires` clause naming one, naming both
sorts. A `requires` makes the sort it is written in a subtype of the sort it names (§8.2),
and the demand it also is would be answered by the data sort itself, which provides itself
and has no dictionary of its operations (§8.2): such a clause only opens a closed sort.
Over `sort X { entity e1(k: Int64)  operation get(x: Self) -> Int64 = match x case e1(k)
-> k }`, `sort X1 { requires X  entity e2(j: Int64) }` let `take(e2(j: 5))` over `take(x:
X) = X.get(x)` load clean, and the match died at run time on `e2(j: 5)` (measured before
the refusal). So a sort's `requires` names a sort without constructors: a spec or a marker.
Each rule holds of a **parametric** sort exactly as of a plain one (`requires Option[T =
Int64]`), reads a type alias as the next paragraph has it, and is asked of the sort the
clause **names**, not of the one it is written in: a provider with constructors is the
ordinary concrete carrier, and a data sort requiring a spec (`sort Dict { sort K = ?
requires Eq[T = K]  entity dict(k: K) }`) the ordinary data sort, its requirement handed to
its operations. An operation's `requires` is a goal and no refinement, and is not this
rule's: `operation needs() -> Int64 requires Red` holds at a data sort `Red`, which provides
itself (§5.3).

*It used to be a CLASSIFIER on the other spelling, and that is worth recording because
it was the sharpest edge the two-reading `fact` had.* While a `fact Spec[…]` could be a
provision, a data-sort functor was what told the two apart: `fact Polynom[Int64]` says
the instantiation is well-formed, not that `Int64` is a polynomial, and `fact Box(value:
Other)` constructs a box. Both filed a provider edge until the rule was applied whole —
the second changing an upcast's verdict, since a bogus edge admits the widening and the
refusal that follows is then about something else. The **written surface** could not
decide it: `[…]` applies types and `(…)` constructs, but a data `fact` is ordinarily
written with brackets, so brackets carried no claim of provision. Since WI-20260917-S8JYF
retired the `fact` spelling of a provision there is nothing to classify — no `fact` is a
provision, and one headed by a sort's type application is refused — and the data-sort rule
survives only on the `provides` side, where it was always a refusal rather than a reading.

**A spec clause reads a type alias as the spec it stands for** (WI-20260924-F8PYZ). With
`sort StoreAlias = Store`, a `provides` clause (its `where` block and `default` mark with
it), a provision's `:- …` condition, and a sort's or an operation's `requires` read
`StoreAlias[State = WIS]` as `Store[State = WIS]`: it is `Store` that is provided, required
or conditioned on — in the provision relation, at dispatch, and to every check, the rule
above included, so an alias of a data sort is refused as that data sort. An alias carrying
bindings supplies them: `provides WisStore` over `sort WisStore = Store[State = WIS]` is
`provides Store[State = WIS]`, bare in an operation's `requires` as anywhere, and a
positional binding after it binds the next parameter the alias left open. A binding that
names a type parameter of the declaring sort (`sort StoreOfS = Store[State = S]` inside the
sort that declares `S`) is that parameter, as the clause spelled directly has it. A chain
of bare aliases is followed to the sort at its end; an alias written over another alias's
APPLICATION (`sort S2AB = S2A[B = NoSp]` over `sort S2A = Spec2[A = WIS]`) stands for the
sort the inner alias stands for with both binding lists — `Spec2[A = WIS, B = NoSp]`. It
does not matter where the alias is declared — below the clause, or in a later file. Before, each of these spellings loaded as something other than
what it reads as: a provision was never found by dispatch (the first call died "operation
has no body"), its `default` mark let another provider answer, an alias of a data sort
walked past the rule above, a condition conditioned nothing — the provision held at an
argument providing no such spec — and a requirement went unchecked unless the body called
the spec's operations.

What a clause cannot read an alias as is **refused at load**, naming why, and never
resolved by picking one reading: an alias that stands for no sort (`sort Pair2 = (Int64,
Bool)`), a chain that comes back to itself, a clause binding again a parameter its alias
fixes (`provides WisStore[State = X]`), and a name that is an alias AND owns members of its
own (a sort body beside `sort X = …`, or a `namespace X` entry at the alias's address),
which has two readings. And a spec's qualified name is resolved WHOLE: `provides qa.Colour`
written in another namespace is refused under the rule above, where the last segment alone
had been resolved in the writing scope, found nothing, and let the clause through.

**An alias in a name is read through** (WI-20260924-SNJPR) — wherever the name is USED:

- a member reached through it: `StoreAlias.peek(…)`, `WisStore.peek(…)`, `qa.StoreAlias.peek(…)`
  are `Store.peek`; a value typed by an alias has the fields and dot-operations of the type
  it stands for (`p.l` with `p: IntPair`);
- the receiver of a member reached through it: an operation call, a construction, a rule
  citation or a type member through an alias is at the parameters the alias fixes.
  `WisStore.peek(…)` over `sort WisStore = Store[State = WIS]` is the call `Store[State =
  WIS].peek(…)` makes, written or through a name a `let` bound to the alias (§5.4);
  `IntBox.mk(5)` over `sort IntBox = Box[V = Int64]` is the construction `Box[V =
  Int64].mk(5)`; `WisStore.rel` is cited as `Store[State = WIS].rel` is; and `CQ.L` over
  `sort CQ = Q[A = Int64]`, `Q` as in §8.1, is `List[T = Int64]`. A parameter the alias
  leaves open is left to the call, as a written bracket leaves it, and an alias that fixes
  nothing says nothing. The alias is the receiver of its own members only: in `OA.Inner.m`,
  with `Inner` nested in the sort `OA` stands for, what `OA` fixes binds nothing of
  `Inner`'s;
- the bare-spec sugar: `StoreAlias.State` is `Store.State`; a member the alias FIXES is its
  type (`WisStore.State` is `WIS`); a member it leaves open keeps what it fixes in the
  synthesized requirement (`S2A.B` requires `Spec2[A = WIS, B = ?P]`);
- the names a clause brings into scope: `requires StoreAlias[State = S]` makes `Store`'s
  names bare, and `sort Mid provides BaseAlias[T = T]` lends `Mid` `Base`'s;
- a binding block: `provides StackAlias language rust … end` realizes `Stack`;
- an import: `import qa.StoreAlias.{peek}` is `import qa.Store.{peek}`;
- a call-site bracket key: `usePeek[StoreAlias = FileStore]` selects for `Store`;
- a type position applying an alias further: `IntPair[R = String]` over `sort IntPair =
  Pair[L = Int64]` is `Pair[L = Int64, R = String]`, and a positional binds the next
  parameter the alias left open. Binding again what the alias fixes (`IntPair[L = Bool]`)
  is refused, naming both;
- a type written bare: `b: IntBox` over `sort IntBox = Box[V = Int64]` is `b: Box[V =
  Int64]`, and `b: AnyBox` over `sort AnyBox = Box` is `b: Box`, its parameters left open
  as the written name leaves them. It holds for a parameter, a result, a field, an
  annotation, a type argument and a row written inside one (an arrow's `@ {E}`), and for
  an alias reached by a path (`Host.IntBox`). An alias that names a type parameter of the
  sort declaring it is read this way only inside that sort. A slot the alias's own
  definition leaves open with `?` (`sort Some = Box[V = ?]`) names no parameter: such an
  alias is read this way everywhere, and the slot is open anew at each place the alias is
  written, as a written `?` is. Among the elements of an
  operation's own `effects` clause the alias is kept as written: the effect rules follow
  it (§5.5) and name the element as the author wrote it;
- a clause binding's value: `requires Show[T = IntBox]` and `provides Tag[T = IntBox]` are
  about `Box[V = Int64]`, in a sort's clause and in an operation's. An alias that names a
  type parameter of the sort declaring it is about that parameter there: inside `sort
  Outer[S]` with `sort OB = Box[V = S]`, `provides Tag[T = OB]` is `provides Tag[T = Box[V =
  S]]`;
- a type written as a value — in an operation body, in a clause's data slot, in a query:
  over `sort IntOpt = Option[T = Int64]`, `PartialEq.eq(IntOpt, Option[T = Int64])` holds,
  and a fact holding `IntOpt` is found by a goal or a query writing `Option[T = Int64]`. An
  alias applied further is the sort it stands for with both bindings, as in a type
  position: `IntPair[B = String]` and `IntPair[String]` are `Pair[A = Int64, B = String]`,
  and binding again what the alias fixes is refused. A slot its definition leaves open with
  `?` is left unwritten: `sort Some = Box[V = ?]` is the value `Box`. An alias that names a
  type parameter of the sort declaring it is read this way only inside that sort, where the
  parameter is read as a value is (§5.4). An alias of a tuple, an arrow or a row is that
  type in an operation body, as a bracket's entry writing it is, and is read as written in
  a data slot, where a tuple written is a tuple of values.

It does not matter where the alias is declared: every alias of every file is recorded
before any other declaration reads one, an alias after the aliases its definition names —
so `x: WisStore.State` and `sort Y = WisStore.State` read an alias declared below them or
in a later file. A NAME'S ANSWER DOES NOT DEPEND ON THE PHASE that asks: the scan resolves
each alias's target sort once imports are wired, and the imports, scope parents and
binding-block census it decides read the alias through that, as the load pass reads it
through the recorded target. **A name is never read through where one is DECLARED**: a rule
head `rule RecAlias.freshp(…)` names the address it spells, and a `namespace X` entry at an
alias's address is the alias's own (WI-20260924-FS8M3). An alias that also owns members
(`namespace X` beside `sort X = …`) has two readings and is read as written.

**One spec operation, one symbol** — WITHDRAWN by WI-20260825-KD9SW, and the paragraph that stood here is gone rather than amended.

WI-20260824-BFB9A refused a **free-standing** `operation` that took a spec operation's name (`operation eq(a: Int64, b: Int64) -> Bool` beside `anthill.prelude.PartialEq.eq`), because the second symbol would shadow the implicit-tier entry a minted `=` resolved through, and the operator would silently change meaning. The refusal was exactly as wide as that tier: its population was the twelve spec operations the tier carried.

A minted operator names its target **absolutely** now (§5.5), so no tier entry remains for a declaration to shadow and the capture is *unrepresentable* rather than refused. Such a declaration therefore **loads**, and the two are simply different operations: `operation mod(a, b) = 99` beside a minted `7 % 2` is legal, and the operator still answers `1`. What the author gets instead of a refusal is the rule in §5.5 — the operator and the bare call are no longer interchangeable, and writing the operation's own name (imported, or qualified) is what says which is meant.

What has **not** changed is that a carrier gives a spec operation its own meaning by **provision** (`provides PartialEq[T = MySort]`), which attaches an implementation to the one symbol and selects it by carrier at the call site (§8.7). That was the repair the refusal pointed at, and it is still the way to implement a spec operation; it is simply no longer the *only* thing a same-spelled declaration can be.

**The question is what the name denotes, not which table it is in.** The declared name
runs the ordinary ladder at its own address (§8.6) — enclosing scopes, then imports, then
the dotted readings, with nothing below them since WI-909 emptied the implicit prelude —
and the refusal fires when what
comes back is a spec operation other than the declaration itself. Three consequences,
each of which a membership test would get wrong:

- **The tier's own target is not a rival of itself.** `anthill.kernel.not` *is* what a
  bare `not` resolves to, so a namespace declaring `not` is refused only if `not`
  denoted something else there.
- **Anything the ladder answers stands the rule down**, because the tier is its last
  rung and never runs. With `import mylib.Fixed.{add}` in scope — `Fixed` a
  *non-parametric* sort, so its `add` is not a spec operation — a bare `add` never
  denoted `Additive.add`, so declaring one does not rival the tier. It *captures*
  `mylib.Fixed.add`, which is the rule below's question rather than this one's. (The
  import has to name a **member**: a free-standing `operation add` in `mylib` would be
  refused by this very rule.) The same holds for every other rung, and two are easy to
  miss because they answer with something that is not an operation at all: a sibling
  **`namespace add`**, and a sibling sort's **exposed constructor** (§8.6 leaks an
  enum's / sort's constructors to the enclosing namespace, so `sort S { entity eq(…) }`
  makes a bare `eq` in that namespace *construct an `S`*). Both end the ladder, so
  neither address denotes the spec operation and neither declaration is refused.
- **An import of the spec operation does not excuse it.** `import
  anthill.prelude.PartialEq.{eq}` beside `operation eq(…)` is refused, and so is an
  import of the declaration's *own* symbol (`import n.{eq}` written inside `n`) — the
  latter is not an answer to "what did this name mean here" at all. Standing down on
  either would let the one line that makes the collision real defeat the rule.

A **hidden `internal`** name used to be the one rung that did *not* stand it down: a
reference whose only match was an `internal` name it could not see consulted the implicit
tier **before** the forbidden-access diagnostic (§8.6), so the tier was genuinely what
such a name denoted. **WI-909 removed that case rather than changing it** — the tier is
empty, so there is nothing for the descent to reach and the forbidden-access diagnostic is
now the answer. The paragraph is kept because the ORDER it describes is unchanged and
still visible in `remap_name_str_inner`; only its last rung is gone.

**Read per file, refused for any reader.** An import resolves only in the file that
wrote it (§8.6), so two files writing text at one address can read one name
differently; the declaration is refused if *any* of them reads it as the spec
operation, and where that reader is not the declaration's own file the message names
it. A declaration whose own file imports some other `add` still repoints a sibling
file's bare `add`, and the sibling has no repair to make.

**The rule is about a spelling.** It reaches a declaration whose name is a spec
operation's *own* name; nothing else can make one spelling denote two symbols. (A
renaming import would be the exception, and there is none to reach — proposal 063 is
design-only. When it lands, a spec operation reached under a chosen second spelling is
a captured file-local alias, the rule below's question.)

Four things are outside it, each for its own reason.

- A **type member** is not a rival — `Set.eq` lives in its carrier's scope and is
  reached by dispatch or qualification, never by the bare-name ladder, which is
  precisely the shape the error tells an author to write. A `namespace X` at a sort's
  address is a **secondary entry** to that sort's scope (§5.2, proposal 059 R2/R3), so an
  operation written there is a member too.
- The rival must be a **spec** operation — a member of a *parametric* type, the only
  kind a `provides` clause can name. A tier entry on a **non-parametric** carrier
  (`Bool.and`, `BigInt.to_bigint`, `BigInt.to_int`) or a
  namespace-level **primitive** (`anthill.kernel.unify`, `.cut`, `.not`, `.or`) has no
  provision to write, so there would be no repair to name, and a free-standing
  declaration of one is left alone. What that costs is recorded at
  **WI-20260825-P9Y67**: a namespace-level `or` *does* capture a minted `|`, silently,
  and in a rule body it turns the disjunction into a suspended boolean test.
  `Int64.div` / `Int64.mod` **used to be on this list**, and are worth reading twice.
  They left it under **WI-20260824-VT8CF** not by a new exemption but by the tier being
  repointed at `Divisible.div` / `EuclideanDomain.mod` (§6.6) — parametric carriers, so
  the rule above reaches them with nothing added here. The escape was never a property of
  division; it was a property of what the tier entry pointed at.
  `anthill.reflect` declaring its own `unify` is the same exemption and is **settled
  rather than tolerated**: a `<=>` written there still means the kernel primitive
  (§8.3), and only a *written* `unify(a, b, kb)` call reaches the local declaration.
  Since **WI-909** that is settled by the OPERATOR carrying `..anthill.kernel.unify`
  outright rather than by the tier being consulted below scope — which is the stronger
  guarantee, because the tier lost to any `unify` in scope and an address cannot. The
  bullet keeps `unify` and `.cut` as examples of the non-parametric shape; neither is a
  tier entry any more.
- **Constructors** are outside it, though `cons` / `nil` / `some` / `none` do sit on
  parametric sorts: they are not operations, and a sort with constructors is a data
  sort, which cannot be the subject of a `provides` clause at all.
- Nothing here reaches a **sort**, an **entity** or a **`const`** — the rule is gated on
  the declaration category, and only `operation` is in it. A user's own `sort List` is a
  genuinely different type from `anthill.prelude.List` and must keep shadowing it — which
  is why the implicit tier sat below scope resolution for as long as it existed, and why
  it could be removed without disturbing this rule: a user's `sort List` now shadows
  nothing, because nothing answers below scope. A `const` taking a
  spec-operation name is the same *shape* as this rule; widening to it needs its own
  census, which is what would decide it.

**A namespace-less file is not exempt.** A declaration written with no `namespace` lands
in `<global>`, which is a scope like any other here — not a type — so it is free-standing
and refused on the same terms. That address is also the one where such a declaration goes
*ambiguous* as well: `<global>` is a non-enclosing parent of every scope (§8.6), so the
name is reachable from inside the stdlib's own namespaces, where it ties with the
prelude's.

**Why the language wants this.** The implicit tier *was* the lowest-precedence rung
specifically so that a user's own `eq` could shadow the prelude's without the two going
ambiguous — the footgun a flat `<global>` injection had (§8.6). That requirement existed
only because the rival is permitted, so refusing the rival is what let the tier stop being
load-bearing for spec-operation names — and, once the same argument had been made for
every other group, what let WI-909 remove the tier altogether. The rule stated here is
what survived it: the shadowing problem is gone because there is no longer a prelude name
to shadow.

**A declaration may not capture a name it does not override** (proposal 059 R4
clause 3; `check_name_captures`, `kb/load.rs`). A name can already mean something
in a sort's scope without being a member of it, and a declaration taking that
name silently repoints every unedited body that was reading it: measured, a body
calling a bare `f(…)` that resolves through `import lib.f` answers `1`, and a
declaration of `f` in the sort's scope makes the same text answer `2`. The load
is refused, naming the capturing declaration's line and what the name meant.

- **Over the whole sort SCOPE**, main entry and secondary entries alike — the
  flip is identical for both spellings, so this is not a rule about entries.
  Nothing here reaches an *ordinary* namespace, one at an address no type
  occupies.
- **The captured name need not have been declared.** A predicate a **rule head**
  introduced (§8.6: a head functor is resolved, not declared) is a name a member
  of a sort in that namespace may capture through the enclosing parent, with no
  `import` anywhere — so `sort Vec3 { operation vec_add(a, b) }` beside a
  namespace-level `rule vec_add(?a, ?b, ?c)` is refused, in either text order.
  This is the rule that decides whether a namespace-level rule and a sort member
  may share one short name: they may not. Because the check is asked only of
  declarations in a **sort** scope, it is always the member that is named as the
  capturing side; the rule is named by one of its clauses.
- **Over every declaration category that can win lookup**: an `operation`, a
  `const`, and a nested type (a `sort`/`enum` with a body, or an alias
  `sort A = T`). A `const` captures without ever joining the dispatch surface,
  and a nested type captures the very type a receiver then dispatches against —
  so the rule is stated over *lookup*, not over membership. A binder and an
  entity variant are identity, not additions, and never capture.
- **Excluded when the declaring sort `provides` or `requires` the sort that owns
  the captured name** — a relation, never the route the name was reached by, and
  transitive on both legs. `provides` is how a sort implements what it provides.
  `requires` is excluded because the two operations may be genuine refinements
  (§8.7's `requires`-refinement tie-break) and because a requirement bound to a
  *type parameter* — `sort Polynom { requires Ring[R]; operation add(…) }` — is
  about the element type, not about the declaring sort. A requires-shadow that is
  merely suspicious is WI-346's advisory warning, not this refusal.
- **Not asked of a name reached only through §8.6's variant exposure**, nor of a
  captured **namespace**: see §8.6 and §8.7's *members and constructors are named
  per type*. An `import` anywhere along the path spends the first exemption — a
  name an import put in view is one the author asked for.
- **Asked once per file that has text at the address**, not over their union: an
  import resolves only in the file that wrote it (§8.6), so a name may have meant
  something else for one file and nothing at all for another. The union reading
  refuses programs no file could have misread.

### 5.2 Sort

A type declaration. Sort has three forms — **unspecified** (declared, carrier unknown), **type alias** (equated to another type), and **sort with body** (inhabitants enumerated as a closed ADT, or algebra with operations/rules):

Design records: [proposal 002](proposals/002-arrow-sorts.md) for the sort/arrow
parameter lineage and [proposal 045](proposals/045-effect-sets-and-expressions.md)
for effect-row binders.

**A TYPE IS DEFINED ONCE** (proposal 059 R1; `DeclLedger`, `kb/load.rs`). Two
*type* declarations sharing a **(scope, local name)** are a load error naming
both spans: `sort X` beside `sort X`, `enum X` beside `enum X`, and — as
**siblings** — `entity X` beside `sort X`, §6.3 making that pair two spellings of
one declaration. The harm is reopening a closed ADT: before this, a second
`sort C { … }` body beside `sort C { entity Red }` silently added variants —
both constructed, and the second body's members dispatched. The message names
the remedy the language does have: a `namespace X … end` at the same address,
which adds members to the type without redefining it (§5.1's secondary entry).

**Keyed on the declaration AS WRITTEN, not on the address it ends at**, and
§6.3's eponymous constructor is why. `sort Vec3 { entity Vec3(…) }` collapses the
constructor onto the sort's own symbol (§8.6, WI-926), so *both* declarations end
at address `ns.Vec3` — keyed by address that is indistinguishable from the
sibling pair this rule refuses, and a legal shape is rejected. Written-keyed they
differ: the sort is `(ns, "Vec3")` while the entity, scanned with the sort's own
scope, is `(ns.Vec3, "Vec3")`; the sibling pair is `(ns, "Vec3")` twice and stays
caught. Measured, the corpus holds 4 eponymous sites (`Vec3`, `TotalFloat`,
`Duration`, `Timestamp`) among 140 `sort`/`enum` headers, and re-keying on the
address stops the stdlib itself loading at exactly those four. The check must
also run *while* the defining pass makes the declarations: `define` merges two
same-named declarations in one scope onto one symbol, so afterwards the
duplication has been absorbed and no walk over the finished table can find it.

**A body-less type ALIAS is outside the rule — stated as a limit, not covered.**
`sort Alias = T` is not recorded, so measured today: `sort Code = Int64` twice
LOADS, and so does `sort Code { entity mk(…) }` followed by `sort Code = Int64`.
Written in the other order — the alias first, then the body — the pair *is*
refused, but for a different reason and with a different message: the defining
pass gives a declaration its enclosing-scope parent link only where the
declaration is NEW, and the alias has already taken the name, so the later body
inherits nothing and every name inside it is an `unresolved name`. That is a
cascade, not a report of the pair — the same loud-for-the-wrong-reason shape
`entity X` beside `sort X` had before this rule reached it.

**So R1 and the entry classification disagree about an alias, and the divergence
is here rather than there.** §5.1's classification does reach it — a `namespace`
at an alias's address is a secondary entry, measured — and R3 admits an alias
*inside* a secondary entry as a new type at its own address. This rule is the one
that has not followed, and 059 §Definitions leaves the underlying question open:
an alias writes its definition after the `=` rather than inside a body, so
whether it is a main entry at all is undecided. Until it is settled, read R1 as
covering the three shapes that carry a definition inside.

```
Sort ::= DescriptionBlock*
           [Visibility] 'sort' Name '=' VariableTerm              -- unspecified
           [ParamDefault] [MetaBlock]
       | DescriptionBlock*
           [Visibility] 'sort' Name '=' Type                      -- type alias
           [MetaBlock]
       | DescriptionBlock*
           [Visibility] 'sort' Name [SortTypeParamList]            -- sort with body
           Body[SortContent*]
           [MetaBlock]
       | SortVarBinder | SortBracketBinder

SortTypeParamList ::= '[' SortTypeParam (',' SortTypeParam)* ']'
SortTypeParam     ::= Identifier [SortTypeParamList] ['=' Type]    -- `A`, `F[T]`, `T = Int64`
ParamDefault      ::= 'default' Type                               -- `sort T = ? default Int64`
SortVarBinder     ::= DescriptionBlock* [Visibility]
                      'sort' Var [SortBinderBody] [MetaBlock]
SortBracketBinder ::= DescriptionBlock* [Visibility]
                      'sort' '[' Identifier ']' [SortBinderBody] [MetaBlock]
SortBinderBody    ::= '{' (SortVarBinder | SortBracketBinder)+ '}'

EffectsSortItem ::= DescriptionBlock* [Visibility]
                    'effects' Name '=' Type [ParamDefault] [MetaBlock]

Enum ::= DescriptionBlock* [Visibility] 'enum' Name
         Body[EnumContent*] [MetaBlock]

Constructor ::= 'entity' Name ['(' FieldList ')']            -- variant/constructor
FieldList   ::= Field (',' Field)*
Field       ::= Name ':' Type
```

The enclosing-list form (`sort CpsMonad[F[T], A] { ... }`) and the
per-statement forms (`sort ?A`, `sort [A]`) declare the same non-rigid sort type
parameters (proposal 002, WI-451/WI-454).  A structured per-statement binder has
a brace-only, non-empty body containing binders only, recursively; it cannot
silently acquire operations, entities, or facts.

**A parameter may declare a default** (proposal 069): after `=` in the
enclosing list (`sort Box[T = Int64]`, `sort Pair[T1, T2 = T1]`, `sort
Traverse[F[T] = List, A]`), or as a `default` tail on the statement form
(`sort T = ? default Int64`, `effects E = ? default {}`). The tail is admitted
only where the declaration declares a parameter: `sort T = Int64 default X` is
refused, `sort T = Int64` being the type `Int64` itself. A default is checked
at its declaration: it may name only the parameters declared before it, so
naming itself or a later one is refused and a chain of defaults ends at a slot
something else decides; it is of the parameter's kind — a type for a type
parameter, a row for an effect-row parameter (or an earlier one of either), and
for a higher-kinded parameter a sort declaring as many parameters, written
bare. A written type that leaves the parameter out takes its default, in every
position (§8.1, *Expansion during unification*). A rule reads a default
through `anthill.reflect.SortParamDefault(param, default)`, an earlier parameter
it names written by reference.

**A higher-kinded parameter takes a constructor** (proposal 074 stage 8).

```anthill
sort Mon[M[T]]
  operation pure[A](a: A) -> M[A]
end
sort Box
  sort V = ?
  entity box(v: V)
end
sort BoxMon
  provides Mon[M = Box]
  operation pure[A](a: A) -> Box[A] = box(v: a)
end
sort PairMon
  provides Mon[M = Pair[Int64]]
  operation pure[X](a: X) -> Pair[Int64, X] = Pair.pair(fst: 0, snd: a)
end

operation viaBox() -> Box[Int64] = Mon.pure[M = Box](7)                   -- box(v: 7)
operation viaExpected() -> Box[Int64] =
  let b: Box[Int64] = Mon.pure(7)
  b                                                                         -- box(v: 7)
operation viaPair() -> Pair[Int64, Int64] = Mon.pure[M = Pair[Int64]](7)  -- pair(fst: 0, snd: 7)
```

`M` is bound to a constructor: a sort with the parameters it writes, over the
ones it leaves unwritten — `Box` over `V`, `Pair[Int64]` over `B`. Those
parameters, in declaration order, take the arguments of an application of `M`,
and there are as many of them as `M` declares: `M[A]` is `Box[A]` at `M = Box`
and `Pair[Int64, A]` at `M = Pair[Int64]`. The names do not decide it; `Box`'s
`V` takes `M`'s `T`. A binding that leaves another count open is refused where
it is written: `provides Mon[M = Pair]`, two open for `M`'s one;
`Mon[M = Option[Int64]]` and `Mon[M = Self]`, none (`Self` is the sort at its
own parameters, a type), the refusal naming the constructor to write,
`Mon[M = Box]`; and a call's bracket, `Mon.pure[M = Pair](7)` or
`Mon[M = Pair].pure(7)`. A call's bracket fixes the constructor, and so does the
type the call's result or an argument is at. Where that type fits two
constructors, the spec's provisions choose: `Result[Boom, Int64]` is
`Result[Boom]` over `T` and `Result[T = Int64]` over `E`, and `Result provides
Monad[M = Result[E = E]]` leaves `T` open, so `Monad.map(r, lambda (x: Int64) ->
x * 2)` at `r = ok(value: 41)` answers `ok(value: 82)`.

A constructor may itself be a higher-kinded parameter, over its own parameters.
Under `requires Mon[M = F]`, `M[A]` is `F[A]`, and a call at `F = Option`
answers through `Option`'s provider:

```anthill
sort UseM[F[T]]
  requires Mon[M = F]
  operation lift(x: Int64) -> F[Int64] = Mon.pure(x)
end
operation viaOption() -> Option[Int64] = UseM[F = Option].lift(7)      -- some(value: 7)

sort OptionT[F[T]]
  sort T = ?
  entity optT(run: F[Option[T]])
end
sort OptionTMon[F[T]]
  requires Mon[M = F]
  provides Mon[M = OptionT[F = F]]
  operation pure[A](a: A) -> OptionT[F = F, T = A] = optT(run: Mon.pure(some(a)))
end
operation overList() -> OptionT[F = List, T = Int64] = Mon.pure[M = OptionT[F = List]](7)
                                                              -- optT(run: [some(value: 7)])
```

A provider over a constructor writes its own parameter into its provision's
constructor (`OptionT[F = F]`, over `T`), and the spec at `F` it requires is the
provider its body's calls are answered by: `Mon.pure[M = OptionT[F = List]](7)`
is built of `List`'s `pure`.
A match reads a field that applies the higher-kinded parameter at the
constructor the scrutinee's type has: `case optT(run)` over an `OptionT[F = List,
T = Int64]` binds `run` as a `List[Option[Int64]]`, and over an `OptionT[F = G, T =
A]` as a `G[Option[A]]`.

**A parameter of a higher-kinded parameter is an effect row by use** (proposal 074
stage 8, G1). No syntax declares it. It is an effect row if an operation's
signature or an entity's field type writes an effect row at it (`M[E = {}, T =
A]`, or `M[E = R, T = A]` with `R` used in `@ R`). It is also an effect row if a
clause binds the higher-kinded parameter to a spec's slot that has an effect row
in the same position. Otherwise it is a type.

```anthill
sort Eff
  effects E = ?
  sort T = ?
  entity eff(run: () -> T @ E)
end
operation force[R, A](m: Eff[E = R, T = A]) -> A effects R =
  match m
    case eff(run) -> run()

sort GradedMonad[M[E, T]]
  operation pure[A](a: A) -> M[E = {}, T = A]
  operation bind[R1, R2, A, B](m: M[E = R1, T = A], f: (a: A) -> M[E = R2, T = B]) -> M[E = {R1, R2}, T = B]
  operation lift[R, A](body: () -> A @ R) -> M[E = R, T = A]
end
sort EffMonad
  provides GradedMonad[M = Eff]
  operation pure[A](a: A) -> Eff[E = {}, T = A] = eff(run: lambda () -> a)
  operation bind[R1, R2, A, B](m: Eff[E = R1, T = A], f: (a: A) -> Eff[E = R2, T = B]) -> Eff[E = {R1, R2}, T = B] =
    eff(run: lambda () -> force(f(force(m))))
  operation lift[R, A](body: () -> A @ R) -> Eff[E = R, T = A] = eff(run: body)
end

operation greet[M[E, T]](name: String) -> M[E = ConsoleOutput, T = Int64] requires GradedMonad[M = M] =
  GradedMonad.bind(GradedMonad.lift(lambda () -> println(console(), name)), lambda (u) -> GradedMonad.pure(1))

operation build() -> Eff[E = ConsoleOutput, T = Int64] =
  let b: Eff[E = ConsoleOutput, T = Int64] = greet("x")
  b                                                              -- prints nothing
operation go() -> Int64 effects ConsoleOutput = force(build())   -- prints x, answers 1
```

`GradedMonad`'s `E` is an effect row: `pure` writes `{}` there, `bind` writes
`{R1, R2}`, and `lift` writes `R`, which `@ R` uses as an effect row. `greet`'s
signature writes only the single label `ConsoleOutput` at `E`, and a single label
does not make `E` an effect row. But `greet`'s clause binds its `M` to
`GradedMonad`'s `M`, so `greet`'s `E` is an effect row, and `ConsoleOutput` is the
effect row that holds that one label. The body's grade, `{{}, ConsoleOutput}`, is
therefore the declared `ConsoleOutput`. Three other bindings read the effect row
the same way:

- a sort's own higher-kinded parameter bound by the sort's `requires` (`sort
  UseG[F[E, T]]` with `requires GradedMonad[M = F]`);
- a parameter typed at the spec, whose member is applied (`greetWith(m:
  GradedMonad, name: String) -> m.M[ConsoleOutput, Int64]` over `greet`'s body,
  called at `Dictionary.instance[GradedMonad[M = Eff]]()`, §8.2);
- an operation's higher-kinded parameter with no clause, where its own signature
  writes an effect row (`keep[M[E, T]](x: M[E = {ConsoleOutput}, T = Int64]) ->
  M[E = ConsoleOutput, T = Int64] = x` loads).

The grade is checked. `greet` declared `-> M[E = {}, T = Int64]` over the same
body is refused, since the body's effect row holds `ConsoleOutput`. `force(b)` in
an operation whose effect row lacks `ConsoleOutput` is refused too.

A provider's constructor must agree with the slot in kind, parameter by
parameter, in the order that lines them up. An open parameter that takes an
effect row is declared `effects E = ?`, and one that takes a type is a type
parameter. A mismatch is refused at the provision:

- `provides DelayMonad[M = Delay, …]` over a `Delay` whose `E` is `sort E = ?` is
  refused, because `DelayMonad` writes effect rows at `M`'s `E`;
- `provides Mon[M = RowBox]` over a `RowBox` whose one open parameter is `effects
  E = ?` is refused, because `Mon`'s `T` is a type.

`effects E = ?` is the effect-row-specific spelling of such a sort parameter;
`effects E = Row` binds it to a row.  It lowers to the corresponding sort
declaration plus the effects-runtime requirement described in §5.5 (proposal
045 / WI-320).

`enum` is the explicit closed-ADT-facing spelling implemented by the grammar.
Its contents are the constructor/specification subset admitted by
`EnumContent`; like a sort with constructors it records one sort identity and
the listed entity variants.  The spelling has no separately numbered proposal,
so its implementation provenance is the grammar and loader rather than a
proposal document.

`SortContent` mirrors `NamespaceContent`: imports are ordinary statements that can appear anywhere in the body, interleaved with sorts, entities, rules, operations, sugar forms, descriptions, or even nested namespaces.

**Unspecified sort** (`sort Name = ?`) — declares that a type exists without specifying its representation. Unspecified sorts appear inside sort bodies, where they serve as **type parameters** — their carrier is provided later by an implementation or by inline instantiation.

```
sort T = ?                           -- unspecified: type parameter (inside a sort body)
sort T = ?Name                       -- unspecified: named logical variable (shared within scope)
```

**Logical variables as types** — The `?` and `?name` syntax (logical variables) is valid in any type position, not just in `sort ... = ?` definitions. Named type variables share identity within their enclosing scope (operation, rule, entity), just like term variables:

```
operation identity(x: ?T) -> ?T           -- ?T is the same variable in param and return type
entity Pair(fst: ?A, snd: ?B)             -- two distinct type variables
operation transform(x: ?T {< input type >} ?) -> ?T  -- with inline description (trailing ? closes)
```

**Type alias** (`sort Name = Type`) — creates a name that is equivalent to an existing type. Useful for domain-specific naming:

```
sort Money = Int64                     -- Money is an alias for Int64
sort Velocity = Float                -- Velocity is an alias for Float
```

An alias stands for its type in a type position, and for the spec it names in a spec clause: `provides StoreAlias[…]` over `sort StoreAlias = Store` provides `Store` — and in a name, wherever the name is used (§5.1, which lists the clauses, the names, and what is refused). Being read through, an alias is no more visible than what it names: a public alias of an `internal` sort is refused (§8.6).

An alias whose definition names the alias itself is refused where it is declared, and the message names the chain: `sort S = S`; `sort A = B` with `sort B = A`; `sort Loop = List[T = Loop]`. A recursive type is written as a sort with a constructor: `sort Loop  entity loop(items: List[T = Self])  end`.

Unspecified properties are expressed as accessor operations within the enclosing sort body:

```
sort linear_algebra {
  sort Vector = ?                    -- unspecified: type parameter
  operation dim(v: Vector) -> Int64     -- accessor
}
```

**Sort with body** — a sort can have a body containing entities (constructors), sub-sorts (parameters, either unspecified or aliased), `requires` declarations (sort-level constraints), operations, rules, and other items. When a sort body contains entity declarations, they are constructors of that sort, making it a closed ADT:

```
sort Color {                         -- closed set of constructors
  entity red                         --   nullary constructor
  entity green
  entity blue
}

sort List {
  entity nil
  entity cons(head: T, tail: List)
}
```

A sort with entity constructors is **closed** — exactly the listed constructors exist. Pattern matching in rules works via unification on constructor terms:

```
rule length(nil) <=> 0
rule length(cons(?x, ?xs)) <=> add(1, length(?xs))
```

These illustrate the `<=>` equational-rule *mechanism*. In the current prelude such per-constructor equations for an operation with a body (`length`, `append`, `contains`) are **not** hand-written: WI-580 makes the operation body the single source of truth and derives its equational and relational views from it on demand (the SLD one-step body-unfold; see docs/design/abstract-interpreter-and-rules.md §3.3). Hand-written `<=>` rules survive for genuine standalone equations and carrier `eq` overrides.

**`Self` — the sort a declaration is written in, at its own parameters** (proposal 070 §1.2; WI-20261001-80ZV8). Inside a sort's definition `Self` is that sort applied to its own parameters: in `sort Cell` with `sort V = ?` it is `Cell[V = V]`, and in a sort without parameters it is the sort. It is replaced by that written form where a type is lowered, so every `Self` of one signature is one instance — the one the call fixes — and nothing after name resolution can tell the two spellings apart:

```
sort Cell {
  sort V = ?
  operation new(v: V) -> Self                  -- the cell holds what was passed
  operation get(c: Self) -> V                  -- returns what this cell holds
  provides Modifiable[T = Self]
}

sort List {
  sort T = ?
  entity cons(head: T, tail: Self)             -- a List at this list's element, not a `cons`
  operation append(xs: Self, ys: Self) -> Self
}
```

`Self` is read where it is WRITTEN. In a `sort` or `enum` body, and in a secondary entry at the sort's address (§5.1 — the entry is scoped by the sort's type parameters), it is that sort; in a provision block it is the providing sort; in a spec it is the spec, and does not become each carrier (a spec's carrier parameter is what stands for the carrier); in a witness it is the witness, not the sort it provides for; in an entity's fields it is the sort that declares the entity. It may be written in an operation's parameter and return types, an annotation inside a body (`let x: Self = …`, a lambda parameter's), a call's bracket (`id[A = Self](b)`), an entity field, a `provides` or `requires` binding, and a rule-variable bound in either spelling (`?x: Self`, `c: Self`) — where it also counts as the head's own carrier, so a clause typed `Self` joins a predicate a `requires` exposes exactly as one typed with the sort's name does (§5.3). Everywhere else it is a **load error**: outside a sort — a namespace-level declaration, or a plain namespace nested in a sort body, whose operations are not the sort's; with bindings (`Self[V = Int64]` — another instance is written with the sort's name); and as a term, where it used to be interned as an unknown constant and load clean. Those three name their own case. A qualified call's head (`Self.op(x)`) is refused by its unknown-name refusal, and a requirement guard's binding as `Self` written as a term is. The name is **reserved**: no sort, type parameter, entity, entity field, operation, const, operation type parameter or operation parameter may be called `Self`, which is what lets the lowering read it before resolving any name — and keeps `x.Self` (below) from ever being a field.

**Inside its own definition a sort's bare name is the sort at `?`, as everywhere** (proposal 070 §1.3; WI-20261001-80ZV8). A reference to the enclosing parametric sort that leaves a slot out — bare (`o: Cell`) or partial (`s: Stream[T = Int64]`), at any depth (`tail: Option[T = List]`) and in every position `Self` is read in — is that sort with a fresh `?` in each slot it leaves out: any cell, not this one. It is `Self` that is this instance. An alias of the sort is the sort it stands for (`sort MyCell = Cell` written inside `Cell` is any cell; `sort IntPair = Pair[L = Int64]` leaves `R` to a `?`), and a named requirement slot (§4.7) is a slot like the others. The enclosing sort is the one `Self` names there: a secondary entry is the sort's definition; a sort nested in another names the outer one as it names any sort. Two written forms are not references and take no `?`: a companion receiver's own bracket (`Cell[V = Int64].get(c)`), which is a call's bracket — what it leaves out the call's arguments or expected type fix (§5.4) — and an effect label's own name, which is compared by identity and not expanded (§8.1). A type written *inside* either is an ordinary reference.

**A sort's parameter needs a carrier where the operation takes the sort.** `operation get(c: Cell) -> V` takes any cell and returns the operation's own `V` — a type parameter the call fixes by a bracket, its arguments or the expected type (§5.4) — where every reader takes that `V` for the cell's. It is refused at the definition: a signature that *uses* a parameter `V` of its sort, and has a parameter that is — or holds — the sort at an *open* `V` (left out, or written `?`; an alias is read as the type it stands for, so `p: MyCell` under `sort MyCell = Cell` is such a parameter, and so is one typed by an alias of a list of cells), must have a **carrier**: a parameter that is the sort at `V` itself, which is what `Self` is. A slot left out is left out whether or not a declared default then fills it: under `sort Cell[V = Int64]`, `get(c: Cell) -> V` takes an `Int64` cell, and is refused the same way. The author says which was meant. `get(c: Self) -> V` makes `c` the carrier. `get(c: Cell) -> c.V` takes any cell and returns *that* cell's `V`, by projection. The rule leaves alone, each by a condition failing: an operation that takes no value of its sort (`new(x: V) -> Self`, `empty() -> Self`, a spec's `eq(a: T, b: T)` or `zero() -> T` — `V` is then only the type parameter it always was); one that has its carrier (`both(s: Self, o: Cell) -> V`); one that names the other instance's parameter itself (`[X](c: Cell[V = X])`); and one that does not use `V` (`same(a: Cell, b: Cell) -> Bool` is any two cells, which is what it says).

The carrier rule exists because the bare reading alone would let a forgotten `Self` *widen* a declaration without breaking it, and an operation with no body has nothing to notice: `get(c: Cell) -> V` loaded, and `asString(c: Cell[V = Int64]) -> String = Cell.get(c)` read an `Int64` cell as a `String`. It is also where the habit of C++, Rust and Swift (inside a type, its bare name is the current instance) meets this reading. What it does not see is a declaration that never mentions the parameter — `Set.eq(a: Set, b: Set)` compares any two sets, and `entity cons(head: T, tail: List)` holds a tail of any element type; a body, a pattern or a field read meets the difference where the element is used (§8.1).

**A `?` at the sort's own slot — written, or left out — is a variable like any other** (proposal 070 §1.3). `o: Cell[V = ?]` inside `sort Cell` is any cell: the caller picks its `V`, and the body may not take it for the receiver's. `-> Cell[V = ?]` is a cell whose `V` the operation picks — its body returns whichever cell it likes — opened at each call (§8.1). An entity field `next: Cell[V = ?]` holds any cell, and what takes it out — a pattern's binder (`case node(n)`) or a field read (`c.next`) — is a cell at an unknown `V` of its own, opened there as a call's result is (§8.1); a named variable two fields share (`two(a: Cell[V = ?x], b: Cell[V = ?x])`) is one unknown for both binders of a pattern, and for both reads off one holder. A field read off a stable value path names that unknown by the path, as a pattern's binder over the path does — `c.next` is a `Cell[V = c.next.V]`, the neutral a written `c.next.V` is, so two reads of one path agree and reads of two paths do not — while a read off what no path names (`mk().next`) opens a fresh one at each read (§8.1, "How the slot is named"). A field that leaves another sort's slot out (`item: Cell`, outside `Cell`) is read the same way. `provides Sp[T = Cell[V = ?]]` provides `Sp` at every cell, a named variable written twice in one provision being one variable (`Rel[A = Cell[V = ?x], B = Cell[V = ?x]]`); and a provision that leaves a parameter of the spec out writes `?` there (`provides Sp[T = Int64]` is `provides Sp[T = Int64, K = ?]`) — except where an operation of the spec takes a value of that parameter: a provision binds each such type-var to a type, and neither spelling is admitted (§5.1). A parameter typed by the spec's parameter itself (`mix(a: A, b: B)` at `B = Cell[V = ?]`) reads ONE instance of the binding per call — every parameter typed `B` the same one, and the argument says which — so what is no cell is refused there; the same holds for whatever else a binding leaves open at a call: a parameter of the carrier the receiver's type does not write is a fresh variable of that call. Each projection of such a binding (`o: s.T`) is an instance of its own (§8.7), read by its position as a written type is: in a parameter the caller's to fix, so the body may not take it for one cell and a member may not tie it to the parameter beside it; in a return the operation's to pick. This instance is `Self`, or the slot written with the sort's own parameter (`V = V`).

The same word projects a VALUE's whole parameterized type: for a value `s`, `s.Self` is `Stream[T = Int64, E = {}]` for a stream of that type, usable wherever `s` is in scope, inside a sort or outside one — `operation echo(l: List) -> l.Self`. It was `s.Sort` (WI-376) and has no second spelling: `Sort` is now an ordinary member name, and `s.Sort` on a type that declares none is the ordinary missing-member refusal.

**A closed sort's DERIVED MEMBERS.** The constructor list is not only a pattern
vocabulary — two relations are derived from it, and they are the universal and
existential readings of the same list:

- `<Sort>.induction(?P)` — the induction principle: one case per constructor,
  with an inductive hypothesis at each self-typed field (proposal 025). Derived
  for every sort with constructors. The principle owns its name: an operation or
  a rule written under `<Sort>.induction`, in the sort or added to it by a later
  load, is refused at load, since its clause would answer a goal at that name in
  the declaration's place. So is an entity of that name with fields, since a goal
  at the name is then read as the entity's and reaches the principle no more. An
  entity without fields, a const or a nested sort of that name loads.
- the sort's **domain** — "`?x` is an inhabitant of `T`", one clause per
  constructor, the constructor in its head and each field's own domain filled in
  its body (WI-20261115-YR3N7). This is what makes a typed relational head a
  GENERATOR, and what CHECKS a bound value; see *A closed sort defines its domain*
  under the rule section, where the rule that reads it is written up.
- `<Sort>.domain` — that same domain as a first-class `Relation` value: a clause
  of its own, typed at the sort, that hands the sort's dictionary to the domain.
  Derived for a sort with constructors, unless the sort writes its own `domain`,
  in which case the written relation is the value face.

Both take the constructors in DECLARATION order, from one walk, so their case
orders cannot disagree.

**A `Bool`-valued expression in goal position is a CONDITION** (WI-20260822-J38JE item 1): it evaluates, and the goal succeeds iff the value is `true`. The reading is **type-directed** — it follows from the term denoting a truth value, not from a list of admitted shapes — so every spelling of a boolean expression means the same thing wherever a goal is expected.

| in goal position | reads as |
|---|---|
| a name carrying clauses — rule, fact, entity | ordinary **resolution** |
| `not` / `or` / `and` | the resolver **primitives** (§6.6) — see below |
| a **`Bool`-valued expression**: `true` / `false`, a `Bool` operation at its declared arity, a `Bool` dot projection, a variable bound to one | an evaluated **condition**, `eq(expr, true)` |
| an **operation at arity + 1** | its **functional-relation** view (below) |
| a resolver **builtin** or scoping marker (`unify`, `find_dictionary`, `forall_impl`, …) | that builtin's own goal semantics |
| a **non-`Bool`** term that is not a relation — a non-`Bool` operation, a non-boolean constant | a **load error**: it denotes no truth, so it can never match |

None of the builtins in the resolver-builtin row is reachable bare. Each is written in its surface form — `forall_impl` as the discharge `(forall(?x), A -: C)`, `forall_in` and `some_in` as the bounded quantifiers `(forall ?x in xs: B)` and `(some ?x in xs: B)`, `unify` as the `<=>` operator or a goal-position `let` — or, when the name itself is written, under an explicit import of it from `anthill.kernel` (§8.6). `find_dictionary` is none of these: it is the read a requirement guard makes, and a program naming it is refused. A bare `forall_impl(…)` is the writer's own name: a predicate of that name in scope, or a goal that names nothing.

`not`, `or` and `and` are not an exception to the condition reading, and §6.6 is not in tension with it. All three names at a goal position resolve to the **resolver primitives** before anything is typed, so they never become `Bool` expressions there at all — the redirection is a rule about *names*, applied first. (`and` was the exception until WI-20260822-J38JE, for want of a `kernel.and` to be redirected TO; §6.6 named the comma and `a & b` was refused. `push_and` supplied the primitive and the three are symmetric now.) A genuine `Bool`-valued `and` of two `Bool` **values** is still a condition like any other — the conjunction reading **subsumes** it rather than competing with it (§6.6).

"A goal the resolver expects" means one it **proves**: the body's atoms, a `not` negand, an `or` / `push_choice` branch, a bounded quantifier's body, a discharge's **consequent**. A discharge's **antecedents** are not among them — a hypothesis *declares* the predicate the consequent proves against, so the slot binds rather than proves, and nothing above reads it.

**A rule body evaluates both a goal and a value slot; what it declines is an operation no runtime here can RUN.** The reading above is the design, and the limit is narrower than "the evaluator has not arrived" — two evaluators run, and both ask the same question: *is there an implementation this process can call, and is calling it effect-free?* Measured (**WI-20260825-P9Y67**, **WI-20260826-VPEWK**), and each pair is a separating row:

* **at a goal** — `:- String.contains("abc", "b")` answers **1**, `:- String.contains("abc", "z")` answers **0**. A `Bool`-returning host operation takes the relational view of §5.3, which `op_reducible_in_rule_body` admits an interpreter-mapped op into alongside a bodied one (**WI-20260822-J38JE**). `Bool.and` is *not* the witness for this row, though it answers 1/0 too: at goal position it is **position-directed** to `anthill.kernel.and` (§6.6) and resolved as a conjunction of two goals, so no host function runs and the row answers the same with the host route removed.
* **in a value slot** — every operand is evaluated by the one strategy of §8.3 (*An operation application in a rule body is a computation*; **WI-20260926-K4JGC**, which replaced **WI-482/WI-483**'s top-of-operand `reduce_operand`), at any depth and in a goal's arguments too, and it runs: with `operation bodied() -> Bool = true`, `:- bodied() = true` answers **1** and its `false` twin answers **0**. A bodied operation whose BODY calls a host op reduces too (`:- viaHost() = true` answers 1).
* **the gate** — a host-implemented operation reduces in a value slot when its implementation is one *this* runtime registers and its declared `effects` row is **empty**: `:- Bool.and(true, true) = true` answers **1** and `:- Bool.and(true, false) = true` answers **0** (**WI-20260826-VPEWK**; **WI-20260822-ZJZS7** first recorded the row, when it answered 0). The reduction and the *delay* are asked the same question, so an operation the gate admits but whose arguments are not ground **suspends** rather than being compared as data — `:- Bool.and(?b, true) = true` carries a residual, exactly as its bodied twin does. (A host function that *sees variables* waits only where it reads one — §5.3, after the four states of a call.)
* **what the gate still declines**, and the reasons are different. A **body-less spec op** is no longer among them: it dispatches by its ground carrier (**WI-20260926-K4JGC**), and one no provider supplies is UNREDUCED — `:- Set.insert(Set.empty(), 1) = Set.insert(Set.empty(), 1)` is undecided, not **1** *as data* as it was while the gate declined it as symbolic algebra (068 §2.3; `Set`'s route is WI-20260926-QCJ0B). An **effectful** operation is declined because a host function performs a state effect where the bridge cannot see it — its declared row is the only guard, and a bodied op's effect is caught by the bridge instead. A row whose every member is `Error` (bare, applied, or guarded, `Error[DivisionByZero] :- eq(b, 0)`) does not decline a host function: the error is what the function returns, and the bridge reports it as it reports a raise in a body — the call has no value, the answer set is marked incomplete, and `not(…)` over the call is undecided. A zero divisor of the arithmetic builtins propagates the same way (§5.4, a call that raises). A third case CLOSED with **WI-880** and is recorded because it was a soundness gap rather than an incompleteness: an operation whose host function was registered by **hardcoded name** rather than by an `operation_map` clause was declined for neither reason above but because the gate could not **see** it (**WI-884**'s split). `:- String.concat("a", "b") = "ab"` answered 0, and — unlike the two cases above — it was *decided false* rather than suspended, so `not(…)` over it answered **1**: a positive definite answer out of a call that never ran. WI-880 migrated the whole remaining hardcoded surface — `String`'s eight, `Int64`'s arithmetic, conversions and division, `Float`'s division and IEEE predicates, `BigInt`'s conversions, and the **26 `anthill.reflect` accessors** — so the gate sees one registry and both rows flipped (`wi_vpewk_host_op_operand_test::a_migrated_registration_is_visible_to_the_gate`). It was not yet the WHOLE surface: 46 more stayed hardcoded — `PartialEq.eq`/`neq`, `struct_eq`, `Map`, the relational algebra, the runtime-effect operations and the dispatch-value readers — until **WI-20260922-BRT4Y** moved them too, so every operation the interpreter registers is now one this gate can see (the effect-row clause above still declines the effectful ones). The reflection family was the one whose consequence was not "a host op is awkward at one position": since the whole accessor surface sat in the invisible half, **no rule could decompose a term at all**, and `not(term_as_int(7) = some(7))` answered **1 DEFINITE** — a positive conclusion drawn from a term the rule never read (`wi880_reflect_mapping_test`). Twenty of those twenty-six are declared at NAMESPACE level and so have no `<carrier>.<operation>` key; a binding block whose target is the **namespace** registers them, which is a different question from §8.7's "a namespace-level operation is not BACKING" — that rule is about discharging a `provides`, and a mapping says what *realizes* a declared operation.

**A NESTED host call reduces too, and that took a second fix.** `reduce_op_value` used to σ-walk each argument to a `Value` without REDUCING one that was itself an op-call, so a nested call residualized — WI-20260826-VPEWK's documented remainder, sound but incomplete. Making the accessors host-mapped turned that incompleteness into a **wrong answer**: an un-reduced call IS a term, so a parameter declared `Term` passed the bridge's ground check and the host function ran ON THE CALL — measured, `:- term_as_int(as_term(7)) = none()` answered **1 DEFINITE** where the true value is `some(7)`. (The `= some(7)` row is 0 on both sides of that back-out and cannot see it; the un-fired path and the wrong-value path agree there by accident.) A host callee's arguments are reduced before the bridge now, so the nested call answers correctly and VPEWK's remainder closes with it. Two guards are measured across that change and unmoved by it: symbolic algebra — undecided since WI-20260926-K4JGC, and answering 1 as data then (`:- Set.insert(Set.empty(), 1) = Set.insert(Set.empty(), 1)` — those callees are in no interpreter registry, so the recursion bails on them) — and a bodied op split against a host call is unchanged. **What still declines** is the BINDING case: `eq` never binds, so `term_as_int(7) = ?v` suspends — a question about the connective, owned by `WI-20260822-F0HHB`.
* a `const` named as a goal is the search its value is when the const is a `Bool` (§5.3), and in a value slot it is its value (§5.9): with `const nn: Int64 = 5` and `const flag: Bool = true`, `:- flag`, `:- Int64.gt(nn, 3)` and `:- flag = true` answer 1, as their literal spellings do and as the same references inside an operation body do.

`a & b` in a goal is **not** refused — that refusal was lifted with the conjunction primitive (§6.6), and `:- true & true` / `:- true & false` answer 1 / 0.

A **`Bool`-returning operation may be used directly as a rule-body goal** (WI-583): `:- valid(?x)` (with `valid: T -> Bool`) resolves as its relational view `eq(valid(?x), true)` — the operation reduces, `true` ⇒ the goal succeeds, `false` ⇒ it fails, an under-determined argument ⇒ it suspends as a residual (never NAF-decided). This is *position-directed*, like the boolean operators (§6.6): the gating applies only in **goal** position and at the operation's declared arity; the functional-relation form `f(args, result)` (one extra argument, the result column — e.g. `status(?fs, ?p, FileStatus(…))`) is the separate **arity+1** view described below, and a `Bool` operation in **value** position is just a value. A **non-`Bool`** operation in goal position has no such reading, so it is a **load error**, not a silently-failed relation lookup.

**And at every goal position, not only a rule body's own atoms** (WI-20260902-VZC2C): a `|` / `&` **branch**, a **top-level query** goal, and a **constraint guard** body take the same reading, as §6.6 already says of the connectives ("at every GOAL position: the body's atoms, and the goal slots of the connectives above them"). This is worth stating because it was false for a **nullary** operation and silently so — `:- flag` answered 1 while `:- p(999) | flag`, the query `flag`, and `no ?n: Box(n: ?n) -: flag` each answered nothing, with `:- p(999) | not(flag)` then *succeeding*. The cause is that the two nullary spellings are **one term** (§8.3 / the storage canon: `flag` and `flag()` are indistinguishable once stored), so a goal that reaches the resolver *through* a term — a connective branch is bound by the head match of `or(?a, ?b) :- push_choice(?a, ?b)`, a query and a guard are built as terms outright — arrives as the bare name, which has no call to reduce. The application is restored where the relational view is taken, since that is the only point that knows the position; a bare nullary name in a **value** slot keeps §5.4's two readings (the eta lift and the zero-arg call), and neither is affected.

**The functional-relation view: `f(a₁…aₙ, ?r)` (WI-938).** A goal at **arity + 1** on a *rule-less bodied* operation of arity n is that operation's relational view, with the result as the last positional column. It resolves to **`unify(f(a₁…aₙ), ?r)`** — the call is reduced through the body (the SLD→eval bridge) and the result is **bound**. So the relation *generates*: `vec_add(a, b, ?c)` answers one definite solution with `?c = Vec3(11.0, 22.0, 33.0)`.

`unify`, **not `eq`** — this paragraph previously said `≡ eq(f(args), result)`, which described a form that could never answer. `eq` is a semantic equality *test* that never binds (§8.3), so an unbound `?r` can only delay; measured, such a goal residualized with `?r` free. The binding view is the useful one and is what the deleted `anthill.geometry.vec_add/3` clauses were a hand-written stand-in for.

Eligibility mirrors the `Bool` view above and each clause is load-bearing: not a builtin; **has a runnable body** (the view is derived from it — a body-less spec op dispatches instead, WI-573); **effect-free** (an effectful body is not a relation); and **rule-less** — a hand-written clause of the same functor WINS while both exist (design §3.3 precedence), the same rule that governs the `Bool` view and the WI-669 prover seam. Named arguments are not this shape: the result column is positional and last.

`Error.reify` has neither a body nor a host function, and the view admits it: what the bridge runs for it is the thunk it is given, so its row `{Rho}` is read as a bodied operation's is.

The result column may be named `result:`, at any arity: `clamp(12, result: ?r)` is `?r <=> clamp(12)`, the parameters left out taking their defaults (§5.4). A goal on an operation that declares a default, written with fewer arguments than its parameters and no result column, is a call of it: for a `Bool` operation the condition above, and for any other a load error naming `result:` — `clamp(12, ?r)` would read `?r` as `low`.

**For the `Bool` view, "effect-free" is about the row's MEMBERS, not its length** (WI-20260830-DQD5W). An operation declared over an effect-row PARAMETER — `Iterable.isEmpty(c: C) -> Bool effects E`, on a sort declaring `effects E = ?` — has a non-empty row that names no effect: `E` is instantiated by the CARRIER, and `List` writes `E = {}`. Such an operation IS granted the `Bool` relational view. So is a bodied operation whose row's concrete members are all `Error`, bare or applied: the bridge runs the body, and a raise in it leaves the call unreduced, which is what the call answers in a value slot. A row with any other concrete member (`Modify[c]`, `Clock`) is refused. Measured before this: `rule empty(?b) :- Box(items: ?ls), isEmpty(?ls)` answered **NO SOLUTIONS** beside a `contains(?ls, "a")` that answered 1, and a goal with no clauses is FALSE rather than an error — so `forall ?ls: Verdict(labels: ?ls) -: nonEmpty(?ls)` loaded clean and then fired on **every** verdict, indistinguishable from a working constraint. The parametric row is admitted only for a **bodied** operation, and that is what keeps it safe rather than lenient: the SLD→eval bridge runs a body under an empty effect registry, so a carrier that instantiates the row to a real effect raises it, the bridge catches it, and the goal residualizes as before. A HOST-implemented operation performs a state effect where the bridge cannot catch it — its declared row is the only guard — so a parametric row does not admit one; an `Error` member does, since a host function's error is returned to the bridge, which reports it.

**A raise that escapes the bridge is a FAULT, not "no solutions"** (WI-20260911-0V0F7). The bridge turned every evaluator error into a residualize-and-say-nothing, so a goal whose callee *ran and raised* came back indistinguishable from one the structural fold merely declined — and the empty answer set read as a relation with nothing in it. Measured on an operation whose row is EMPTY so nothing else warns: `rule answer(?r) :- guardExhaustible(0, ?r)` over a guard-exhaustible `match` answered **no solutions** with no diagnostic, beside `guardExhaustible(5, ?r)` answering `?r = 5`. The goal still **residualizes** — WI-483 substitution transparency says a callee's own failure must not break the enclosing rule — but the search now records the raise on `ResolveStats::errors` and marks itself **incomplete**, so an empty result is *undecided*, not a refutation. The repair the diagnostic names is `Error.reify` (§ the `Error` layer): declaring the label instead does not catch the raise: the goal stays undecided. What is *not* a fault is a raise that is not a domain failure of the callee — a floundered relation drain (`relation_floundered`) and a scoped load reporting its diagnostics (`load_failed`) both ride the same channel and both mean "no answer yet" — so the partition is by the payload's constructor, not by the raise channel. Nor is a drain whose search was cut by one of its limits (§8.3): an `execute` stream or a relation hands out the rows found before the cut and raises `search_truncated(limit)` where it would have ended, `limit` naming the limit, and a rule-body call that raises it waits, its search incomplete, with nothing to report. `relation_floundered`, `load_failed`, `evaluation_failure` and `search_truncated` are the runtime's accounts of what it could not do: a program matches one in an operation's pattern and raises a caught one again, and does not construct one, so a construction of one in a program — in an operation body, a const, a fact or a rule — is refused at load. A payload of one of them is therefore the runtime's wherever it is raised, also where a boundary caught it and the program raised it again, in the same operation or in a later goal of the rule. An effect that a call the bridge runs for a rule body asks of its handler is declined the same way and reported — a call that performs one is refused at load where a clause writes it (§5.3, "A rule body performs no effect"), so what reaches the bridge is a goal no clause wrote, or an effect no row declares: the run stops there, the goal is undecided, and the fault names the effect ("it performs `anthill.prelude.Time.Clock`, and a rule body performs no effect"), so a relation drained from an operation body fails with that reason, and a rule that calls that operation is told the effect, not to reach for `Error.reify`, also where the operation catches the failure and raises it again. Like a raise, the fault marks the whole search incomplete from the moment the goal is first tried, a branch a later goal refutes included: a negation over the goal is conditional, a quantified constraint over it cannot be decided and the program does not load, and the verdict follows the order of the goals. Where the operation's own row declares no such effect, the fault says that instead: the run asked a handler for an effect the row does not hold.

**The arity+1 view reads the row the same way** (WI-20260830-NX4FD). `size(?ls, ?n)` — `FiniteCollection.size(c: C) -> Int64 effects E`, reached through `List`'s provision — binds `?n` to the list's length, exactly as the carrier's own `length(?ls, ?n)` does. It answered **nothing** before, and the effect clause alone did not fix it. The other half is a rule about **requirement dictionaries**, not about this view: when a call's argument types pin some of a `requires` clause's type-parameters and not others (`FiniteCollection requires Iterable[C, Element, E]`, of which `size(c: C)` pins only `C`), the slot is completed from the spec's providers where they leave exactly one possibility, and otherwise **kept as a recorded absence** — a slot that is loud at any read and costs nothing at none. Aborting the whole call instead is what made the goal silent. The absence belongs to this route (it holds argument values, which carry no type arguments), not to the program: the compile-time dictionary builder resolves the same slot from the call's types, and a slot it can't fill is refused at load (WI-20260925-4ZZKZ).

**Two further conditions on the `Bool` view, both fixed by the same ticket and each measured with `List.contains` rather than a spec op.** (1) The routing applies **at the declared arity** — the sentence above always said so, but the resolver did not check: a 3-ary goal on a 2-param operation was wrapped in `eq(…, true)`, the extra column was dropped by arg-place lookup, and the goal answered one **definite** solution with the result variable free. Gated, such a goal reaches the arity+1 view instead, which binds it. (2) The operand is rebuilt on the **occurrence** carrier before the rewrite, because the reduction folds only an occurrence and hands a hash-consed term straight back. That is what a **constraint guard** carries: `constraint c: no ?ls: Box(items: ?ls) -: contains(?ls, "z")` loaded clean over `fact Box(items: ["z"])`, so a `no` never fired and its `forall` transform (`no … not(body)`) fired on every row — the same inertness for a carrier's own operation as for a spec op.

**A call that does not run WAITS instead of answering nothing** (WI-20260926-CYNPE). Only a call that ran is routed to `unify` — `unify` never binds a call that did not run, since a binding never holds one (§8.3, *An operation application in a rule body is a computation*). A call that did not run is the goal's answer in its own state: a BLOCKED call delays the goal, which is asked again once its argument is bound — `rule late(x: Colour) :- Colour.score(x, 3)` answers `blue`, though the typed head's generator runs after the call — an UNREDUCED one (no provider supplies it, or two tie) is undecided, and one with no value fails. Until then such a call fell through to candidate selection, where no clause is written for `f/n+1`: an unbound argument, a missing supplier and a supplier tie all answered nothing, silently (WI-20260924-35E14). One exception: a call that did not run is still matched against the *hypotheses* in scope — a `forall` discharge's antecedents, Γ — when one matches the goal as written, since for a call stuck on an eigenvariable the hypothesis is all there is to know.

**Requires declaration** — a standalone `requires` in a sort or namespace body declares a sort-level constraint: the enclosing scope depends on another algebraic spec. This is distinct from an operation-level `requires` clause, which is scoped to the one operation — a *precondition* when it names a boolean condition, and an *op-scoped requirement* when it names a spec (see below).

```
RequiresDecl ::= 'requires' [Identifier ':'] Type
               | 'requires' Name '(' Args ')'          -- a goal, in a sort body
               | 'requires' 'not' Atom
```

An optional binder names the requirement slot (`requires O: Ord[T]`, proposal
058 / WI-840).  A named slot is a type parameter of the enclosing sort and is
therefore addressable in type/selection position; an anonymous slot remains a
constraint that is solved rather than incorporated into the sort's identity.

A requirement is the sort it names at the bindings written for it, under the name
it is given, and that is how it is told from another.  `requires OK: WeakOrd[T = K]`
and `requires OV: WeakOrd[T = V]` are two requirements, each with a dictionary of its
own, also at an instance that puts one type in `K` and in `V`: a call at a value of
`K` reads the first, and a call at a value of `V` the second.

Two `requires` that name one sort at the same bindings are two requirements where
each has a name of its own (WI-20261013-50ZMN).  `requires Plus: Mon[T]` beside
`requires Times: Mon[T]` is two dictionaries: `Semi.mulAdd[T = Int64, Plus = Sum,
Times = Product](2, 3, 4)` gives each a provider, and `Semi[T = Int64, Plus = Sum,
Times = Product]` is a type that carries both.  A call's goal does not tell the two
apart — both are `Mon[T]` — so a body says which it reads by the name:
`Plus.combine(a, b)`, a call through the requirement's name, which is
`Mon.combine[Mon = Plus](a, b)` written shorter (§5.4).  A call of `Mon`'s operation
that names neither is a load error naming both; it is not read from the first
written.  The same holds between a sort's named requirement and one an operation of
the sort states under another name, between two goals of one operation's `requires`,
where one of the two leaves unbound a parameter the other binds, and where one writes
through a type alias a binding the other writes out.

A `requires` line with no name of its own states the requirement the line beside it
names, and adds nothing: `requires Mon[T]` beside `requires Times: Mon[T]` is one
requirement, `Times`, and so is an operation's `requires Mon[T = HT]` under its
sort's `requires m: Mon[T = HT]`.  A line that leaves unbound a parameter the named
one binds states it as well: a call the one answers, the other answers too.  Beside
two named requirements it could state either, and it is a load error where it is
written, naming both.

A binding that is an arrow or a tuple is compared by its parts, where it is the whole
binding and where it stands inside an applied sort.  Two arrows are one binding when
they take as many parameters, their parameter lists relate as two parameter lists do
(§4.4 "Arrow types"), their results are the same, and their effect rows are the same
row.  Two tuples are one binding when they have the same labels in the same order and
the same component types.  So `requires Apply[F = (Int64) -> Int64]` and `requires
Apply[F = (String) -> Int64]` are two requirements: a call at a value of the second
type does not read the first, and neither does a call at `(Int64, Int64) -> Int64`.  A
tuple with a component more is another binding than the narrower one, though it
conforms to it as a type.

A provision answers at such a binding by the same comparison, its result read through
the subtype relation: a call's result may be the provision's or a subtype of it, and
each parameter must be the provision's.  A provider at `(Animal) -> Int64`, whose member
hands the callback an `Animal`, does not answer a callback at `(Dog) -> Int64`, nor one at
`(Nothing) -> Int64`.  A provider at
`(Int64, Int64) -> Int64` answers a call at `(p: Int64, q: Int64) -> Int64` and
supplies a `requires` written at it, the two being one arrow, as a provider at the
arrow with the names answers at the one without.  A provider at
`(x: Int64, y: Int64) -> Int64` does not: two lists of unrelated names are two
arrows.  Two providers whose arrows differ only in the names one of them writes are
two providers at one binding, and a call that selects neither is refused as a tie is
(§8.7 "Instance coherence").

A row is one row with another when the two hold the same labels, in any order, and the
same tail; an arrow written without a row has the empty one.  A provider at
`(Int64) -> Int64` does not answer a call at `(Int64) -> Int64 @ {ConsoleOutput}`, nor
the other way round, though a pure function can be passed where the effectful arrow is
expected; and `requires Apply[F = (Int64) -> Int64]` is not read by a call at the
effectful arrow.  A provider that answers at any row writes a row parameter of its own,
`provides Apply[F = (Int64) -> Int64 @ {R}]`: the call binds `R` to its row, or to what
its row has beside the labels the provider writes next to `R`, and the provider's
`requires` and conditions are read at that row.  A type parameter written in a label,
`@ {Error[T = A]}`, is bound as one written anywhere in the binding, and held to one
type.  A call at a row variable of the caller's — an operation's own row parameter — is
answered by a provider at a row parameter, or by a requirement written at that row.

Because a named slot is a type parameter, **omitting it means two different
things and they are decided per call site** (proposal 058 §3.4, WI-1094).  Where
nothing anywhere has bound it — a construction such as
`SortedSet.empty[T = Int64]()` — the dispatch ladder answers and the answer is
**bound into the parameter**, so it is part of the constructed value's type and
every later bracket-less call reads it back.  Where a *signature* omitted it
(`size(s: SortedSet[T = String])`), the slot is universally quantified — the
argument's provider was chosen elsewhere — and the dictionary is **forwarded from
that argument** (WI-20260921-EE0EP).  Nothing is recovered from the value: the
slot is the projection `s.O` (§"How the slot is named"), so it names the
parameter, and the *caller* reads the provider out of that argument's type, where
it is written.  The call therefore answers with the comparator the value's own
construction site chose, so at **a typed call site** writing `O` and leaving it out
mean the same thing at run time.  A rule body's call (§5.3) and a host call (§8.2) are
such call sites.  A call no typer reads — a goal a program builds and hands to the
resolver, an operation applied inside a data term — has **no types** and cannot read
it: a runtime value carries none of its type arguments (§4.7).  It takes the slot's
spec's provider only when there is exactly **one**, never by a ranking among several
(neither specificity nor §3.2's default rung), and delays on a tie.

Three cases keep the older **refusal**, each because there is no argument to read:
a slot nothing spells (WI-1061's nested `List[T = SortedSet]`, which takes a fresh
rigid rather than a projection), an existential **return** (WI-1063, whose opened
skolem names no provider), and a slot some other entry of the frame already covers
— an anonymous `requires` of the same spec, a second parameter of the same
carrier, or another named slot of that carrier at the same type (`s: Semi[T =
Int64]`, both of `Semi`'s unwritten) — where which dictionary the body means is not
decidable and is refused rather than guessed.  The repair differs and the diagnostic names it: for a
collision, name the slot on the enclosing declaration and write that name in the
parameter's type (`first(s: SortedSet[T = E, O = OE])` under `requires OE: Ord[E]`);
for a nameless or existential slot, write it where the value is **produced** — a
bracket at the consuming call pins only the parameter's type and leaves the
argument's own slot a skolem.  (The last two share one message: neither has an
argument to read, and the repair is the same.)

A fourth was listed here and is gone: an operation that writes its **own**
`requires` used to get no channel, because the widening that lets a body read a
synthesized slot was chosen per call site and would have forwarded the author's
op-scoped slots with it.  WI-20260921-3G1YT made that widening unconditional, so
the reason lapsed; such an operation now takes the channel like any other.  (A **default** on a requirement slot would remove the
existential case entirely, since omission would then name one determinate provider on
both sides; not built.)

**A written slot is read back on every route to the provider, not only at a direct
call** (WI-456).  `SortedSet.insert(s, x)` reads `O` off `s`'s type; so does
`PersistentCollection.insert(s, x)`, and so does a generic consumer whose `requires
PersistentCollection[C = C, …]` is built at `s`'s type.  On those routes the callee is
the spec's and names no slot, so the reading happens where the provider is chosen: a
provision whose head writes the slot (`provides PersistentCollection[C = SortedSet[T =
T, O = O], …]`) binds it in the match, and the sub-goal for `requires O: WeakOrd[T]` is
**pinned** to that witness rather than searched.  A slot the carrier's type leaves
unwritten is read exactly as the direct route reads it: forwarded from the caller when
the signature declares it (`s: SortedSet[T = E, O = OE]` under `requires OE: …`), and
otherwise forwarded from the ARGUMENT (WI-20260921-EE0EP) — in both cases whatever the
provider count, since the count was never what made the answer right.  A concrete provider whose provision head does
not write the slot cannot carry it there, and is refused naming the `O = O` to write.

**A WITNESS's own named slot is written in the same two places, one level in** (WI-456).
Where the provider chosen for a slot is itself a witness with named slots
(`SortedSet[T = Boxed[E = String], O = ByInner]` under `ByInner requires OI: WeakOrd[E]`),
nothing the carrier's type said reaches `OI`, and its sub-goal searches.  That search is
where rival orderings tie — and the binding that answers it is an ordinary nested type
application, written either in the bracket value WI-870 delivers
(`f[WeakOrd = ByInner[OI = ByLength]]`) or, where the witness is reached through a type
rather than a bracket, in that type (`O = ByInner[OI = ByLength]`).  The two spellings
are one mechanism: a named slot is a type parameter, so nesting needs no separate rule,
and the binding composes to any depth.  **The tie's diagnostic names that slot**, because
the repair is unwritable without its name: a message that printed the *schema*
(`f[Spec = W[Slot = Chosen]]`) told an author to declare a slot on a provider that
already had one.  Where the tied sub-goal fills no binder at all — an **anonymous**
`requires`, conditional or not, or a provision **condition**, whose `:- goals` tail
admits no name at all (§4) — there is nothing to bind, declaring a named slot really is
the first step, and the message says that instead.

**At run time a named slot is never recovered from a value.**  A value names its sort and
carries none of its type parameters, so a dispatch that has only the value cannot learn
which provider the value's construction chose.  Where more than one could have been, the
slot is recorded as **absent** rather than guessed: an operation that never reads it
(`SortedSet.collect`) runs, and one that does is refused at the read, naming the cause.

**A spec's DEFAULT BODY is not such a dispatch** (WI-20260921-R10KC; it was named as the
example here until this ticket).  A body-less spec operation *is* a dictionary entry, so
a default body calling a sibling — any shared body over a member the carrier supplies —
takes its EVIDENCE **by projection out of the dictionary its own frame was entered with**
rather than rebuilding it from the argument value. (The dictionary picks the target too,
for a sibling with a receiver as for a **receiver-less** one, which no argument could
classify: nothing is read from the argument's value.)  The dictionary is the call site's: `dict_layout`'s provider half already
reserves the carrier's own `requires`, so one dictionary carries both what the sibling
resolves to and the evidence that implementation reads.  This holds whether or not the
spec declares `requires` of its own — a spec with an empty chain still has a provider
half — and it is what makes a shared body over a witnessed carrier answer by *that
carrier's* witness: one polymorphic body over two rival orderings gives two answers.

What remains without a static type to build a dictionary from is narrow, and each route
answers differently: an **existential return** opened to a rigid skolem (§"In a RETURN
the quantifier flips to ∃") names no provider, so the read is refused as above; and a
**rule-body bridge** keeps the tie a verdict and residualizes.  A **host entry** is not among
them: it is typed as the same call in an operation body, its arguments' values fixing its
type parameters at the boundary and nothing else (§8.2; proposal 074 §1.4).  See
`docs/design/path-dependent-types.md` §5.5 for why this is the boundary of dynamic
δ-elimination rather than an implementation gap.

A **default** (§8.7) reaches a named slot exactly where the ladder above does, and the
two readings split it the same way (WI-861, narrowed by WI-1094).  Where the binder is
*unbound anywhere* — the construction case — the ladder is consulted **in full**, a
default included, and its answer is written into the parameter: that is not a default
standing in for the slot, it is the slot being decided for the first time, by the one
mechanism that decides it.  Where a **signature** omitted it the call is refused before
any default is asked for, and a default would be the wrong answer in any case, for the
reason the refusal exists: a default fills *silence*, and this is not silence — the
value flowing in already chose, and its choice is part of its type, so answering here
would override a decision made elsewhere.  Measured, letting a default answer there
reads a `SortedSet[T = Int64, O = Descending]` back in **ascending** order.  One place
besides holds the rung back, and it is the only one left: *inside* a resolution tree,
at the chosen provider's **own** named slots (`LexFst requires OA: Ord[A]`), where
there is no call site to infer at and nothing has been said at any level.

The `requires` declaration takes a type expression — either a simple sort name or a parameterized sort with bindings:

```
sort Ord {
  sort T = ?
  requires Eq[T]                     -- this sort depends on Eq over T

  operation gt(a: T, b: T) -> Bool
}

sort banking {
  sort Money = ?
  requires Numeric[T = Money]         -- this sort (algebra) depends on Numeric over Money
}
```

When loaded into the KB, a `requires` declaration emits a `Requirement` fact scoped to the enclosing sort or namespace.

A `requires` followed by a call of a relation, where a requirement has a type, is a goal over the sort's parameters, which every instance of the sort must satisfy:

```
enum Text {
  sort Trust = ?
  requires is_entity_of(Trust, TrustLevel)
  entity text(raw: String)
}
```

At an instance, each parameter the goal names is replaced by the type the instance binds it to (a parameter left out takes its default), and the goal is resolved. `Text[Public]` loads; `Text[Int64]` is a load error wherever the instance is made: a written type, a call that binds an operation's type parameter (`mk[X](x: X) -> Text[X]` called as `mk(5)`), a construction whose field fixes the parameter, in a body or in a clause. A goal is resolved only once every parameter it names is bound to a concrete type, one that holds no variable and no type parameter: `join[L](a: Text[L], b: Text[L]) -> Text[L]` loads, and each call of it is held to the goal at what it binds `L` to. A goal that names none of the parameters is decided once, where it is declared. A search that is cut short, faults, or answers only under goals it cannot decide refuses the instance as undecided. The goal's own variables are existential (`requires level_rank(Trust, ?n)`).

The parameter is substituted as the type it is bound to, so the facts a goal reads are written over types (§4.4): `fact flows_to(Untrusted[], Public[])` answers `requires flows_to(From, To)` at `Transfer[From = Untrusted, To = Public]`, and `fact flows_to(Untrusted, Public)`, which holds of the two instances, does not.

A goal is not a requirement: it names no spec, so the sort does not refine one through it and no dictionary is passed for it. It is recorded as `SortGoalInfo(sort_ref, goal)` in `anthill.reflect`. Only a sort declares one; a namespace and a secondary entry may not. A goal that names a namespace, or a relation or an argument that nothing declares, is refused where it is written.

**Operation-level `requires` over a spec** is an *op-scoped requirement*, not a precondition: when the clause names an algebraic spec, it declares that **this operation** — and not its sort — depends on that spec (`List.contains requires Eq[T]`, so a `List[NonEq]` still dispatches `IndexedSeq.nth`). It may name the operation's **own** type parameters as well as its enclosing sort's — one list, as for a call-site bracket key (§5.2), and renaming them does not change what the clause means. Its effect is to **license** the spec's operations over those parameters in the operation's body: the call stays the spec op, and the dictionary the clause names answers it (WI-1091, below).

The clause **determines** as well as licenses (WI-20260829-70XVH). Where a call pins the requirement's carrier, that carrier's provision answers the clause's other elements, and each element naming a type parameter *of the operation* is bound from it: `map[Sc, S, EffS](s: Sc, f: (x: S) -> …) requires Iterable[C = Sc, Element = S, E = EffS]` called over a `List[T = Int64]` reads `List provides Iterable[Element = T, E = {}]` and grounds `S = Int64`, `EffS = {}` — parameters that appear in no argument, and which would otherwise be the loud `expected a type for 'S', got unconstrained` the supply paragraph below names, forcing the author to write a bracket repeating what the source already says. Three limits, each leaving that error rather than a guess: only the **operation's own** parameters are bound (its enclosing sort's belong to the sort instance, not to this call), only ones the call has **not already pinned** (a written bracket outranks the clause, as does an argument), and only values the receiver's own type arguments **determine**. A sort's own clause determines in the same way, at a call of one of its operations and where one of its entities is constructed: under `requires Iterable[C = Source, Element = SourceElement, E = SourceEffects]`, with `entity mapped(source: Source, fn: (SourceElement) -> T @ {TransformEffects})`, a construction `mapped(xs, f)` reads the element and the access effect off the provision of `Iterable` at the type of `xs`. Where the carrier is a type parameter of the calling scope, that scope's own clause about it answers — `outer[Q, E2, R2](c: Q) requires FiniteCollection[C = Q, Element = E2, E = R2] = total(c)` passes its bound on — and a clause over a spec also says what that spec itself requires of the carrier: `requires FiniteCollection[C = P, Element = El, E = R]` says `P` is iterable at that element and effect. In a spec's own default body, at the body's own carrier, the instance is the one the body runs at, and the spec's other parameters are the body's own: under `sort Holder { requires Coll[C = X, E = XE]; entity hold(x: X) }`, `Coll`'s `wrap(c: C) = hold(c)` reads `XE` as `Coll`'s `E`. The carrier is the parameter the spec's operations receive on, wherever the spec declares it. A parameter a field or an argument has fixed stays as fixed, and the requirement is owed at that instance: a callback over another element than the source walks builds an instance no provision answers at, and the construction is refused (§5.2).

**A requirement's carrier may be a PATH PROJECTION** (WI-20260909-S8CBV): `operation pick(x: Box) requires Desc[T = x.E]` names the `Desc` instance of the element of *whatever `Box` this call was handed*, not a fixed sort. This is the ordinary path-dependent type of §8.1 in the one position that could not previously spell it — a parameter type (`e: x.E`) and a return type (`-> x.E`) always could, and a `requires` bracket reported `unresolved name 'x.E'`. The member is read off the receiver's **argument type at the call**, so one declaration answers a different instance per call site; a bracket naming a concrete sort does not, and that difference is the whole content of the form. A requirement at one projection answers a call at that projection alone, a projection being equal to itself only (§8.1): under `m(xs: List, ys: List) requires Stamp[T = xs.T], Stamp[T = ys.T]`, a call at an element of `ys` is answered by the second clause, and under the first alone it is refused naming `ys.T`. A **compound** receiver (`x.f.E`) is refused: it needs an occurrence carrier the goal's term slot cannot hold.

Where the call *cannot* ground the projection — the caller passed its own abstract parameter, so the receiver is still a variable — the dictionary can only come from the caller, and the caller must **declare the same requirement**. `operation outer(b: Box) requires Desc[T = b.E] = pick(b)` supplies it; the same body without the clause is a **load error** naming the projection. Inferring the clause instead is not yet done, and the boundary is a real one rather than a convenience: matching the callee's projection against the caller's means comparing two neutrals with *different* receivers, which is the ζ identity check of `docs/design/path-dependent-types.md` §4.1 and needs the receiver re-keying that section defers.

An op-scoped requirement **does** occupy frame slots of its own, placed after its parent sort's (WI-822). A call site fills them from the call's own substitution, exactly as it fills the sort's; the operation's slots are the *operation's*, so a sibling member of the same sort neither inherits them nor is inherited from. **A body reads them at the same point it reads its sort's** (WI-1091): where the call it writes is licensed by a `requires` clause in scope, the dictionary that clause names is what answers it — and which declaration carries the clause, the sort or the operation, changes nothing an author can observe. Moving a `requires` from a sort to an operation narrows *who* is obliged to supply it, never how the body is served.

**And it FORWARDS one, to a cross-sort callee, exactly as a sort-level slot does** (WI-20260921-159S9). Where a body calls an operation whose own `requires` must be supplied, the dictionary the call builds may project out of *any* slot the running frame holds — its sort's and its operation's alike. Until this, the instance-dictionary channel read the sort half alone, so `operation ins[E, OE](s: SortedSet[T = E, O = OE], x: E) requires OE: WeakOrd[E]` was refused at load ("a slot declared on the OPERATION does not reach this call") while the identical clause written on the enclosing sort ran — the two-spellings-disagreeing signature that the paragraph above names as a defect, one coordinate over.

What makes the forward sound is an invariant about ENTRY rather than about the call: **every route into an operation fills its op-scoped slots.** The channel is read strictly at evaluation — a projection that names a frame slot must resolve or the dispatch has no target — so a route that filled none would turn a load-time refusal into a run-time unbound read, which §5.3's own rule forbids. The routes are four, and, as with the five ways a body "reads the slot" above, the enumeration is the point rather than the number: a call site fills them from its own substitution; a **host call** is typed as a call site and fills them as one does (§8.2); an **eta'd reference** carries them captured at the mint, since the function value escapes to a foreign frame; and a call whose member is chosen at evaluation — deferred to a requirement the caller holds, or to the dictionary an instance carries (proposal 073 §2) — fills the slots of the spec operation it names, from its own substitution as any call site does, and the member that answers reads them. A body written in a spec, entered through the dictionary of a provider that takes it, reads its own `requires` from that provision (§8.7). No route fills a slot from the argument values on entry. A slot no route can pin stays ABSENT and the body's own read reports it — "has a chain" and "needs it" being different questions, as everywhere else in this section.

A call of a spec operation supplies that operation's own requirements, and the member that answers reads them as its own. A member states a spec operation's `requires` as the spec operation wrote it, over type parameters and under names of its own: `Desc.pair[U](x: T, y: U) requires other: Tagger[T = U]` is restated by `Coin.pair[V](x: Coin, y: V) requires o: Tagger[T = V]`. The member's type parameters are paired with the spec operation's. Those the two declare — in a bracket, or by the member sugar (§5.4) — are paired by position where the two declare as many. A variable written in a parameter type, and a declared parameter the positions leave unpaired, is paired with the parameter that stands at its place in the spec operation's signature, the two signatures read as types: one parameter's type opposite the same parameter's, the result opposite the result, an application's arguments by key, an arrow's parameters and result, a tuple's fields by label. So `Desc.d(x: T, y: ?t) requires TypeValue[T = ?t]` is restated by `Leaf.d[U](x: Leaf, y: U) requires TypeValue[T = U]`, and `Desc.d(x: T, y: Pair[A = ?a, B = ?b]) requires TypeValue[T = ?b]` by `Leaf.d(x: Leaf, y: Pair[B = ?p, A = ?q]) requires TypeValue[T = ?p]`. A parameter standing opposite two different parameters of the spec operation is paired with neither. The member's requirement is the spec operation's that reads the same once they are paired, and one that reads as a requirement about another parameter is none of the spec operation's and is refused (§5.4, *Where the clause goes*); the name is the member's own. So `Desc.pair[other = Loud](coin(n: 5), "s")` is answered by `Coin.pair` with `Loud` for `o`, and a requirement the caller holds is handed on the same way. It is so whether the member is known where the call is written or chosen when the call runs — the receiver a parameter of the caller under `requires Desc[T = X]`, or the call a spec's default body calling its sibling. A member that states no requirement reads none.

The requirement is owed where the call is written. Where the member is known there, it is the member's that is owed: at a type with two providers and none selected, or at a type parameter of the caller that the caller requires nothing of, the call is a load error, as the same call written on the member is. Where the member is chosen when the call runs, it is the spec operation's that is owed, and judged the same way. That is an operation body's call. A rule body's call is judged the same way, at the types the clause gives its arguments: in `rule late(?r) :- Sp.dflt(?s, ?r), ?s <=> car(n: 1)`, `?s` is a `Car`, and the call is `Car`'s.

That reading is what makes a call-site `[Spec = Witness]` decide on either spelling: the supply honours the bracket, and the body reads the supply. It was not always so — while an op-scoped call was served by value-directed dispatch, which never sees a selection, such a bracket had to be refused rather than accepted and silently dropped (a program that loaded and computed the answer of the provider the author had not named). Two spellings of one program disagreeing is what identified the placement as the defect rather than the refusal.

A slot the call site could not fill is simply **absent**, and a body that reads an absent slot fails at the read naming the running operation and the slots its frame does hold — never on a dictionary that could not be justified. "Has an unpinnable chain" and "needs it" are different questions and only the body answers the second, so a body that ignores such a slot runs unchanged. **A tie is the one absence that is a verdict rather than a gap**: two providers coexist by design (§4.3's nameability rule), so no earlier pass will report one, and the route that finds it must. Where a call site pins the element, that is a load refusal naming the requirement and both providers; a **rule body** is refused at load too, since WI-20260922-0DK3H a tie there is an undetermined dictionary rather than a question deferred to fire time (§5.4). Only a **host entry** — which has no call site at all — still raises it when the dictionary is built. Both spellings of the program are refused the same way and at the same moment.

**Requirement supply at a call site is checked at load** (WI-828). A cross-sort call to (or function-value use of) an operation whose parent sort carries `requires` — and equally a call into the caller's **own** sort at **another instance** than the one the caller runs at (WI-20261001-80ZV8; the caller's `requires Tag[T = T]` is about its own `T` and covers no other) — must be able to supply each requirement. So must a call of a spec's own operation in that spec's own body (proposal 074 stage 8): the body is handed the provider of its own instance alone, so a call there that its bracket, its arguments or its expected type places at another instance is refused unless a requirement hands one at that instance — `confused[A](a: A) -> F[A] = wrapG(a)` in `sort Box[F[T], G[T]]` is at `Box[G = F]` and refused, where it ran the body's provider at the wrong types (`[7]` where `Option` is declared), and `viaReq(a: Int64) -> F requires Box2[F = F, G = F] = wrapG(a)` answers through the provider its requirement hands. A requirement is supplied either *constructed* from a provider fact at the call's instantiation, or *forwarded* from a covering `requires` of the enclosing scope whose element denotes the **same** type parameter under the call-site substitution (σ-class agreement, WI-821 — a wildcard cover over a *different* parameter is no cover). A cover must answer for **every** element the requirement names, so an enclosing entry that names *fewer* elements covers nothing (WI-826): the bracket-less `requires Desc` form binds no element at all, and therefore never forwards a dictionary to a requirement that has one — the call constructs instead. The converse is *not* symmetric, and deliberately so: a **requirement** that names no element (the callee's own bracket-less `requires Desc`) is the callee's wildcard — it says nothing about which instantiation it wants, so any enclosing `requires` of that spec supplies it. Naming fewer elements weakens a *supply* and widens a *demand*. (Bracket-less `requires` remains the ordinary spelling for a spec with no parameters, where there is nothing to name.) Omitting some bindings of a parameterized spec, or writing them `?`, leaves them open, as an unwritten parameter is everywhere (§8.1): `requires Pair[P = T]` requires `Pair` at `P = T` and any `Q`, and `Q` is no element of the call. The requirement is met by a dictionary at the bindings it writes: a covering `requires` of the enclosing scope, whatever that writes for `Q`, or the provisions that answer `Pair[P = T]` where they name one `Q` — one provision, or several naming the same type. Provisions that answer it naming different types for `Q` leave the requirement saying none of them, and the call is refused naming them; the repair is to write `Q`. A slot of a type the call states that nothing at the call fixes — `N` in `buf(v: 1)`, whose fields name no `N`, or `T` in the bare `Bag` that `Bag.empty()` returns (§8.1) — is answered only by a provision that holds at every value of it: beside `provides Store[State = Buf[T = Int64, N = Bool]]` alone, `Store.peek(buf(v: 1))` is refused naming `N`, two such provisions are the same refusal and not a tie, and a provision at `Buf[T = Int64, N = F]` answers it. The repair is to write the slot in the type of the value, or to select the provider in the call's bracket. A slot an existential return opens is fixed by the callee, and is not one. A projection lent by such a requirement (`T.Q`) is read at a call through the provision that answers it, and where no one provision says it the call cannot read it and is refused. The same reading holds where a provision of the requiring sort is checked, and where its member is compared with the spec. A requirement element left **genuinely unconstrained** at the call (nothing in the call pins it — e.g. an element appearing only in the callee's return type, called with nothing that determines it) is a **load-time error** naming the requirement, the unconstrained element, any σ-refused covering entry, and the construction outcome. There is no fallback semantics: silently instantiating the element from the caller's (different) parameter was the pre-WI-821 unsoundness, and deferring the failure to evaluation would be a clean load that crashes at run time. The sort-level spelling (`sort F = ?` plus `requires Spec[…, F]` on the enclosing sort) carries this verdict too, and until WI-945 it carried none — it loaded clean and raised at evaluation, the one outcome this paragraph forbids. It is not the *same* check as the operation-level one, and the difference is real rather than an implementation accident: an operation's own undetermined type parameter is rejected outright — the caller cannot recover the return type, which is the loud `expected a type for 'F', got unconstrained` (WI-270; §8.1 reads the same asymmetry at a return position) — whereas a sort parameter left open is rejected only where the requirement it feeds is actually owed. The error is owed wherever nothing discharges the requirement. A declared `requires` is owed by the caller because it is declared, and not because the callee's body reads it, so a call whose callee never reads the slot is refused as one whose callee does. What discharges it is one of the three routes of §8.7: the caller's own `requires`, a requirement the clause declares with its head's introducer, and, for a goal in a rule body, provider facts that determine exactly one dictionary. A rule body's goal over untyped variables pins nothing at load, so the last two are how such a goal is supplied; a spec that declares no operations leaves a rule body nothing to read, and a goal there is not refused over it.

**A requirement whose carrier the call names, and which that carrier does not provide, is a load error** (WI-1102, proposal 058 §3.10 — the *use-site discharge*). Where the call site pins **every** type parameter of the requirement to a concrete type, the requirement is a question with an answer: the goal `Spec[T = Carrier]` either resolves — against a provision row, an instance fact, or the enclosing scope's own `requires` read as an assumption — or it does not, and *providing nothing at all is not an accepting state*. The refusal names the call, the carrier sort, and the provision it lacks, so the repair is the line the author must write. This is the same verdict on either spelling of the requirement (its parent sort's or the operation's own), for the reason §5.3 gives.

It is **not** owed where the requirement is not that question, and the exclusions are the ones the paragraph above already draws, plus one of its own: a type parameter left **abstract** at the call (the caller's chain or a later instantiation may still supply it); a goal in a **rule body** (dictionaries are built from the concrete argument values at resolve time); and equality, which every carrier has: one that writes no `eq` of its own compares structurally, so no provision would change the outcome. A refusal withheld here leaves the program exactly the behaviour it had, the evaluation-time raise included.

**A requirement whose carrier is the CALLER's own type parameter, which the caller declares nothing about, is a load error** (WI-20260920-XSVCS). This is the *abstract* half of the exclusion above, and it is an exclusion only where the parameter is one a later call still pins. A parameter of the **calling** declaration is not: `mid[U](y: U) = tyOf(y)` against `tyOf[B] requires TT[T = B]` forwards `U` into an operation that demands evidence about it, and the caller's frame — which holds no such slot, because the caller declared none — is the only thing that could ever supply it. Nothing downstream fills it and no later instantiation reaches it, so the call is refused where it is written, naming the caller, the parameter, and the clause to add. The verdict is **carrier-shaped, not spec-shaped**: it holds for any spec, which is what distinguishes it from §8.4's `TypeValue` rule, whose own arm is stronger for that one spec (`type_value()` being nullary, an unfilled slot is never benign there, so the refusal needs no body evidence at all). A parameter the call hands inside a type it builds is forwarded the same way: `f[C](x: C) = tyOf(some(x))` asks `TypeValue[T = Option[T = C]]`, whose instance holds only where `C`'s does, and is refused naming the evidence the caller lacks, `TypeValue[T = C]` for the library's specs, whose instances are derived per type argument, and the requirement as the call states it for any other. The refusal does not depend on whether the callee's body reads the slot: a requirement the callee declares is owed by its callers, and one its body never reads is a clause to delete.

A variable written in a parameter type is a parameter of the calling declaration (§5.4), and a forward of it is refused the same way: `midInline(y: ?t) -> Type = tyOf(y)` as `mid[U](y: U)`, the clause printed over the variable as written, `requires TypeValue[T = ?t]`. So is a slot the caller's signature leaves unwritten. At the top of a parameter's type — left out, written `?`, or left open by a type alias — the slot is the projection that names it in the body (§8.1), and the refusal names the projection wherever the slot stands in what the call passes: `relay(xs: List) -> Type = tyOfL(xs)`, over `tyOfL[B](xs: List[T = B]) requires TypeValue[T = B]`, is refused naming `xs.T`, and so is `tyOf(xs)`, which passes `List[T = xs.T]`; the clause printed, `requires TypeValue[T = xs.T]`, is the repair. A slot nested in a parameter's type (`xs: List[T = Box]`, `xs: List[T = Box[V = ?]]`) has no name a clause could write, and the refusal says to write a variable in it; the clause is then written over the variable. A requirement the caller holds covers the forward wherever it holds the evidence, at any depth of what it requires: `m(a: ?t, b: ?t) -> Bool requires Ord[T = ?t] = same(a, b)`, over `same[B](a: B, b: B) requires PartialEq[T = B]`, is answered by the `PartialEq` dictionary that `Ord`'s holds through `WeakOrd` and `Eq`. A member backing a spec operation states only the requirements the spec operation states (§5.4), so the clause for a forward in its body is declared on the spec operation and restated on the member. A reference to an operation as a function value forwards what a call of it forwards (§5.4).

A construction owes its sort's requirement where the value is built. A constructed value carries no dictionary: an operation reached through it — a member dispatched on the value, an operation of a spec its sort provides — is handed the requirement by its caller, at the instance the caller's types say. So where no provision could answer the requirement at what the construction fixes, and the constructing scope does not hold it either, no operation of the sort could run on the value, and the construction is a load error. Under `requires Iterable[C = Source, Element = SourceElement, E = SourceEffects]`, `mapped(5, f)` is refused where it is written, naming `Iterable` and `Int64`, and so is `mapped(p, f)` over a type parameter `P` of an operation that requires nothing of `P`. The supply is one a call has: a provision at the instance, the constructing scope's own `requires` about that parameter, or, in a spec's default body at the body's own carrier, the instance the body runs at. What the construction fixes is compared with a provision argument by argument, so a provision at `Buf[T = Int64, N = 3]` answers no `Buf[T = String]`, whatever `N` is. A slot the construction leaves open is not judged there: `run(user(buf(v: 1)))` types its argument before the parameter says the slot, and the call that fixes it supplies the requirement. Nor is a choice between providers: where two provide the requirement at the instance, the value is built, and the use that selects one — a call's bracket, a named slot in the value's type — is where the tie is settled or refused. The check is made in an operation body; a rule's term is matched, not built.

A value typed at a sort that is its own carrier (`rest : Stream[T, E]`) is an instance of that sort: the sort's operations as implemented by the sort that built the value. Its dictionary is fixed where its sort is known — by the member that returns it at a concrete sort, or where a value of a known sort is returned, passed or stored at the abstract type — and kept in the requirement channel. It is used only through the sort's operations, and a data structure of such values holds instances. No operation or dictionary is chosen from a value when the program runs. A rule's column typed at such a sort holds instances: the goal `dflted(car(n: 1), ?x)` of `rule dflted(?s, ?x) :- Sp.dflt(?s, ?x)` pairs `car(n: 1)` with `Car`'s dictionary where it is written, and a goal passing a `Van`, which provides no `Sp`, is refused. So is a query's variable there, `dflted(?s, ?x)`: a query has no caller to pass the instance.

**Standalone `entity`** is syntactic sugar for a single-constructor sort (see §6.3):

```
entity Account(id: AccountId, balance: Money)
-- desugars to: sort Account { entity Account(id: AccountId, balance: Money) }
```

### 5.3 Rule

**THE knowledge primitive.** A Horn clause. All knowledge in the KB is expressed as rules. Two important special cases are given syntactic sugar (see §6):

Relevant design records: [proposal 032](proposals/032-symmetric-rule-arrows.md),
[proposal 033.1](proposals/033.1-cut-and-the-barrier-mechanism.md), and
[proposal 060](proposals/060-clause-level-requirements-and-typed-heads.md).

- `fact X` = a clause with the empty body — `X :- true` (§6.1)
- `constraint I :- G` = integrity-declaration sugar (the current executable
  subset and ordinary-denial boundary are in §6.2)

**No body ⇒ DECLARES; a body ⇒ asserts (proposal 061).** A rule with no body
**declares** its head's predicate and asserts nothing; it has no clauses. This removes
`rule`'s exception: `operation f(…) -> R` declares and `= body` defines, `const N: T`
declares and `= expr` defines, and `rule` was the sole construct whose body-less form
*asserted* — only because §6.1's desugaring had spent that form on `fact`. Moving one
`:- true` into that desugaring gives all four constructs one reading.

| written | reads as |
|---|---|
| `rule p(?x, ?y)` | **DECLARES** `p` — asserts nothing, has no clauses |
| `rule p(?x, ?y) :- G` | a **clause** of `p` |
| `rule p(?x, ?y) :- true` | a **clause** of `p` with the empty body — what `fact` desugars to |
| `fact p("a", "b")` | an **assertion** (§6.1) |
| `rule lhs <=> rhs` | a **defining equation** — untouched (below, WI-881) |

The arguments carry no part of the distinction: `rule p(?x, ?y)` and `rule p(1, 2)` are
read the same way, because it is the **body** that says whether the rule asserts. `true`
is the **empty conjunction**, so `:- true` is the explicit spelling of the empty body and
produces exactly the clause `fact` produces — which is what a site needs when it wants an
assertion *and* a citation label of its author's choosing, since `fact` writes none (it takes a generated one, §4.1, §6.1).

**A boolean constant in GOAL position is a search: `true` succeeds, `false` fails**
(WI-20260822-J38JE). `rule p(1) :- false` is legal and its clause is **dead** — a
deliberate way to disable one — and the reading holds at *every* goal position, not only
at the top of a body: `not(true)` fails and `q | true` succeeds even where `q` does not.
This is §6.6's own rule for the boolean operators ("at every GOAL position: the body's
atoms, and the goal slots of the connectives above them") applied to their constants.
Both readings agree at the top of a body, where the `:- true` above has already been
erased at load — that erasure is what keeps the body EMPTY, which is what makes `fact H`
and `rule H :- true` one clause rather than two with equal answers. Every OTHER
constant in goal position is a **load error** (item 4): `:- 42`, `:- "hello"` and `:- 1.5` name no
predicate, so the clause can never fire — and before the refusal they loaded with no word
said, indistinguishable from a deliberate `:- false`, while `:- not(42)` answered *one*.
WI-1034's "goal names nothing" refusal cannot reach them, because it tests a goal's
FUNCTOR and a constant has none; the refusal therefore sits with WI-583's non-`Bool`
operation error, which answers the same question — *is this term readable as a goal at
all?* — and the error names the constant, its position, and both repairs (an argument
`p(42)` or a comparison `?x = 42`; `false` if the clause is meant to be dead).

A `Bool` const named as a goal is the constant it holds, so it is the same search: with
`const flag: Bool = true`, `:- flag` succeeds and `:- not(flag)` fails, however the const
is spelled. The value is the one a data slot takes when the clause loads (§5.9), so a
`Bool` const that table gives no value is a load error at the goal; a query evaluates it
instead. A const of another type is a load error, as its value would be: `:- nn` with
`const nn: Int64 = 5`. A const is named and not applied, so `:- flag()` is a load error,
as `flag()` is in a value slot and in an operation body.

**Equations are not this construct.** An equational rule (`lhs <=> rhs`) extends
unification; its clauses are indexed under the connective, not under its subject, so the
subject owns no clauses and there is no predicate to declare (§8.7, WI-898). A body-less
equational head therefore keeps defining, and `@[simp]`'s enablement is untouched. The two
shapes are told apart by the head's functor — a minted equality-family connective is an
equation, anything else is a predicate head — which is the reader §8.3's own refusals
already run.

**A subject that declares no predicate is still not a GOAL** (WI-20260902-8K4RB) — the
third member of the "is this term readable as a goal at all?" family above.
`rule reader(1) :- tauX` beside `rule tauX <=> 7 @[simp]` is a **load error**: an
equation's clauses are indexed under the `eq`/`unify` connective and never
under its subject (WI-898, below), so `tauX` owns no clause and the goal can never match
— in any program, in any branch, under any binding, and *however the equations are
written or tagged*: `@[simp]` rewrites a **value**, and a goal is **matched** rather than
rewritten. (It does fire inside a rule body — in a value slot: `rule r(?v) :- ?v =
tauX()` stores the already-inlined `eq(?_, 7)`. It is the *position* that admits no
rewrite, not the construct.) It reached neither existing gate: WI-1034's "goal names
nothing" declines because the name **resolves** (the mint stamps it an equation
functor), and the goal-reading pass tests an operation record, which an equation declares
none of. Measured before the
refusal, one file, three rules: `:- tauX` and `:- tauX()` each answered **0** and
`:- not(tauX)` answered **one** — the same negation-as-failure laundering `:- not(42)`
shows, so the silence was a wrong answer and not merely an absent one. The refusal is a
**sibling** of `UnreducedEquationFunctor` and not that error, because the repairs differ:
that one is a *value*-position citation the rewriter left standing, so it sends the
author to tag the equation `@[simp]` or to inspect the left-hand patterns, and here the
equation may be tagged **and** firing while the position still admits no rewrite. The
error names the goal and its location and prescribes the two repairs that are driven —
cite it from an **operation body**, where the equation inlines before dispatch, or give
the name a **predicate** rule with `:-` if a relation was meant. A name a scope writes in
**both** head shapes is unaffected: a predicate clause is then indexed under it, it
denotes a relation (above), and its goal answers.

**A body-less rule that can declare nothing is refused.** A `⊥` denial names no
predicate, a multi-head rule names several, and a **qualified** or desugared head
introduces no name at all (§8.6). Two more shapes declare nothing for a different reason:
a name **another construct already declares in that scope** (an `operation`, a `sort`, an
entity) — the declaration merges into it and adds nothing, which is the no-op 059 R4
clause 3 refuses everywhere else — and a name that resolves to an inherited or imported
declaration, so the head correctly does not mint a shadowing local. Each would assert
nothing and declare nothing, so each is a located load error rather than a silent drop;
write a body (`:- true` asserts it, and against an operation that is a lemma about it —
§8.6) or choose a new local name. A **label, a `@[…]` tag, a `[t]` type-variable
introducer or a typed column `?x: T`** on a declaration is refused for the same reason: a
declaration stores no clause, so there is nothing for a citation handle to cite, nothing
for a tag to govern, no body goal to bound a `[t]` (§5.3's `:- Spec[t]`), and no rewrite
and no clause body for a typed-pattern bound to be enforced in. That last one is
narrower than it was: WI-742 gave `?x: T` a reader on a relational CLAUSE, so `:- true`
turns this refusal into a working guard. What stays refused is the DECLARATION reading —
the annotation as the column's type with nothing to enforce it — which is undelivered,
so the ascription is refused rather than accepted and ignored.

**A description block is not on that list**, and the difference is what the block names.
The others need a *clause*; a description names a **declaration symbol**, and a
declaration is precisely a thing that has one. So `{< … >}` on a body-less rule is
admitted and emits `DescriptionInfo` against the declared predicate (§4.1) — the one rule
form that documents itself without a label.

A predicate has one arity. Its clauses, and the clauses written under an operation, all
have the same number of arguments in the head, positional and named counted together,
and a predicate's declaration states that number. A clause or a declaration of another
arity is a load error that names each arity and where it is written, whether the two sit
in one load or in two, and so is a fact of another arity written at run time. Arity is not part of a name: a bare name is a value (`apply1(twice, 3)`, a
cited relation), and a value position has no arity to choose by. Same-named predicates in
different scopes are different predicates. An operation's functional-relation view at its
arity plus one (§5.2) stores no clause, so it is no second arity, and an entity's fact
head has its constructor's arity, an omitted field filled. The kernel's `Constraint` rows
are not a predicate: the loader writes one for each `constraint` item, in a shape that
depends on the constraint's form.

The named arguments of a head and of a goal are matched by key, not by the order they
are written in: `r(b: ?y, a: ?x)` answers `fact r(a: 3, b: 4)`, and `fact r(b: 4, a: 3)`
is the same fact. A named tuple keeps its order, since component order is part of a
tuple's identity (§4.5).

```
Rule ::= DescriptionBlock*
           'rule' [Name ':'] RuleShape
           [MetaBlock]

RuleShape   ::= Heads ':-' RuleBody
              | RuleBody '-:' Heads
              | Heads
Heads       ::= Goal (',' Goal)*           -- one or more heads (multi-head: conjunctive sugar)
              | '⊥'                        -- bottom (for denials; cannot mix with positive heads)
RuleBody    ::= Goal (',' Goal)*           -- premises (conjunction)
Goal        ::= Cut | LetBinding | Term
Cut         ::= '!'
LetBinding  ::= 'let' VariableTerm '=' Term
RestArg     ::= '...' VariableTerm         -- variadic capture (§11 CallArg); legal ONLY as
                                           --   the last positional argument of a @[simp]
                                           --   equation head's LHS — see below
```

A leading `DescriptionBlock` requires either the optional `Name` label or an absent
`RuleBody`. The label is the description target (and, for a multi-head rule, remains one
target regardless of how many stored clauses the sugar produces); with no body, the
declared predicate is (§4.1, §5.3). The grammar retains the remaining combinations —
unlabeled with a body, and unlabeled over an equational head — only to produce the
precise §4.1 refusal.

**Single arrow per rule.** `:-` and `-:` are mirror surface forms of the same implication operator (proposal 032). Exactly one of them appears per rule (or neither, for a bare-head fact). The dual-arrow form `head :- body -: conclusion` is **not** part of the grammar — under the unified design the head IS the rule's conclusion, so a separate `-:` slot would duplicate it. `:-` reads as "if" (head if body); `-:` reads as "then" (body therefore head). They produce the same internal Horn clause; choice is purely stylistic.

The grammar deliberately shares `Goal` between heads and bodies so the two
comma lists do not form competing parses.  `let` and cut are nevertheless
body-only constructs: conversion rejects either in a head, as well as an
outermost literal (§4.1), with a located diagnostic.

A parenthesized list of goals written where a goal stands is their conjunction:
`p(?x) :- (a(?x), b(?x))` is `p(?x) :- a(?x) & b(?x)`, and so is the list in a branch, a
negand, a quantifier's body, a mirror-form rule's body, a query's goal and a `requires` /
`ensures` clause, so `not(a(?x), b(?x))` holds where the two do not both hold, and
`requires (x > 0, x < 10)` is the precondition `requires x > 0 & x < 10` is. The empty list `()` is `true`, the empty conjunction, and a
named tuple, whose labels name components, is a load error where a goal stands. In a value
position, such as a goal's argument or an operand of `<=>`, the same text is a tuple (§4.5).

**Cut (`!`, proposal 033.1 / WI-568).** A standalone `!` body goal commits the
current rule invocation: once reached, alternatives created since that
invocation's choice-point barrier are pruned, while choice points belonging to
its callers remain available.  It is distinct from prefix negation (`!atom` or
`not atom`): the standalone token is control, the token with an operand builds a
negated goal.

A rule declares a requirement as an operation does: a type parameter on the head's
introducer and a guard naming the spec at it, `rule cmp[A](?a: A, ?b: A, ?c) :- WeakOrd[T =
A], WeakOrd.compare(?a, ?b, ?c)` (the introducer, below). The guard may be written with the
keyword, `require WeakOrd[T = A]`, and under a name, `require up: WeakOrd[T = A]`, which the
body calls through, `up.compare(?a, ?b, ?c)`, and a citation's bracket binds, `cmp[up =
Descending](1, 5, ?c)` (§5.4). One parameter takes several requirements, read as an
operation's `requires` lines are: unnamed ones of one instance beside a named one are that
one, and two names are two dictionaries. A requirement the clause declares holds its spec's
`requires` chain, as an operation's does (§8.7): under `FiniteCollection[C = C]`, `size(?ls,
?n)` at `?ls: C` has the `Iterable` that `FiniteCollection` requires, and a call at another
of the clause's type parameters does not.

A sort's type application written as a goal or a query is a type check: it holds where
type checking finds the instance, by the search a guard reads. Over the standard library
`WeakOrd[T = Int64]`, `Ord[T = Int64]` and `WeakOrd[T = Pair[A = Int64, B = Int64]]` hold,
the last by `Pair`'s conditional provision, and `WeakOrd[T = Float]` does not; so `rule
cmp1(?c) :- WeakOrd[T = Int64], WeakOrd.compare(1, 5, ?c)` gives `-1`. An element written as
a variable is bound to the one the provision writes, `Sp[C = Red, P = ?p]` binding `?p`, and
a goal whose carrier is not known waits until it is, `WeakOrd[T = ?t]` and the bare
`WeakOrd` alike. A sort with constructors, or with no type parameter, provides itself, as
its `requires` clause is discharged: `Pair[A = Int64, B = Int64]` holds.

Each element a guard writes selects the instance: `Sp[C = A, P = Int64]` reads the
provision at `P = Int64`. A guard at a spec with a carrier at two parameters names both,
`Conv[A = X, B = U]`, and its read waits until each is known. An element left unwritten, or
written as a variable, does not discriminate: `Sp[C = A, P = ?p]` reads what `Sp[C = A]`
reads. An element is a type; a literal, a rule name, a tuple or an arrow type, or a name that
denotes nothing is a load error naming it.

`require[X]`, `?d = require[X]` and `requires(X)` are not rule-body goals: each is a load
error naming the forms above, and so is the kernel's dictionary read written by its name.

A rule takes a dictionary at a type variable only where it declares it. A requirement that
a rule-body call or goal needs is supplied as an operation call's is (§5.2): at a concrete
instance it is built from the provisions, and at an instance that names a type a head column
reaches, by the requirements the clause declares, directly or through a conditional
provision; the clause is refused where none supplies it. A goal of another rule needs the
requirements that rule's clauses declare. Over `rule cmp[A](?a: A, ?b: A, ?c) :- WeakOrd[T =
A], WeakOrd.compare(?a, ?b, ?c)`, `rule ints(?c) :- cmp(1, 2, ?c)` loads, `rule outer(?a, ?b,
?c) :- cmp(?a, ?b, ?c)` is refused, and `rule outer[A](?a: A, ?b: A, ?c) :- WeakOrd[T = A],
cmp(?a, ?b, ?c)` loads and hands `cmp` the dictionary it holds, at every turn of a recursion
too. A rule of a sort holds the requirements its sort states, as the sort's operations do: in
`sort Holder` with `requires Marker[T = T]`, `rule viaH(?x: T, ?t) :- keep(?x, ?t)` passes
`keep` its `Marker[A]` at `T`, and `Holder[T = Int64].viaH(1, ?t)` answers through `Int64`'s.
It holds them at the sort's own parameters, and at an instance built of them (`Self`), not at
another type the clause's typing infers: in `sort Box` with `requires PartialEq[T = T]`, `rule
twin(x: Option[T = Box], y: Option[T = Box]) :- y = x` compares two of ANY box, whose element
is no parameter of the sort, and is refused, as the same rule outside the sort is; at `Option[T
= Self]` it loads, and so does `twin[E](…) :- PartialEq[T = E], y = x`;
a requirement the sort states at another instance, or under two names, is refused at the goal.
A citation fixes the clause's declared type parameters at the citing call's
instantiation, as an operation call's are, and a dictionary it passes is the requirement's,
whatever the value's own type. A requirement at a type no head column reaches, or one no caller passes, is refused at load,
naming the requirement and the type it is open at: over `fact src(1)` and `fact src(true)`,
`rule answer(?r) :- keep(?x, ?r)` and the query `keep(?x, ?r)` are refused, and `keep(1, ?r)`
passes `Int64`'s instance. A query is typed where it is read, as a rule body's goal is, and
its bracket binds what the relation declares: `keep[A = Int64](?x, ?r)` passes `Int64`'s
instance and answers the `Int64` row. A query a program builds as a value is typed when
`KB.execute` reads it, before it runs, and one the typer refuses is reported as
`malformed_query`. A relation's query is typed when the relation is drained, so a condition
`where`, `join` or `fix` adds is decided at the column it reads. A guard `KB.add_guard`
registers is typed when it is checked, as a query is: one the typer refuses blocks the load
that checks it, and a fact asserted under it is rejected. A typed variable in a query reads
as one in a rule head:
`account(?id, ?o, ?b: Int64)` checks `?b`, `anyOf(?c: Colour)` over `rule anyOf(?c) :- true`,
which binds nothing, lists `Colour`'s values, and `?o: Option`, whose type leaves a parameter
unwritten, is refused, as is `?b: String` over an `Int64` column. Its type is checked in the goal
it is written in: at the top of a query it is held to the whole query, as a head's bound is to
the body, and under `not` or in a branch of `|` it types that negand or branch and is held to its
columns, and the typer reads the variable at that type there, as a rule body reads a head
variable at its bound: `PartialEq.eq(?xs: List[Int64], ?ys: List[Int64])` compares at
`List[Int64]`, its operands bound to `nil` or not, where without the types it is refused, nothing
fixing the element (WI-20261124-C6VN0). A variable is read at one type where it is read: two
types written for it at the top of a query, or one inside the goal another types, are refused;
two branches of `|` may each type it. A query a program builds as a value writes a typed
variable with `typed_query(var: ?x, type: T, query: q)`, which is `?x: T` written in `q`: its
goals stand around `q`, and `q` is where it is checked and read. A quantifier's binder, which
ranges over its collection, is refused written with a type. A member with a default body that takes a value of the
carrier owes its spec's instance as a body-less one does, where anything provides the spec: over
`sort Desc { sort T = ?  operation describe(x: T) -> Int64 = 1 }` and `Leaf` providing it at `7`,
`rule via(?x, ?r) :- Desc.describe(?x, ?r)` is refused. A static member with a body (§8.7) owes
none where its spec has no body-less member and no `requires`: `?v <=> Desc.dflt()` over `dflt()
-> Int64 = 2` answers 2. A sort whose every operation has a body and that nothing
provides is a parameterized module, and a call of its member owes only that member's `requires`.
A comparison is read as the next paragraph says.

A call whose arguments' types are known at load is decided there, by its carrier, and
has no condition: `rule cmpInt(?c) :- WeakOrd.compare(1, 5, ?c)` is `Int64`'s own
`compare` whoever cites it, and a carrier that provides no instance is a load error. So is
a requirement of an operation's own `requires` that the call's types fix — its arguments,
a typed head, the parameter's default — as in an operation body: over `d[T = Int64]()
requires Desc[T = T]`, `rule v(?n) :- d(?n)` takes the provider at `Int64`, and is refused
where none provides it. A call of an operation of a sort with abstract values, at a receiver
the clause types at a concrete carrier whose own member answers it, is that member's call, and
its result is of the member's type: over `vs: List[T = Int64]`, `Stream.splitFirst(vs) <=>
some(pair(fst: ?x, snd: ?r))` makes `?r` a `List[T = Int64]`. At a receiver the clause types at
the abstract sort, the result is the spec's: an instance. An
equality (`=`) and a comparison (`<`) are their carrier's members, read as any call is where the clause types it or declares its spec, and refused at a type the clause leaves open and declares nothing for: `rule same(?a, ?b) :- eq(?a, ?b)` is refused, and `rule same[A](?a: A, ?b: A) :- PartialEq[A], eq(?a, ?b)` loads. A call
in a `|` or `&` branch, a negation, a quantifier's body or a discharge's consequent has its
condition there, read beside the goal it is in, which a citation reaches as it reaches one
before the body's own goals. A call under a `lambda`, `let`, `match` or `if` is typed as an
operation body is (below). Where its instance is open and a clause variable carries it, it has
its condition before the goal that holds the form, as a call of that goal has:
`?c <=> (if ?f then WeakOrd.compare(?a, ?b) else 0)` compares by the dictionary its citation
hands, and a `lambda` keeps the dictionary it is built with. Where no provider is at the
carrier, the condition records that none is instead of failing: a branch the form does not take
costs the clause nothing, and the goal fails only where the call runs. A call one of whose
arguments names a variable of the form's own — a `lambda`'s parameter, a `let`'s or a case's
binder — is decided as in an operation body, the variable not existing before the form runs. A requirement no argument carries — at a type
parameter none of the operation's parameters writes — and one at a spec nothing provides are
load errors wherever the call is written, no value being able to derive them: over `mk[B]()
requires WeakOrd[T = B]`, `rule five(?c) :- mk(?c)` is refused, as `mk()` is in an
operation body. The spec nothing provides is the clause's condition where the sort the rule
is written in is that spec or requires it, whose citation supplies it: with nothing providing
`Relatable`, `rule linked(?x, ?y) :- related(?x, ?y)` is refused at namespace level and loads
in `sort Linking { sort T = ?; requires Relatable[T = T] }`. A member of the sort the clause
is written in reads its sort's `requires` as the clause's own, which the citation supplies. A named requirement of that sort is supplied only by what the citation writes, as for a call of the sort's operation (§5.4): a witness, `Ranked[T = Int64, O = Descending].ordered(…)`, or a requirement of the citing declaration by its name, `Ranked[T = A, O = up].ordered(…)` under `requires up: WeakOrd[T = A]`; a citation that writes neither — `Ranked[T = Int64].ordered(…)`, or `Ranked[T = A].ordered(…)` under `requires WeakOrd[T = A]` — is refused, naming the slot.

What a rule variable's type is at load is read off the whole clause, as an operation
body's variables are: one typing over the clause's variables, in any order of its goals,
from every position that declares a type. These are the head's bound; an operation's
parameters and its result, in a value slot and as the result column of `f(a₁…aₙ, ?r)`; a
constructor's fields and its result; an entity goal's fields; a rule goal's columns; and a
field read — each a goal the clause commits to, not one inside a `|` branch, a quantifier's
body or a negation. A parameter that leaves a named slot of its type unwritten is open there
(§5.2), and a position that writes the slot fixes it for the variable: with `byLength() ->
MySet[T = String, O = ByLength]` and `has(s: MySet[T = String], x: String)`, `?s` in `rule
r(?b) :- ?s <=> byLength(), ?b <=> Bulk.has(?s, "aa")` is a `MySet[T = String, O = ByLength]`,
and the call reads `s.O` off it as a body's call reads it off `let s = byLength()`. A rule goal reads the callee's columns as the callee's clauses type
them, the same for a written and an inferred column, fresh at each goal: a column's type is
the join of its clauses', and a tie two clauses make between columns differently is not kept.
A clause holds no type at a column whose variable's only other position is a goal on the
relation itself or on another of its cycle of goals, so a relation that calls itself reads its
columns as one type; a column
whose variable nothing in its clause names is of every type. Over `entity cnt(n: Int64)` with
`bump(c: Cnt) -> Int64`, the dot in
`rule h(?a: Int64, ?x) :- ?x <=> ?a.abs()` is `Int64.abs`, and in `rule g(?x) :- gen(?c),
?x <=> ?c.bump()` over `rule gen(?c) :- ?c <=> cnt(n: 4)` it is `Cnt.bump`; in `rule
r(?p: P, ?x) :- ?y <=> ?p.t, ?x <=> ?y.abs()`, `?y` is the field's type. In the parameter
form a dotted path on a parameter is read on that parameter's value as on its sigil
spelling: `p.t` is the field, and `p.t.abs()` and `(p.t).abs()` the call on it. A dot on a
variable whose type is the one a requirement slot of another variable's type states a spec
at is that spec's member: in `sort Box` with `requires O: WeakOrd[T]`, `?p <=> box(a: ?x, b:
?y), ?c <=> ?x.compare(?y)` types `?p` as `Box[T = t, O = o]` and `?x` as `t`, so the dot is
`WeakOrd.compare(?x, ?y)`, as `a.compare(b)` is in a member of `Box`. The
enclosing sort's parameter a bound names is rigid in the body, as in an operation body. A
variable no position types stays open, and a call at it is dispatched by the value when it
runs. *Not yet read*: a goal on another relation of the clause's own cycle of goals (`ev` and
`od` calling each other) gives its arguments no type.

A position that does not fit what the rest of the clause says of it is a load error, named
by the position: a construction's argument against its field, in a body, a head or a fact; a
rule goal's argument against the callee's column; a head's bound against the body; a call's
result, a result column and a dot's value against the slot they fill; and two positions of
one variable. So is a `domain(?v, T)` goal whose `T` is no type — a lambda, an `if` — wherever
in the clause it stands. The enclosing sort's parameter is rigid in the clause: in `sort Box3[T]`, `rule
pr(?x: Self) :- ?x <=> b3(v: 5)` is refused, `expected T, got Int64`, while `rule pr(?x:
Box3)`, an open slot, loads. A column whose clauses give it no common type is of some type: a
value read from it goes wherever any type is taken, and a demand on it (a call's argument at
a parameter of a stated type, a dot) is refused until a test narrows it: `domain(?v, T)`,
`<=>` against a construction or a literal, or a head's bound. A clause that puts such a value
in its own head column, and types it nowhere else, makes that column of some type too: over
`fact holds(1)` and `fact holds("a")`, `rule anyHolds(?x) :- holds(?x)`. A citation reads a
column of some type at an unknown of its own: over `rule mix(?v) :- isInt(?v)` and `rule
mix(?v) :- isStr(?v)`, `mix.takeN(5).length()` loads, `mix.head.v` returned as an `Int64` is
refused, and an argument there is a filter, so `mix("a")` holds the solutions at `"a"`.

This is the requirement-binding half of proposal 060, as 060.1 revises it. Its typed-head
half is delivered separately, below. §2.2's domain generation is delivered (WI-743), and its VALUE
face for a non-parameterized sort with it (WI-20260911-WT8WG); see the entry
after the typed-head one below. Do not confuse proposal 060 with the unrelated
work item WI-060.

**A type annotation on a relational rule head (proposal 060 §2, WI-742).** A
variable in the head of a rule with a body may carry a type bound, and it means
what the equational form means — "the value's carried type conforms to `T`" —
reached by a different route: the head is stored structurally BARE (so the
discrimination tree indexes it identically) and the annotation compiles, at
typing time, to a `domain(?x, T)` goal PREPENDED to the clause body. That goal
is ordinary — it delays on an unbound operand, wakes by rotation, and
participates like any other — and at run time it only READS the value's carried
type. It is three-valued exactly as the equational form is: it holds where the
carried type conforms, fails that binding where it is refuted, and SUSPENDS
where the variable is still unbound or either side is a type VARIABLE, never
deciding an undecided guard by negation-as-failure. **Only a variable withholds
a verdict** (WI-20260908-PW9A0): the goal RESTRICTS, so a bound with no nominal
head — an arrow, a tuple — is decided like any other determined type rather than
suspended. It used to suspend on those, which handed back as conditional answers
exactly the rows the guard exists to reject. A guard still
undischarged when the search ends leaves its answer CONDITIONAL; it is never
presented as a definite row.

Two consequences follow, and both are the point of running the goal rather than
recording the bound. The relation's declared column type (052) becomes true BY
CONSTRUCTION — the relation only ever yields conforming rows — rather than an
assertion nothing checks. And a clause so guarded satisfies C666A's join rule:
see that entry below.

`rule p(?x: T) :- true` is included, `true` being the empty conjunction (§6.1):
the clause is a clause, and the generated guard becomes its whole body. What
keeps its loud rejection is the **untagged equational** head, which has neither
reader — no rewrite fires it, and it is not a relational clause.

**A closed sort defines its DOMAIN (proposal 060 §2.2, WI-743; the value face,
WI-20260911-WT8WG).** A sort with
constructors already says what its inhabitants are; a typed relational head is
what RANGES over them. The loader derives, from the same constructor list the
induction principle is derived from, one clause of a member relation — "`?x` is
an inhabitant of `T`" — and the typer appends a goal of it to every clause whose
head annotates a variable with such a `T`. So

```
rule colouring(wa: Colour, nt: Colour, sa: Colour) :- wa != nt, wa != sa, nt != sa
```

enumerates, with no generator written down: `sort Colour { entity red, entity
green, entity blue }` is the generator.

The derived relation is the constructor list read EXISTENTIALLY — ONE CLAUSE PER
CONSTRUCTOR, the constructor in the clause's head and each field's own domain filled
in its body — where the induction principle reads the same list universally. It is
the sort's `SortDomain` provision (proposal 060 §2.3, 067):

```
Letter provides SortDomain[T = Letter]                            -- derived
  rule fill(a)
  rule fill(b)
  rule fill(c)
List provides SortDomain[T = List[T = T]] :- SortDomain[T = T]    -- derived
  rule fill(nil)
  rule fill(cons(head: ?h, tail: ?t)) :- fill(?t), SortDomain[T].fill(?h)
Bool provides SortDomain[T = Bool]                                -- derived
  rule fill(true)
  rule fill(false)
```

A primitive whose values are finitely many LITERALS — `Bool` alone — is derived
the same shape, a clause per literal, the literal in the head
(WI-20260911-5TK6B): `rule b(?x: Bool) :- true` answers `true`, then `false`, and a
`List[T = Bool]` spine with free cells fills them. Every other primitive
(`Int64`, `BigInt`, `Float`, `String`) is infinite, and its `fill` is the
conformance check, waiting while its value is unbound.

**The head decides the mode** (WI-20261115-YR3N7). A bound value selects the one
clause its constructor heads, so a typed column CHECKS it and proposes no other
case; an unbound value matches every head, in clause order, and the column
GENERATES. The dictionary a fill call is handed names whose clauses run — the
value never does — and every sub-domain below it comes out of its slots: a
recursive field is handed the same dictionary, a field typed by a parameter the
condition's slot. A type builds a dictionary only where no caller hands one,
never below one, so the sub-domain a caller handed for a rigid `X` is the one
used (below). A DERIVED domain is its sort's own constructors: no sort refines a
sort with constructors (§5.1), so a value another sort's constructor heads is in
none, and an unbound value is filled with the sort's own constructors. A
hand-written or primitive provider's own clauses decide.
`List[T = Bit]` and `List[T = Letter]` are one provision, conditional on the
element's `SortDomain`: the element's domain reaches `fill` as that condition's
sub-dictionary, built from the type a column names or handed in by a citation.
`anthill.kernel.domain` is the conformance guard §2 prepends. So a typed column's
check of a ground value costs what the same domain written by hand, a clause per
constructor, does: a list of `Product(id: Int64, price: Int64)` ten resolution steps
per element, the dictionary a call hands in not read again (WI-20261115-YR3N7; the
derivation first emitted ONE clause whose body was a disjunction over the
constructors, which proposed each of them to a bound value too, 27 steps per element).

**A tuple's domain is the tuples of its components' domains**, in the type's order:
`rule pair(?x: (Colour, Size)) :- true` answers six tuples, `(red, small)` first, and a
field typed `(Colour, Size)` is filled the same way. A bound value is checked by label, as a
tuple is read (§4.5): `(s: small, c: red)` is a member of `(c: Colour, s: Size)`. A
component of a type with no cases keeps the conformance guard, as a field of that type does.

**Finiteness is not a condition.** It decides only whether the stream ENDS. A
closed sort with a recursive constructor has a fair, lazy, INFINITE domain
(`takeN` reads the rows within the search's limits; a drain past them raises
`search_truncated`, §5.2, §8.3), and fairness comes from SIZE
(WI-20260911-09E6M): a `fill` not asked inside another's round generates in
ROUNDS, the k-th yielding every member built of k constructors with fields — a nullary
constructor, a primitive's value, a tuple and a part already bound cost nothing
— so each member comes out once, in the round of its size, and a round that cut
nothing short ends the stream (a finite domain ends; `Colour` is one round). One
round spans the whole value: the two infinite fields of `node(l: Tree, r: Tree)`,
the components of a tuple and the holes of a bound value (`[?, ?]` at
`List[T = Tree]`) share it, and so do a clause's typed columns written one
after another (`rule pair(a: Tree, b: Tree)`), so a free `Tree` reaches
`node(node(leaf, leaf), leaf)` in the round of size 2, which clause order alone
never did. A fill that WAITS inside a round — its condition's type not pinned
yet — generates after the round ends: complete, but not fair against it. The fill's clause
order — base constructors before recursive ones, and inside a case the recursive
fields before the others — orders the members of ONE size, so a free
`List[T = Letter]` comes out `[]`, `[a]`, `[b]`, `[c]`, `[a, a]`, `[b, a]`, ….
A cut that commits past a fill commits its later rounds away. A bound value is
checked in round 0, and a ground check costs per element what the same domain
written a clause per constructor does. Only a sort with NO cases (an infinite
primitive such as `String`, an abstract sort, a spec) keeps §2's ladder: delay,
re-ask on binding, flounder loudly at the end.

**The generated goal is APPENDED, where §2's conformance guard is prepended**,
and the two placements are not interchangeable: a generator ahead of the written
body enumerates a recursive type forever before the body can prune it. The
conformance guard stays, and is what a sort with no domain has.

**A typed column is checked where its value enters the typed program,
not again inside it** (WI-20261124-YFD7F). A goal of a rule body hands
each typed column of its callee that has a domain either the column's
dictionary — the callee checks and fills its argument as above — or that
dictionary with the caller's evidence that the argument conforms, and the
callee then runs neither the column's guard nor its fill. The caller has
that evidence for an argument it has ESTABLISHED at the column's type: one
of its own typed columns that has a fill; a part of one destructured by a
`<=>` on the way to the goal — a conjunct of the clause, or of the branch
of `|` the goal is in — at its field's type (`?t` of
`?l <=> cons(head: ?, tail: ?t)`, `?l` a `List[T = Int64]`, is a
`List[T = Int64]`); or a literal. The type is the one the caller's CHECK
established, never the goal's own unification, and it must be the callee's
column type: ground, or, in a goal of the clause's own relation reaching
the clause itself, the column's own type at its own variables. So the
caller's check covers the value — or its caller's, where it was trusted in
turn — down to a goal handed none: a query's, a host's, a citation's. A
value from outside is checked once, where it enters, and its holes are
filled there: `rule outerPair(?l: List[T = Bool]) :- pair(?l)` answers
`pair`'s four lists, filled by `outerPair`'s fill. `memT(?x: Int64,
?l: List[T = Int64])`'s recursion on its own tail walks the list once —
n steps where it took n². A goal under a negation or a quantifier, and
every goal of a clause that holds a cut, is handed the plain dictionary:
the cut would commit past the cells a trusted callee's fill no longer
fills before it.

**`<Sort>.domain` is the VALUE face of the same relation** — the sort's domain
cited by name, as an ordinary `Relation` (proposal 052). It is DERIVED beside the
clause above, in the sort's own scope, the way `<Sort>.induction` is; the author
writes no domain expression at either face:

```
Colour.domain(?x)  ==  domain_member(?x, Colour)

Colour.domain            -- Relation[T = (x: Colour), E = {Error}]
Colour.domain.takeN(5)   -- three rows, every one definite
Colour.domain.where(lambda c -> eq(c.x, red()))
```

Its column is typed at the sort, so `Colour.domain.head.x` is a `Colour`. An
infinite domain is a lazy stream like any other (`Nat.domain.takeN(4)` is `z`,
`s(z)`, `s(s(z))`, `s(s(s(z)))`); a `Relation` has no full drain to flounder in.

**`<Sort>.domain` is superseded by `SortDomain[T].fill`** (proposal 060 §2.3,
2026-11-02). It still answers — `List[T = Letter].domain` through the dictionary its
bracket builds; bare `List.domain` is refused — but a domain wanted as a value is a
typed rule cited by name (`rule colours(?x: Colour) :- true`, then
`colours.takeN(5)`), which also reaches the domain of a type variable. `Bool`,
derived after the decision, has no `.domain` at all (user, 2026-11-27): every
fill reaches its clauses through the dictionary, and `Bool.domain` names nothing,
refused at load as a goal and as a citation.

**Any sort may write its own `domain`**, as a relation `domain(?x)` in the sort's
body, and it then REPLACES the derivation for that sort — today's wrapper pattern
(a `Palette` sort plus three facts) is a hand-written domain the language gave no
name. A written `domain` IS the value face, and the kernel's 2-ary form forwards
to it. It is DOMAIN-DEFINING, not a generator hint: where a sort defines its
domain, BOTH modes read it, so a value that conforms to the sort but is not a
member is REFUTED. A `domain` in a sort's scope that is not a relation of that
shape — an operation, a const — is not the sort's domain and changes nothing; a
sort in that position has a domain and no `.domain` to cite it by. (A FIELD named
`domain` is not such a case: a field is reached through its entity, so
`Address.domain` the relation and `addr.domain` the field coexist.) A rule-local
narrowing ("this rule's `x` ranges over a subset") stays an ordinary body goal, as
today.

**Not yet:** an ABSTRACT `T` (a type-variable bound introduced by the rule's own
bracket) does not enumerate — nothing is derived for a spec, so the bound keeps
§2's delay. Reaching the caller's instantiation needs `domain` to be a member of a
kernel finiteness spec and a dictionary channel that carries a RELATION
(WI-20260909-NAR1X).

A bound that is a TYPE VARIABLE — `rule el(?x: T) :- true` inside `sort Wrap[T]`
— names no sort, so its domain is an implicit parameter of the clause: a
`SortDomain[T = T]` dictionary, where `anthill.reflect.SortDomain` is the kernel
spec whose member is a sort's `fill` (through `Fillable`, proposal 067) and whose
instances the loader derives for every sort with one. A citation fills it from its
caller's evidence —
`operation countAt[X]() requires SortDomain[T = X] = Wrap[T = X].el.takeN(5).length()`
counts `Colour`'s three values under `countAt[X = Colour]()` — and with `?x` bound
the clause reads it off the value's type; with neither, the bound keeps §2's
ladder (WI-20260911-5G28A). Inside `countAt` the `X` is RIGID — a name, not a
domain — so the dictionary is the only thing that knows `X`'s domain, and it is
threaded whole: the citation routes the clause's read to `countAt`'s slot, the
read hands it to its provider's clauses, and a clause hands it on unchanged to a
recursive field and its condition's sub-dictionary to a field typed by a
parameter. So `countAt[X = Wrap[T = Colour]]()` counts three, `wrap(red)`,
`wrap(green)`, `wrap(blue)`: `Wrap`'s clause `fill(wrap(v: ?v))` fills `?v`
through `Colour`'s dictionary, `Wrap`'s condition (proposal 060 §2.3, "How `fill`
is threaded").

**The parameter form (proposal 060 §2.1).** In the head of the predicate a rule
DEFINES, `name: Type` introduces a typed clause variable with no `?` sigil:

```
rule adult(name: String, age: Int64) :- person(name: name, age: age), gte(age, 18)
```

which is the same rule as `rule adult(?name: String, ?age: Int64) :- …`. This is
the notation the language already uses at its other declaration site —
`operation f(a: Int, b: Int) = a + b` introduces `a` and `b` sigil-free — and 052
says a rule IS such an operation, so a rule head's parameter list is that same
form rather than a new convention. The introduced names are clause-scoped and
referenced bare in the body, and they SHADOW a same-named symbol in scope. The
schema follows the parameter list: `adult : Relation[(name: String, age: Int64)]`,
names and types alike.

A parameter is a COLUMN, and it holds the position it is WRITTEN in, so
`rule g(x: Red, ?d)` is `g`'s first column and `rule g(?d, x: Red)` is its
second. Parameters and sigil variables may therefore be interleaved freely. A
named argument that is NOT a parameter takes no column at all and keeps its key
where it stands (`rule mixed(from: ?a, x: Red)` is one column, `x`, plus the key
`from:`).

A parameter NAME denotes one clause variable for the WHOLE rule, not per head:
a multi-head rule's heads share one body, so `rule twin: aa(x: Red, ?d), bb(?d,
x: Red) :- …` reads one `x` in both heads, exactly as the `?x` spelling does.

Only a `(…)` ARGUMENT LIST carries parameters. A `[…]` BRACKET is a type
application, so `T = Red` inside one is the type ARGUMENT it has always been, not a
column named `T`, and `rule Spec[T = Red] :- …` is a sort's type application at a head,
a load error (§5.1).

The form reaches every head that has one, not only a relational clause's head
atom (WI-20260910-7NBZX):

- **An equational head** reclassifies its LHS — for the whole equality family,
  a guarded `=` included, since which connective encloses the annotation decides
  only what is done with the bound afterwards. So `rule pk: pick(a: Red, ?b) <=>
  7 @[simp]` fires exactly as `pick(?a: Red, ?b)` does, an untagged spelling of
  either is refused alike (an untagged equation has no reader for the bound), and
  a `===` head defines nothing in either spelling. The RHS may read a parameter
  bare, as it may read a sigil variable.
- **A body-less RELATIONAL head** — a plain `rule f(…)` with no body and no
  connective, which under 061 DECLARES the predicate — is refused in both
  spellings: a declaration stores no clause for the bound's one enforcer to run
  in (see the `?x: T` entry above), so `rule f(?d, x: Red)` is refused just as
  `rule f(?d, ?x: Red)` is. Write `:- true` to make it a clause. **It stays
  refused now that a closed sort generates** (WI-743), and 061 is the reason: the
  shape DECLARES the predicate, and a declaration that also enumerated would
  assert a row of every inhabitant of every annotated column merely by saying what
  the predicate's schema is. The two readings cannot share one spelling, and the
  clause reading already has one. (An equation
  head is body-less too and is NOT what this refuses — it has the rewrite reader,
  per the bullet above.) A declaration that claims no bound is unaffected, and so
  is a named argument that is not a parameter (`rule reaches(from: ?a)`).

The reclassification is decided by the head's RESOLVED CATEGORY, never by case:
an ENTITY-CONSTRUCTOR head keeps its named arguments untouched (`fact
palette(c: red())` is unchanged, and entities are commonly lowercase). It also
requires the argument to actually be `name: Type` — a named argument whose value
is a variable or a datum (`rule reaches(from: ?a, to: ?b)`) stays a named
argument. A constructor's name after the `:`, or a bracket applying it, is the
constructor's type (§8.2): `rule p(c: Colour.red)` is `rule p(?c: Colour.red)`,
and `rule p(b: Buf.buf[T = Int64])` is `rule p(?b: Buf.buf[T = Int64])`; a call
builds a value, so `c: red()` is a datum. Everywhere outside such a head,
`name: Type` stays a named argument: a sort is a legal argument VALUE (055), so
`f(kind: Int64)` passes the type as data.

An unresolved bare name in a head stays what it has always been — a **symbolic
constant**, not an implicit variable and not an error. `fact q(alpha, beta)`
beside `rule p(alpha, ?y) :- q(alpha, ?y)` works because both spellings of
`alpha` denote one unresolved name and unify. So this form's typo — a parameter
written without its type — reads as a constant column rather than as a variable:
a different meaning, not a dead clause. (In an argument of an operation's `requires` or
`ensures` clause such a name is refused instead, §5.4.)

The written type may be a bare name, a qualified path, or a parameterized
application (`c: Colour`, `c: lib.Colour`, `xs: List[T = Int64]`) — the same
three the `?x: T` spelling accepts, since the two lower to one internal form.

**Forms:**

```
-- Derivation rule (Horn), backward and forward forms:
rule ancestor(?X, ?Z) :- parent(?X, ?Y), ancestor(?Y, ?Z)
rule parent(?X, ?Y), ancestor(?Y, ?Z) -: ancestor(?X, ?Z)

-- Ground assertion: a clause with the EMPTY BODY. `fact` is its short spelling;
-- a body-less `rule parent("alice", "bob")` DECLARES the predicate instead (§5.3).
rule parent("alice", "bob") :- true
fact parent("alice", "bob")

-- Predicate declaration (proposal 061): no body, asserts nothing
rule ancestor(?X, ?Z)

-- Denial / integrity constraint, backward and forward:
rule non_negative: ⊥ :- balance(?a, ?b), lt(?b, 0)
rule non_negative: balance(?a, ?b), lt(?b, 0) -: ⊥

-- Positive theorem — the head IS the conclusion:
rule lower_bound:
  reachable_real(?l, ?f), position_distance(?d, ?l, ?f),
  DistanceBounds(d_min: ?d_min, d_max: ?_)
  -: gte(?d, ?d_min)

-- Same theorem, backward form:
rule lower_bound: gte(?d, ?d_min)
  :- reachable_real(?l, ?f), position_distance(?d, ?l, ?f),
     DistanceBounds(d_min: ?d_min, d_max: ?_)
```

**A head is an atom.** Each head in a `rule`'s head list is a *conclusion* — an application, a name, or a connective term (`<=>`, `:-`-free relational forms) — or the denial `⊥`. A bare **literal** (`42`, `"s"`, `true`, `[…]`, `{…}`, `(…)`) is refused **when the file is converted** (parse time, not load — `convert_rule_heads`): it denotes a **value**, and a value is not a proposition. The same holds for a `fact`'s term, a fact being a rule with an empty body. Literals are legal *inside* a conclusion (`p(42)`, `f(?x) <=> 42`); only its own outermost shape is constrained. A `let` binding and a cut `!` are refused for the same reason — they are body goals, and heads and bodies share one grammar.

**A rule-introduced functor is scoped where it is written (WI-894).** A rule head that names something no enclosing scope defines *introduces* that name, and the name belongs to the scope the rule is **written in** — the sort when written inside a sort, the namespace when written at namespace level. This is the rule `operation`, `entity` and `const` already follow; a rule functor is not an exception to it. Consequently two sorts may each define a `pick` by their own laws, and each sort's calls reach its own; there is no global rule namespace for them to collapse into. The name a rule introduces is the **conclusion's own** functor, except for an equation (`lhs = rhs` / `lhs <=> rhs`), where the head functor is the *connective* and the introduced name is the **LHS head** — `rule ite(true, ?t, ?_) = ?t` introduces `ite`, never `eq`. An **equation is bodyless** (§8.3), so `f(?x) = ?y :- guard` is a predicate rule whose head names the connective, not a definition of `f`. A head is an equation because the **infix operator wrote it**, never because of how its functor is spelled (WI-948): `eq` and `unify` are the names the `=` / `<=>` desugar mints, but they are also ordinary identifiers, so a head written as a *call* — `rule eq(?a, ?b)` — is a 2-ary predicate head whose subject is itself. (`===`/`struct_eq` is *not* on that list at all — it is a test, not a defining connective, and a `===` head with no body goals is refused; WI-1090, above. It is still an infix connective for every question about the head's **shape**: a `[T]` introducer rides on its LHS operand exactly as on an equation's.) Reading a connective head as an equation when it is a written call instead makes its first **argument** the subject, which is both a wrong name to introduce and the wrong place to look for a head's `[T]` introducer. This settles *what the loader reads*, not whether such a rule runs: every connective spelling is reserved vocabulary, so the head **resolves** rather than declares (below), and an ordinary predicate clause joins the connective's own symbol and participates in SLD beside any native handler (WI-899). Three shapes introduce nothing. A conclusion whose outermost form the parser *desugared* — `?x.m(?y)`, `?x.f`, `?a + ?b`, in either an equational or a predicate head — carries the desugar's functor, not the rule's. A **qualified** subject (`rule String.isEmpty(?s) <=> …`) *references* an existing name rather than introducing one. And a name that **already denotes something at that scope** is never captured, in an equational *or* a predicate head: `rule cons(?h, ?t) <=> ?h` states a law about `List.cons`, and minting a scope-local `cons` would silently repoint every bare `cons` in that scope at a different function (the same reason an `eq`/`unify` connective head never mints `<ns>.eq` — WI-530). **The whole enumeration, and where it is kept** (WI-20260821-RDGQC): the three above are the ones an author is likely to write on purpose, and the loader refuses two more on SHAPE — a **body-less** rule with **several heads** (a body-less rule DECLARES, and a declaration declares one predicate), and a head that is not an application at all (a `⊥` denial, a bare variable `rule ?x`) names nothing to introduce. Those five are one type in the loader, `NoIntroduction`, so the verdict and the sentence the author is shown cannot describe different rules; they used to be two walks, and did. A multi-head rule **with a body** is not on the list: it is N clauses (§5.3), so each head asks the question on its own and gets the answer its single-head rule `Hᵢ :- B` would — introducing at the scope the rule is written in, joining what its name already denotes (WI-20260908-NE0E4). It used to introduce nothing, and each head then fell to one global intern: two sorts that each wrote `rule law: aa, bb :- …` shared one `aa`, and a reader in one sort answered from the other's clause. A **fact** head asks the same question and gets the same answers: `fact H` **is** `rule H :- true` (§6.1), one clause written two ways, so its head declares its predicate at the scope it is written in exactly as the `rule` spelling does. It did not always — a fact head declared nothing, which made one clause into two programs depending on the keyword — and closing that is WI-20260821-RDGQC. A head inside a host `provides Carrier language L … end` block asks the same question in the CARRIER'S scope (WI-20260821-TTHRK), matching the scope where §10.2 already puts its clause: two carriers whose blocks introduce `pick` therefore declare two predicates, `CarrierA.pick` and `CarrierB.pick`, rather than sharing one uncitable global. The rule's label, and the predicate a body-less rule there declares, are defined in that scope too. `wi_rdgqc_head_introduction_census_test` drives all of them and is where the list is complete.

**What an introduced name denotes (WI-898).** The two head shapes introduce two different *kinds* of name, and only one of them is a relation. A **predicate** head's functor owns its clauses — they are indexed under it — so the name denotes a relation, and the citation forms run it. An **equation**'s subject owns none: the stored clause is headed by the `eq`/`unify` *connective*, so the name denotes a function *defined by rewriting*, with neither a relational nor a value reading of its own. A citation of it is answered by a `@[simp]` clause firing before dispatch (§5.3) or it is **refused** — and the refusal names which failure it was, because they call for different repairs: defining equations that carry no `@[simp]` tag and so can never fire, tagged clauses none of whose left-hand patterns matched the citation, or no live clause at all. Before WI-898 the two shapes shared one kind, so the relation reader answered for both: it found zero clauses under an equation functor and reported a name that resolved perfectly well as *unresolved*. Whether a name denotes a relation is decided by the **clause index**, not by the head shape alone — so a name a scope writes in **both** shapes is a relation whichever rule comes first: a predicate clause is indexed under it, and which rule sits higher in the file does not enter into it.

**A rule head functor is resolved, not declared (WI-896).** Whether a head *defines* a new predicate or *concludes about* an existing one is decided by **name resolution**, exactly as in any other position: the functor runs the ordinary ladder — enclosing scope, imports, then the implicit prelude — and the rule contributes a clause to whatever it lands on. Only when the ladder finds **nothing** does the rule introduce the name, scoped where it is written (above). So `rule bound: gte(?x, 3.0) :- gte(?x, 5.0)` is a lemma about `PartialOrd.gte` because `gte` *resolves*, and its unlabeled twin is the same lemma for the same reason. To introduce a name that already resolves, **declare** it — a local `operation gte(…)` is found before the fallback tier, and the rule then binds to that declaration. That route is open for **every** name since WI-20260825-KD9SW: a free-standing `operation gte(…)` used to be refused (§5.1 *One spec operation, one symbol*, now withdrawn) because it would shadow the tier a minted `>=` resolved through, and a minted operator carries its own address now, so it shadows nothing. Note the consequence for THIS paragraph's example: with the tier gone, a bare `gte` reaches `PartialOrd.gte` only where an **import** puts it in scope — so whether such a rule is a lemma about the spec operation or introduces a new predicate is now the import's answer, not the tier's.

**An unguarded predicate head may not join through a whole-scope non-enclosing edge (C666A).** Resolution still decides which predicate a head denotes, but reaching a declared `Goal` *only* through `requires`, a conversion-style `provides`, or a wildcard import does not opt this clause into that predicate: the loader refuses the head and names both its writing scope and the qualified target. A local declaration, a predicate imported **by name** (`import lib.{p}` / its plain-name equivalent), or the lexical enclosing chain is an explicit owner and remains admissible. An ordinary source body is not the missing guard. The admissible non-enclosing form is proposal 060's generated, carrier-selecting `domain(?x, T)` guard (WI-742): a head written inside `sort A` whose annotation names `A` — the sort whose edge exposed the predicate — may join, because the guard keeps that clause to `A`-carried values. The admission is that predicate and not "the head is annotated": an annotation naming some other sort selects nothing about `A` and stays refused, and a wildcard-import join stays refused however it is annotated, a namespace being no carrier at all.

**And an undeclared head declares AT THE SCOPE IT IS WRITTEN IN (WI-20260822-845G7).** "Only when the ladder finds nothing" once needed a *when*, because this was the one position whose own answers changed the table it reads: every other name is defined before any name is resolved (the WI-321 cross-file invariant), while a rule head was *introduced* during the same pass that decided it. Asked against the scanned prefix, textual order decided the program — measured, `rule p(1)` beside `sort Rec { rule p(2) }` loaded as **one** predicate with two clauses when the namespace-level rule was written first and as **two** predicates when it was written second, and the same pair across two files split on whichever file the loader reached first. WI-980 closed that by asking whether some scope this one can *see* already introduces the name, resolved through a non-monotone fixpoint over the finished program. 061 then made a predicate **declared** rather than discovered, and 845G7 measured what was left for the fixpoint to do: over the whole corpus and every test fixture, **234,078** head decisions, of which **233,917** were "introduce here", **161** were "join another scope's head" — every one of those in a fixture written to exercise the fixpoint — and **zero** in the shipped corpus. It computed a constant, so it is gone, and the *when* dissolves with it:

> A rule head whose functor **resolves** is a clause of what it resolves to. One that resolves to **nothing** declares its predicate at the scope it is **written in** — never anywhere else. Nothing is asked about any other head, so no order can enter.

This reaches **every** head shape, an equation's subject included. 061 puts equations outside the *declaration* rule — their clauses index under the connective, so the subject owns none — but not outside this one: measured, exempting them silently split `zeq { rule f(true) <=> 1 @[simp]; sort Rec { rule f(false) <=> 2 @[simp] } }` into two symbols where it had been one, which is the hazard the refusal below exists for, permitted for half the shapes.

**A scope-local head may not capture a sibling file's imported head (WI-20260821-JR7BB).** Imports are **file-local**, while a declaration belongs to **every** file that reopens its scope. Consequently, if file A imports `lib.{p}` and writes `rule p(…)`, while file B reopens the same scope without that import and writes another undeclared `rule p(…)`, their frozen pre-declaration answers disagree: A's head **denotes** `lib.p`, while B's head would **introduce** the local `p`. Minting B's local is not a harmless completion — locals precede imports, so it would silently retarget A's unchanged clause from `lib.p` to the new local. The loader therefore refuses this mixed answer and names both the importing and introducing files. It does not carry A's old answer only into clause placement: that would let the same bare `p` mean one thing in A's head and another in its body. Make the ownership explicit instead: qualify the foreign head, import it by name in every contributing file, or explicitly declare the local predicate and qualify the foreign contribution. A selective import and its contribution in one file remain valid when no sibling asks to mint the local; so does an ordinary import such as `Bool.{ite}` with no competing head.

**But an equation's subject may not resolve to another scope's PREDICATE (WI-20260821-D0EXD).** "A clause of what it resolves to" is only coherent for an equation where what it lands on is a thing equations *define* — an `operation`, or another equation's subject. A rule-introduced predicate is neither: an equation's clauses index under the `eq`/`unify` connective and never under its subject (WI-898), so the equation does not become a clause of the predicate — the subject merely points at it, and the equation-defined operation the writing scope meant to name **ceases to exist there**. Measured, two arms one token apart with the sort body identical in both: `qlib { rule f(2); sort Rec { entity r(n: Int64); rule f() <=> 1 @[simp] } }` left `qlib.Rec.f` **absent** — `Rec.f()` was *"unknown functor"* while `f()` under `import qlib.*` answered `Int(1)` — and renaming the declaration to `rule other(2)` gave the exact mirror. Both loaded and nothing was reported, so a caller was right in exactly one of two programs that differ by a rename elsewhere. Such a subject is now a **load error** naming the scope losing the operation and the scope declaring the predicate, and prescribing the two repairs that are driven: an `operation` in the predicate's scope, which *is* the declaration of an equation-defined name, or a body-less `rule` in the equation's own scope, which says the two are separate things that share a spelling.

What the subject may not name is a **relation** rather than a predicate specifically: a rule's operation name is its label else its head functor ([052](proposals/052-rules-as-stream-valued-operations.md) §"Naming the relation"), so a labelled rule's own name is the same category error one spelling over — measured, `lc1 { rule f: p(?x) :- q(?x) … }` beside `lc2 { import lc1.*; rule f(true) <=> 7 @[simp] }` loaded clean with `lc2.f` absent and the citation answering `Int(7)` out of `lc1`'s label.

`<global>` is not a party to it **as a target**, and only as a target — the exclusion the visibility error below takes, on its own reason: nobody opts into the scope every file shares, so a namespace's equation must not be answerable for what a namespace-less file happens to spell. Measured before the exclusion, a top-level `rule f(?x)` beside `namespace pg { rule f(true) <=> 7 @[simp] }` was a load error naming `<global>` and prescribing a declaration there, while the predicate spelling of the same pair loaded clean. That argument is **directional**: a `<global>` head reaches a namespace's name only through an import it wrote, so it opted in exactly as any namespace does, and taking the exclusion both ways left the defect live in that half — a namespace-less file writing `import pgz.*` and an equation defined `pgz`'s predicate, visible as `Int(7)` to a third namespace that never saw the file. The target-side exclusion used to cost a silence — a `<global>` predicate absorbed a namespace's equation subject and nothing said so — and since WI-20260821-HSG31 it costs nothing: a subject written inside a namespace never resolves to a `<global>` declaration at all ("`<global>` is not a party to any of it", below), so it defines its own operation at the namespace. Measured before, `rule f(?x)` at top level beside `namespace pg { rule f(true) <=> 7 @[simp] }` left `pg.f` absent, so a third namespace's `pg.f(true)` was *"unknown functor"*; it now answers `Int(7)`.

It is **refused rather than split**, because the language already refuses this pair wherever neither side is minted before the head pass reads the table: `zi { rule f(true) <=> 7 @[simp] }` beside `zj { import zi.*; rule f(1) :- true }` is the visibility error below, since both heads introduce. A 061 **declaration** is minted in pass 1, so it is the one shape that arrives already denoting — a hole in that refusal rather than a second question. And it is stated over **another** scope's predicate, on that refusal's own principle: the shadow itself is not the defect, inventing it is. `sort Rec { rule f(?y); rule f() <=> 1 @[simp] }` is one author writing both in one place, the name carries both roles, and it answers — driven, `Rec.f(false)` = `Int(2)`. Census over the whole corpus and every fixture, instrumenting the head pass with the resolved symbol's kinds: **643,866** heads that denote, of which **516,224** are an equation subject on an `operation` and **12** on another equation's subject, **63,915** a predicate head on a predicate and **63,654** on an operation — against **4** an equation subject on a predicate, every one of them in a fixture written for the visibility refusal itself. Zero in the shipped corpus. The remaining **57** land on a kind this rule does not reach and are named rather than left as a gap in the arithmetic: 30 a predicate head on a nested sort's constructor, 16 an equation subject on an **entity**, 6 a predicate head on an entity, 2 on a name that is both a predicate and a sort, 2 on one that is both a predicate and an operation, 1 on a namespace. The 16 are the class this rule admits in silence — whether an equation may define an entity constructor is a separate question from whether it may define a relation, and it is not answered here.

One consequence lands on the visibility error's own text: a body-less `rule` in the named owner does **not** collect an equation subject written in another scope, since such a subject is exactly what this rule refuses. Where one of the colliding heads is a subject written outside the named owner, that message prescribes an `operation` there instead — measured by taking its old advice, which traded one refusal for the other.

**Two scopes that can see each other may not both introduce one name (845G7).** The rule above is total and order-free, but it makes a second scope's same-named head a **shadow** rather than a clause — a scope's own name beats what it imports or inherits, because `resolve_in_scope` reads `locals` and returns before consulting any import or parent. Measured with a paired control: `mA { import mB.*; rule p(1) :- true; rule usesp(?x) :- p(?x) }` beside `mB { import mA.*; rule p(2) :- true }` answers `usesp(1)`=1 and `usesp(2)`=**0**, while the same `mA` with no `p` of its own answers 0 and **1** — so the import works, and the local is what killed it. The **shadow itself is not the defect; inventing it is.** An author who *writes* `rule p(?x)` in `mA` gets exactly this and should. So a name introduced at two scopes either of which can reach the other is a **load error**, naming them and naming both repairs: one body-less `rule p(…)` in the scope that owns it, plus a named import of that predicate in every non-enclosing contributor, makes the others' heads its clauses; one declaration in **each** scope says they are separate predicates. Enclosing contributors need no import. Where one existing scope is reachable from every head the message names it as the minimal-change owner; where none is, it says so rather than inventing one. Which place that is, and why the obvious reading of it is wrong, is below.

It is stated over **visibility**, not over files, and that is a deliberate departure from 059 §Definitions' file unit. The file boundary answers *"a predicate assembled by two parties that never agreed on it"*; this is a different hazard, and one author writing `demo { rule p(1) :- true; sort Rec { rule p(2) :- true } }` in one file is not two parties — they are one party who would otherwise silently get two predicates where the language used to give one. Corpus cost of the wider rule, measured: **zero**, the same as the narrow one. Two scopes that *cannot* reach each other are untouched: unrelated namespaces sharing a short name are two ordinary predicates, which is the overwhelmingly common case and what the rule must not disturb.

**A predicate is DECLARED, not discovered ([proposal 061](proposals/061-rule-declarations.md)).** A rule with no body **declares** its head's predicate (§5.3) and asserts nothing, and its name is minted in the pass that defines every other name — so a head has something to land on, put there like every `sort`, `operation` and `const`, and the WI-321 invariant covers predicates too. Nothing about resolution changes: the head runs the ordinary ladder and contributes a clause to whatever it lands on. This is also the form §WI-896's own remedy always assumed — before it, the only way to declare a predicate name was a body-less `operation`, which drags in a signature and membership of the dispatch surface ([059](proposals/059-secondary-entries.md) §Definitions: the dispatch surface of `X` is exactly the operations). A declaration is **not** on the dispatch surface and has no return type; whether the name it declares is citable as a `Relation[T]` value is decided at the reader, from the clause index, exactly as it is for a rule-introduced name today (§8.7, [052](proposals/052-rules-as-stream-valued-operations.md) OQ2).

**Auto-declaration, and where it stops (061, narrowed by 845G7).** Requiring a declaration for every predicate would be a migration for no gain in the common case, so:

> A predicate whose heads are all written at **one scope** in **one file** is auto-declared there. Heads at more than one scope are the visibility error above; heads in more than one file must be declared explicitly, and without a declaration are a load error naming the files.

The **file** is the unit for the second half for 059 §Definitions' own reason: what that rule guards against is a predicate "assembled by two parties that never agreed on it", and two blocks in one file are one author making one edit — a file boundary is the smallest place where *two parties* is real. It is also the unit `import` already uses, since an import resolves only in the file it is written in (WI-995). Corpus census over stdlib + `anthill-stl` + `examples/github-todo`: **102** predicates carry rule heads, every one has its heads in exactly one file, and none spans two scopes — so neither half refuses anything that exists.

What the file rule removes is every **cross-file absorption**: a sibling file's head moving another file's clause, a mutual-import cycle picking an owner by file order, one pair at one address giving two different programs. Under 845G7 none of those is even representable — a head never moves — and what remains of them is the two refusals above.

It is a **whole-program property**, and that is a real cost rather than an oversight: a predicate becomes "multi-file" when someone adds a second file, so an edit in one place can require a declaration somewhere else. This is the same discomfort 059 records for secondary entries — a namespace becomes a secondary entry because someone else declared a sort at its address — and it is recorded here rather than discovered.

**Inside a SECONDARY ENTRY the two rules above are not the whole story** (§5.1, proposal 059 R3). A `namespace X` at the address of a sort declares into `X`'s own scope, so its rules would otherwise be ordinary clauses of `X`'s predicates. They are admitted only when the head **introduces** and when **one entry writes every clause** of it — and the declaration form is refused there outright, a declaration being exactly what lets clauses spread past one entry. Where R3 refuses a predicate, the multi-file report above is suppressed: its repair is the declaration R3 forbids, so printing both would prescribe a repair the other error refuses.

**A declaration and an explicit path are what join scopes.** `demo { rule p(?x); rule p(1) :- true; sort Rec { rule p(2) :- true } }` is **one** predicate with two clauses, because `Rec`'s head reaches `p` through its lexical enclosing scope. That head declares nothing at `Rec`, so `demo.Rec.p` is not a name and a citation of it, `import demo.Rec.{p}` or `demo.Rec.p(?x)`, is refused, also when the declaration at `demo` is written in another file. Across a non-enclosing boundary, the corresponding opt-in is a named import of the declared predicate; `requires`, conversion-style `provides`, and wildcard import open whole scopes and are insufficient on their own (C666A, above). Wanting a separate predicate, or a `Rec.p` that others can cite, is §WI-896's case — declare it locally, or write it somewhere else. Without any declaration the pair is the visibility error, because nothing in the text says which of the two readings was meant. The **file** rule still applies on top: two files' clauses explicitly joined at one declared predicate are fine; two files' clauses at an *undeclared* one are not.

The difference between an **absent** predicate and an **empty** one matters to anyone reading the KB: an empty predicate answers a goal with zero solutions, while an absent one is a name nothing resolves. A declaration produces exactly the first — `anthill.logic.Constructive`'s axioms are declarations, so they are named symbols with no clauses (their file says so: they exist so a `proof … :- modus_ponens, …` hint block can reference them, and the `-:` pass will read them as schemas rather than facts).

**`<global>` is not a party to any of it** (WI-980, kept by 845G7). It is the one scope nobody opts into — a namespace-less file's heads land there without naming it — so it takes the one exception in this section. Such a head **introduces** its name there, exactly as the `**Forms:**` block above and `examples/classic-mini/ancestor` are written; but a head written *inside* a namespace **never resolves to a name whose only home is `<global>`**, whatever kind of name it is — a `sort`, an `operation`, a `const`, a 061 declaration or another head — so a name at `<global>` can neither absorb one nor refuse one (WI-20260821-HSG31). Such a head reads the ladder with `<global>`'s own declarations removed and, where nothing else answers, declares at the scope it is written in, exactly as the total rule above says; once minted, that local is what every reference in the namespace reads, so the head and the references agree.

The rule is about the **scope**, not about how the name got there, and it was not always stated that way. WI-980 enforced it for a `<global>` rule *head* only, so the same harm was one respelling away: a `<global>` declaration is defined in pass 1, the namespace's head resolved to it, and the namespace's predicate ceased to exist. Measured before the widening, one namespace-less file declaring `operation type_compatible(a: Int64, b: Int64) -> Int64 = 1` — or `sort type_compatible …` — left `anthill.reflect.typing.type_compatible` **absent** with its five stdlib clauses on the user's name, loading clean, while `rule type_compatible(1, 2) :- true` left it intact. The stdlib predicate now survives every spelling.

What the rule does **not** reach, each deliberately:

- **A namespace-less file's own sorts and operations.** They are not inside a namespace, so their heads join a top-level declaration through the enclosing chain, the same as `demo { rule p(?x); sort Rec { rule p(2) :- true } }` joins inside one.
- **References.** A body goal, a type or a call written in a namespace reads the full ladder, so top-level code stays usable from inside a namespace.
- **An explicit path.** A dotted head names its target, and naming it is an opt-in.
- **An ambiguity.** Where a namespace reaches the name both at `<global>` and through another parent (`import nd.*`), the head does not quietly pick a side: the namespace's own references to that name are ambiguous too, and an ambiguity is reported at the reference (WI-900).

**What it costs** is a way to contribute: a head inside a namespace can no longer add clauses to a top-level predicate by writing its bare name, and there is no opt-in, `<global>` having no qualified name to import. A predicate meant to be shared belongs in a namespace.

**It holds across staged loads**, unlike the visibility refusal above. That refusal is decided over the heads of one scan, so a later `load_all` into the same KB cannot revisit an earlier batch's decision; this rule is part of the ladder's answer, which is the same in every batch. Measured before, batch 1 `rule zq(0) :- true` at top level and batch 2 `namespace zq1 { rule zq(1) :- true }` put both clauses on `<global>.zq` and left `zq1.zq` absent, where one `load_all` over the same pair kept them apart; both orders now give two predicates. Fusing the two questions fails either way round, both measured — treat `<global>` as a party and a one-line `rule modus_ponens(7, 8)` in a file with no `namespace` makes `anthill.logic.Constructive.Constructive.modus_ponens` cease to exist, on a program that loads clean; refuse the pair instead and the language's own documented first form stops loading. It is excluded from the **candidate set**, not merely from the overlay a head resolves through: the group is the *undirected* closure of reach, so excluding it one way round still pulls a namespace into a group with `<global>` when the namespace-less file itself writes `import ns.*` — measured, and the repair that refusal named deleted the `<global>` head's predicate. **What that costs is a named silence**: a namespace-less file importing a namespace and writing its head name does shadow it, and nothing says so. That is the trade this scope has always taken, recorded here rather than discovered.

**A named owner must be reachable from every other member.** When the refusal names a scope it promises a minimal-change repair: declare there and replace each contributor's implicit non-enclosing reach with a named import, while enclosing contributors already have an explicit path. The scope it picks is therefore the one *every* other member reaches **from every file that member writes a head in** — not the one that reaches nothing, and not one merely reached from some file. The two differ wherever reach is not transitive, which a wildcard import always is: it is never re-exported. Measured on `zzA → zzB → zzC`, the old reaches-nothing reading named `zzC`; before C666A, following the declaration-only advice loaded with `zzA` silently split off, while C666A now refuses `zzB`'s wildcard-only join. In a mutual cycle every member qualifies and the first in display order is named; where no scope qualifies the message says so and offers per-scope declarations or an explicitly imported owner instead. The per-file half is the same defect one coordinate over: visibility is measured from every file, never unioned per scope.

**A PAREN-LESS nullary head is an application of arity 0** (`rule holds :- base(1)`; WI-20260821-P85Z7). It introduces its predicate and is scoped where it is written, exactly as `rule holds()` is, so the refusal above reaches it and §"A rule-introduced functor is scoped where it is written" governs it. The two spellings used to be different programs: the parser gives a bare name a `Term::Ident` rather than a zero-argument `Term::Fn`, and the loader's head walk read only the `Fn` shape — so the bare one introduced nothing anywhere and fell to the one global intern that section exists to prevent, with two scopes sharing one uncitable predicate and the loser's clause answering inside the winner's scope, on a program that loaded clean. **And the two spellings are ONE TERM** (WI-20260902-CZJ2N). Until that ticket the introduction rule above had moved and the term had not — a paren-less subject built a `Ref` leaf and a parenthesised one a zero-argument `Fn`, and the two did not unify, so `rule holds :- base(1)` was not reached by the goal `holds()` nor `rule holds() :- base(1)` by the goal `holds`, on a program that loads clean. `Fn{f}` is now stored as `Ref(f)` for every name **without a type reading**, and one view head serves both, so a predicate assembled from both spellings answers from either. **The EQUATION side is the SAME rule, where it used to be the opposite one**: `rule tau <=> …` defines exactly as `rule tau() <=> …` does, and a bare equation subject is minted exactly as a parenthesised one is. What stops a citation of a *nothing-owning* subject being silent is a loud channel that exists for it at every arity, not a spelling-dependent refusal at arity 0 — and there are **two**, one per position: `UnreducedEquationFunctor` (WI-898) where the citation is a *value*, and the goal-position refusal above (WI-20260902-8K4RB) where it is a *goal*. The second is what the guard had been covering by accident at arity 0 alone: deleting the guard made the bare goal citation as silent as the parenthesised one already was — one rule at every arity, and the right direction — and the goal-position refusal is that rule's loud half, at every arity and in both spellings.

**A name with two readings has a term for each, and the spelling `()` picks neither.** A constructor — nested or standalone — has a type reading and a data reading (§4.4, *A name has a reading in each context*), and so does a sort that shares its name with an operation, whose data reading is the operation. `Foo` and `Foo()` are its instance, ONE term, exactly as for a predicate, an operation, an equation functor or a namespace. Its TYPE written as data is the different term `Foo[]`, so `fact holds(Foo)` is not found by `:- holds(Foo[])`. This paragraph used to keep a `SymbolKind::Sort` name's two SPELLINGS apart instead, on the ground that `Ref(S)` was the dispatch wildcard and a nullary `Fn{S}` the concrete spec identity (WI-391, WI-387). That ground is gone: the wildcard is read off the symbol's ROLE, in either spelling (WI-20260829-7QVD5). What the split was measured holding up on 2026-10-17 (WI-20260902-JB6RS) was the value/type distinction instead. With it removed, the standard library loads; the two programs that then changed — `()` typed `Type (TupleLiteral)`, `role: Alpha831()` no longer refused — were readers asking the spelling for an answer the symbol gives. So the distinction stays, and moves to where it belongs: between a constructor's instance and its type, for every constructor, decided by the context and not by the parentheses. One exception keeps the parentheses: the three collection-literal forms of `anthill.reflect` (`TupleLiteral`, `ListLiteral`, `SetLiteral`) are the syntax vocabulary a term encodes a literal in, and their empty application is the empty literal's node — `()` is `TupleLiteral()` — which is not their bare name. **How each paren-less spelling is scoped — none remains unscoped:** a **fact** head is SCOPED at every arity, so `fact holds` and `fact holds()` are alike in declaring the predicate where they are written — this sentence said the opposite until WI-20260821-RDGQC measured it: `fact H` is `rule H :- true` (§1234), and the two spellings of that one clause were different programs. Each head of a **multi-head** rule is scoped too, in both spellings, since each introduces as its single-head rule would (WI-20260908-NE0E4). A head inside a `provides … language … end` block is scoped to the block's carrier in both spellings (WI-20260821-TTHRK). One spelling is neither, and it is now **closed**: a **qualified** paren-less head (`rule nsx.tgt :- b(1)`) folds into a minted `field_access` chain, so it used to neither introduce nor reference and its clause landed under `field_access` — the whole rule dropped in silence, while `rule nsx.tgt()` referenced correctly. The chain is now read as the NAME it spells wherever the term states a proposition (§6.7, *A dotted paren-less name in a LOGICAL position is the name it spells*), so the two spellings reference alike and the head introduces nothing in both, a qualified name being a reference (WI-20260901-719FJ). A **marked absolute** paren-less head (`rule ..nosuch :- b(1)`) had the same two-spelling split and is closed with this one: it is refused when it names nothing, as `rule ..nosuch()` already was (WI-1075), and a resolvable `..tgt` joins its predicate in either spelling.

It is the **same ladder**, to the rung (WI-900), which settles the two edges. A name that is **ambiguous** at that scope resolves — to several things, which is still resolving — so the head concludes about it and the ambiguity is reported at the reference; introducing instead would put a scope-local ahead of the candidates and decide the conflict silently. And the implicit-prelude / reserved-kernel tier answers only when its **target is loaded**: in a knowledge base that does not load the declaring file, `and` resolves to nothing, so the head introduces it in its own scope — rather than falling to one shared global that a sibling scope's same-spelled head would collapse onto.

A namespace is not a relation, so a head does not conclude about one. A head whose name reaches a namespace declared in another scope introduces its predicate where it is written, as its declaration does: inside `namespace probe.zed`, `rule zed :- base(1)` introduces `probe.zed.zed`, which `import probe.zed.{zed}` reaches. A `fact` or a rule clause whose head names a namespace is refused — one written in the scope that declares the namespace (`rule zed(1) :- true` in `namespace probe`, beside `namespace probe.zed`), and a qualified one (`rule probe.zed(1) :- true`) — and so is an equation whose subject names a namespace (`rule zed(1) <=> 2`), in either place. Nor is a namespace a goal: a goal naming one is refused wherever a goal is written — a rule body, a constraint, a contract clause, an effect guard and an `anthill query` pattern (`rule q :- probe.zed`, `not(anthill.prelude)`).

**But a clause may not occupy a bodied operation's GRAPH slot** (WI-939 item 4; `check_operation_body_and_clauses`, `kb/load.rs`). A clause under the operation's functor, labelled or not, since a label names the clause and not what its head is about, written at the operation's arity + 1 — the slot WI-938's derived relational view answers — is a second definition of it, not a second view, and the pair is a **loss, not a trade**. Measured: with the body alone the arity+1 goal answers a definite value through the derived relational view (WI-938); add one clause and design §3.3's precedence suppresses that view, and the goal answers a **residual**. The clause takes the working reading away and computes nothing in its place, which is what WI-580 found when it retired `List.contains`'s twins (then spelled `member`) (they branched on structural unification while the body used the declared `Eq`, so the two could disagree). The load is refused, naming the operation, its declaration and every clause.

The same holds for an operation a `language rust` binding block maps to a host function, and for `Error.reify`, whose boundary the interpreter installs: the host function, or the boundary, defines the operation as a body does, so a clause at its arity + 1 is a second definition whether or not a view reads the goal there, and so is one at its own arity where it returns `Bool` and has the relational view of §5.3, as for a bodied `Bool` operation below. Where a view reads the goal, the clause would answer the rule-body goal while a value slot and an operation body still make the call: beside `rule String.length(?s, 99) :- true`, `String.length("abc", ?n)` would answer `99` where `?n <=> String.length("abc")` answers `3`. Such a clause is refused at load, and its repair is to give the relation a name of its own.

One operation, **one definition** — and either form may be the one. Three neighbouring shapes are **not** this and stay legal, each for its own reason:

- a clause at the operation's **own arity** is a **law and an SLD clause** when the operation has a native relational implementation — `rule bound: gte(?x, 3.0) :- gte(?x, 5.0)` against `PartialOrd.gte`. The native implementation and every written clause contribute alternatives to one predicate search (WI-899), while the same rule remains citable by the SMT backend. **Arity alone does not separate this from a second definition**, and it is the Bool case that shows why: a Bool-returning operation's body-derived view sits at its **own** arity (`eq(op(args), true)`), not at arity + 1 — so a same-arity clause on an effect-free bodied Bool operation with no native relational implementation is refused, exactly as an arity + 1 clause is. An effectful one has no view there, and a clause at its own arity takes nothing away. Measured: `operation isbig(b) -> Bool = true` beside `rule isbig(box(n: 0))` loaded clean and made the goal answer *nothing* while the body says `true`;
- a body-less operation carrying clauses, with no host function and no boundary behind it, is one definition written relationally — `anthill.prelude.Set.contains` / `.subset` / `.eq`;
- an **equation** (`<=>`; `=` at a bodyless head is a load error, WI-888) is a law about the operation and loads under the connective's functor, so it is not a clause of it at all — §5.3 owns when an equation instead *backs* a body-less operation.

Corpus census of the refused shape: **zero**.

A **label plays no part** in what the head is about: it names the *clause*, so it can no more decide that than a variable's name can. `bool.anthill`'s `ite_true:` / `ite_false:` are two labeled clauses of one `ite`. (Until WI-896 a label did suppress a *predicate* head's introduction — proposal 032's "a labeled rule already has an identity". That stood in for the missing fallback tier and was right only by coincidence: it saved the labeled `gte` lemma while the unlabeled twin was captured, and it made a genuinely-new labeled head travel to the global namespace.)

**Native predicate handling and written clauses are additive** (WI-899). A registered resolver builtin is an implementation of the predicate, not a distinct language-level owner and not an exclusive dispatch tier. At an arity where the native handler applies, it is one choice beside every matching indexed clause; at another arity it contributes no choice and the clauses behave unchanged. Thus the `gte` law above is both citable by the SMT backend and executable by SLD. Replacing an Anthill implementation with equivalent native backing cannot make an accepted clause disappear. Enumeration order may put the native answers first, as clause order orders ordinary answers, but neither answer source suppresses the other. “Clause on the predicate” is determined from the **written head**, not merely the internal index bucket: an infix equation is stored under the canonical `eq`/`unify` connective, but its language-level subject is its LHS (§8.3), so WI-899 does not reinterpret every equation as a definition of the connective predicate. A head explicitly written as `rule eq(…)` or `rule unify(…)` is an ordinary predicate head and does participate.

**Naming one from elsewhere.** Because the functor is scoped, it has a qualified name, and every way of writing that name works: an import by name — selective (`import anthill.prelude.Bool.{ite}`, which is how `ordered.anthill` and `int64.anthill` reach `bool.anthill`'s `ite` laws) or plain (`import anthill.prelude.Bool.ite`) — or the qualified spelling at the use site (`Bool.ite(c, t, e)`). Either import reaches a functor a rule head introduces in the same load, not only one an earlier load introduced (WI-295, WI-20261022-JBHQC). Without one of those, a bare use is **refused** in an operation body (unknown functor). In a rule body it is refused in **goal** position too (WI-1034): a body goal whose functor names nothing — no clause indexes it, no declaration of any kind carries it — can never match, so the rule silently answers the empty set, and the loader names the goal and its `line:col`. Three positions are exempt and each for its own reason: a resolver **scoping marker** (`forall_impl` at arity 3, …) carries no clause by design; a functor this rule **assumes**, as the antecedent of a `(forall(?x), P(?x) -: Q(?x))` discharge, is declared by that antecedent; and a **bare `or` / `push_choice` branch or bounded-quantifier body** is left to resolution, since such a branch may fail while its sibling succeeds — the same tolerance a query pattern gets, for the same reason. The ARGUMENT position is refused too (WI-1058), by a separate check with its own exemptions and its own sentence ("rule-body **term** … names nothing"): a rule body's data slots also carry things the KB deliberately declares nothing under — a discharge's binder tuple, a binding pattern, and the interior of a **type** — so the check skips those and reads every other compound term. Both positions ask one question of one authority, so they cannot disagree about which names exist. A **contract clause** is the third position (WI-20260822-59CDQ): a `requires` / `ensures` goal is written on a *declaration* rather than in a body, so neither walk above saw it, and an invented predicate there loaded byte-identically to a real one. It is now refused by the same authority, over the clause's conjuncts (the loader lowers several comma-separated goals as one `conjunction(…)`, which names nothing itself and is split, never tested). The consequence stated is its own: such a clause is silent as a *condition* — a `requires` conjunct no clause can match can never be proved, an `ensures` conjunct is assumed about a name nothing else can query — and it is **not** inert, because the override-refinement check of §8.7 compares contract clauses structurally, so an undeclared name matches another undeclared name of the same spelling and mismatches every declared one, deciding whether a provider is accepted on a name that denotes nothing. A **head argument** of a rule or fact is the fourth position (WI-20260904-B8ESG), and its consequence is again its own: a head is not proved and not rewritten, it *matches*, so a compound argument built on a name that denotes nothing matches only another undenoting term of the same spelling — `fact stored(cons(head: 1, tail: nil))` with only the `List` sort imported loads with an unchanged fact count and never matches `stored([1])`. It is refused by the same authority, naming the functor at its `line:col` ("head argument term … names nothing"). What is *not* judged is what a head legitimately writes without denoting: the head's **own** functor, which the head introduces; a node the parser **minted** (the marker encoding of a `lambda` / `match` pattern), decided by provenance rather than spelling; a call through a **local binder** (`lambda f -> f(x)`), whose functor denotes the binding, or through a **requirement's name** (`R.add(?a, ?a)` under `requires R: Ring[F]`), which reads the operation that requirement's dictionary holds, as an operation body reads it; anything inside a quote (`anthill.reflect.quoted(term: …)`), which holds what is written (proposal 068 §1.3); and, for a head written with an equality connective (`<=>`, `=`, `===`), the **subject** node itself, which is what the equation defines — every segment of it when it is a paren-less dotted name (`Foo.Bar.c <=> 0` introduces `Foo.Bar.c` as `Foo.Bar.c()` does) — and the subject's own functor where the replacement names it again (`bar(?a) = bar(?a) :- g` is a law about `bar`, as `baz(?a) = 0 :- g` is one about `baz`). Both sides below it are judged: the subject's *arguments* are a pattern the rewrite must match, and the **replacement** is what the subject is said to equal, refused in a sentence of its own ("equation replacement term … names nothing"). Untagged, a law is read only by the proof layers, so a right-hand side naming nothing was a law about nothing that loaded clean — `VectorSpace`'s scalar-side laws carried five such addresses after their operations moved off `Ring` (WI-20260825-6RRVA). A bare nullary name is not a compound argument and is not judged: written without parentheses it is a symbolic constant. A **qualified** one is not a symbolic constant — `Ring.one` is a path, and a path with no answer (no declaration of any kind, hidden or not, reached by any rung of the dotted ladder, a spec's `provides` included) is judged as a compound is, in an argument and in a replacement alike. What is a projection rather than a path is not: a chain rooted at a clause parameter or a local binder (`p.x`, `vv.H` under `let vv = V`), one whose prefix names a value — a rule, a const, a nullary operation — and reads a field of it, and one read through a requirement's name (`R.zero`). A paren-less fact head **declares** the name it spells — `fact Bogus.zero` is an arity-0 proposition a goal `Bogus.zero` answers — so `fact holds(Bogus.zero)` beside it names something. A path whose only answer is an `internal` member of another scope is refused as that forbidden access, as its applied spelling is. A chain is named where its resolution fails, so `Bogus.x.y` is refused once, as `Bogus.x`. A call through a sigil-free **parameter** in a replacement is not a binding read and is judged: `app(f: (x: Int64) -> Int64, x: Int64) <=> f(x)` keeps `f` as a bare name, which the rewrite never applies, so the name names nothing and is refused. A goal of an effect guard is the fifth position (§5.5), judged by the same authority with every branch read as inside a `not`, since a call refutes the guard by proving its negation.

**What types a rule's variables** (WI-741 / WI-20260819-9C2PZ). A rule body declares nothing, so its variables take their types from the *positions* they occupy — an operation-parameter slot and an entity-field slot each say what the value there must be — unified across every position a variable appears in. Those types are what a rule read as a `Relation` publishes as its free **columns**, and what a rule-body **dot** resolves its receiver on. A callee's own **type parameters are instantiated per call**: `eq(?x, ?y)` puts *these two* variables on one type, a second `eq` in the same body puts *its* two on another, and neither speaks for the other. So `rule twoeq(?x, ?n) :- gen(?x, ?n), eq(?x, "a"), eq(?n, 1)` publishes `(x: String, n: Int64)` — two independent columns, and `twoeq("a", 1)` runs while `twoeq(1, "a")` is a load error — whereas `rule pair_eq(?x, ?y) :- eq(?x, ?y)` publishes two columns of *one* type, refusing `pair_eq(5, "s")`. A **literal** argument types the parameter it fills, which is where the two concrete columns above come from; a variable a call forces equal to a concretely-typed one **inherits** that type, transitively (`eq(?x, ?y)` beside `gt(?y, ?z)` puts all three on one type); and a **subgoal on another rule** types nothing — its columns are not read back — so a variable only a subgoal binds stays open, which is the ordinary case and not an error. None of this was per-call before WI-20260819-9C2PZ: every call to one spec operation anywhere in the knowledge base recorded that spec's own parameter symbol, so unrelated variables were treated as one type and the correct citation above was refused.

A call written in a rule body — an operation's application in a value slot, and a goal that is an operation's call (`f(args)` of a `Bool`, `f(args, ?r)`) — is typed as an operation body is: its arguments are held to the operation's parameters, a `@[simp]` equation rewrites it, and the clause stores the rewritten call. Over `operation dbl(n: Int64) -> Int64` and `rule dbl(?n) <=> ?n + ?n @[simp]`, `?x <=> dbl(2)` and the goal `dbl(2, ?x)` answer 4, and over `sub2(x: Int64, y: Int64)` the clause `?c <=> sub2(1, 5, 9)` is refused. A type written in the arguments of a call in a value slot is the type value it denotes, as in an operation body: `?x <=> which(Outer.Inner)` hands `which` the sort. The arguments of a goal and the operands of a comparison (`=`, `<=>`) are the rule's own term: whether a goal on an operation is its call or a relation its clauses define is known only once every clause is loaded. An arrow written in the rule's own term is a type written as a term, and what it holds is data, as a tuple's components are: a call in it is a call in a value slot, so with `plus1(n: Int64) -> Int64`, `?t <=> Int64 -> plus1(1)` binds `arrow(Int64, 2)` and `?t <=> Int64 -> plus1("a")` is refused as `?t <=> plus1("a")` is. As an operand of `=` an arrow is a value of `Type`, as a sort name is: `(Int64 -> Int64) = (Int64 -> Int64)` holds.

**The two sides of a `<=>`, `===` or `!==` goal are held to one type, as `=`'s and `!=`'s are by their parameters** (WI-20261124-YFD7F). Once the clause is typed, a side whose type neither unifies with the other's nor conforms to it is refused at load, at the second side: under `?l: List[T = Int64]`, `?l <=> cons(head: ?, tail: ?t), ?t <=> "x"` is refused as `?t = "x"` is, in either order of the two goals, and so is `?v <=> some(?v)`, whose sides are of no one finite type. A side the clause leaves untyped, or types `Term`, is not compared. Only a goal the clause commits to is compared — one in a `|` branch, under a negation or in a quantifier's body types its variables for itself alone — and the guard of an equation or of a guarded law, and a query's goals, are not compared either: a query is where a value from outside enters. So the value a typed variable holds in a rule body is of its type, which is what lets a call pass on what the typer knows of an argument.

A rule body performs no effect. A call written in one whose row, as the call is typed, holds an effect other than `Error` is refused at load, naming the call and the effect: over `operation stamp() -> Int64 effects {Clock} = 3`, the clauses `?x <=> stamp()`, `stamp(?x)` and `not(stamp(3))` are refused. The row is read as at an operation's boundary (§5.5): a `Modify` of what the call binds itself is not performed outside it, so `?v <=> (let c = Cell.new(3)  Cell.get(c))` loads, while `?c <=> Cell.new(3)`, which hands the fresh cell back, is refused. A row the clause leaves open names no effect: `applyThunk(?f, ?r)` over `applyThunk[Rho](f: () -> String @ {Rho})` loads. A function a rule hands over is held to its own row, since what receives it applies it where nothing says whose it is: handed to a relation, and to an operation whose row parameter it does not fix, a function whose row holds an effect other than `Error` is refused. Over `rule applies(?f, ?r) :- applyThunk(?f, ?r)`, the clause `applies(lambda () -> now(), ?r)` is refused, and `useVia(?c, lambda (x) -> Cell.set(x, 9), ?u)`, whose callback writes the cell it is given, is refused where `useVia(?c, lambda (x) -> (), ?u)` loads. The function is read wherever the clause gives it a type — a side of `<=>` (`?f <=> (lambda () -> now()), applies(?f, ?r)`), a value whose data sort holds one in a field (`?b <=> box(f: lambda () -> now()), holds(?b, ?r)`), another relation's column — and a relation whose column already holds such a function is not handed it, since it can apply none: `giveF(?f), applies(?f, ?r)` is refused at `applies` alone. A goal on such an operation that no clause writes — a query's, or one a rule builds at run time, `?p(?x, ?r)` over an operation passed as data — is not run: it is undecided, and the decline is reported as the bridge reports one (§5.3, the relational views).

**Equational rules (`<=>`).** A bodyless rule whose single head is a `<=>` (unification) term — `rule LHS <=> RHS` — is an **equational rule**: an oriented rewrite / definitional equation the engine derives L→R. It is a **law**, and — with `@[simp]` — a rewrite the normalizer fires (below); it is **not** how an operation acquires a definition, and that holds for the `eq` family too, including where the right-hand side is the literal `true`/`false` (WI-1092, measured). An equation's clause is indexed under the **connective**, not under its subject (WI-898, above), so `rule eq(red, red) <=> true` leaves `eq` owning no clause: SLD has nothing to try, and neither the `eq` bridge nor a dictionary dispatch can run it. A carrier defines its own `eq` by cases with **predicate heads** — `rule ceq(red, red) :- true` (a body-less `rule ceq(red, red)` is the predicate's declaration, not a clause), the shape `set.anthill`'s `rule eq(?a, ?b) :- subset(?a, ?b), subset(?b, ?a)` uses — whose clauses ARE indexed under the operation and which the eval→SLD `eq` bridge (WI-625) proves; §8.7 has the whole declaration. There is no catch-all `<=> false` case to write beside them: absence is falsity, since the sub-proof is a closed test over a complete search. The prelude's `rule neq(?a, ?b) <=> not(eq(?a, ?b))` is likewise a law stated beside the native `neq` predicate rather than a clause of it: the equation is indexed under `unify`, while an ordinary predicate-headed `rule neq(…) :- …` would join `neq`'s SLD search under WI-899. For any other operation on a provided spec an equational rule is a law and not executable backing either; see "Backing is executable", §8.7 / WI-818. (An operation that has a *body* — `length`, `append`, `contains` — is **not** given hand-written `<=>` twins: WI-580 derives its equational and relational views from the body on demand; see docs/design/abstract-interpreter-and-rules.md §3.3.) The head connective is `<=>`, **not** `=`, and this is **enforced at load** (WI-888): a bodyless rule or fact head written with `=` is a **load error** naming the subject and the substitute spelling. `=` (`PartialEq.eq`) is a semantic equality *test* that dispatches to a carrier's own equality and never binds, whereas an equational rule head *unifies* the redex with the rule's LHS and derives the RHS (binding the LHS variables) — see §8.3. It is the same rule the spec's equality table already states and that `===` was held to (WI-1090): `=` and `===` are the **test** column, `<=>` is the **bind** column alone, and only a connective that binds can head an equation. The equation is **logically symmetric** and citable both ways via `using`; the `@[simp]` attribute (proposal 043) picks the auto-normalizer's firing direction (only one orientation of e.g. `add(?x, 0) <=> ?x` terminates). Guards, contracts (`ensures eq(…)`), and constraints stay `=`/`:-` — they *test*, never bind, and that position is untouched by the refusal.

The refusal is **not** a repair of a silence, and knowing that is what keeps its message honest: an `=`-spelled head **worked**. Driven across all four (connective × attribute) combinations (WI-884, measured), the answer tracked the `@[simp]` **attribute** alone — `=` fired and an untagged `<=>` was dead. What the refusal finishes is proposal 049's migration (build step 6, WI-526), which relabelled 40 heads and left 44 in the stdlib, and it retires the affordance that made both spellings classify alike "while the relabel is in flight". So `@[simp]` is still the enablement (WI-881) — the connective now decides only whether the rule **loads**, and the attribute alone decides whether it **fires**.

Two boundaries are deliberate. A **guarded** equation — `lhs = rhs :- guard` — keeps its `=` spelling, because proposal 049 draws the migration line at the **empty body** and `map.anthill` writes one directly beneath its `<=>` siblings; emptiness is judged **after guard folding**, so a rule whose only body goal was a folded `Spec[T]` bound is a definition and is refused. And a `<=>` head **never** binds to a same-named symbol in scope: `<=>` is structural-only and never dispatches (§8.3's Invariant), so a namespace that declares its own `unify` — `anthill.reflect` does, for proposal 049's term-level face — does not capture the connective. Only a *written* `unify(a, b, kb)` call reaches such a declaration. `=` is deliberately the opposite, since a carrier's own `eq` **is** meant to override it (§8.7).

**A guarded equation is a CONDITIONAL rewrite (WI-20260820-8RJK8).** `lhs <=> rhs :- guard` is one rule with a precondition, and the guard is the ordinary `:- body`, proved **post-match** against the substitution the left-hand side's match produced. Firing is three tiers and only the LHS is indexed ([proposal 043](proposals/043-simp-rewrite.md) §4.6, `docs/design/constrained-term-substrate.md` §"Conditional rewrite rules"): the discrimination tree narrows **structurally**, the type-side guards — the enclosing sort's `requires`, a typed pattern `?x: T` — decide on **carried types**, and the written guard decides on **values**. So a guarded and an unguarded rule with the same left-hand side index identically; the guard never enters the index. It used to be read by no firing site at all: every one of them gated on a predicate whose first clause was "the body is empty", so `map.anthill`'s `get(put(?m, ?k2, ?v), ?k) = get(?m, ?k) :- neq(?k, ?k2)` — written directly beneath its `<=>` `@[simp]` siblings — was dead beside them. A guard is typed where the equation fires: each variable has the type of the parameter its match placed it at.

**The tag still decides, and the guard does not substitute for it.** `@[simp]` remains the enablement (WI-881, above): an untagged guarded equation is exactly as inert as an untagged bodyless one. That is what keeps `field.anthill`'s `div(?a, ?b) = mul(?a, recip(?b)) :- neq(?b, 0)` a **law about** division rather than a rewrite that turns every division into a reciprocal multiply — the guard says *when the equation is true*, the tag says *whether to orient it*, and they are different questions. The corresponding obligation is on whoever tags one: a tagged guarded equation is a **rewrite**, so its right-hand side must be smaller than its left in whatever sense makes the normalizer stop. The stdlib tags only reducing ones and leaves `logical_stream.anthill`'s recursive `interleave` laws untagged with that reason written at them.

**A guarded `=` law is a premise of a proof from what holds in a body.** Beside the `eq`
builtin, resolution tries no clause whose head is an equality connective, so
`rule isEmpty(?s) = true :- splitFirst(?s) === none` answers no `eq` goal of a rule body.
Where the typer proves a goal from what holds at a point of an operation body — a guard's
discharge, a precondition, an in-body `proof`, a guarded row (§5.5) — it does, tagged or
not: `isEmpty(s)` is shown where `splitFirst(s) === none` holds.

**A law over a type variable is a lemma, used at a type that provides its sort**
(WI-20261117-V0RPW, user decisions 2026-11-17). A guarded law may write the type variable it
is about and the instances it needs, as a rule does: `rule euclid_div: add[A](mul(?b: A,
div(?a, ?b)), rem(?a, ?b)) = ?a :- EuclideanDomain[T = A], Additive[T = A], neq(?b, zero)`.
Using it in a proof instantiates it: `A` is the type of what its bounded variable `?b`
matches — a literal's by its spelling (§2.4), any other expression's as the typer typed it —
and each guard is the typer's instance at that type, as a typed citation passes a rule's.
Where nothing provides it, the lemma is not used: `euclid_div` holds at an `Int64` and a
`BigInt` divisor, and the `Field` laws hold at no carrier that only divides (`Int64` and
`BigInt` round toward zero, `Float` rounds, so `(1.0 / 49.0) * 49.0` is not `1.0`). A
member written with no argument resolves through the instance the clause holds: `zero`
above is `Additive[T = A]`'s, and at a `BigInt` divisor it is `0n`. A law written with no
type variable is used at every type whose operations its terms name, which for an
arithmetic identity is wrong somewhere — so the library's are written over theirs. A law is
a premise for the proofs of its own load as it is for those of a later one: a load
elaborates its laws — their bodies typed, the goals of their bounds, the reads of their
requirements — before it types the operation bodies whose guards and preconditions are
proved with them (WI-20261117-22S8N). With `rule mul_div: div[A](mul(?a, ?b: A), ?b) = ?a :-
EuclideanDomain[T = A], Additive[T = A], neq(?b, zero)` beside `operation risky(a: Int64, b:
Int64) -> Int64 requires eq((a * b) / b, a)`, `risky(x, 2)` in the same file is proved and
`risky(x, 0)` is refused. So are the relations a law's guard calls, with the load's other
rules (WI-20261117-8J8NG), and a law's goal is passed the instances the law holds, as a
clause's goal is passed the clause's: with `rule nz[A](?b: A) :- PartialEq[T = A], Additive[T
= A], neq(?b, zero)` and the law's guard written `PartialEq[T = A], nz(?b)` beside its other
two, `risky(x, 2)` is proved in one load as in two, and `risky(x, 0)` in neither. Before, such
a goal was passed nothing, and the proof was undecided in every load.

**Every firing site answers alike** — the resolver's rewriter, the typer's operation-body pass and the typer's dot-rule pass all share one guard evaluator — so a tagged rule means the same thing at a resolution goal, in the operation body that spells the same call, and at a method call. At the typer the redex is compile-time syntax, so most guards are simply under-determined and decline; the ones that fire are the ones already decidable from the program text (`nth(xs, -1)` under `nth(?_, ?i) = none :- lt(?i, 0)`), which is constant folding.

A tagged equation may not put a call of a potentially effectful operation where it fires: one whose declared effect row is not empty, or is a row variable an effectful carrier can fill. Rewriting such a call duplicates, reorders or drops it, and an effectful operation is not equational. An operation the rule names, on either side or in its guard, is refused where the rule is loaded. The operation a dot reaches is the receiver's, known only where the rule fires, so three calls are refused at each call the rule rewrites, naming the rule: one a dot in the rule's text reaches, the one a dot rule replaces (what its member reaches on that receiver without the rule), and one the macro at the head of the right-hand side builds. The macro itself is not such a call, since it runs when the rule fires and leaves only what it builds. With `rule dr: dot_apply(?e, bump, ?x) <=> ?e.inner().risky(?x) @[simp]` in `Holder`, where `inner` returns an `Other` whose `risky` declares `effects Error[Boom]`, the rule loads and `h.bump(5)` is refused where it is written. A rule no call fires on is refused for none of the three.

A const's value is typed as an operation body is, with the equations applied, and the
typed value is what the const holds (§5.9). With
`operation dbl(n: Int64) -> Int64` and `rule dbl(?n) <=> ?n + ?n @[simp]`,
`const c: Int64 = dbl(4)` is `4 + 4`, as `operation go() -> Int64 = dbl(4)` is. A guarded
equation decides there as it does in a body: beside `operation twice(n: Int64) -> Int64 =
n + n` and `rule twice(?n) = 0 :- lt(?n, 0) @[simp]`, `const t: Int64 = twice(-1)` is 0.

**What the guard BINDS is part of the answer.** A variable bound only by the guard and used in the right-hand side — `headOption(?s) = some(fst(?p)) :- splitFirst(?s) <=> some(?p)`, the standard conditional-rewrite idiom (the guard is written `<=>` because it BINDS — the dispatched `=` is a test and binds nothing) — carries the guard's **witness** into the rewrite. Because the rewrite's result then depends on that witness, the guard must **determine** it: a guard with two different witnesses for a right-hand-side variable does not decide the rewrite and the rule declines, the same answer an under-determined guard gets. A guard variable the right-hand side does not mention is an ordinary existential and constrains nothing.

**An UNDETERMINED guard suspends; it is never decided by negation-as-failure** (WI-067) — the three-valued reading a type bound already has, collapsed here to "fire" / "do not fire" because a rewrite has only two outcomes. The guard is discharged by an ordinary **definite-only** search, so an undischarged residual — a delayed goal over an unbound variable, a negation over an undecidable inner goal — yields nothing and the redex is left standing rather than rewritten. `not(p(?x))` over an undecidable `p` is the shape that makes this load-bearing: plain negation-as-failure would launder it into a fire. A **definite** witness fires regardless of truncation elsewhere in the search, truncation being able to hide only further solutions, never unmake the one already proved. And proving a guard may not itself require proving a guard: one level, past which the guard is undecided and the rule does not fire.

An **open-world operand** is undetermined in the same sense and declines before the search runs. At the typer a parameter reaches a guard as its compile-time stand-in, which a scalar builtin reads as an ordinary ground constant — so `neq(p, q)` over two parameters would succeed *structurally*, and a rule guarded on it would fire on a call whose two arguments may be equal at run time. Measured: `pick(?a, ?b) <=> ?a :- neq(?a, ?b) @[simp]` rewrote a body `pick(p, q)` to `p` while the ground `pick(1, 2)` beside it folded to `1`. The ground one still folds; the symbolic one is left standing.

**`@[simp]` is what makes an equation run (WI-881).** The attribute does not merely pick a *direction* — it is the *enablement*. An **untagged** equational rule is inert: the normalizer never fires it, so a body-less operation whose only definition is an untagged equation dies `OperationBodyMissing` at eval — and is refused at load wherever nothing else could run it (§5.4, WI-20260909-M8QWJ). That verdict is now uniform across the routes to such an operation (WI-1092), which it was not: a carrier's `eq` member reached through the eval→SLD bridge — by a requirement **dictionary**, or from the `eq` builtin's carrier dispatch — used to be handed to the resolver anyway, exhaust an EMPTY candidate set, and come back *refuted*, so the program silently computed with "not equal" wherever that carrier's equality was consulted and raised nothing. An absent definition is not a false one: a **declared** operation with no clause, no body, no host mapping and no builtin is unrunnable and says so, while an *undeclared* predicate symbol with no clauses stays the empty relation and refutes, which is ordinary closed-world SLD. Inside resolution the same target leaves the goal **undecided** — the resolver has no error channel, and an undecided goal is the one answer that is not wrong. Tag the same equation `@[simp]` and the operation runs, because the typer rewrites LHS→RHS in operation bodies before any dispatch. That is **inlining, not dispatch**, and the distinction is load-bearing: the §8.7 backing check does not count a `@[simp]` equation, so one cannot discharge a *spec* operation's obligation (a rule is not backing — WI-818); what it can do is give a sort's **own** operation a meaning **for the calls that name it**, and nothing more: it is **not** a backing kind (WI-885). An operation defined by a `@[simp]` equation alone runs where a call names it at a known carrier. It may not stand where a dispatch would invoke it: a provision that owes its spec's operations and supplies such a member for one of them is refused at load (§5.4). That holds even where the spec's default backs the operation, because the default would otherwise run in the member's place and one call would answer by the name it was written with. A body beside the equation (`Float.recip`) is what a dispatch runs, and the equation still rewrites the calls that name the operation. `@[simp]` needs two things a *dispatched* call does not have: a syntactic **redex**, and a **statically known carrier** (`set.anthill` states the second — its laws fire "once the redex's carrier is known to provide `Set`"). Dispatch through a requirement **dictionary** has neither: `dispatch_via_sort_ops_table` resolves an operation *symbol* out of the dict and invokes it, and the invocation path is builtin → body → value-directed impl. There is no slot a rewrite rule could occupy, so **no dictionary entry can be built from a `@[simp]` equation** — which is why such a member is no dictionary entry, and the provision that would make it one is refused (§5.4). Treat `@[simp]` as proposal 043's directional-rewrite attribute; write a definition as a body (WI-580: the equational, relational and proof views are *derived* from it — WI-669) or as a host mapping. A bare-identifier RHS immediately before the attribute is safe: `<=> none @[simp]` is the name `none` and its block, because `@[` is one token that no instantiation bracket begins with — this was a trap while the attribute was a bare `[simp]`, which read as `none[simp]` (WI-20260915-G9EA9). **A nullary HEAD no longer needs its parentheses** (WI-20260902-CZJ2N): `rule tau <=> …` and `rule tau() <=> …` are one term and one law, because a nullary application is stored bare — see *A PAREN-LESS nullary head is an application of arity 0*, above. That was the second trap here until CZJ2N, and it is deleted rather than narrowed. A `@[simp]` head still matches an **application**, so it rewrites `tau()`; a bare `tau` **call site inside an operation body** is a `var_ref` and is still not a redex, which is §5.4's type-directed reading and a different question from the head's. A nullary operation whose call sites are written both ways therefore still wants a body or a host mapping.

The tag stands on an equation, in its `rule` or its `fact` spelling, and nowhere else: `@[simp]` on an operation, on a rule or fact whose head is a predicate, a `===` test or `⊥`, on a constraint, a sort, an entity or a const is a load error. A declaration's `@[…]` is written after it (§5.8), so in `operation g(x: Int64) -> Int64 = x` followed by a line `@[simp] rule g(?x) <=> 20`, the tag is the operation's, and is refused there; the rule takes its tag as `rule g(?x) <=> 20 @[simp]`.

**`@[simp]` is the one rewrite tag** (WI-906). Both engines read it: the typer where a body is typed, the resolver where a goal is resolved, each firing the equation where its own conditions hold. `@[unfold]` was a second tag, which enabled an equation at the resolver alone and never where a body is typed; nothing stated how it differed from `@[simp]`, and a dot rule tagged with it fired at no dot call a program can write. It is a **load error** wherever it is written, on an equation or off one, naming `@[simp]` — not an ordinary entry of the block, which would leave the equation it stands on an inert law without a word.

Every sort provides itself, by its own operations, and a call of a sort's operation is
answered by the member of its carrier. The carrier of `S.op(…)` is the sort of the argument
written where `op` declares a parameter of type `S`; or the type bound to the type
parameter of `S` that `op` receives on; or `S` itself where `op` names neither. For a sort
with a dictionary and no parameter (§8.2), `S` itself names its provider: the one the
operation is handed — a parameter typed `S`, or a `requires S` — and otherwise the one chosen
at load as any provider at one type is. The carrier
provides `S` — it is `S`, or it declares `provides S` — and a call whose carrier is known
at load not to is refused there. The carrier's member `op` answers the call, and `S`'s
own does where the carrier declares none, which is what makes a body on `S.op` a default.
Whether `S` takes a type parameter plays no part: with `sort Sp { operation size(s: Sp) ->
Int64 }` and `sort Car { entity car(n: Int64); provides Sp; operation size(c: Car) ->
Int64 = 42 }`, `Sp.size(car(n: 1))` is 42, and so is `Sp.size(s)` under `s: Sp` where `s`
is that car. A sort declared by one load may be provided by a later one.

Where the carrier can only be `S`, the operation is `S`'s own: its body, its host mapping
or the `@[simp]` equation that defines it is what a call runs, and nothing is asked of a
provider. That is so for a sort with constructors, with type parameters or without: nothing
provides a data sort (§5.1), and its parameters are its content. With `sort Box { sort V =
?; entity mk(v: V) }` declaring `operation open(b: Box[V]) -> V` and `rule open(?b) <=>
peek(?b) @[simp]`, `Box.open(Box.mk(4))` is `peek(Box.mk(4))`, as it is where `Box` takes
no parameter. It is so for a sort with no type parameter that no sort provides. And it is
so for an operation that names neither its sort nor one of the sort's type parameters in a
parameter, its result or its effects, where no sort provides the sort, or where the sort takes
no type parameter and the operation has a body: `operation f(x: Int64) -> Int64` declared by
`sort Util { sort T = ? }` is `Util`'s own while nothing provides `Util`. A body-less one of a
sort with a dictionary and no parameter is answered by the sort's provider (§8.2). Where a sort does, a requirement or a selection
names the provider through `T`, and the provider's member answers. An equation written for
an operation another carrier may answer is a law of the carriers, and fires only where the
carrier is known to provide the sort — as the sort itself does: a law written in `Set`
fires at a `Set`.

Clauses written under a body-less operation are its definition, and they answer a goal,
not a call. With `sort Box { entity mk(v: Int64) }` declaring `operation open(b: Box) ->
Int64` and `rule open(mk(v: ?v), ?v) :- true`, the goal `Box.open(Box.mk(4), ?x)` answers
`?x = 4`: the result is one more column, positional and last, and a predicate's goal is
written at the operation's own arity. A call names the operation, and a call runs a body,
a host mapping or a builtin. In an operation body `Box.open(Box.mk(4))` has none of them
to run, and is a load error that names the operation and the goal that answers. This is
the rule for an operation of a namespace, of a sort with constructors, and of a sort with
no type parameter where the operation has no parameter and no result of the sort's type.
Any other call of a sort's operation is dispatched to the member its carrier supplies, and
a load may declare the sort that a later load provides.
A carrier's `eq` written as clauses is the one operation a call runs by proving them
(§8.7). A rule body is not held to this: there the application is the goal the clauses
answer, or a term another goal matches or calls. In an operation body the clauses are
reached as a relation: written as a rule with no `operation` beside it and a variable
for each head argument, the rule is cited by name, and `open(Box.mk(4))` is the relation
of its results (§8.3).

**Variadic capture in a rule head (`...?args`, proposal 056 §2.3 / WI-1129).** The last positional argument of a `@[simp]` equation's **left-hand side** may be written `...?name`. It **collects every named argument of the redex that the head does not name** into a single record and binds `?name` to it, so `rule fix(?r, ...?args) <=> fix_of(?r, ?args) @[simp]` fires on `fix(r, x: 1, z: 2)` with `?args ↦ (x: 1, z: 2)`. Everything else about the rule is unchanged: the capture variable is an ordinary positional slot of the stored head, so matching, variable numbering and clause indexing are exactly what they would be without the marker.

This is the **second face** of the same capture the operation declaration has (`...name: R`, §5.4), and the two are not interchangeable — which face a construct wants is the macro-vs-typer-direct choice of proposal 052:

- The **operation** face hands the callee a *record value* whose type is built from each argument's type. A captured `"name"` therefore arrives as `String`: a name reaches type position only as a *denoted*, there being **no singleton types** (§4.5). It is the face for a construct whose return type is a function of the captured **types** — `fix`'s `Without[Drop = R]`.
- The **rule-head** face binds the residue as a record **occurrence** — the argument *syntax*, labels and sub-expressions intact — which is what a compile-time macro (proposal 043.1) reads, through `sub_occurrences` and its peer `sub_occurrence_labels` (`anthill.reflect`). It is the only way a variadic construct can get a **name** to the type level: the macro reads the label and splices it.

Because the reader is a macro, and a macro is expanded at compile time by the `@[simp]` engine alone, the capture is admitted in exactly that one position. Written anywhere else it is a **located refusal**, not a marker quietly read as an ordinary argument: on a rule head with no `@[simp]` tag, as a second `...`, before another positional argument, on a rule body goal or an operation body call, on an equation's right-hand side, nested inside an argument, or on a **dot-form** rule head (`rule ?r.rename(...?cols) <=> …` — a `dot_apply`-headed `@[simp]` rule is fired by a different engine, which has no fold step; write the head applicatively). That last one is about the HEAD only: a dot **call site** reaches the capture normally, since the method fallback synthesizes the applicative call and re-visits it, which is what makes `r.rename(who: r.name)` — the driving surface — work. Correspondingly, the capture is a *typer*-side lowering only: the resolver's own `@[simp]` firing skips a capture-bearing rule, since a runtime goal is not a syntax bracket (043.1 §5).

The head's arity is **not** checked against the operation's declaration — `@[simp]` matching is structural, and a head that matches nothing simply never fires. In practice the two faces appear **together**: the operation declares `...args: R` so that `r.rename(who: r.name)` is a well-formed call at all, and its `@[simp]` rule captures the same residue as syntax **first** — the typer fires `@[simp]` at an application before it matches arguments to parameters, so the two captures cannot both run on one call. An **empty** capture is a record with no components, not a failure (056 §3 OQ #6).

**Typed rule patterns (`?x: T`) on an EQUATION are a directional-rewrite
feature (WI-582, WI-903).** (The relational reading is above; the two spellings
share one decision about what the annotation MEANS, and differ only in what
reads it.) A variable in a rule's LHS pattern may carry a type bound —
`rule keep_id: keep(?x: Int64, ?y) <=> ?x @[simp]` — read as the guard "the
matched value's carried type conforms to `T`". The annotation is **stripped from
the head**, so the indexed pattern is the untyped one, and the bound is
three-valued: it fires where the carried type conforms, and neither fires nor
refutes where that type is under-determined. This bound-mode meaning is the
compatibility contract for proposal 060's plain-relational form, and the two
now share ONE predicate rather than agreeing by inspection: the rewrite reader
collapses its three outcomes to fire/don't-fire, which is all a rewrite has.
Body-goal placement, column typing, and the future output mode are different
execution duties, not a different meaning for the annotation.

A GUARDED `=` law reads its bounds too (WI-20261117-V0RPW): it is a premise a proof takes
(above), its bounds become goals of its body, and a proof using the law instantiates the
law's type variable before its body is asked (§5.3), so the bounds are asked at that type.
An untagged equation that is no guarded `=` law — `lhs <=> rhs :- g` untagged, or one with no
guard — is neither a premise nor a rewrite, nothing reads a bound on it, and `?x: T` there is
still refused.

A variable's type is read as a parameter's is (§8.2). A sort with a dictionary (§8.2) is no
type of the values of the sorts that provide it, so a variable typed at one matches
nothing, and `?x: Summable` is a load error where it is written — bare, inside a
bound (`?x: List[T = Summable]`), under an alias of the spec (`sort Sum1 = Summable`,
`?x: Sum1`), in either spelling of the head, and as the type of a `domain(?x,
Summable)` goal written in the body of a rule or of a constraint. The same source goal
in a query reports a diagnostic rather than answering by provision, including under
negation; qualified sort operands, aliases and nested type positions have the same
verdict (WI-20261006-8DXVK). A label of an effect
row inside a bound (`?f: (Int64) -> Int64 @ {Error[String]}`) is not what the variable
is typed at. The requirement that the matched
value's sort provide the spec is written with the spec's member, as in an operation's
signature (§5.4):

```anthill
rule keep_id: keep(?x: Summable.T, ?y) <=> ?x @[simp]
```

`?x` is a value of some sort, and `Summable` is required of that sort: the rule
fires over `keep(5, 7)` where `Int64 provides Summable[T = Int64]` and leaves
`keep(true, false)` alone. The member named is the parameter the spec's operations
receive on, since that is what a provider is of it — another member of the spec is
refused naming that one, and `?x: Stream.T` is refused the other way: `Stream` is its
own carrier, and the variable is typed `Stream`. A member may stand anywhere inside
a bound (`?x: List[T = Summable.T]`), and the parameter form takes it as the sigil
form does. A member reached through an alias that fixes other members
(`sort IntTagger = Tagger[Out = Int64]`, `?x: IntTagger.C`) retains those instance
bindings, just as the introducer bounded by the alias does
(`r[A](?x: A) :- IntTagger[A]`). KSSA4's temporary refusal prevented silently
dropping them; WI-20261006-8DXVK retains them instead.

The **introducer** spelling of the same requirement binds a type variable in the
head and states the spec of it as a guard — `keep[T](?x: T, ?y) = ?x :- Summable[T]
@[simp]` — which the loader **folds out of the body**, so the rule is still an
equation. The two spellings are one clause.
Named and positional bindings normalize against the spec's declared parameters:
`Tagger[C = A, Out = Int64]` and `Tagger[A, Int64]` retain the same instance
restriction. The introduced variable must bind the carrier member; other written
bindings and those fixed by aliases survive in the requirement and in a dictionary
read through proposal 060's channel. A bare `Tagger[A]` leaves the other members
unspecified (WI-20261006-8DXVK).

The introduced name denotes a **carrier type**, shared by every occurrence of that
name in the clause. In `r[A](?x: A, ?y: A) :- src(?x, ?y), Tagger[C = A, Out = Int64]`,
`?x` and `?y` are ordinary values of the same `A`; neither becomes a spec or a
dictionary. The full `Tagger` requirement and its dictionary occupy separate clause
bindings. Carrier-bearing operations at those values, and a carrier-less operation
uniquely covered by the requirement, dispatch through that dictionary. The rule
reads it through the dictionary read its guard makes. A generic caller can pass its dictionary through the existing
citation channel: the clause's fresh `A` binds to the caller's rigid type while the
caller type stays rigid. Separate member annotations (`?x: Tagger.C`,
`?y: Tagger.C`) introduce separate anonymous carrier types; they do not assert the
shared identity an explicit `A` asserts. A call covered by distinct carrier
requirements without a unique attribution is a load error.

The bound is read by whichever of the annotation's two readers the rule has, so
an introducer is equally at home on a **relational** head: `rule g[A](?a: A, ?b)
:- src(?a, ?b), Summable[A]` is an ordinary bounded clause, its bound read by the
generated `domain` goal above. What is **refused at load**, naming the rule, is
the shape with NEITHER reader. For an **equational** head that is the tag: the
head must carry `@[simp]`, the resolver firing no other rewrite — so an
**untagged** equation's bound is refused however it is written. A guard does not
disqualify it: since WI-20260820-8RJK8 a tagged guarded equation is a conditional
rewrite, its bound read at the match beside its guard. The
refusal also includes a **dot rule** — a sort-scoped law written against the
method-call form, `rule dr:
dot_apply(?receiver, member, ?x) <=> … @[simp]`: such a rule is fired by the typer,
which enforces typed bounds nowhere, so the bound could only be ignored — write
the law as an operation-headed equation instead. The resolver fires it too, and
reads the bound, but only at a `dot_apply` *term*, which a dot call written in a
program is not: that reaches the typer's dot path. So every dot rule is refused a
bound (WI-906), one written outside a sort included. That one fires at no dot call,
no receiver's sort being its enclosing one; the only `dot_apply` term it meets is a
dot left undispatched in the right-hand side of a typed-bound equation, which the
typer never fires — a defect (WI-20261105-8412E), not a reader the bound is kept for.

**An introduced type variable may be written ANYWHERE inside a bound, not only
as the whole bound** (WI-20260908-PW9A0). `?x: List[T = A]` is "a list whose
element type is the bounded `A`" — an element type of which `Summable` is required,
what the member spells `?x: List[T = Summable.T]`. It is a fact about what the NAME
denotes rather than a rule about type SHAPES: no shape is singled out, so a type
argument, a nested one, a tuple element, an arrow parameter, and an application's
own head (`?x: A[T = Int64]`, which requires `Summable[T = Int64]`) all read alike. Whether the resulting bound then DECIDES is the separate
question every bound faces, and it is answered the same way with a substituted
variable in the bound as with a concrete type in the same place: every DETERMINED
bound decides (`Int64`, `Summable.T`, `List[T = Int64]`, `List[T = Summable.T]`, and
an arrow or tuple alike — a `(x: Int64)` bound keeps a `(x: 1)` row and drops a
`(x: true)` one), and only a bound that IS a variable withholds a verdict. Both spellings of the head take it: `g[A](a: List[T = A], …)` is the same
clause as `g[A](?a: List[T = A], …)`. A name the head introduced is never
reported as an **unresolved name** — that message's repair, declare or import
`A`, is wrong for a variable the same head binds; an introducer with no bounding
guard is one fault, reported once, naming the variable and the `:- Spec[A]`
clause it wants.

Because the variable shadows at every depth, an introducer whose name **already
resolves** in scope is **refused**: `g[Bool](?a: List[T = Bool], …)` could be
read as the bounded variable or as the sort `Bool`, and nothing in the program
says which. (Measured before the refusal: it kept opposite rows under the two
readings, loading clean under both.) The repair is to rename the type variable.

**Bounded quantification over a collection (WI-027).** A rule-body goal may quantify over the elements of a list:

```
rule all_warm(?c)  :- coffees(?c), (forall ?x in ?c: warm(?x))
rule has_decaf(?c) :- coffees(?c), (some ?x in ?c: decaf(?x))
```

`(forall ?x in xs: P(?x))` is a finite **conjunction** — it holds iff `P` holds for every element of the list `xs` (an empty list holds vacuously). `(some ?x in xs: P(?x))` is a finite **disjunction** — it holds iff `P` holds for at least one element (an empty list fails: no witness). The binder `?x` is bound to each concrete element in turn; any other variables in the body are ordinary rule variables, shared with the surrounding clause (so `(forall ?x in xs: edge(?x, ?y))` constrains a single `?y` across all elements). This eliminates the hand-written recursive list-walking rule the same query would otherwise need.

The construct is parenthesised so its comma-separated body does not bleed into the enclosing rule-body conjunction. The collection is any term that evaluates to a ground `cons`/`nil` list (or list literal); a collection that is not yet ground when the goal is reached is carried as an undischarged residual (it is never silently decided). The binder is **not** separately scoped — it shares the enclosing clause's variable space — so it must be a **fresh** name, used only inside its quantifier: a binder the clause also writes outside the quantifier — in the head, in another goal, in the quantifier's own collection, or as the binder of an enclosing quantifier — is **refused at load** (WI-20261115-JY1XE). Two sibling quantifiers may share a binder name; each binds it over its own body. Before the refusal a reused binder CAPTURED the enclosing variable, and the reading then turned on the order of the goals: `rule c(?p) :- (forall ?p in [1, 2]: ?p > 0)` answered `c(?z)` for every `?z` and refused `c(-1)`. Whether a binder should instead **shadow**, as a `let` or lambda binder does in an operation body, is an open question (WI-20261121-9WMZ1). This is **distinct** from the unbounded hereditary-Harrop `(forall(?x), Q(?x) -: P(?x))` form (used by the auto-generated induction principles), which skolemises its binder rather than ranging over a collection; its binders are held to the same freshness rule, scoped over its antecedents and its consequent.

**A negated quantifier is decided** (WI-20261115-JY1XE). `not` delays on a negand that holds an unbound variable, since a caller may yet bind it; a quantifier's binder is not such a variable, since the quantifier binds it and nothing else can — the freshness rule above is what guarantees that. So the gate reads each binder as bound inside its quantifier, and `!(forall ?p in [1, 2]: ?p > 5)` holds, `!(some ?p in [1, 2]: ?p > 5)` holds, and `!(forall ?p in [6, 7]: ?p > 5)` fails, as the same quantifier written behind a predicate (`!all_big([1, 2])`) always did. The reading reaches a quantifier under `,` / `&`, `|`, a nested `!`, and the body of another quantifier, whose binder may be the inner one's collection. Everything else still delays: a free variable of the body other than the binder (`!(forall ?p in [1, 2]: ?p > ?y)` with `?y` unbound), a collection that is not yet ground, which the binder does not scope, and a quantifier written as data, in an atom's argument. A hereditary-Harrop discharge's binders read the same way, and the negation of a discharge is then decided by whether the discharge is provable: `!(forall(?x), nat(?x) -: even(?x))` holds where `nat(?x)` does not prove `even(?x)` for a fresh `?x`.

**Multi-head (conjunctive sugar).** A rule may carry multiple comma-separated head terms — the conjunctive multi-head form. `H1, H2 :- B` (or its mirror `B -: H1, H2`) desugars at load time into N Horn clauses sharing body B; logically `body ⇒ (H1 ∧ ... ∧ Hn)`. **What it declares is what those N clauses declare:** each head introduces its name, or joins the predicate the name already denotes, exactly as the single-head rule `Hᵢ :- B` would (above, *A rule-introduced functor is scoped where it is written*; WI-20260908-NE0E4). Its label — written, or generated from its first head (§4.1) — is the rule's one citation handle (`using`, `proof`, a description); the clauses are its heads', filed under the predicates the heads name. A multi-head rule the loader refuses — one with no body (it would be a declaration, and a declaration declares one predicate) — stores nothing, and so introduces nothing. The comma `,` always means logical conjunction in Anthill — both inside the head list and inside the body — a deliberate departure from classical CNF convention (where head-`,` would be disjunction). `;` and `|` are reserved in head position and rejected by the loader (a future proposal may introduce disjunctive heads under those tokens). `⊥` may not be mixed with positive heads.

**Z3 mapping** (rules with positive heads are *citable* via `using`; denial-shape rules with head `⊥` are not):

| Mode                         | SMT-LIB encoding                                            |
| ---------------------------- | ----------------------------------------------------------- |
| `proof X by z3(...)`         | `(assert <body>); (assert (not <head>)); (check-sat)` — `unsat` ⇒ theorem holds. For multi-head rules `head` becomes `(and H1 ... Hn)`. For denial-shape rules (head=⊥) the encoding collapses to "body unsat." |
| `proof Y using X by z3(...)` | `(assert (forall (<vars>) (=> (and <body>) <head>)))` injected into Y's preamble before Y's own assertions. |

The forall-quantification covers every free SMT variable of the lemma (the `var_<i>` synthetic names produced from the rule's de Bruijn indices). The encoding is deterministic by construction — the head is the conclusion, full stop.

**Citability.** Rules with positive heads are uniformly citable via `using`. Denial-shape rules (head = `⊥`) are **not citable**: their statement is "the body has no satisfying instance," which has no determinate conclusion to lift as `body ⇒ head`. Authors who want to cite a denial must rewrite it in positive form (state the conclusion explicitly).

**Other backends.** SLD resolution treats the head as the goal and chains through the body as in any Horn rule. The arrow direction (`:-` vs `-:`) is erased before resolution.

Rules can optionally be **named** (e.g., `non_negative:`) for reference in error messages, retractions, and documentation. Named rules with positive heads are also the citation handles for `using <Name>`.

**Rule head functors are scoped definitions.** The functor (predicate name) of a rule's head term is defined as a named symbol in the enclosing scope, just like sorts, entities, and operations. Multiple rules with the same head functor in the same scope share a single symbol. This means rule predicates participate in the namespace import system — they are visible by default and can be imported elsewhere. For example, `refines` defined inside `anthill.reflect.typing` has the qualified name `anthill.reflect.typing.refines` and is visible from other scopes via import.

### 5.4 Operation

A typed behavioral specification with contracts. Kernel-level because sorts + operations + laws = **algebra** — the foundation of the verification system. The kernel type-checks signatures and generates proof obligations from contracts.

Relevant design records: [proposal 018](proposals/018-expressions-and-operation-implementation.md),
[proposal 041](proposals/041-operation-result-naming.md), [proposal
042](proposals/042-explicit-type-parameters-on-operations.md), and [proposal
058](proposals/058-modular-instances.md).

```
Operation     ::= DescriptionBlock*
                    [Visibility] 'operation' Name [TypeParamList] '(' [ParamList] ')' '->' Type
                    OperationClause*
                    ['=' BodyExpr]
                    [MetaBlock]

OperationClause ::= 'requires' RequiresBody
                  | 'ensures' RuleBody
                  | 'effects' EffectSet
RequiresBody ::= RequiresItem (',' RequiresItem)*
RequiresItem ::= RequiresBinder | Goal
RequiresBinder ::= Identifier ':' Type

TypeParamList ::= '[' TypeParam (',' TypeParam)* ']'
TypeParam     ::= Identifier [SortTypeParamList] ['=' Type]   -- 042; a default per 069 §1.3 (`{}` for a row); `F[T]` higher-kinded, with no default (074 stage 8)
ParamList     ::= Param (',' Param)*
Param         ::= ['...'] Identifier ':' Type ['=' Expr]   -- leading '...' = variadic capture (056); '= Expr' a default (069 §1.1)
```

The optional body uses §4.8's expression grammar, either directly or inside a
single pair of braces (proposal 018).  A body-less operation is an abstract or
host-backed obligation; an operation with `=` has an Anthill implementation.

**A body-less operation must have something that can run it, and the load refuses the program where nothing can** (WI-20260909-M8QWJ). What runs one is a host function (`@[host_implemented]`, evidenced by an `operation_map` entry — §8.7), a resolver builtin, a `@[simp]` defining equation (§5.3), clauses (they answer a goal; the one call they run is a carrier's `eq`), `Error.reify`'s frame — or, for a member of a sort that may be provided, the member a provider supplies for the carrier the call brings. An untagged equation is not among them: it is inert (§5.3). Before this rule such a program loaded clean and every use failed when it ran — `OperationBodyMissing` from a body, and from a rule body a comparison decided as though the unreduced call were data, or a delay with no warning. It is refused at the site that holds the information:

- **At the declaration**, when the owner cannot be provided: a **namespace** (a provider supplies only a member of a sort it provides, §8.7) or a **sort with constructors** (nothing provides one, §5.1). Nothing loaded later can change the answer, so it is decided once, for every use — a call, a rule-body goal, a function value, and a declaration nothing uses yet. The `eq` a carrier's equality dispatches to — its own member of that name, or the operation a provision binds as its `eq` — is defined by the clauses the `eq` bridge proves (§5.3), so one with no clause is refused here whatever equations it carries, tagged `@[simp]` or not: an equation is indexed under its connective and gives the bridge nothing (WI-885; before it, such an `eq` loaded and every comparison through it failed when it ran, WI-1092). One an earlier load declared, which a later load's provision binds as an `eq`, is not judged here again: the provision refuses it where `@[simp]` equations alone define it, and otherwise a comparison through it fails when it runs. The `eq` of a sort that may be provided is not judged here — `Map.eq` is a slot no host implements yet, and a comparison of two `Map`s is refused where it is written. A signature with no implementation is written in a sort without constructors, where a provider can supply it.
- **At the provision**, when the provider is the dictionary a call reaches and nothing stands behind it. Three providers must back every operation of the spec they provide: one **with constructors** (§8.7), a **host-realized carrier** providing a spec at itself or at a ground type (`Int64 provides Additive[T = Int64]` owes `zero`), and a **witness** — a provider without constructors that names a type other than itself (`sort Hi { provides Lo[T = Int64] }` makes `Hi` the provider of `Lo` at `Int64`, and values of `Int64` are not values of `Hi`). What backs an operation here is §8.7's list — a body, a host mapping, a builtin, the spec's default — and not a `@[simp]` equation, since a call through a requirement dictionary cannot be inlined (§5.3). The member a provision supplies for an operation — the provider's own member of that name, a witness's, or the operation an instance binding names — must likewise be one of those. One defined by a `@[simp]` equation alone is refused, even where the spec's default backs the operation: a call naming the member would run the equation and a call through the spec the default, so one call would answer two ways, and a call through a requirement would find nothing to run (WI-885). A carrier's `eq` defined by predicate-headed clauses is not such a member, since the `eq` bridge proves them, and a `@[simp]` equation beside them changes nothing. A provision at the provider's own parameters (`Ord provides WeakOrd[T = T]`) or at a sort without constructors and host (`NonMonotonicStore provides Store`) is a **sub-interface**: its values are its providers' values, and it may leave the operations to them. A forwarding row on a host carrier is read as a sub-interface too, and that is a known gap rather than the rule's intent — `Relation provides LogicalStream[T = T, E = E]` backs none of `LogicalStream`'s construction operations, which no carrier implements.
- At the call, in an operation body, of a body-less member of a sort `S` that may be provided, when its carrier (§5.3) cannot answer it:
  - the carrier is `S` itself, and `S`'s own member runs nothing (`Set.empty()`);
  - the carrier is a sort that supplies no such member, and `S`'s own runs nothing (`LogicalStream.mplus(r, r)` with `r: Relation[…]`).

  A result names a carrier only through a type parameter of `S`, since `Self` in `S` is `S`. Where an argument stands at `S`, the carrier is the sort of its value, and the call is not refused.
- At the call, in an operation body or a rule body, of a body-less member `op` of a spec `S` whose substituted sort the call does not fix. The **operation carrier** of `op` is the type-vars of `S` its signature mentions, in a parameter or in the result, directly or inside an application (`m: M[A]`); `Self` mentions them all. The call fixes what it can of them: a parameter's by the argument, the result's by the type expected at the call itself (not one a later use of its value expects), and any type-var of `S` by a bracket or a `requires` in scope. For a self-representing spec, a value at a parameter typed `Self` fixes the provision's carrier, the provider whose value it is, and so does the type expected at a result typed `Self`. Whatever the call leaves unfixed, in the operation carrier or not, is read off the provisions at what it fixes, as `Iterable.find(xs)` reads `Element` off `List`'s and `let x = Coll.first(foo)` reads `Elem` off the one provision at `C = Foo`. A bracket naming a provider (`Dflt.dflt[Dflt = W1]()`) fixes that provider's provisions, and what the call leaves unfixed is read off them. A spec with no type-vars (`Greeter.greet()`) is fixed only that way, or by a `requires`. Whether one provider or several provide `S`, the call is refused when:
  - it fixes no type-var of `S` at all and names no provider: `let x = Dflt.dflt()`, with nothing expected, even where one provision exists;
  - the provisions at what it fixes give a type-var it leaves unfixed different types: `Conv.tag("km")` over `Meters` and `Feet` at `B = String`, whether or not `Conv` declares `conv`; `let x = Coll.first(foo)` over provisions at `C = Foo` that disagree on `Elem`.

  The substituted sort is then written at the call: a bracket (`Conv[A = Meters].tag("km")`, `Coll[Elem = Int64].first(foo)`) or a `requires` on the operation; in a rule body, on the call's receiver. Two providers at the same substituted sort are not this case: a bracket naming the provider, or a default, chooses between them (§8.7). A provider's own pair of provisions that agree where it heads a binding and bind another type-var apart (`Foo provides Coll[C = Self, Elem = Int64]` beside `Coll[C = Self, Elem = String]`) is this case too: `Coll.first(foo)` reads `Elem` off what the call fixes. A projection `c.Elem` off a `c: Foo` fixes the receiver and nothing else, so it is refused, naming both types.

  A rule written in a sort that requires `S` reads that requirement for a call with no argument at `S`'s carrier, and for one whose receiver is at the parameter the requirement is at: its instance is the one the citation fixes the sort's parameters to. In `sort Sat[C] requires Builds[C = C]`, with `operation fromList(l: List[T = Bit]) -> C` in `Builds`, `rule model(vs: C) :- vs <=> Builds.fromList([?p, ?q, ?r]), …` cited as `Sat[C = List[T = Bit]].model` is answered by the provider of `Builds[C = List[T = Bit]]`; asked uncited, its instance is open, and the clause waits. In `sort Two2[T, U] requires Conv[A = T, B = U]`, `rule direct(?x: T, ?r) :- Conv.conv(?x, ?r)` cited as `Two2[T = Int64, U = Bool].direct` reads `Conv[A = Int64, B = Bool]`, which `Int64` alone leaves to two providers.

What still reaches an unrunnable target when a program runs is a dispatch gap only the run can find — a carrier no provider supplies an operation for. From an operation body it is the fault `OperationBodyMissing`; from a rule body it is §8.3's UNREDUCED comparison, parked as undecided so that a failing sibling still refutes the clause.

**An operation not written yet has the body `todo()`** (WI-20261017-JRHZ0; user decisions 2026-10-17). `anthill.prelude.todo() -> Nothing` is a host function, pure, nullary, and imported like any prelude name. `Nothing` is the bottom sort and conforms to every type, so `operation area(s: Shape) -> Measure = todo()` keeps its signature under the rule above, whatever the signature says — type parameters, an open row, a `requires`. It is the hole Rust spells `todo!()` and Scala `???`:

- **It loads, and runs.** The load gives no warning, and nothing about a program that holds one changes until a call reaches it.
- **Reaching it is a fault**, `NotImplemented`, naming the operation whose body called it — for a `todo()` inside a lambda, the operation that wrote the lambda, not the one that applied it. It is not a domain failure, so it is outside every effect row and no boundary catches it — as `Int64.add`'s overflow is reached from a pure operation — and not the `Error` channel that `match_failed` and `division_by_zero` ride. From a rule body it is a fault of the goal: the goal has no value, the search is reported incomplete, and the hole is named — never a refutation. A search an operation *drains* (a relation, an `execute`) reports that fault as it reports any: as the drain's declared `evaluation_failure`, which names the hole. That raise is the drain's, so a boundary around the drain catches it; the hole itself is caught nowhere.
- **Codegen refuses it.** A backend that lowers a body refuses one that calls `todo()` — an operation's body or a const's value — naming the declaration that holds the hole: there is no host expression a hole could map to, and generated code that compiled one would fail only when it ran. The C++ backend is the one that lowers bodies today; the Rust and Scala generators emit signatures only, and the Rust bundle runs the interpreter, which faults as above.

A body that only calls itself is not the same thing: `stub(x) = stub(x)` loads too, and a call of it never returns.

Parameters are **named bindings** — referenced by name (without `?`) in
`requires`, `ensures`, effects, and the body. This distinguishes them from rule
variables (`?x`), which are pattern-matching unification variables. A
`RequiresBinder` (`requires plus: Monoid[T]`) names an operation-local
requirement slot; like its sort-level peer in §5.2, it is a type parameter and
can be selected by its binder (proposal 058 / WI-840). Other items in the same
comma list are ordinary spec requirements or value preconditions.

**An operation's `requires` list holds two kinds of item, and different machinery
checks them** (proposal 058 §8's split; WI-539 and WI-448 respectively).

- A **value precondition** names a boolean condition over the parameters —
  `requires neq(b, zero)`. It is *proved*, at the call site, from what the caller
  knows: in an operation body any unproved precondition is a load error, and in a rule
  body only a ground **refutation** is one — an under-determined condition legitimately
  floats rather than raising, since a rule-body goal's arguments are variables and a
  precondition over a symbolic one is undecided rather than violated (WI-557/WI-602:
  act on a decided obligation, never on an undetermined one). It is also what §8.5
  turns into a proof obligation.

  **A contract's comparisons are typed in the operation's signature.** Each `=`, `eq`
  and `neq` in a `requires` or `ensures` clause or in a guard of its effects row (§5.5) is
  the call of its carrier's member, typed at the parameters' declared types and `result` at
  the return type, and one that does not type is refused at load: `ensures eq(result, "a")`
  over an `Int64` result, `effects { Boom :- eq(c, 1) }` over `c: Color`. So is a goal there
  calling a spec's member: `requires Pred.ok(x)` over `x: Leaf` is the call of `Leaf`'s `ok`,
  and over an `x` whose type provides no `Pred` it is refused. A comparison of any two values
  is structural equality, `===`. An operation with no body — a host operation, a spec's — is
  held to this as one with a body is (WI-20261109-5VM2G): its contract and its guards are
  typed at its declaration, so `effects { Error[DivisionByZero] :- PartialEq.eq(b, 0) }` over
  `b: BigInt` is refused there. A proof of a guard, a precondition or a contract reads no
  dictionary from the values: where a call's dictionaries were not decided by the typer, the
  proof is undecided. Nor does it read a term that is not its value — a call written with no
  argument, whose term is its bare name (`zero()` is `zero`), or a `const`, which a clause
  keeps as its name: compared, either is a datum unequal to every value. A comparison over one
  is undecided either way, so `effects { Boom :- eq(b, zero()) }` keeps `Boom` at every call
  and `requires neq(b, zero())` is proved at none. A guard is refuted only where each of its
  goals is one the resolver answers over arguments that read as their values, so a guard
  calling a function parameter (`Boom :- g(b)`) keeps its effect; a precondition's or a
  contract's predicate is proved by a clause that writes its arguments the same way
  (`holds(Box[V = Untrusted])` by that fact) (WI-20261109-5VM2G).

  **A name in a contract clause denotes what it names in the operation's scope, as in its
  body** (WI-20261126-78B4M, user decision 2026-11-26). A bare name in an argument of a
  `requires` or `ensures` clause that resolves to nothing there is refused at load: it is not
  the symbolic constant an unresolved bare name in a clause head is (§5.3), the clause being a
  condition on the operation's values. In a goal slot it is a goal, which the goal check
  judges: at the clause and under a negation or a conjunction one that names nothing is
  refused, and under a disjunction or a quantifier it is not yet. A name a binder form in the clause binds (`known(x, lambda (y: Int64) -> y
  + x)`) names its binding, and one inside a quote (`quoted(term: …)`) is held as written (proposal 068 §1.3). A const,
  an entity constructor or a sort named QUALIFIED in an argument is the reference its
  one-segment spelling is: `requires n < Spec.lim` holds the term `requires n < lim` holds
  inside `Spec`, so a caller's precondition written in either spelling discharges a callee's
  written in the other, and a provider restates a spec operation's clause naming the spec's
  const by its qualified name (§8.7). The bare `lim` reaches no const in the provider, whose
  body refuses it too, and is refused there. A qualified name that names nothing — a member
  a sort or a namespace declares nowhere, `Spec.limm` — is refused as in the body, naming the
  segment that is missing (WI-20261126-EZQGX), and a member `internal` hides from the clause is
  refused as that access; in a goal slot too (`requires Spec.limm`), except a discharge's,
  whose antecedents declare the hypotheses its consequent uses. A compound whose functor
  names nothing is refused in an argument as that name is, written bare or qualified
  (`requires n < nosuch(1)`, `below(n, Spec.limm(1))`), and in a goal slot as the goal that
  names nothing. A type alias that owns no members is read as its sort, as in the
  body: `CA.T` over `sort CA = P[T = String]` is `P`'s member, and `CA.Tt` is refused naming
  `P`. A field read on a value (a parameter, `result`, a const), a member one of the sort's
  provisions lends and a member read through a requirement or a type parameter are no such
  name.

  **A load's proofs are made over its whole program, as a later load's are over an earlier
  one** (WI-20261117-8J8NG). A load types and elaborates its rules — their requirement reads,
  their goals routed — before it types the operation bodies whose guards, preconditions and
  contracts are proved with them, and a citation in a body is routed where it is typed. So
  `effects { Boom :- firstIs(r, -1) }` at `g(made[A = Int64, WeakOrd = Descending](1, 5))`,
  where `made` returns the relation of `rule cmp[A](?a: A, ?b: A, ?c) :- WeakOrd[T = A],
  WeakOrd.compare(?a, ?b, ?c)`, is refuted with the rule in the program's file, its first row
  `c = 4`, as it was with the rule in an earlier load. And an operation or a constant a proof
  runs before the typer has reached it is typed there first: where a body is written changes no
  verdict, and `big(n) = n.gt(3)` written after a caller whose guard calls it is run typed. A
  proof that reaches a body the load has not typed — the one being typed (its own recursion
  under a guard, or a body that calls it back), or one whose typing failed — is undecided there.
  One limit remains: a body reached from a rule's own typing — the refutation of a precondition
  at a rule-body call — is typed before the load's rules are elaborated, so a proof of its own
  that runs a rule of the same load may be undecided there, as every body's was before the
  rules came first.

  **An unsatisfied precondition does not suppress the same call's other verdicts**
  (WI-20260830-JM7A8). A precondition is proved from the KB; the call's effects are read
  off the callee's declaration and checked against §5.5's row. The two are independent,
  so a call that fails both is reported for both in one load, and a diagnostic list is
  never silently truncated at the first contract failure.

  **What the caller knows includes the argument's TYPE** (WI-9PGCM). A value
  precondition may name a variable bound in a *parameter type* rather than among the
  value parameters — `send(body: Text[L = ?l]) requires flows_to(?l, Public)`, where
  `?l` is a label the sort carries as a type parameter. Such a variable is decided by
  the call's **type unification**, not by the substitution of arguments for parameters:
  `send(fetch())` with `fetch() -> Text[L = Untrusted]` binds `?l := Untrusted`, and the
  obligation the call must discharge is `flows_to(Untrusted, Public)`. So the clause is
  walked through the call's type substitution before it is proved, exactly as the
  operation's declared effects are. The three-state rule above then applies unchanged,
  and its middle state is what makes this sound: a variable that **survives** the walk
  leaves the obligation *undetermined*, and an undetermined obligation must not be handed
  to the resolver at all. A free variable in a goal is witnessed **existentially**, so
  `flows_to(?l, Public)` would prove itself off an unrelated fact about some other
  label and the contract would gate nothing.

  **Surviving is not the same as being undetermined, and the difference is the
  quantifier** (WI-K88TN). Read the surviving variable's *kind*. A **flexible** one — an
  inference variable no caller has bound and no later pass has solved — is genuinely
  undetermined and floats. A variable the enclosing operation's **own signature binds**
  is not, and this section states no new rule about it — §"Expansion during unification"
  already settles the quantifier: "Inside a body, then, an unwritten parameter is
  **rigid** … At a *call* it is flexible again, and binds from the argument. Same
  variable, two positions". A variable the author *writes* in a parameter type is that
  same family, spelled out there under WI-1FKR2 (`via(b: Box[?t])`), so `?m` in
  `relay(t: Text[L = ?m])` is rigid in the body exactly as `?t` is. What WI-K88TN
  changed is only that the `requires` check now reads that kind instead of treating
  every surviving variable alike. So in `relay(t: Text[L = ?m]) -> Unit = send(t)` the
  obligation is `∀m. flows_to(m, Public)` — **decided**, and false, since only `Public`
  flows to `Public`. It is refused, and the diagnostic names the clause and the repair.

  **The repair is to declare it**, and a declared clause is then an *assumption* inside
  the body it guards — proposal 050's Hoare reading, so an operation's own value
  preconditions seed its body's Γ₀. `relay` writing `requires flows_to(?m, Public)`
  discharges its `send(t)` obligation from Γ and propagates the contract to its own
  callers, where `?m` is flexible again and each call decides it: `relay(banner())`
  loads and `relay(fetch())` is refused naming `flows_to(Untrusted, Public)`. The
  obligation is restated in the vocabulary of whichever signature owes it, so a wrapper
  of a wrapper owes the same declaration — no pass reads a callee's body to discover
  this, and each operation is checked against its signature alone.

  This is **declare-or-refuse**, the same discipline `effects` obeys on the other half of
  this clause list: a body incurring an effect its signature does not declare is a load
  error, not an inferred addition to the signature. The alternative — inferring the
  floated clause onto the enclosing contract — was weighed and rejected: it leaves a
  contract no reader can see in the source (the objection this section makes to invisible
  slots), it needs a call-graph fixpoint to stay modular, and it still cannot place a
  clause naming a variable *no* signature binds, which `f() = send(pick())` over a
  polymorphic `pick() -> Text[L = ?k]` produces and which is refused under either regime.
  A wrapper whose obligation holds for **every** instantiation needs no declaration: the
  clause is decided by proof and not by membership in the declared set, so a goal a rule
  proves for all labels discharges it where a fact about one label does not.

  **A variable no signature binds is a third case, and it has no repair.** The rule above
  reads the surviving variable's kind, and a rigid one has two sources: a signature's own
  parameter, universally quantified and *declarable* — and an **opaque witness** opened
  from a callee's return, which §"In a RETURN the quantifier flips to ∃" mints fresh per
  use. `f() = send(pick())` over `pick() -> Text[L = ?k]` raises an obligation about that
  witness, and no `requires` on `f` can name it: a `?k` written there is `f`'s own new
  variable and never meets the opened one. Such a call is refused and the diagnostic says
  so rather than prescribing a declaration — the value's label is unknowable here, and the
  program must give it a type whose parameter is known or take it as a parameter so a
  caller's label flows in. Nothing may be assumed about an opaque witness; that is what
  makes the opening sound in the first place.
- A **type precondition** names a spec — `requires Ord[T]`, or the named form
  `requires lo: Ord[T]`. It is *never* proved from the caller's Γ. It declares a
  **requirement slot**, which the call fills with a dictionary: its rules are the
  op-scoped requirement in §5.2 (what it licenses, whose frame slots it takes, and the
  supply check that must be able to fill it) and the selection surface below.

The implementation draws exactly this line, which is what makes the split observable
rather than editorial: the call-site contract check splits each clause into its
conjuncts and keeps only the value goals (`is_value_precondition_clause`), leaving the
spec goals to dispatch. The split is per **conjunct** and not per clause because one
comma list may mix the two — `requires neq(a, 0), lo: Ord[T = Int64]` lowers as a
single `conjunction(…)`, and classifying that whole clause once proved the spec half
from Γ, which is precisely what a type precondition must never be (WI-862).

A **named** op-level slot is a type parameter of the *operation*, not of any sort, so
§5.2's named-vs-anonymous rule reaches it only halfway: naming it makes it addressable
in a bracket, and tells two requirements on one sort apart (`cmp2[ok = ByLength, ov =
Descending](…)` over `requires ok: WeakOrd[T = K], ov: WeakOrd[T = V]`), but there is
no value whose type could carry the choice — an op-scoped requirement is evidence
about *this call of this operation* and belongs to no instance (proposal 058 §3.9).
§5.2's inference for an omitted named slot therefore stops at the sort level and does
not run here: a named slot of an operation is written at each call.

`requires` is checked before execution and therefore cannot reference
`result`. `ensures` and `effects` may reference the reserved `result`, which
denotes the return value; a named-tuple return can be addressed through normal
field access (`result.a`, `result.b`). A parameter named `result` is refused.
Inside an operation body, `result` has no reserved output meaning and follows
ordinary lexical binding rules. This delivered widening is proposal 041 /
WI-261.

**Operation type parameters** (`[T1, T2, ...]`) declare per-call polymorphic slots scoped to a single operation invocation. They may appear in the parameter list, return type, requires/ensures, and effects positions. At a call site the bindings can be written positionally (`foo[Int64, String](args)`) or named (`foo[T1 = Int64, T2 = String](args)`), with the positional-first rule borrowed from `SortBinding` (see §5.2). Operation type parameters are **per-call** — each invocation binds them afresh — in contrast to sort-level type parameters which are pinned at sort instantiation. See `docs/proposals/042-explicit-type-parameters-on-operations.md` for the full design and `docs/design/operation-call-model.md` §"Operation type arguments" for the runtime threading through `frame.requirements`.

**A bare spec member in a signature is a type parameter, spelled shorter** (WI-201). `Spec.Member` in an operation's parameter, return or effect type — where `Member` is a type parameter of a constructor-less sort `Spec` — is a fresh operation type parameter `P` with `requires Spec[Member = P]`: `operation cmd(s: WorkItemStore.State)` is `operation cmd[P](s: P) requires WorkItemStore[State = P]`, and typechecks as that does. Every occurrence in one signature is the same `P`; another operation gets its own. The members of one spec named in one signature are one instance of it: `total(c: FiniteCollection.C) -> Int64 effects FiniteCollection.E` is `total[P, Q](c: P) -> Int64 effects Q requires FiniteCollection[C = P, E = Q]` — the collection `c` is, and the effect its own walk incurs. A member the signature does not name is that instance's all the same, read off the carrier's provision where the requirement is supplied; a call at a carrier whose provisions do not say it is refused. In the operation's body the spelling names the same member (`mapElems[EffP = {Llm.E, Error}](…)` under `llm: Llm.C … effects {Llm.E, Error}`), and a member the signature did not name has no instance there and is refused. A member that backs such an operation for a provider restates the signature, and the two are compared type parameter for type parameter, the sugar's among them (§8.7). The parameter has no name but the spelling. A diagnostic prints it as `Spec.Member` — through an alias, as the alias is written — and a call's bracket does not bind it: a key that reads as the member is resolved as any key is, among the parameters the operation and its sort declare and then the requirement slots, and a positional binding counts the parameters the operation writes in its own bracket. At a call it is fixed by the provision at the carrier — the argument's, or the one the calling scope's own clause says — by an argument typed by it, or by the type the result is expected at; where a signature leaves a call none of these, the parameter is written in the bracket instead. This is how a position is typed that takes a value of any sort providing the spec (§8.2). Outside an operation signature and a rule head (§5.3) — a field type — the bare form is not sugar, and stays the refusal it always was. **Inside a carrier, it names the carrier's binding** (WI-20260923-ZBWMC): in a block of a sort that provides `Spec` — its body, or a `namespace <Sort>` secondary entry (§5.1) — `Spec.Member` is the type that block's `provides` clauses bind `Member` to, so under `provides WorkItemStore[State = WIS]` it means `WIS`, with no parameter and no requirement. Only a `provides` clause does this; a `fact Spec[…]` is not a provision (§5.1). The narrowing reads the provisions written in the operation's own block, but a sort's provisions are the sort's wherever they are written, so if the sort's provisions give `Member` **more than one binding** — two in the block, or one in the body and another in a secondary entry or another file — `Spec.Member` names no one type there and is a **load error** listing every binding (`docs/design/path-dependent-types.md` §5.3, "two carriers in scope"): write the type meant, or take it as a parameter. A sole binding no signature in the block could spell — a family (`State = ?x`, `State = List`, which `State = List[T = ?]` is; a constructor at a higher-kinded slot is none), another sort's abstract member, an operation — narrows nothing, and the sugar keeps its generic reading. A higher-kinded member is applied as written, and each reading above holds for the application:

```anthill
operation lift(x: Int64) -> Mon.M[Int64] = Mon.pure(x)
                                 -- is lift[P[T]](x: Int64) -> P[Int64] requires Mon[M = P]
operation viaOption() -> Option[Int64] =
  let o: Option[Int64] = lift(7)
  o                                                            -- some(value: 7)

sort R2
  sort E = ?
  sort T = ?
  entity r2(t: T)
end
sort R2Mon[E]
  provides Mon[M = R2[E = E]]
  operation pure[A](a: A) -> R2[E = E, T = A] = r2(t: a)
  operation lift(x: Int64) -> Mon.M[Int64] = r2(t: x)       -- Mon.M is R2[E = E] here
end
operation viaR2() -> R2[E = String, T = Int64] = R2Mon[E = String].lift(7)   -- r2(t: 7)
```

Inside `Mon`'s own declaration, `Mon.M[A]` is `M[A]`. In the body of an operation whose signature spells `Mon.M`, the spelling is the signature's `P`. `lift(x: Int64) -> Mon.M[Int64]` used to load and answer `?_`: the application read the spec's own `M`, which nothing binds at a call.

A variable written in a parameter type is a type parameter of the operation, as one its bracket declares is. `operation viaInline(b: List[T = ?t]) -> Type requires TypeValue[T = ?t] = tyOf(b)` declares `?t` as `operation viaBracket[U](b: List[T = U]) -> Type requires TypeValue[T = U] = tyOf(b)` declares `U`, and the two are read alike wherever an operation's type parameters are: the arguments that bind it are joined, a requirement forwarded to it is refused naming it (§5.2), a member restating a spec operation pairs it by its place (§5.2), and its read as a value is a requirement dispatch, refused without the clause (below). An operation's type parameters are those its bracket declares, then those the member sugar mints, then the variables its parameter types write, in the order they are first written, and one variable is one parameter everywhere the declaration writes it. A call's bracket binds the first of these alone (*What a key may name*, below). An anonymous `?` is no parameter: it names nothing and ties nothing. Nor is a slot an alias's definition leaves open: it is unwritten in the parameter's type, and is named as an unwritten slot is (§8.1).

**A type-parameterized operation as a FUNCTION VALUE** (WI-1083). A bare operation name in a
function-typed slot denotes the operation as a value — its eta expansion, `inc(n: Int64) ->
Int64` becoming `(Int64) -> Int64` (§4.4 "Arrow types"). When the operation declares type
parameters, or its signature otherwise binds a logical variable, the value's type is the **∀**
over them: `idp[A](x: A) -> A` denotes `∀A. (x: A) -> A`, whose structural form is
`TypeExtractor.PolyType(binders, context, body)` (§4.4), with an **empty** `context`: an
operation's constraints are its written `requires` clause, which the declaration already owns.
The **reference** is where the ∀ is eliminated, which is §5.6's rule read at a value rather than
at a call — a type parameter is the caller's to instantiate — so two references to one operation
are instantiated separately and share no variable, and the operation may serve two element types
in one program.

A reference owes what a call of the operation owes. A requirement the reference fixes at a type
parameter of the calling declaration that declares nothing about it, or at a type no provision
answers at, is refused where the reference is written, as the call would be (§5.2):
`m[U](y: U) -> Type = app1(tyOf, y)` is refused as `tyOf(y)` is, and the clause it prints is the
repair. An operation used as a function value is the lambda that calls it: `app(useS, a)` is `app(lambda (x: A) -> useS(x), a)`, and the call in it is typed at the instance the value is used at, which the parameter it is passed to or a sibling argument may fix. A member of a spec named on its application where a function is expected is the same: `Additive[T = Int64].zero` at `() -> Int64` is `lambda () -> Additive[T = Int64].zero()`. So `applyL(5, [tyOf])` over
`applyL[X](y: X, gs: List[T = (x: X) -> Type])` applies `tyOf` at `Int64`. An element only the
result names is fixed by the result of the arrow the reference is expected at, and one nothing
fixes is refused at the reference. A lambda or an operation name in a construction's field is
typed at the instance the construction states, by its bracket or by the type it is expected at,
the field written by name or by position.

**Which variables the ∀ quantifies** is the same set §8.1 uses to decide which *return*
variables are existential, read positively: a variable named in a **parameter** type, in a
**`requires`** clause, by the operation's own **`[A]`**, or by its declaring sort's parameter.
So an operation that writes no brackets at all still generalizes — `mplus(a: LogicalStream[T = ?A,
E = E], b: LogicalStream[T = ?A, E = E]) -> LogicalStream[T = ?A, E = E]` binds `?A` for exactly
the reason §8.1 does not open it — and the two rules partition a signature's variables between them rather than competing for
one. The quantification happens at the lift, where the operation is referenced: the declaration holds its type parameters (above) and no ∀. The
same set is what the **body** is checked under, skolemized (§"Expansion during unification",
WI-1FKR2): a variable this list quantifies is the caller's to instantiate, so the body may use it
and never constrain it.

**The two readings of a bare operation name, and what partitions them** (WI-20260828-2TMB5). A name written without parentheses has two candidate readings: the **eta** one above, and the **zero-arg call** — `operation main() -> Int64 = total`, where `total` denotes its *result*. In both a reference to an operation of a parametric sort fixes the sort's parameters as a call does: each reference has its own, taken from where it stands, so over `sort Box[V]` with `operation empty() -> Box[V]` and `operation wrap(x: V) -> V`, `let b: Box[V = Int64] = empty` and `let f: (x: Int64) -> Int64 = wrap` hold, and `wrap` is a function at `Int64` in one place and at `String` in another. **The same partition governs a RULE-BODY slot** (WI-20260902-CZJ2N): `rule c(?v) :- ?v <=> seven` binds 7, exactly as `?v <=> seven()` does — and so does a **dotted** name of one, `?v <=> Box.zero` binding what `?v <=> Box.zero()` binds (the call is made where the chain is reduced as an operand, so its *term* is still the chain and `fact f(Box.zero)` is still matched by the goal `f(Box.zero)`; §6.7, *A dotted paren-less name in a LOGICAL position*) — and `rule r(1) :- flag` runs the operation's relational view where it used to fail silently — with `not(flag)` then *succeeding*, negation-as-failure reading a goal that could not run as a proof. Which reading a rule body takes is **type-directed** in exactly the same way: an arrow-typed slot lifts, everything else calls. Only a **nullary** operation has the second; for every other operation a zero-arg call is an arity error (§"A call must fill the parameter list exactly"). So a **non-nullary** bare name has exactly one reading, and it needs an **arrow to lift against**: written where the slot's declared type is not a function type — an `Int64` field or parameter, a type parameter the call site has not pinned to an arrow — it denotes **nothing**, and that is a load error naming the operation. The same error covers an operation with no function-value form at all (a body-less builtin or spec declaration, which cannot eta-lift because the typer's accepted set must stay a subset of the evaluator's), reported at the reference rather than wherever its return type first fails to conform. **The refusal is not a narrowing**: every position that could lift still lifts, through the function-typed-slot rule above, which is the only one that ever had an arrow to lift against. Lifting *without* one is what this rule forbids, and it is forbidden because such a value cannot be **minted**: the expected arrow is what pins both the requirement dictionary and the argument-spread labels (§"Applying a lambda", WI-1087), so an operation lifted against nothing yields a function value that dispatches on an empty dictionary and spreads its arguments by source order — a silently wrong answer, measured. Until WI-20260828-2TMB5 the zero-arg reading was ungated, so a non-nullary bare name silently denoted its **return type** in any slot the eta rule declined: `entity plain(v: Int64)` fed `plain(inc)`, with `inc(x: Int64) -> Int64`, loaded clean because `Int64` *is* the declared field type, while the applied spelling `plain(inc())` was an arity error. That fall-through was the same one WI-1063 found laundering an existential return and WI-1083 a ∀; both repaired the *eta* rule so fewer references reached it, and this one repairs the reading itself.

**A declared type parameter may carry a DEFAULT** (proposal 069 §1.3; WI-850 refused the form until then). `operation decode[T = String](bytes: Bytes) -> T` declares the type a call takes for `T` where nothing else binds it; its value is written as a type argument's, so a row parameter's default is a written row (`[E = {}]`), and `[T = ?]` is the bare `T`, which declares none. At a call a parameter is settled in this order: (1) a binding the call writes (`decode[T = Json](b)`); (2) inference — the arguments, the requirements, the receiver and the expected result; (3) its declared default; (4) the unconstrained-parameter refusal. Each argument is checked at what its parameter is settled to, one the arguments left open included: under `sort Both` with `requires Wide[W = Int64]` and `requires Wide[W = String]`, `optOf[Y](x: Wide[W = Y]) -> Option[T = Y]` applied to a `Both` is at `Int64` where an `Option[T = Int64]` is expected, and is refused where an `Option[T = Bool]` is. A default fills silence and never overrides evidence: over `which[T = String](o: Option[T])`, `which(some(42))` is at `Int64` and `which(none())` at `String`. It is installed once, in declaration order, where the call's own inference is done, and every check after it reads the parameter through it; a default naming an earlier parameter (`[T, U = List[T = T]]`) is read at what the call has there. A call written as an argument meets its slot's type first — `wantI(pick())` is at `wantI`'s — and a `let` with no evidence is the boundary: `let o = pick()` is at the default, and a later use at another type is refused. In a rule body too, a type default being context-free; but the clause types a variable from all of its goals before its calls, so a later goal of the clause is evidence (`?o <=> pick(), wantI(?o, ?n)` is at `Int64`), and the default reaches only a call nothing in the clause fixes. A rule-body call's own `requires` that the default fixes is decided at load, as one its arguments fix (§5.3). A default may name the bracket's earlier parameters and the enclosing sort's. It is refused at the declaration, and not recorded, where it names its own parameter or a later one; where its kind is not the parameter's — a type for a parameter the signature uses as an effect row, or a row for one it uses as a type, an operation's parameter declaring no kind but its use (an element of a row — the operation's `effects`, an arrow's, a written one — or the value of a sort's effect-row slot, `Stream[T = Int64, E = E]`, is a row use); where it holds a value; and where it holds a variable that is no parameter (`[T = List[T = ?x]]`) or leaves a slot out (`[T = List]`, which `[T = List[T = ?]]` is), a slot it would leave open. *Not yet:* a bare zero-arg call (`let o = pick`) does not take it — that reading settles none of the callee's type parameters, the unconstrained-parameter refusal included (WI-20261024-97QN7). A refusal quotes the default as the type it lowered to, never its source text. A declared default is reflected as `anthill.reflect.OperationTypeParamDefault(op, param, default)`. Code generation emits the parameter without its default: a Rust function and a Scala method admit none, and a generator from the parsed file emits no call a default could fill.

**An operation's higher-kinded parameter** (proposal 074 stage 8). An operation declares one with the sort's spelling. Its own parameters only count the parameters of the constructor it takes (§5.2, *A higher-kinded parameter takes a constructor*):

```anthill
sort Mon[M[T]]
  operation pure[A](a: A) -> M[A]
end
sort OptionMon
  provides Mon[M = Option]
  operation pure[A](a: A) -> Option[A] = some(a)
end
-- ListMon provides Mon[M = List], BoxMon provides Mon[M = Box] (`sort Box` with `sort V = ?`)

operation lift[F[T]](x: Int64) -> F[Int64] requires Mon[M = F] = Mon.pure(x)

operation viaBracket() -> Option[Int64] = lift[F = Option](7)     -- some(value: 7)
operation viaPositional() -> List[Int64] = lift[List](7)          -- [7]
operation viaExpected() -> Box[Int64] =
  let b: Box[Int64] = lift(7)
  b                                                                -- box(v: 7)
```

A call fixes `F` as it fixes any type parameter: by its bracket, by position, by an argument, or by the type its result is expected at. Where one of these fits two constructors, the call is refused. The refusal names both constructors and the bracket that picks one:

```anthill
sort PairMon
  provides Mon[M = Pair[Int64]]
  operation pure[X](a: X) -> Pair[Int64, X] = Pair.pair(fst: 0, snd: a)
end
operation size[F[T]](m: F[Int64]) -> Int64 = 0

operation expected() -> Pair[Int64, Int64] =
  let p: Pair[Int64, Int64] = lift(7)       -- refused: fits `F = Pair[A = Int64]` and `F = Pair[B = Int64]`
  p
operation argument() -> Int64 = size(m: Pair.pair(fst: 1, snd: 2))         -- refused, naming the same two
operation bracket() -> Pair[Int64, Int64] = lift[F = Pair[A = Int64]](7)   -- pair(fst: 0, snd: 7)
```

Neither the last parameters nor the providers of `requires Mon[M = F]` choose. That is where an operation's parameter differs from a spec's own parameter, whose providers do choose (§5.2). Kinds count: under `sort Eff` with `effects E = ?` and `sort T = ?`, `let e: Eff[E = {}, T = Int64] = lift(7)` fits the one constructor `F = Eff[E = {}]`, because `E` is a row and `F`'s parameter takes a type. A parameter of a higher-kinded parameter is a type, or an effect row by use (§5.2), and it takes no parameters or default of its own, so `lift[F[G[T]]]` and `lift[F[T = Int64]]` are refused where they are written. A higher-kinded parameter declares no default either: `lift[F[T] = Option]` is refused.

**Every call-site binding must land, and only an operation body may carry one** (WI-839). Within one bracket, each binding must reach a **distinct** target of the callee. Four ways it can fail, all **load errors**: a named key naming no target; the **same key twice**; a positional with no parameter **left** to bind (those a named key already took do not count as available); and a callee that is neither an operation nor a constructor — a function value, an applied rule citation — which has no type-parameter list for a bracket to bind. A constructor's list is its sort's (below).

**What a key may name — two rungs, in order** (WI-841, proposal 058 §4.2). (1) A declared **type parameter**: the operation's own, **or its enclosing sort's**. Both scopes, one list — an operation may not declare a parameter whose name collides with its sort's, so no key has two targets, and that collision is refused at the *declaration*. A parameter the member sugar mints for `Spec.Member` is not declared and is not in the list, and neither is a variable written in a parameter type: `hd[t = Int64](xs)` over `hd(xs: List[T = ?t])` is refused, its key naming no target, and so is `hd[Int64](xs)`, a positional with no parameter to bind. (2) A requirement's **spec short name**, when it picks out exactly **one** *anonymous* requirement slot of the callee — its own `requires`, its enclosing sort's, or, for a body-less spec op, the spec being dispatched (`Monoid.combine[Monoid = AddM](a, b)` selects the dictionary backing that very call). The value there names a **witness sort**, and the binding *selects* that provider for the slot: explicit selection outranks both the search for a unique provider and a deferral to the enclosing frame's dictionary. It may instead name a **requirement of the enclosing declaration** (*A call through a requirement's name*, below). A slot the author **named** (`requires m: Monoid[T]` — WI-840; proposal 058 §4.7) is reached by its binder under rung (1) — which both pins the parameter and selects — and is no longer answered by its spec's short name, so one bracket cannot bind one slot twice. A **positional** binding is rung (1) only: a requirement slot has no position a call site could count to. It takes the next parameter of that one list no key took, the operation's own first and then its sort's: `Cell.pick[String](1, "s")` over `pick[W](x: V, y: W)` binds `W`, and `TypeValue.type_value[Option[T = E]]()` binds the spec's `T` as `type_value[T = Option[T = E]]()` does.

Three refusals belong to rung (2), all **load errors**: a **qualified** key (`fold[algebra.Monoid = AddM]`) is refused rather than resolved — resolving it would make selection depend on the *caller's* imports, while the supply path consults no scope at all, and every selection a short name cannot express is written by naming the slot; a short name matching **two or more** anonymous slots (the gate that makes matching by short name sound at all); and two keys selecting **different** witnesses for one requirement.

A selection is for one requirement of the callee. A callee with two requirements on one sort takes a witness for each: `Entry.cmp[K = String, V = Int64, OK = ByLength, OV = Descending](…)` over `requires OK: WeakOrd[T = K]` and `requires OV: WeakOrd[T = V]` selects `ByLength` for the keys and `Descending` for the values, and each witness is validated against the bindings of its own requirement. The two may equally be carried by the value's type, or one be written in the bracket and the other carried by the type. A selection for one requirement says nothing of another: where one is selected and the other left out, the other is decided as an omitted named slot is at a call that selects nothing (§5.2). Two requirements on one sort at one type, each under a name of its own, are two as well (§5.2): `Semi.mulAdd[T = Int64, Plus = Sum, Times = Product](2, 3, 4)` over `requires Plus: Mon[T]` and `requires Times: Mon[T]` selects a provider for each. Where the callee states one requirement again under no name (§5.2) — on the sort and again on the operation — a selection under the name, or under the sort's short name for the line that has none, is the selection for that requirement, and two different witnesses for it are refused, naming both.

**A call through a requirement's name** (WI-20261013-50ZMN). Where the declaration a call is written in names a requirement — `requires Plus: Mon[T]`, on the operation or on its sort — `Plus.combine(a, b)` calls `Mon`'s operation `combine` and is dispatched through the dictionary that declaration holds for `Plus`. It is the call `Mon.combine[Mon = Plus](a, b)`: the rung-(2) key of the call's own dispatch, with the requirement's name for its value where a witness sort would stand. With `requires Times: Mon[T]` beside it, `operation mulAdd(a: T, b: T, c: T) -> T = Plus.combine(Times.combine(a, b), c)` answers 10 at `[T = Int64, Plus = Sum, Times = Product](2, 3, 4)` and 20 with the two providers swapped. The name is a type parameter of its declarer (§5.2), so the dotted callee is read this way where its head is one that a `requires` line names and the required sort declares an operation of that name, or provides a sort that does: under `requires O: Ord[T]`, `O.compare(a, b)` is `WeakOrd`'s `compare`, read through the `WeakOrd` dictionary an `Ord` one holds, and written in full it is `WeakOrd.compare[WeakOrd = O](a, b)`. The call written in full reaches further than the name: an operation the requirement's dictionary holds only past a `requires` — `PartialEq`'s `eq` beneath `Ord`, by way of `WeakOrd`'s `requires Eq[T]` — is read as `PartialEq.eq[PartialEq = O](a, b)`, and `O.eq(a, b)` is no call, as `Ord.eq` is no name. A head that is a value is a method call on the value, as it was, and any other is a qualified name. An operation the spec gives a body of its own is read through a name in the same two spellings — `Plus.twice(a)` runs the member `Plus`'s provider has for `twice`, and the spec's body where it has none — and its key takes a witness as a body-less operation's does: `Mon.twice[Mon = Sum](a)` runs `Sum`'s instance, its member for `twice` or the spec's body, whose own calls read that instance (§8.7, *A call that names its witness*).

The name says which requirement, and not that it fits: the requirement must be at the call's own type, and `Plus.combine(1, 2)` under `requires Plus: Mon[T]` is a load error, as a call at `Int64` is not read from `requires Mon[T]`. So it is at a higher-kinded carrier: `M.unit(42)` at a result typed `Option[T = Int64]`, under `requires M: CpsMonad[F = G]`, names a requirement at `G` and is refused. A witness sort selected at the same key outranks the name's reading as it outranks every deferral — `Mon.combine[Mon = Sum](a, b)` reads no requirement.

The same value answers a callee's **anonymous** requirement of that sort: `Fold.all[Mon = Plus](xs)` hands `Fold`, which states `requires Mon[T]` under no name, the enclosing declaration's `Plus` dictionary. A callee's *named* slot takes it as the forward below (`[M = Plus]`), through the parameter the name is.

A call that names none is refused where two requirements under two names both answer it — each covers it, or holds a dictionary that does, as two on `Ord` both hold a `WeakOrd` — at a spec operation's call, written as a qualified name or as a method of its argument, and at a callee's requirement the call leaves unsaid — naming both and a spelling that picks one: the name's where the name reaches the operation, and the call written in full where it does not. Two requirements at two types are not such a pair: a call's own element tells them apart, and it is read from the one at its type. Two with no name at two instances that the call's own elements do not tell apart are such a pair: under `requires Conv[A = T, B = Int64]` and `requires Conv[A = T, B = Bool]`, `Conv.conv(x)` with `x: T` — `conv(x: A)` writes nothing of `B` — is refused, in an operation and in a rule of the sort alike, naming both; it is not read from the first written. Its bracket writing what tells them apart, `Conv[A = T, B = Bool].conv(x)`, reads the one it writes, and a rule's citation fills it as the sort's requirement there.

A requirement a call fixes only in part is answered at load as §8.7 answers a dispatch: under `requires Spec2[B = P]`, which leaves `A` unwritten, `useB(nosp(n: 5))` takes the one provision that agrees with `B = NoSp`, the more specific of two that agree, or the default, and is refused naming the candidates otherwise. Inside the body the unwritten slot is the instance's own type, any type: a call there at a type of the body's own, `Spec2.both(a, b)` with `a: WIS`, is refused.

**A selected witness is validated at the call site** (proposal 058 §3.5). The witness is the sort a selection names, as `ByLength` in `[O = ByLength]`. It must provide the spec **at the call's own bindings** — a witness that provides it at other bindings is as loud as one that provides it not at all. It may be any provider of the spec, a **concrete** one — a sort with constructors — included (proposal 074 stage 9; WI-20260911-TX0G6 refused one where a value at the call reads its provider, and WI-20261122-CXR5B admitted one where none does). A call uses the dictionary its operation is handed before the provision of its arguments' own sort (§8.2), so a bracket naming that sort's provider says which one the call means: inside an operation handed `Alt`'s dictionary of `Tag[T = Leaf]`, `Tag.tag[Tag = Leaf](leaf(k: 0))` answers `Leaf`'s own `tag`. Where nothing is handed it names what the bare call chooses, and it tells apart two providers nothing else does: `Dflt.dflt[Dflt = C2]()` over two data sorts providing `Dflt[T = Int64]`, `SortedSet.empty[T = String, O = ConcOrd]()` with an ordering of `String` that declares an entity of its own, and `Src.make[Src = Ones]()`, a value of `Ones`. A selection applies to the call's **own** goal and not to the sub-goals a conditional witness resolves: those search, as they always did. To steer one, name the witness's own slot in the key's value position (`fold[Monoid = ListM[O = MyEq]]`), where the selection happens at the witness's boundary as a callee slot again.

**Both call-site spellings validate alike, and a type is held to the first rule only** (WI-20260911-TX0G6). A companion receiver's binding of a named slot, `SortedSet[T = String, O = W].empty()`, is refused exactly where the callee's `SortedSet.empty[T = String, O = W]()` is, and in the same words. That covers a value with no sort head and a sort that provides nothing. A **type** that carries a named slot's witness — the type of a parameter, a result or a `let`, or the type inference writes for a bracket-less construction — is held to the first rule only, that the witness provide the spec: `SortedSet.empty[T = Pair[Int64, Int64]]()` itself infers `O = Pair`, the prelude's own ordering of pairs, and every later call reads that back out of the value's type. A named slot bound at a call to one of the enclosing declaration's own **parameters** selects nothing. It is a **forward**: `[O = OE]` inside a sort declaring `requires OE: WeakOrd[E]` means whatever that sort's caller chose for `OE`, and it means the same in either bracket spelling as in a type. A forward is answered by the enclosing frame's dictionary **for that parameter**, and by nothing else. That dictionary is the parameter's own named slot, on the sort or on the operation, or a slot a requirement of the enclosing declaration binds to it: `requires PersistentCollection[C = SortedSet[T = E, O = OE], …]` holds `SortedSet`'s own `O` dictionary, for `OE`. A requirement that merely covers the slot's goal is not the parameter's and is never used in its place — another parameter's slot of the same spec, or an anonymous `requires WeakOrd[E]` — and no dictionary is constructed for the goal either. The value was built with the parameter's provider, and any other answers for a different ordering. So a **plain** parameter (`[O = P]`, or a set typed `O = P`, beside `sort P = ?`) that no such requirement ties to a dictionary is refused. The refusal is the same on every route a forward takes: a direct call, a call through the spec, an operation used as a function value, and either bracket spelling (WI-20260923-WN9P8). A key reached by a spec short name (rung 2 above) binds no parameter, so it has nothing to forward through: a value there that names a requirement of the enclosing declaration on that sort is a selection of it (*A call through a requirement's name*, above), and any other parameter is refused.

The bracket is read in exactly **three** positions: on a call **in an operation body**, written applicatively or as a dot; on a citation of a rule that declares type parameters or requirements, in an operation body or as a rule-body goal, as a call's is — `cmp[A = Int64, WeakOrd = Descending](1, 5, ?c)`; and as a rule **head's** type-variable introducer, where only the *bare* form is accepted (`keep[T](…) = …`, §8 — a concrete binding such as `r[A = Int64](…)` is an error). Written **anywhere else** it is a load error naming the callee — a rule-body goal of a relation that declares nothing, a `fact` head, a `constraint`, an operation's `requires` / `ensures` contract expression, and any other position: the rule is *"read or refused"*, enforced by checking that some lowering consumed the bracket rather than by a list of positions, so an unlisted position refuses too. A sort's bracket written before a relation's name in a rule-body goal is read as a citation reads it (§8.1): over `rule el(?x: T) :- src(?x)` in `sort Wrap[T]`, the goal `Wrap[T = Int64].el(?x)` passes `el` the `SortDomain[T = Int64]` its typed head reads and answers `src`'s `Int64` values alone, and so does the goal through an alias that fixes `T`. Written before a relation named as a value (`?r <=> Wrap[T = Int64].el`), or before a goal of a relation with no clause of its own (`SortDomain[T = Colour].fill(?x)`), it is refused: nothing passes it on. A rule body selects an instance on a citation of a rule that declares the requirement; elsewhere it calls an operation whose body carries the bracket (proposal 058 §4.2). This is distinct from a parameterized **type** written in term position (`is_modifiable(Cell[V = Int64])`, §5.2), which is a different production and remains valid wherever a type may be written. A bracket written alone on an operation or a relation — `two[1, 2]`, `mine[1, 2]`, a head `fact myrel[T = Red]` — is a load error in every position: a rule is an operation, and the bracket on either writes its type arguments, never its arguments.

A dot call carries the bracket of the call it resolves to. The bracket written on the member of a dot on a value is the type arguments of the call the dot is replaced by: over `ByHeat` and `ByName` both providing `Score[T = Colour]`, `red().score[Score = ByHeat]()` is `Score.score[Score = ByHeat](red())`, and `xs.map(f).map[Dst = Int64](g)` binds the second `map`'s `Dst`. The bracket is read where a call's is, by the rule above, and a key the call does not take is refused as on the applicative spelling. A selection of a provider of the spec the receiver's own member backs makes the dot that spec operation's call: `leaf().describe[Desc = W]()` is `Desc.describe[Desc = W](leaf())`. A dot that makes no operation call refuses the bracket: one that reads a field or a relation's column (`p.x[T = Int64]()`), one a `@[simp]` dot rule rewrites, and one on a receiver that denotes a sort (`t.tag[T = Int64]()` after `let t = Box[V = Int64]`), whose call is written on the sort. A qualified companion receiver keeps the bracket and reads it as the call's type arguments: `Map[K = String, V = Int64].empty[T = Int64]()` means what `Map.empty[T = Int64]()` means. Off a call the bracket is not admitted (`?x.field[T = Int]` is a syntax error).

**A companion receiver's bracket BINDS the sort's type parameters for the call** (WI-20260829-W6JH0, WI-20260911-RS2G4). `Map[K = String, V = Int64].empty()` — proposal 035 form (3) — means what form (1)'s `let m: Map[K = String, V = Int64] = Map.empty()` means, and 035 says how: it "desugars to `empty()` resolved within the scope of `Map`, with `K` and `V` bound at the call". So the receiver writes the **same** channel the callee bracket writes — rule (1) above spans the operation's parameters *and its enclosing sort's* — and the two spellings `Map[K = Bool, V = Bool].size(m)` and `Map.size[K = Bool, V = Bool](m)` are one call with one verdict, reported at the same site with the same words. A receiver naming a sort that provides the callee's spec binds the spec's parameters as that sort's provision binds them: under `Numeric provides Additive[T = T]`, `Numeric[T = String].add(1, 2)` is refused at `add.a`. Previously the bindings were erased when the callee was flattened to its name segments, so the bracket constrained nothing at all; W6JH0 then read it in **one** place — as the call's result, and only where the callee's declared return was the receiver's own sort — which left it a **silent wrong answer** on every other member: `Box[T = Int64].empty()` in an `Option[T = Letter]` position loaded clean, because nothing else carried `T` and the expected type pinned it instead. Typing the result is now one *consequence* of the binding rather than the rule: a callee returning some other type (`Map[…].size(m) -> Int64`) is checked against the receiver's bindings through its arguments, exactly as the callee spelling checks it. Where both brackets are written and bind one name differently, that is a **contradiction the author wrote** — one error naming the parameter and both sources — and not a precedence question, since both now bind one variable. The **callee** bracket reaches the result as the receiver's does, since the return is written (`Map.empty() -> Self`, proposal 070): `Map.empty[K = Bool]()` and `Map[K = Bool].empty()` are both a `Map[K = Bool]`, its `V` — which nothing fixed — left open (§8.1). A bracket names the instance the call is at and says nothing more of the result, which is what the operation declares, read at that instance. A return that names the sort's parameters is at the receiver's: `Map[K = Bool].empty()` above, and `Pair[L = Int64, R = String].swap(p)` over `swap(p: Self) -> Pair[L = R, R = L]` is a `Pair[L = String, R = Int64]`. A return written at one instance is that instance wherever the call is: over `operation ints() -> Cell[V = Int64]`, `Cell[String].ints()` is a `Cell[V = Int64]`. A slot the return leaves open is the operation's to choose: over `operation empty() -> Cell`, `Cell[V = Int64].empty()`, `Cell.empty[V = Int64]()` and `Cell.empty()` are each some cell, accepted where any cell is taken and refused where a `Cell[V = Int64]` is asked for. A constructor in an operation body is called as an operation is: over `sort Box[V]` with `entity mk(v: V)`, `Box[V = Int64].mk(5)` binds `V` for the construction, the field is checked at it — `Box[V = Int64].mk("s")` is refused at `mk.v` — and the value is a `Box[V = Int64]`. The bracket on the constructor itself is the same binding: `Box.mk[V = Int64](5)` is that construction, checked and typed at the same sites, and where it and a receiver bind one parameter differently that is the contradiction above. A constructor declares no type parameters, so the keys of its bracket name its sort's — any of them, whether or not a field is typed by it: over `entity left(l: L)` in `sort Pair[L, R]`, `Pair.left[R = String](5)` is a `Pair[L = Int64, R = String]`. A positional takes the sort's next parameter no key took, in the order the sort declares them, as in the constructor's type (§8.2): `Box.mk[Int64](5)`. A requirement slot the sort names is one of its parameters, bound and validated as on an operation; a spec's short name is not a key of a constructor, the value built carrying no dictionary for an anonymous requirement. A key the sort does not declare, a parameter bound twice and a positional past the sort's parameters are load errors, as on an operation. A construction's bracket is written with the argument list — `Box.hole[V = Int64]()` for a constructor without fields. Written without it, `Box.hole[V = Int64]` is the constructor's TYPE, as a bracket is in every context (§4.4, *A name has a reading in each context*; WI-20260902-JB6RS): standing alone in a value position, where it is a type value and refused where a `Box` is expected, as much as an entry of another bracket (`Cell[V = Box.hole[V = Int64]]`, §8.2). It was a load error naming the applied spelling until then. In a clause's term positions — a rule body, a fact or rule head, a pattern — a constructor is a term the clause matches, not a call, and a bracket written on one applied there, the receiver's or its own, is a load error.

A receiver that denotes a sort takes a dot as the written companion call. A receiver denotes a sort when it is a written type, `(Box[V = Int64]).tag()`, or a name a `let` bound to one, `let t = Box[V = Int64]` then `t.tag()`. The member is an operation, a constructor, a rule or a type member of that sort, or an operation one of its provisions lends (§8.7); the arguments are the call's as written, the receiver filling no parameter; the bracket binds the sort's parameters, a positional argument binding the next parameter no name took, and a receiver that is an alias binds the parameters the alias fixes (§5.1). A rule is the relation the written `Box.rows(…)` cites, and in a rule body a bracket on it is refused as the written one is. A type member is the type its written name is, in a type and as a value, read at the parameters the receiver binds (§8.1): under `let t = Box[V = Int64]`, `t.V` is `Int64`, and a member the receiver leaves open is refused as the written `Box.V` is. Written after the bracket the member is read the same way, in a type and as a value: `Box[V = Int64].V` is `Int64`. Written without parentheses the member is read as its one-segment name is, at the receiver's parameters: in an operation body `Box.zero`, `Box[V = Int64].zero`, `(Box).zero` and `t.zero` each call `zero`, the sort's parameters inferred where the spelling binds none, and `Box.rows` and `t.rows` are the relation `rows`. An operation that takes arguments is its function value where one is expected — `let f: (x: Int64) -> Int64 = Box[V = Int64].wrap`, `ap(t.inc)` — the bracket binding the sort's parameters in its type, and denotes nothing elsewhere, as its one-segment name does not. Written as `Box.inc()` it is the call with no arguments, an arity error. The members of `Type` itself are not reached through such a receiver: `t.eq(u)` is refused where `Box` declares no `eq`, and two type values are compared by `PartialEq.eq(t, u)`. A value of type `Type` that denotes no sort known at the dot — a parameter, the result of a call — is a value like any other. Parentheses make a receiver an expression: `(e).m(…)` is a dot on the value of `e`. In a rule body the member is an operation: a constructor there is the term the clause matches and is written by its name, `Box.mk(5)`, so `(Box).mk(5)` is refused.

An entry of a bracket written in a term is a type argument, so a tuple type, an arrow type and an effect row written there are the types they are: `Box[V = (Int64) -> Int64]`, `Box[V = (a: Int64, b: String)]`, `Box[(Int64, String)]`, `Spec[E = {}]`, and one bracket down, `Box[V = Box[V = () -> Int64]]`. In an operation body — an argument, a `let`, a result — the bracket evaluates to the type the same text is in a signature, and a parenthesized receiver written so, `(Box[V = (Int64) -> Int64]).tag()`, is its companion call. In a clause's own term — a fact, a rule's head, a rule body — the entry is part of the term the clause matches: a fact that holds it is matched by a goal that writes the same type, and a variable inside it is the clause's, `holds(Box[V = (Int64) -> ?r])`. There the entries are inputs normalized to one term: a positional takes the parameter it binds, and the order the entries are written in carries nothing, so `Pair[Int64, String]`, `Pair[A = Int64, B = String]` and `Pair[B = String, A = Int64]` are one term, as an operation body evaluates them to one type, and a query writes them so too. An entry that leaves its parameter as it is is not written: a `?` at a slot that declares no default is that slot left out, so `Pair[A = Int64, B = ?]` is the term `Pair[A = Int64]` is; at a slot that declares a default it is written, the slot being open rather than at its default (§8.1). In an operation body such an entry is one type, fixed when the body is loaded. One that names a type parameter, a variable or a projection off a value — `Box[V = (T) -> Int64]`, `Box[V = (s.Elem) -> Int64]` — is a load error, with or without a `TypeValue` clause: the clause answers a parameter read on its own or as an entry of a nominal bracket, `Box[V = T]`, which is assembled from its entries where the body runs, and a tuple or an arrow is not assembled there. A receiver's bracket binds the call's types and is no value, so there the entry may name a parameter: `(Box[V = (T) -> Int64]).tag()` is the call at that type. Standing alone in a value position the same text is not a type: `(Int64, String)` is a tuple of two type values, and an arrow is refused (§4.7). A query pattern does not take a tuple type or an arrow type as an entry, and refuses one where it is written; a variable in its place is bound to the stored type.

**An unwritten slot in a bracket VALUE is a fresh variable, not an absent one** (WI-20260911-RS2G4). `[T = List]` says *a list of something*, and the something is a variable an argument can pin — so `Box.mine[T = List](box(v: [1]))` against a declared `Option[T = List[T = String]]` is refused naming both inner types, exactly as the bracket-less call is. Written bare it was an absent slot, which width-ignoring unification let the context fill, so the argument's element reached nothing. A slot that is a **named requirement slot** is the exception and stays unwritten: its value names a *provider*, chosen by the resolve hook at the goal's bindings, and a variable there would say "some provider" where the author wrote nothing.

**A sort's type parameter reaches a member's BODY** (WI-20260911-RS2G4). A member reading `T` reads the *receiver's instance*, so `operation selfType() -> Type = Box[T = T]` called as `Box[T = Letter].selfType()` evaluates to `Box[T = Letter]` — the WI-708 rule one scope up, on the same call-site channel. A **bare sibling call** inside a member body (`selfType()` written with no receiver) means "the instance I am running at", so it carries no binding of its own and inherits the enclosing frame's — unless the call says otherwise. A written bracket does, and so do an **argument** and the **expected type** (WI-20261001-80ZV8): a sibling call is placed as any call is (§5.4), and only what the bracket, the arguments and the expected type all leave open is the enclosing instance's. `List.mapElems` calls `reverse` on a list of its `Dst`, and that call is at `Dst`; `let other: Box[T = B] = fresh()` inside a member of `Box[T = A]` calls `fresh` at `B`. A sibling call placed at another instance is supplied as a call from another sort is (§8.7) — it is handed that instance's requirement dictionaries, built from what the call fixed, or it is refused at load — and never the frame it was made from. The same holds for a sibling passed as a function value, which is placed by the arrow it is passed at. **A parameter a call fixes by none of these fills no slot of its result** (WI-20261001-80ZV8): called from outside its sort with no bracket, no argument and no expected type to say so, `List.empty()` — declared `-> Self` — is a `List` whose element is open, and takes the instance it meets: the parameter it is passed to, an annotation, the other arm of an `if` or a `match`. The call is typed at that instance, as an annotation there would type it, so a requirement it owes at the slot is supplied there; one owed at a slot nothing says is refused at load. A branch join is the instance the other arm says, slot by slot — `if c then none() else some(1)` is an `Option[T = Int64]`, and `Duo.left(1)` beside `Duo.right("s")` a `Duo[A = Int64, B = String]`, through a named tuple's components and a function's result as through a slot; it was the open side, which every instance admits, so `takes_strings(if c then nil else cons(head: 1, tail: nil))` loaded. The slot is left out rather than filled with a variable: it is not an inference variable, and nothing a later use says reaches an earlier one. **So a name closes it** (user decision 2026-10-04). Where the value is bound — a `let`, a pattern variable — each slot still open becomes that name's own unknown: `let e = Bag.empty()` is a `Bag[T = e.T]`, the type a parameter declared bare has in its operation's body, and adding an `Int64` to it is refused at `expected e.T, got Int64`. Two names are two unknowns; one name is one. A scrutinee that is destructured has no name, and its open slot is one unnamed unknown shared by every binder of the pattern; a slot nested in the bound type (`let p = pair(fst: Bag.empty(), snd: 1)`) is closed likewise, unnamed. A function is not the values its calls make: `let mk = lambda (n: Int64) -> Bag.empty()` names a function to an open bag, and each `mk(i)` is said by what it meets. Two unknowns that print alike — a second `let e` shadowing the first — are two, and a refusal between them says so. Before, each use read the value as it liked — `let x = MutableStack.new()` took an `Int64` and then a `String`, one stack at two element types. The slot is said at the binding, `let e: Bag[T = Int64] = Bag.empty()`, or at the call, by a bracket. **In a covariant position the slot is `Nothing` instead** (user decision 2026-10-04). Where every slot from the top of the bound type down to the open one is declared `Covariant`, the open slot is the bottom type: `let xs = nil` is a `List[T = Nothing]`, as is `let xs = []`, and `let o = none()` an `Option[T = Nothing]` — which covariance makes a value at every instance, so `cons(head: 1, tail: xs)` and `takes_strings(xs)` both load. It is the type the author can write by hand (`let xs: List[T = Nothing] = nil`), and it says what is true: a call that fixed no parameter had no value of that parameter to put in its result. Only a slot NO VALUE stands in is given it — one left out, or an empty literal's: a type merely not determined yet (`pair(fst: x, snd: 1)` over an un-annotated lambda binder `x`) has a value standing there, and such a slot is the name's unknown as anywhere else. So is a slot a DECLARATION leaves open — a lambda parameter annotated `List`, or checked against a callback type `(o: Option) -> Int64`, takes any list and any option, and inside the lambda the element is the parameter's own unknown (`xs.T`), never the bottom type. A list inside the prelude's `Pair` is in such a position; a parameter with no `Covariant` fact (`Bag`, `MutableStack`), a slot under one (a list inside a `Bag`), and an effect row keep the name's unknown. The wildcard an empty literal carries for its element is an open slot like the others — at a name, and in a branch join (`if c then [] else [1]` is a `List[T = Int64]` in either order; the literal first, it was admitted as a list of `String`). A list of nothing stands first as well as second — `List.append(acc, [1])` over `let acc = nil` — because a sort's parameter takes the join of the arguments that bind it (§8.1). *Not reached*: an un-annotated lambda binder is a flexible variable with a name, not an open slot, and is still read at more than one instance. Inferring the slot from the later uses of the name, over the whole body, is WI-20261004-KEGNC.

**A rigid type is a VALUE only where a requirement says so** (proposal 065, WI-20260919-N31XX; amends 055 §2's type-parameter bullet, supersedes WI-20260918-R541X's paragraph). Reading a type parameter `B` in **value** position — a bare `B`, a `B` inside a type expression (`Cell[V = B]`), a `Type`-slot argument — is well-formed only when `TypeValue[T = B]` stands among the requirements in scope, the operation's own or its enclosing sort's. Otherwise it is a **load error** naming the parameter, the read's line and column, and the clause to add. A type member the receiver's type leaves open, `x.T`, is read the same way: it is well-formed only off a parameter, under `requires TypeValue[x.T]` written on the operation, even where `x`'s provider holds that `TypeValue` (§8.2). Without it a signature `f[B](x: B) -> R` promises nothing about whether `f` inspects `B`: parametricity is false, a provider's own parameter entered through a requirement slot has no call site that could supply it, and an erasing backend has nothing to read. The clause is **explicit, never inferred** — the signature is what a caller and a spec read, and a body-less spec operation has no body to infer from. It does **not** touch type positions (`x: B`, `-> List[T = B]`, a `requires` bracket), which are static and erasable; concrete sorts in value position (`Cell[V = Int64]` reads no rigid, and its `TypeValue` is the derived instance, discharged statically); or rule bodies, which unify types rather than read them. The read is judged **after `@[simp]` expansion**, so a parameter that inlining places in a type position — `dq[K]() = size(put(mkq(K), …))` — is not a value read.

**And a caller may not FORWARD a rigid into an operation that inspects it** without holding the evidence itself (065). The rule above refuses a body that *reads* a rigid; this refuses one that hands its own type parameter to an operation whose `requires TypeValue[…]` names it, while declaring no such clause of its own — `mid[U](y: U) = tyOf(y)` against `tyOf[B] requires TypeValue[T = B]`. The refusal is at the **call**, because the caller's signature is legal on its own and it is this call that needs what the caller has not got; the repair is to declare the same clause on the caller, or to stop passing the parameter. Without this half a signature could still quietly depend on a type it promises nothing about, which is what the rule exists to prevent. An unsuppliable operation-level slot is otherwise a *silent absence* — a body may declare a requirement it never reads — but `TypeValue` is never such a case, because `type_value[X]()` takes no argument and the dictionary of `TypeValue[T = X]` is the only carrier of its answer. §5.2 now refuses the same **forward** for any spec, on the carrier rather than on the name; this arm survives it, and is checked first, because it is stronger where it applies: it needs no evidence from the callee's body, and it reaches a `TypeValue` requirement whose carrier is *not* the caller's parameter.

**A value read of a rigid IS a requirement dispatch** (065 §1). Reading `B` in value position is not a lookup of the caller's type argument but the call `TypeValue.type_value[T = B]()`, answered by walking the dictionary that discharged the clause — so the evidence and the answer are the same object, and a backend that erases types has something to read. A type EXPRESSION mentioning `B` (`Cell[V = B]`) changes only at the leaf: the argument pump already evaluates each argument and builds the application, so it was always the builder. This holds for a clause written on the OPERATION and for one written on the enclosing SORT alike. A consequence worth stating: a call that leaves the read type only PARTIALLY determined — a bracket value with an unwritten slot, or a spec parameter two clauses both name — can no longer supply the evidence, so it is refused at load where it used to load and fault at run time.

`TypeValue.type_value[X]()` answers the type `X` for every `X` whose instance the call can be handed: a ground type, whose instance is derived (`type_value[T = Int64]()` is `Int64`); a sort whose type leaves a parameter unwritten, with that parameter unwritten (`type_value[T = Option]()` is `Option`, *A parameter a type leaves unwritten*, below); a type parameter a `requires TypeValue[T = X]` in scope covers; a member off a parameter under `requires TypeValue[x.T]` (§8.2); and a type built over such parameters, whose derived instance is built over that evidence (`type_value[T = Option[T = E]]()` under `requires TypeValue[T = E]` is `Option[T = Int64]` at `E = Int64`). The answer is the type written in value position: `PartialEq.eq(type_value[T = Option[T = Int64]](), Option[T = Int64])` holds. One whose evidence nothing supplies is refused at load, as a call is: `type_value[T = B]()` in `operation f[B](x: B)` with no `requires TypeValue[T = B]`; `type_value[x.T]()` with no clause written at `x.T`, though `x`'s provider holds `TypeValue`, or off a value no clause can name (§8.2); and `type_value[T = (Int64) -> Int64]()`, since an arrow has no instance. A tuple's instance is derived from its components': `type_value[T = (a: Int64, b: String)]()` is `(a: Int64, b: String)`, and `type_value[T = (Int64, (Int64) -> Int64)]()` is refused at its arrow. A call with no type-argument names no instance and is refused (above).

**Where the clause goes is decided by who supplies it** (065 §3). An **operation-level** `requires` is an extra input the caller supplies per call, and a caller dispatching through a spec knows only the spec's signature — so an implementation's operation-level requirements are a **subset** of the spec operation's, and a direct call to the member does not relax it. A clause over the provider's **own sort parameters** rides the **instance** instead, is supplied by the dictionary's builder at selection, and may therefore be added freely. So a member reading its enclosing sort's parameter carries the clause on the **sort**; a member reading its own type parameter carries it on the **operation**.

**A requirement whose carrier is a STRUCTURAL FORMER and has no provider is refused at the call** (065 open question 3). A `provides` row is written on a **sort**, and a tuple or an arrow is not one, so a former cannot CARRY a provision; the derived instances (§8.4) cover sorts, and tuples for `PartialEq`, `Eq`, `TypeValue` and `SortDomain`, whose instance at a tuple is its components': there the refusal names the component that has none. When nothing provides the spec at that former the slot can never be filled, and the call is refused rather than left to die at run time. **A former is not unprovidable, though** — a *sort* may carry a row whose spec binding is a former (`sort Wrapper … provides TT[T = (a: Int64, b: String)]`), and that satisfies `requires TT[T = B]` at the tuple. So the refusal is about this program having no such row, and its repair names the one that would work: give some sort `provides Spec[… = <the former>]`, or pass a value whose type is a sort. For `TypeValue` and `TypePattern`, none of whose instances may be written, no row can stand in, and the repair is a sort alone — the type of the value passed, or the one named; for these two the same holds at a sort with an arrow among its type arguments (`Option[T = (Int64) -> Int64]`), since a sort's instance of either holds only where each type argument has one. It is located at the **call**, or at the construction of a value whose sort requires the spec, because a body reading `B` cannot see that some caller will pass a tuple. Where the carrier is the former itself the verdict is carrier-shaped, not spec-shaped: the refusal is the same for every spec, a user's included, and only its repair differs. At a sort holding one it is the library specs' alone, since a row of any other spec may name that sort. A body-less callee is held to it too: `Error.reify` declares `requires TypePattern[T = T1]` and has no anthill body on purpose (the boundary is a frame the interpreter installs by symbol), and at an arrow payload it is refused at the call, since its boundary would have no pattern to catch by; and `Error.raise`, host-implemented, declares `requires TypeValue[T = T]`, so a raise at an arrow payload is refused at the raise, since it would have no type to carry (§8.7). In a rule body the call gets the same refusal (§8.7).

A call of a body-less spec operation at a tuple or an arrow is refused the same way where no provision of the spec answers at that type. A value of such a type has no sort whose member could answer when the call runs, so a provision matched where the call is written is the only supplier. `Apply.run(lambda (x: String) -> 1)`, with `Apply` provided at `(Int64) -> Int64` alone, is a load error that names the row some sort would have to carry. Where the type names a type parameter of the enclosing declaration, the provision is each caller's to supply, and the error asks for the `requires`. Where the type has a part nothing states — a lambda binder written without its type, which takes its type from the type around it — a provision is matched at the type as the call states it, and the error asks for the type, in the parameter or in the call's brackets. A call that a `requires` in scope covers, a call in a rule body, and an operation the host implements are not refused.

**Every `TypeValue` instance is derived** (065 §2, WI-20260919-HXGXF). A sort's instance is the loader's; a parametric sort's is conditional on its parameters (`Box provides TypeValue[T = Box[V = V]] requires TypeValue[T = V]`). A hand-written `provides TypeValue[…]` is a load error: a forgeable instance would make every type read a claim instead of a fact, and one answering the wrong type would route a reify boundary, a `facts_of` or an error tag to the wrong sort, silently. `Nothing` has its own instance, and so does `List[T = Nothing]`: at the bottom type its own provision is more specific than every other (§8.7, *Which one a call gets*).

**A parameter a type leaves unwritten** (proposal 074 stage 8, H5). `TypeValue` at a sort whose type leaves a parameter unwritten is derived as at any sort. The unwritten parameter's evidence is an open slot, whose `type_value()` leaves the parameter unwritten. So a constructor read as a value is the bare sort, the value `Option` already is:

```anthill
operation t() -> Type = Option
operation tv[X]() -> Type requires TypeValue[T = X] = X
operation tyOf[B](x: B) -> Type requires TypeValue[T = B] = B
operation tOf(m: Mon) -> Type requires TypeValue[m.M] = m.M      -- Mon as in §8.2

operation direct() -> Type = TypeValue.type_value[T = Option]()          -- Option, equal to t()
operation viaTv() -> Type = tv[X = Option]()                              -- Option
operation pairA() -> Type = TypeValue.type_value[T = Pair[A = Int64]]()   -- Pair[A = Int64]
operation viaNone() -> Type = tyOf(none)                                  -- Option
operation viaDict() -> Type = tOf(Dictionary.instance[Mon[M = Option]]()) -- Option
```

A parameter inference leaves free is unwritten, as a written one is: `tyOf(none)` is `Option`. A host's reading of a value is the same, so an empty list's type value is `List`'s, its element unwritten. The dictionary keeps its shape, one sub-dictionary per declared parameter: `Dictionary.instance[TypeValue[T = Option]]()` is `Dictionary(Dictionary(impl: Unwritten), impl: Option)`. The open slot answers only beneath a sort's instance. A type nothing fixes at all names nothing, and a parameter of the caller is the caller's to hand (`requires TypeValue[T = C]`). No other spec has an answer at an open slot: `eqOf[X = Option]()` over `eqOf[X]() -> Int64 requires PartialEq[T = X]` stays refused, while `eqOf[X = Option[Int64]]()` loads.

`TypePattern[T]` reads the type `T`, which may have open slots, as the types it admits: `TypePattern.admits[T = X](t)` answers whether `t` is a subtype of an instance of `X`. Its one row is `anthill.reflect.TypeValuePattern`'s, `provides TypePattern[T = T] :- TypeValue[T = T]`, written on a sort of its own rather than on `TypeValue`, whose `admits` reads `T` as a value under the row's own condition: a type with no open slot is a pattern that admits its subtypes. A slot a call leaves open in its pattern is open: `TypePattern.admits[T = Boom](t)` over `sort Boom { sort Reason = ? }` admits every `Boom`. The typer builds that evidence, the slot a wildcard, and closes the slot at the call, so a later use of the call's result does not narrow it; `TypeValue` still has no instance at an open slot. A written `provides TypePattern[…]` is a load error, as a written `provides TypeValue[…]` is. The test is the operation `anthill.reflect.type_admits(pattern, t)`. It is nominal on the head: a sort admits itself and a sort that refines it through `requires`, as each instance of it the `requires` clauses give the refining sort, that sort's own arguments put for the parameters a clause names (`sort Narrow requires Wide[W = Int64]` is admitted at `Wide[W = Int64]` and not at `Wide[W = String]`). Between two applications of one sort it compares each argument by the declared variance of its parameter — covariant, the argument is admitted by the pattern's; contravariant, the other way round; both, either; with no fact, the two are equal — and an argument left out on either side, or written `?`, admits every type. An arrow is the `Function` it is (§4.4), and is compared as that application. A tuple is compared by `<:` (§4.5), by label with width and permutation: `(a: Int64)` and `(b: String, a: Int64)` admit `(a: Int64, b: String)`, and `(Int64, String)`, whose labels are `_1` and `_2`, does not. Every pattern admits `Nothing`, no sort admits a tuple, and no tuple a sort. What it does not judge is a run-time error rather than an answer: two effect rows that are not one row, an effect row beside any other type, a type variable, and a data value.

**A body read still reaches the CALLER's type through generic callers** (WI-20260918-R541X), which is what the requirement above now licenses rather than replaces. Inside `operation g[P](x: P)`, the call `Err2.tagOf(x)` binds `Err2.T` to `P`, and what `P` stands for is decided only when `g` is called; the binding rides as a reference to `P` and the callee's frame grounds it against `g`'s at run time. This holds for a sort parameter exactly as for an operation's own, and for a `P` nested inside a type argument (`tagOp(box(x))` → `Box[V = String]`). It never applies inside an effect row, where a parameter is a row *tail*.

A call of a member of a sort that may be provided, whose signature names nothing of that sort (no argument, result or effect stands at the sort or at one of its parameters), names the instance it is at in its bracket: `Stamp.stamp[T = A]()`, `TypeValue.type_value[T = B]()`, or positionally `TypeValue.type_value[B]()`. A `requires` in scope supplies the evidence for the instance a call names; it does not say which instance that is. So under `requires Stamp[T = A]` the call `Stamp.stamp()` is a load error that advises `Stamp.stamp[T = A]()`, and so is every such call that fixes none of the sort's parameters, where some sort provides it. Where nothing provides it, there is no instance to choose and the sort's own operation runs. A member whose argument, result or effect names the sort has its instance fixed by the call's types: an argument, or the type expected of its result. A bracket that leaves a parameter out is at the type the provisions answering the parameters it writes name for it: beside `Bag provides Pc2[C = Bag, Element = Int64]`, `Pc2[C = Bag].both()` is at `Element = Int64`; where they name different types, the call is refused naming them, as a requirement is (§5.2). Where a `requires` of the spec is in scope, a parameter the call leaves open is the one that requirement writes: under `requires Pc2[C = C, Element = E]`, `Pc2.both() -> C` is at `Element = E`, and its own `requires Unit[T = Element]` is `Unit[T = E]`, which the caller owes as it owes any requirement at its own parameter (§5.2). A sibling call inside a member of the sort is at the instance its body was entered at. A parameter that no route binds is **not a type**: reading one is the run-time error *type parameter `…` has no binding in the frame of `…`*, which is now a **backstop** rather than a diagnostic an author meets — the load rule above refuses the program first. **A provider's or witness's own parameters on a member reached through a requirement slot** (`Box provides TypeTerm[T = Box[V = V]]`, whose member reads `V`) used to be the one gap keeping it live, and is closed: the slot's dictionary still carries no type bindings, but the answer no longer needs one, because the evidence that selected the provision IS the type (065 §1/§4). The backstop remains for a KB built without the typer, over which no load rule has passed.

**Variadic capture parameter** (`...name: R`, proposal 056 / WI-727) — a leading `...` marks the one **trailing** parameter that **collects every named argument not matched to a declared parameter** into a single **named-tuple record** value. Its type is an ordinary explicit type parameter (`R`, inferred from the call, exactly as `join[L, R]` infers its schemas). This lets an operation whose "arguments" are a **variadic set of names** — not a fixed parameter list — resolve through the ordinary call path: the leftover `(x: 1, z: 2)` binds `R = (x: Int64, z: Int64)` and reaches the body/runtime as a plain named tuple (a `Value::Tuple`), with no macro and nothing keyed on the operation's identity. At most one, trailing (a second `...`, or a non-trailing one, is a load error). **The slot is a position too** (WI-1130): a **positional** leftover binds the capture parameter **directly**, `R` taking that argument's own type rather than a record wrapping it — so `cap(5)` and `cap(rest: 5)` denote the same thing. The two channels are **exclusive**: one positional leftover *or* any number of named ones, never both. Mixing them is a load error naming the **named argument the author wrote** and saying a positional argument already fills the slot; a *second* positional leftover is the ordinary arity error below. A positional residue is therefore **not collected** — `...name: R` is variadic in the **named** direction only. The record is consumed by an ordinary type constructor — e.g. `Without[T, Drop]` (the dual of `Concat`) drops from a schema every column named in the captured record: `fix[R](p: Relation, ...args: R) -> Relation[T = Without[T = p.T, Drop = R]]`, the driving client. Its **peer** is the rule-head rest pattern `...?args` (§5.3), the same capture surfaced as *syntax* for a compile-time macro rather than as a value — reach for that one when the construct must lift a captured **name** to the type level, which this face cannot (a captured argument arrives as its TYPE, and §4.5 has no singleton types). See proposal 056.

**A call must fill the parameter list exactly** (WI-1100). Every declared parameter takes exactly one argument, or its default (below), and no argument may occupy a slot the declaration has not got. This is the application match of §4.4, which checks a call through a function value the same way, and so one tuple is the argument list here too: a call of one argument whose type is a tuple passes its components, `add2((1, 2))` being `add2(1, 2)` and `add2((b: 2, a: 1))` meeting the parameters by label. An operation of **one** parameter takes its arguments as that parameter's value, the parameter's type being its tuple (§4.4): over `get_a(t: (a: Int64, b: Int64))`, `get_a((a: 1, b: 2))` and `get_a(1, 2)` both pass `(a: 1, b: 2)`, and a wider tuple's extra components are dropped. Its call by name may still name the parameter, `get_a(t: (a: 1, b: 2))` and `inc(n: 5)`, which a call through a function value cannot (§8.6). With **named** arguments it is a coverage question rather than a count: `pair(b: 2, a: 1)` fills both slots and `pair(a: 1, bogus: 2)` fills one, though both write two arguments. A **variadic capture** slot may be filled by the capture rewrite rather than by the caller, so `r.fix()` is complete — or **positionally by the caller** (see the **variadic capture parameter** paragraph above), in which case it counts as an ordinary argument — so a capture-bearing operation admits **one more** positional argument than its fixed list holds, and one beyond that is this error. Anything else is a **load error** naming the operation, its declared arity and the count given — there is no partial application in this language, and an under-applied call denotes nothing. One position admits one more count: a rule-body **goal** may be written at arity **+ 1**, which is the functional-relation view of §5.3 (`vec_add(a, b, ?c)`), the extra positional column receiving the result; a column named `result:` receives it at any arity (§5.3). **It is a position, not a rule body** (WI-1104): the same call written as a *value* inside a goal — `?y = concat("a", "b", "c")` — is refused exactly as it is in an operation body, and the extra column is itself **checked against the operation's declared return type**, since that is what it receives (`Desc.describe(leaf(), "s")` against `-> Int64` is a load error, while an unbound `?r` is left to resolution). What the check replaces is a run-time `ArityMismatch` on the first execution to reach the call — and, on the resolution path, nothing at all: the goal answered *no solutions*, indistinguishable from one that legitimately has none.

A parameter may declare a default, which a call that leaves the parameter out takes: over `clamp(x: Int64, low: Int64 = 0, high: Int64 = 100)`, `clamp(12)` is `clamp(12, 0, 100)` and `clamp(12, high: 20)` is `clamp(12, 0, 20)`. Positional arguments fill the next parameter left, so `connect(port: 5432)` leaves out a `host` declared before `port`; a parameter with no default is still required. A default may name the parameters declared before it, the operation's and its sort's type parameters, and what its declaration's scope names, and its names mean what they mean there, whatever a caller binds under the same spelling. It is checked at the declaration as an argument of its parameter, and its effects are the operation's.

A default is set after all of the call's inference, its type parameters' defaults included: what the call infers is set first, and where inference and a default could both decide, inference wins. The default is typed at what the call fixed — over `which[T = String](o: Option[T] = none())`, `which(some(42))` is at `Int64`, `which()` at `String` and `which[T = Bool]()` at `Bool` — and is evaluated once, after the arguments before it; the callee is called at its declared arity.

A spec's operation owns its defaults: a provider's member declares none, and a call of the member takes the spec's. A function value has none, its arrow being the whole parameter list. Refused at the declaration: a default naming its own parameter, a later one or `result`; one for a parameter the signature reads — an effect over it (`Modify[c]`), a projection off it (`-> b.V`) — which a call reads off its argument during its inference; one that takes itself, a call it makes leaving its parameter out again (`y: Int64 = f(x)` in `f`); and one on a variadic capture. In a rule body a default that writes a call's bracket is refused, as a written bracket is there. A declared default is reflected as `anthill.reflect.OperationParamDefault(op, param, default)`. Code generation: the Scala generator writes a literal default as the method's own and refuses any other, and the Rust generator emits the parameter without it.

**Contracts** (`requires`/`ensures`) are scoped constraints — they generate denials over the operation's input/output bindings when an implementation is asserted:

```
operation deposit(a: Account, m: Money) -> Account
  requires gt(m, zero)
  ensures eq(balance(result), add(balance(a), m))
  effects Modify[Ledger]

operation balance(a: Account) -> Money           -- pure, no contract
```

An operation without an implementation is an **open obligation** — it emits a pheromone signal attracting implementing agents.

### 5.5 Effects

Effects are part of operation declarations, not standalone constructs. An effect declares **non-obvious behavior** — something the operation does that is not visible from its parameter list alone. Reading a parameter is not an effect; mutating it is.

Design records: [proposal 013](proposals/013-abstract-effects.md), [proposal
045](proposals/045-effect-sets-and-expressions.md), and [proposal
048](proposals/048-conditional-effects.md).

Effect labels are **open** and effect rows have the implemented algebra from
proposals 013/045/048:

```
EffectSet  ::= EffectExpr
             | '{' [EffectExpr (',' EffectExpr)*] '}'
EffectExpr ::= SimpleEffect                         -- presence is the default
             | '+' SimpleEffect                    -- explicit presence
             | '-' SimpleEffect                    -- absence/lacks constraint
             | 'merge' '(' EffectExpr (',' EffectExpr)* ')'
             | SimpleEffect ':-' Term              -- one-goal guard
             | '(' SimpleEffect ':-' RuleBody ')'  -- conjunctive guard
SimpleEffect ::= Name
               | Name '[' SortBinding (',' SortBinding)* ']'
               | VariableTerm
```

`{}` is the closed empty row and therefore the explicit pure row. A single
effect needs no braces. `merge(E1, ..., En)` is row union and may nest; a bare
label and `+label` both assert presence, while `-label` records a lacks
constraint. These spellings are accepted both after an operation's `effects`
keyword and after an arrow type's `@`.

A row is called open if it holds a row variable — `?`, `?r`, or a row parameter
(`effects E = ?` of a sort, `[EffP]` of an operation) — and closed if it holds
none: a closed row lists labels and absences only, `{}` among them.

**A row ELEMENT may be a projection, and it stands for the row it resolves to —
not for one label** (WI-20260830-APWM3). `operation ask(llm: LiveLlm, p: Prompt)
effects {llm.E, Error}` reads its worldly effects off the model it was handed,
and what that element contributes is decided by the RECEIVER'S TYPE, not by the
element's spelling:

| `llm`'s type | `llm.E` contributes |
|---|---|
| a carrier binding `E = {}` | nothing |
| a carrier binding `E = {External}` | `External` |

Over a model of any sort that provides `Llm` the parameter is `llm: Llm.C` and the
row is the spec's member, `effects {Llm.E, Error}` (§5.4): a row parameter of the
operation, propagated as one and fixed at each call by the provision of `Llm` at the
argument's sort.

So an element and a label are not the same thing: one projected element may
stand for several labels or for none, and a rule stated about labels has to be
read through the projection to hold. Two are:

- the **coverage** of a body's incurred effects against its declaration — the
  body of `ask` may perform `External` exactly when the carrier it was handed
  admits it, so the row above is neither over- nor under-declared at any
  carrier; and
- proposal 054's **`Branch` × `External`** exclusion, which is what makes that
  row worth writing. `{Branch, llm.E, Error}` is a searching operation, legal
  against a fixture at `E = {}` and refused against a live model at
  `E = {External}` — one row, written once, and the carrier decides.

The **registration** rule below is not an exception to this and never was, and
WI-20260831-RSRP5 settled why. It exempts "a receiver projection (`s.E`)" on the
ground that such a position names no kind — which is right, because the kind is
named where the ROW is WRITTEN, and *that* is where it is judged. **Every**
position that writes a row is checked, for a registered kind and for a lawful
§5.6 `Modify` target alike (WI-20260831-V25N3): a carrier's `provides Spec[E =
{…}]` binding, a sort's bound alias `effects E = K`, a sort's or an operation's
`requires Spec[E = {…}]`, a provision's `:- Spec[E = {…}]` condition, and any
written **type argument** — a parameter or return type, an entity field, a `sort
S = …` alias, a `const`'s type, a body `let` annotation or typed lambda binder,
and any of those nested inside a tuple, an arrow parameter or another
instantiation. So a label cannot reach a projection without having passed both
rules. A row element is therefore judged once, at its origin, rather than again
at every operation that projects it — which is also the only place a diagnostic
can name the line the author wrote.

Two positions are outside that list, each for a reason of its own. A row
parameter still a **hole** (`effects E = ?`) and a **row variable** name no kind
to judge, which is the same exemption the projection has: an operation's bracket
parameter bound into a row (`ask[Eff](…) requires Spec[E = Eff]`) is a variable,
not a label. And an operation type parameter's **default** (`f[T = Spec[E =
{…}]]`) is refused before any row is read — nothing reads such a default, so it
is a load error in its own right (§4.2).

A row bound by a **written type argument** at a use site (`s: Spec[E = {…}]`) is
the third way to make a projection concrete, and it is read on BOTH sides of the
operation: by the declared row's `s.E`, and by the call that incurs the spec op's
own row. So `effects {s.E, Error} = Spec.go(s, p)` loads at any binding the
receiver was given, and a declared row omitting a label that binding admits is
refused naming that label. WI-20260831-PYNS2, whose test file records the one
receiver shape still outside this — a sort with constructors of its own that
also declares a carrier parameter, where nothing tells a carrier argument from an
element one.

**Guarded effects** (proposal 048, WI-478/WI-067) qualify one row element, not
the whole row. The bare spelling admits one guard term so an outer comma still
separates row elements; parentheses delimit a conjunctive `RuleBody`:

```
effects {Modify[s], Error[DivisionByZero] :- eq(b, 0)}
effects {(Error[BadInput] :- malformed(x), unsupported(x))}
```

At a call site the parameters are substituted into the guard. The label is
dropped only when the local logical context **constructively proves the guard's
negation**; a proven guard or an undecided/floundered guard conservatively keeps
the effect. Thus guarded effects are optional precision, not preconditions or
proof debts. A guard over an enclosing parameter can propagate with that
parameter substituted. The same effect label may also occur unconditionally;
refuting one guarded occurrence never removes the unconditional occurrence.
A guard goal whose functor names nothing is refused where it is written, as a
rule-body goal is (§5.3, *Naming one from elsewhere*): no clause matches it, so its
negation would hold wherever it is ground and the effect would be dropped at every
such call. `{ Error[Boom] :- eq(n, 0) }` written without importing `eq` is one, and so
is a goal in either branch of a `|`. A dot is not dispatched in a guard, so `xs.isEmpty()`
names nothing there too, and so does `List.isEmpty(xs)`, which is a dot on `List` elsewhere
(§8.7); `isEmpty(xs)`, with `isEmpty` imported, is the guard.

A guarded element in the row of a callback parameter admits no effect of the
argument. The parameter `f: (x: Int64) -> Int64 @ {Error[DivisionByZero] :- eq(x, 0)}`
promises the operation that `f` raises only where `x` is 0, and the operation's own
row is checked on that promise. An argument whose row holds `Error[DivisionByZero]`,
guarded or not, is refused there, because nothing shows it raises only where the
guard holds. A parameter that writes the label unguarded admits it.

An operation's body is held to the guarded elements of its own row. Where the row
admits a label `L` only under a guard `g`, each call in the body that incurs `L` must
show `g` from what holds at the call: the conditions and match arms it is under, the
operation's preconditions and the laws of the knowledge base, with the callee's own
guard for `L` assumed, its parameters substituted. A write through a `let`- or
pattern-bound name is the write to the memory the name reaches at the call (§5.6).
Otherwise the call is refused, naming `L` and `g`. A lambda's body is not held there:
its effects are incurred where the function is applied.

```
operation always(s: Cell[V = Int64], b: Bool) -> Unit effects { Modify[s] :- eq(b, true) } =
  Cell.set(s, 7)                          -- refused: nothing shows eq(b, true)
operation onlyIf(s: Cell[V = Int64], b: Bool) -> Unit effects { Modify[s] :- eq(b, true) } =
  if b then Cell.set(s, 7) else ()        -- loads: under `if b`, `b = true` holds
operation safeDiv(a: Int64, b: Int64) -> Int64 effects { Error[DivisionByZero] :- eq(b, 0) } =
  div(a, b)                               -- loads: `div`'s own guard is eq(b, 0)
```

A match arm shows that its scrutinee is its pattern, `=` and `===` both; the branches of
`if b` show `b = true` and `b = false`; and a fact that holds answers a goal written as it
is (`isEmpty(xs)` under `if isEmpty(xs)`). A callee's guard is not assumed where it names a
parameter the call gives no argument term for.
`Stream.head` raises in the `none()` arm of `match splitFirst(s)`; the law
`isEmpty(?s) = true :- splitFirst(?s) === none` shows its guard `isEmpty(s)` there (§5.3).

**An `eq`/`neq` guard is refuted by the carrier's OWN equality** (WI-755), because
the refutation is an ordinary resolution of the negated goal and `=` is the
dispatched semantic test of §8.3 — so `{ Boom :- eq(c, Red) }` at `risky(Green)`
drops `Boom` exactly when that carrier's `eq(Green, Red)` is *false*, and keeps it
when the carrier calls them equal even though they are structurally distinct. A
composite's derived `eq` is its instance as an own `eq` is: `eq(o, some(Red))` over
`o: Option[Color]` is `Option`'s `eq` entered with `Color`'s dictionary, so `Color`'s
own `eq` decides it at `risky(some(Green))` (WI-20261105-CBRD2: nothing reads a value's
carrier). The undecided cases keep the effect on the general rule above: an operand
still ranging over a runtime parameter or a rule variable; and — until WI-1125 — a carrier supplying a **`neq`**, which *nothing
dispatches*: equality dispatch keys `PartialEq.eq` suppliers, and every evaluator
computes `neq` as the negation of the dispatched `eq` (its body in `PartialEq`, §8.3). WI-755 held
that case as a narrowed typer gate on this route alone; **WI-1125 decided `neq` is
not an override point and refuses the declaration at load** (§8.3, and §8.7 for the
binding forms), so no program
reaching a guard discharge can carry an equality the resolver cannot see, and the
gate is gone. Where the carrier supplies **both**, that is refused too and for the
second half of the same reason: its `eq` decides — `neq` is defined as that `eq`'s
negation, so dispatching the `eq` *is* consulting the carrier's own equality — which
leaves the written `neq` able only to disagree with it, a coherence question no load
can settle.
This replaces WI-573's earlier floor, which kept the effect whenever an override of
*either* member was merely reachable: sound, but it suspended the `eq` dispatch it
was waiting for — including on carriers that spelled both members consistently.

Currently implemented effect kinds:

| Effect kind | Meaning |
|-------------|---------|
| `Modify[target]` | Mutates a parameter — non-obvious from the signature |
| `Error` | Can fail with an untyped error |
| `Error[type]` | Can fail with a typed error |
| `External` | Depends on, or changes, state outside the tracked heap ([proposal 054](proposals/054-external-effect.md)) |
| `Permission[X]` | Consults an ambient grant for capability `X`, and the consultation may refuse (below) |

Future effect kinds (not yet implemented in codegen):

| Effect kind | Meaning |
|-------------|---------|
| `Suspend` | May suspend and resume execution (async/coroutine) |
| `Branch` | May produce multiple results (nondeterminism, backtracking) |
| Concrete I/O effects | E.g. `Output[stdout]`, `Log[logger]` — ambient resources not in parameters |

This table once also promised a `Requires[capability]` kind, read as *needs a capability
to execute*. `Permission[X]` is the answer to the question it gestured at, and it is
deliberately not that reading: the label goes on the operation that **acquires** the
authority, never on the ones that use it.

**Design principle:** Effects declare what is NOT visible from parameters. If something can be passed as a parameter, it should be a parameter, not an effect. Effects exist for:
- **Mutation annotation** — `Modify[x]` tells the caller that parameter `x` will be mutated, which changes how it is passed in the host language.
- **Failure** — `Error` declares the operation can fail, which is not expressed in the parameter list or return type.
- **Control flow** — `Suspend` and `Branch` change how computation proceeds — suspension, nondeterminism.
- **Ambient resources** — operations that access state not in the parameter list, e.g. writing to stdout.

**Effect targets that name a binder are alpha-equivalent.** A `Modify[x]` target naming a **callback's own arrow parameter** is a binder reference, and its identity is its **position** among that callback's parameters, not its spelling. So

```
(a) -> R @ Modify[a]
(c) -> R @ Modify[c]
```

are the same type: unifying the two arrows aligns the *i*-th parameter of each, so the binders compare equal by position. A target naming anything else — an operation parameter, the result — is a **free** reference and compares by symbol identity; it is never alpha-equated.

**Effect parameters on sorts.** A sort may declare an abstract effect parameter
with the dedicated `effects E = ?` item (proposal 045 / WI-320) to express row
polymorphism; `effects E = Row` binds it. The item lowers to the corresponding
sort parameter plus its effects-runtime requirement. For example, `Stream[T,
E]` declares that iterating the stream may have effect `E`; a file-backed stream
can bind `E = Error`, while a pure in-memory stream binds the closed empty row
`E = {}`.

**Handler discharge — a row minus a handled label.** A handler is an ordinary
operation, not new syntax. It discharges effect `K` by **sharing a row tail** `ρ`
between its body parameter and its result, with `K` present on the body side and
absent from the result:

```
operation handle_K[Rho](body: () -> X @ {K[...], Rho}) -> X @ {Rho}
```

Checking `handle_K(lambda () -> e)` is then the ordinary call-site row machinery
(proposal 045 §5.6, WI-329): `ρ` binds to the **residual** — everything in `e`'s
row other than `K` — and the call's row *is* `ρ`. A body of `{Error[Int64],
Modify[c]}` under `handle_Error` yields `{Modify[c]}`. Because the discharge is
carried entirely by the handler's **type**, it composes: nested handlers drop
their labels successively in either order, and every unhandled label propagates.
The dropped label is decided by the **result** row alone — a handler whose result
row keeps `K` discharges nothing, at the same call.

**A body that does not perform the handled label is admitted**, and `ρ` is then
the body's whole row: `handle_Error(lambda () -> pure())` has row `{}` and
`handle_Error(lambda () -> modifies())` has row `{Modify[...]}`. A callback
argument's row conforms by **subset**, not by equality, so a declared label the
argument never performs is not an error — the handler simply has nothing to
catch. Writing the tail out (`handle_Error[Rho = {Modify[c]}](...)`) yields the
row inference derives, and a wrong explicit tail is refused.

This is the **static** half: it asserts that the program is well-typed, not that a
handler is installed. The runtime half — installation, `HandlerAction`,
continuations — is [proposal
027](proposals/027-effect-handlers-and-standard-effects.md)'s. Consequently a
handler that actually *ran* its body would incur `{K, ρ}` against its own
declared `{ρ}`; the type above describes the contract, and 027 supplies the
machinery that realises it.

**`Error` is the one label whose DISCHARGE has a runtime** (proposal 027.4). (The
effect-handler *registry* is a different mechanism — it supplies an ambient capability
for `Console` and `Clock` and removes no label from any row. A handler raises only what
the raise point admits: the `Error` handler is handed the raise's `TypeValue`, and a value
it raises in its place must be of a type the raise's type admits; a handler of another
effect may raise only what the operation it performs declares.)
`anthill.prelude.Error.reify` IS the shape above at `K = Error[T1]`, and its runtime is
a boundary FRAME the interpreter installs by symbol — not a registered handler, because
`raise(error: T) -> Nothing` has no value to resume with and a short-circuit needs
somewhere to short-circuit *to*. It returns `Result[E = T1, T = X]` rather than `X`,
which is the difference between discharging a label and merely dropping it: the failure
becomes a value the caller can match. §5.7 has the pair. `Suspend` and `Branch` have the
typing and not the runtime; their boundaries need continuation capture.

Users can define additional effect kinds; the kernel stores and propagates them but only interprets the well-known ones.

**An effect kind must be REGISTERED, and a row label that names an unregistered sort is
refused at load** (WI-20260823-VM3YB). Labels stay open — the kernel fixes no list, any
sort may become an effect kind — but becoming one is a declaration, and it is an ordinary
provision of `anthill.prelude.Effect`, with one spelling:

```
sort Kind
  provides Effect[T = Kind]    -- in the kind's own body
end

namespace Kind                 -- or at its address, where it has no body
  provides Effect[T = Kind]
end
```

A namespace-level `fact Effect[T = Kind]` said this until WI-20260917-S8JYF retired the
`fact` spelling of a provision (058 §4, §5.1); it is now an ordinary fact and registers
nothing. What is registered is the **kind**, not an application of it: `provides Effect[T
= Modify[?]]` and `provides Effect[T = Modify]` register the same thing, since a label is
judged on the sort it names — `Tag[T = Int64]` asks about `Tag`. The prelude writes the
`[?]` form to say "for any target", and that reads well, but the argument is inert either
way.

Positions that name no kind are not judged: a sort's declared effect row parameter while
it is still a **hole** (`effects E = ?`, and the `effects E` that uses it), a receiver
projection (`s.E`), and a row variable the checker has opened. A **bound** alias is
followed rather than exempted — `effects E = Kind`, like `sort X = Kind`, is a name for
`Kind` and is judged as one. Registration is what makes a misspelled label an error rather
than a silent new effect.

The rule is enforced on an **operation's own row** only. A row nested in a *parameter's*
arrow type (`handle(body: () -> X @ {K, Rho})`) is a different position, scoped to that
arrow's binder, and is not reached — the same boundary §5.6's `Modify`-target rule
records, and for the same reason: that position's population has not been measured.

**`Permission[X]` — authority as an effect, at the point of acquisition**
([proposal 064](proposals/064-permission-effect.md), WI-20260825-CBRSW). The label
denotes the *runtime consultation of an ambient grant* for capability `X`, and the
consultation can refuse. It is written on the operation that **mints** a capability
object and nowhere else; holding the object is the authority thereafter, and the effect
marks the one moment that authority was checked:

```anthill
sort FsRoot
  internal entity fs_root
  operation open() -> FsRoot
    effects {Permission[FileSystem]} = fs_root()
end

operation write_file(root: FsRoot, path: String, content: String) -> Unit
  effects {External}
```

`write_file` carries no `Permission`: the check already happened, and the `FsRoot` in its
signature is the evidence. This is what makes the label **rare** — a program introduces
far fewer capabilities than it uses — and what makes it an *event* rather than a standing
attribute of code. The kernel registers the **kind** (`anthill.prelude.Permission`); the
**capability** is project vocabulary, so `FileSystem`, `Model` and `AdminFs` are ordinary
sorts a project declares and names in the argument slot.

*Containment is structural, and it is not a convention.* The capability object's
constructor is `internal`, which §8.6 makes the only hide gate — hiding the name from
cross-scope resolution and from field projection alike, with top-level code outside every
declaring scope (WI-977). So the constructor cannot be called from outside its sort and
the `Permission`-carrying operation is the sole introduction. **Without it the effect is
advisory**: a program writes `fs_root()` and skips the check.

*Subsumption is ordinary set inclusion.* `Permission[X]` is a row member like any other,
so `{} <: {Permission[X]} <: {Permission[X], Permission[Y]}` and both legs of the
override rule (§8.7) decide everything: the spec's row bounds a provider's **declared**
row, and the declared row bounds the row **inferred from its body**. A provider therefore
cannot grant itself a permission its spec never gave — it can neither declare one (a
widening) nor mint one in its body while declaring the spec's row (an undeclared effect).
There is no join and no rank; two distinct capabilities coexist by set union.

*`Permission` and `External` are orthogonal*, answering different questions about one
call — *may I* versus *what licence does the runtime have here* — and combine freely. A
row carrying `Permission` without `External` is an in-memory root that is still gated,
which is where a test double lives.

*`Permission` is **contravariant** in its capability*, and this is the one typing rule
that is its own:

```
X <: Y   =>   Permission[Y] <: Permission[X]
```

A permission is a **demand**, and demands weaken as their subject widens: requiring `Y`
is satisfied by anything that is a `Y`, so it asks less than requiring the more specific
`X`. With `AdminFs <: Fs`, a spec granting `Permission[AdminFs]` accepts an
implementation acquiring only `Permission[Fs]` — it takes less — while a spec granting
`Permission[Fs]` **refuses** one acquiring `Permission[AdminFs]`. Covariance inverts
exactly that and admits privilege escalation. The variance is *declared*, not hardcoded:
`fact Contravariant(sort: Permission, param: T)` (proposal 035), written in
`stdlib/anthill/prelude/permission.anthill` beside the sort rather than with the other
variance facts — it decides whether a permission budget can be escalated, so the sort and
its rule must not be separable. Where no subtyping is declared among
capabilities — the expected first case — the rule degenerates to name equality.

*The negative form is downward-closed in the capability, and it needed a rule of its
own.* `-Permission[Y]` forbids `Permission[X]` for every `X <: Y`, because an `X`
capability **is** a `Y` capability — so a denial cannot be evaded by declaring a
sub-capability, which is what makes `-Permission[Model]` worth writing. The converse is
not a violation: denying the stronger demand `-Permission[AdminFs]` leaves the weaker
`Permission[Fs]` admissible.

This is **entailment**, and for `Permission` it runs *covariantly* in the capability
while subsumption runs contravariantly — the two are genuinely opposite, so no reading of
the subsumption order gives both and the verdict compares the capability **arguments**
directly (`typing::permission_entails`). A **bare** `-Permission` is the general denial
*acquires no authority whatsoever*: it forbids every capability at once and needs neither
a capability order nor a root. `-Permission[?]` is the same atom, a `?` at the slot being
the slot left out (§8.1). An argument that is a type parameter (`-Permission[P]`) is not:
it leaves the pair undecided, so such an atom constrains nothing.

> This is stated for `Permission` and **only** for it. What a lacks constraint should mean
> for an ordinary nominal label under subtyping is open: `-Color` beside a present `Red`
> (with `Red provides Color`) loads clean, and generalizing the rule above to every label
> is *backwards* there — measured, it left that case open while newly refusing `-Red`
> beside a present `Color`, which is admissible. Entailment and subsumption coincide for
> an ordinary label and diverge for this one.

**A row may not both admit and lack a label** (`{K, -K}`), and this is refused at **load**,
for every label — the row is uninhabitable, so no call of the operation could be
well-typed. A *guarded* occurrence is exempt: `{K :- g, -K}` defers to guard discharge
(WI-067), since refuting `g` drops the label; only an unconditional occurrence is a
contradiction. The call-site twin, for a row an *instantiation* makes uninhabitable, is
WI-705's.

*Licences taken.* The observable is a possible **refusal** rather than a value: no
constant-folding or equational use, no reorder across the guarded operation, and — the
one that is easy to get wrong — **no drop when the result is unused**, because dropping
the check drops the refusal. Dedup within one grant's extent is sound; there is no
revocation inside an extent. Release, revocation, lifetimes and a general
object-capability discipline are out of scope (064 §Not in scope): a capability is minted
and never given back, and it may outlive the extent that granted it.

### 5.6 Effect Semantics (State-Passing Interpretation)

Effects give operations a precise execution semantics via a state-passing interpretation. An operation

```
operation op(x1: A1, ..., xm: Am) -> R
  effects {Modify[S], Error[Err], Suspend, Branch}
```

is interpreted as a function that threads an **environment** and returns an **outcome**:

```
op_e : Env × A1 × ... × Am → Outcome(R, Env, Err)
```

The outcome type varies with the declared effects:

| Effects | Outcome type |
|---------|-------------|
| (none) — pure | `R × Env` where `Env_after = Env_before` |
| `Modify[S]` | `R × Env` (environment may change) |
| `Error[Err]` | `(R + Err) × Env` (a raise keeps the writes made before it) |
| `Branch` | `List(R × Env)` (zero or more results) |
| `Suspend` | `(R × Env) + Suspended(Env, Continuation)` |
| All combined | `List(((R + Err) × Env) + Suspended(Env, K))` |

where:
- **`Env`** is a partial map from resource names (symbols) to terms representing their current state.
- **`Suspended(Env, K)`** is a paused computation — the current environment plus a continuation `K` that, when invoked, resumes execution.
- On `Branch`, the operation returns a list of results — each with its own updated environment. An empty list means failure (backtrack).
- On `Error`, the operation aborts with an error term. Errors are distinct from empty Branch (no results) — an error is an unexpected failure, empty results is a valid "no match."

An operation without effects is **pure**: it receives the environment unchanged and must return it unchanged. It cannot fail, branch, or suspend.

#### Environment and Resources

Each `Modify[target]` effect declares a **resource** — a named slot in the environment that the operation may update.

- `Modify[S]` — the operation may inspect and update `Env(S)`.
- `Error` / `Error[Err]` — the operation may abort, returning an error instead of a result.
- `Suspend` — the operation may return a suspension instead of a final result.
- `Branch` — the operation may return multiple alternative results.

**A `Modify` target is a PLACE, never a type.** `Env` maps resource *names*, so the
argument of `Modify[…]` must **denote a value** — a parameter (`Modify[c]`), the result
binder (`Modify[result]`, §5.5), or a field path off one (`Modify[c.contents]`). The
rule is *denotation*, not a closed list of spellings. A **type** in that slot — a sort
(`Modify[Cell]`), a sort parameter (`Modify[T]`), a type projection (`Modify[s.T]`), or a
constructor, which in a bracket is its type (`Modify[counter]`) — names no slot, and is a
**load error**; so is a bare `Modify` with no target.

**There are no ambient places: a resource is threaded as a parameter, and the place is
the parameter** (WI-20260902-JB6RS; user, 2026-10-20). Two spellings used to name a slot
no handle is threaded to, and both are refused:
- A nullary CONSTRUCTOR (`Modify[counter]` over `entity counter`, the *ambient resource*,
  WI-20260823-4GBQV). It made this bracket the one place in the language where a
  constructor was read as its instance and not its type. A bracket reads every name by
  one rule (§4.4, *A name has a reading in each context*), so `Modify[counter]` is the
  variant type `counter`, refused like `Modify[Cell]`. `Modify[Slot]` over `sort Slot
  { entity Slot }` is refused for the same reason it always was, and `Modify[wrap]` over
  a constructor that takes fields likewise.
- A zero-argument OPERATION's result (`Modify[slot]` over `operation slot()`, WI-313). It
  was declarable, but no call could write it: a call is no place to re-key onto (below),
  so the declaration named a resource nothing could reach. It is refused, naming the
  operation.

What such a declaration meant is written with a parameter: `operation write(c:
CounterState, n: Int64) -> Unit effects Modify[c]`, and the caller passes the place it
holds.

The rule is not a restriction but a consequence: a type target is unsatisfiable by
construction, because a provision binds a type parameter to a *type*
(`provides Modifiable[T = Cell]` binds `T` to the sort), never to a place — so no
instantiation of `Modify[T]` ever becomes a resource name. Two places that share no
memory are two resources, which is why granting `Modify[a]` does not grant `Modify[b]`; a
target naming the type they share would erase exactly that distinction.

**A value of a modifiable sort is a reference to its resource.** Binding it — by a `let`,
a pattern, or an argument — names the same resource and copies nothing. An operation that
returns a fresh resource makes a new one: it is no other resource, and it shares memory only
with what the operation puts in it, as the operation's postconditions declare (`Cell.new(v)`
holds `v`). A value that names state outside the process, such as a store's root, is connected to that
state's pool, the constant of a pool sort ([proposal 037](proposals/037-anthill-state-model.md)
§3.2), so two such values may be one resource. Within a body, two places name one resource
(`memory_alias`) or may share memory (`memory_maybe_connected`) as the bindings, patterns,
constructions and the callees' declared postconditions say. Whether two parameters share
memory is not known inside the operation; the caller, which knows its arguments, decides it
([proposal 050.1](proposals/050.1-memory-alias-and-maybe-connected.md)).

A place's *type* still matters, and separately: **a `Modify` fires only on a place of a
modifiable type** (proposal 037 Rule 8). A type is modifiable when a `Modifiable[T = …]`
provision names it (`Cell` and `KB` say so of themselves, `provides Modifiable[T = Self]`,
and so does an abstract carrier over a mutable resource — `Store`),
when it `provides` a sort that is (`NonMonotonicStore provides Store`), when a type argument
of it is (`List[T = Cell]`), when an entity field of it is (a data sort holding a `Cell`),
or when it is a **type parameter**: a parameter may be instantiated with a modifiable type,
so a parametric place is not refused for being unknown. A function value carries out only
what it **returns** — an arrow or `Function[A, B]` admits through its result type, never
through its parameters, which its later caller supplies (a closure handing back a fresh
`Cell` carries it; `(c: Cell) -> Int64` carries nothing). A value sort such as `Int64` or
`String` is never modifiable, and a parameterized claim makes its *sort* modifiable, not its
arguments (`Modifiable[T = Box[V = Int64]]` says nothing of `Int64`).
`operation touch(n: Int64) -> Unit effects Modify[n]` is a load error naming `Modifiable`
(WI-20260823-TR8CF), and so is `Modify[result]` on an operation returning one, and so is
such a place in a row written as a type argument (`-> Strm[E = {Modify[p]}]`, judged at
that origin). A field path is judged by the field it reaches — by position in a tuple
(`result._1`), by every constructor declaring the field, with the application's bindings
for a field typed by the sort's parameter. **Where the label arises rather than being
written** — a generic `touch[T](x: T) effects Modify[x]` called as `touch(n)` with
`n: Int64` — the re-keyed `Modify[n]` names a place nothing can mutate, and it is
**dropped** as vacuous: the caller owes no declaration (user, 2026-10-16). One predicate
decides all of these, and also where the operation boundary may re-key a callback
parameter's write and whether a result type carries a region out
(`region::type_admits_modify`), so an operation is never asked to declare a label the
check refuses; a region reachable only through a returned sort's field is therefore kept.
The reflect op `anthill.reflect.is_modifiable(t)` asks the same walk, **definitely**: what
the walk cannot read — a bare `List`'s element, a type variable — answers false there,
where the typer refuses only on a type known to hold nothing; on a concrete type the two
agree. The type is also what the ordinary parameter-conformance check (§8.7) compares
against a provision's binding.

Both rules are enforced by `check_modify_targets` (`kb/typing.rs`) on an operation's own
effect row, and by `check_written_row_bindings` on a written row. A
**computed** region — an application in the target slot, `Modify[glob(pattern)]` — is
refused earlier still, by the type grammar. Inside a *parameter's* arrow type
(`handle(body: () -> X @ {Modify[…], ρ})`) the target is the arrow's own binder, not the
enclosing operation's parameter; that position is not yet checked.

**At a call, the target is re-keyed onto the argument** — `Cell.set` declares
`effects Modify[c]`, so `Cell.set(k, 1)` incurs `Modify[k]`. The argument must therefore
name a place by the same rule: a variable, a field path off one (which coarsens to its
head — `Modify[c.rep]` is covered by `Modify[c]`). A nullary constructor is not one: the
label it would re-key to, `Modify[counter]`, is the constructor's type (above), so
`set(counter(), n)` is refused, with or without the parentheses (it was admitted until
WI-20260902-JB6RS), and told as the constant it is. An argument that names none — an
application, whose result is a fresh value per call — is a **load error at the call**,
naming the caller's own expression: there is no slot for the effect to be re-keyed onto,
and the repair is to give the value a name (`let x = mk()`, then pass `x`).

**A target that is a local name is charged where its memory lies**, when the name's scope
ends — the end of a `match` arm, of a lambda's body, or of the operation. A name bound to a parameter or to a
field path off one is that parameter: after `let x = p`, `Cell.set(x, 1)` owes `Modify[p]`,
and a write through `h` in `case cons(h, rest)` over `l` owes `Modify[l]`. Any other name is
charged to every parameter its value may lie in: a construction lies in its parts, a branch
value in each branch's (`let y = if b then p else q` owes `Modify[p]` and `Modify[q]`), and a
call's result in what the callee's `ensures` connects it to; a callee clause relating two of
its parameters connects their memory. A write to memory the body allocated adds nothing. A
write through a lambda's parameter stays over that parameter, as the lambda's row says it.
The values `kb()` and `KB.loaded` hand out are
connected to `kb_storage`, the pool of the in-memory knowledge base, so a write through one
cannot be declared and is refused. The relations, declared in `anthill.memory`, are answered
in a body's contracts from the same bindings: two values the body allocated are separate, and
two parameters are neither until the operation states it (`requires memory_disconnected(p,
q)`, defined there as `not memory_maybe_connected(p, q)`).

#### Effect-Env Condition

An effectful operation **respects its effect-env condition** if it only modifies the resources declared in its `Modify` effects:

> Every location the operation changes lies in the memory of a name in its `Modify` set, and
> for all resource names `s` that share memory with no name in that set:
> `Env_after(s) = Env_before(s)`.

This is the fundamental correctness property: an operation's declared effects are an upper bound on what it may change. Pure operations (no effects) must preserve the entire environment.

#### Composition

Sequential composition of effectful operations threads the environment. For the basic case (Modify + Error):

```
(g ∘ f)(env, args) =
  case f(env, args) of
    (Error err, env1) → (Error err, env1)
    (Ok r1, env1) →
      case g(env1, [r1]) of
        (Error err, env2) → (Error err, env2)
        (Ok r2, env2) → (Ok r2, env2)
```

An error carries the environment it reached: a raise keeps the writes made before it.

With `Branch`, composition distributes over alternatives — `g` is applied to each result of `f`, and the result lists are concatenated. With `Suspend`, composition chains the continuation — when resumed, the next operation runs on the resumed environment.

If `f` respects effects `E1` and `g` respects effects `E2`, then `g ∘ f` respects effects `E1 ∪ E2`.

#### Verification Obligations

When an `Implementation` fact links code to an operation with effects:

1. The implementation must **respect the effect-env condition** — it may only modify declared resources.
2. `requires` clauses are checked against input parameters and the pre-environment.
3. `ensures` clauses are checked against input parameters, the result, and the post-environment.

These generate proof obligations (see §8.5) that can be discharged at various trust levels.

### 5.7 Monadic Interpretation of Effects

The same effects admit an equivalent **monadic interpretation**. An operation

```
operation op(x1: A1, ..., xm: Am) -> R
  effects {Modify[S], Error[Err], Suspend, Branch}
```

is interpreted as a computation in a combined monad `M_E`:

```
op_m : A1 → ... → Am → M_E(R)
```

where `M_E` layers monad transformers corresponding to declared effects:

| Effect | Monad layer | Purpose |
|--------|-------------|---------|
| `Modify[S]` | `StateT Env` | Thread mutable state |
| `Error[Err]` | `ExceptT Err` | Short-circuit on failure |
| `Suspend` | `ContT R IO` | Suspend and resume execution |
| `Branch` | `LogicT` | Produce multiple results (nondeterminism) |

The full monad is the composition: `M_E = ExceptT Err (StateT Env (LogicT (ContT R IO)))`. In practice, most operations use only a subset. An operation with only `Modify` and `Error` has `M_E(R) = Env → (R + Err) × Env`: a raise keeps the writes made before it, while `StateT` over `LogicT` gives each alternative its own state, so an abandoned alternative's writes are undone ([proposal 037](proposals/037-anthill-state-model.md) §6).

#### Monadic Operations

The monad provides primitive operations corresponding to each effect kind:

| Effect | Monadic primitive | Type |
|--------|-------------------|------|
| `Modify[S]` | `get_resource(S)` | `M_E(Term option)` |
| `Modify[S]` | `put_resource(S, v)` | `M_E(Unit)` |
| `Error[Err]` | `throw_error(err)` | `M_E(A)` for any `A` |
| `Error[Err]` | `reify(body)` | `M_E'(Result[E = Err, T = A])` — run `body`, discharging `Error[Err]` |
| `Suspend` | `suspend(k)` | `M_E(A)` — pause, resume via continuation `k` |
| `Branch` | `choice(a, b)` | `M_E(A)` — nondeterministic choice |
| `Branch` | `fail` | `M_E(A)` — no results (backtrack) |

Each pair is Filinski's `reflect` / `reify`: an effect OPERATION injects a monadic value
into direct-style code, and the boundary captures a direct-style computation as one.
`Error` is the pair the surface language implements (proposal 027.4) —
`anthill.prelude.Error.raise` and `anthill.prelude.Error.reify`, with
`anthill.prelude.Result` as the denotation:

```
operation raise(error: T) -> Nothing effects Error[T] requires TypeValue[T = T]
operation reify[Rho, X, T1](body: () -> X @ {Error[T1], Rho}) -> Result[E = T1, T = X]
  effects {Rho}
  requires TypePattern[T = T1]
```

The boundary CATCHES BY A TYPE PATTERN (proposal 071 §1.4): a raise reaching it is caught
where the `admits` of the `TypePattern[T = T1]` evidence its call is handed (§5.4) answers
yes for the raised type, and travels past it otherwise — so a label the boundary does not
discharge reaches the boundary its row leaves it to, as the row says.

The typer discharges a label of the thunk's row exactly where that pattern admits its payload,
by the same test. An `Error` label of a row means the same: `Error[X]` admits a label wherever a
boundary at `X` would discharge it, and `-Error[X]` denies it there. So `effects {Error[Wide]}`
admits a raise of `Narrow`, and the bare `Error`, the pattern `?`, admits a label at any payload.
An unwritten `T1` is the least pattern that admits every `Error` label of the
thunk's row: over `Error[Boom[Reason = String]]` and `Error[Boom[Reason = Int64]]` it is
`Boom`, open at `Reason`, and catches both; over `Error[Narrow]` and `Error[Wide]`, where
`sort Narrow requires Wide`, it is `Wide`; over `Error[(a: Int64, b: String)]` and
`Error[(b: String, a: Int64, c: Bool)]` it is `(a: Int64, b: String)`, the labels both have;
over the bare `Error` alone it is `?`, which admits
every type, the unknown one included. Labels no one sort heads — `Error[String]` beside
`Error[DivisionByZero]`, two sorts that each refine a third, a payload beside the bare `Error`
— are refused at load, and the call says which it catches, `Error.reify[T1 =
DivisionByZero](…)`; the others stay in the caller's row. A rule's own term cannot write that
bracket, and the boundary goes in an operation the rule calls. A bracket whose type leaves a
slot open is filled from the labels it admits, as a bracket's slot is from the arguments:
`[T1 = Boom]` over the one label `Boom[Reason = String]` is that label. A slot the pattern
leaves open is closed at the call: what the boundary catches holds a type not known there.

A RAISE CARRIES ITS TYPE (071 §1.3): the `TypeValue` evidence of its payload's type, which
`raise`'s clause puts in the call's requirement channel, travels with the raised value, and
the raised type a boundary asks about is the one it names, arguments and all — a boundary at
`Box[V = Int64]` declines a raised `Box[V = String]`. A raise at a type with no `TypeValue` —
an arrow, a sort or a tuple holding one, a `Term` — is refused at
load, as a requirement at a structural former is (§5.4); a generic raiser states the clause
(`raiseAt[P](p: P) requires TypeValue[T = P]`), and its callers thread the evidence, as
`Result.reflect` does. A HOST OPERATION THAT RAISES states it too: an `@[host_implemented]`
operation whose row raises `Error[X]` declares `requires TypeValue[T = X]`, and its host
function raises with the dictionary its call is handed; without the clause, or with more than
one written `Error[…]` label, of which its raise could not say which it is, it is refused at
load. A host operation whose row says only `Error` — `Error[T = ?]`, naming no payload type —
needs no clause, and what its host function raises carries the unknown type: only a boundary
whose pattern is `?` catches it — the one over a thunk whose only `Error` label is the bare
one — and every other boundary lets it pass outward. (A raise written in anthill is `Error.raise`'s, whose type is
always its payload's.) Written out, `Error[T = ?]` and `Error[?]` are that label, a `?` at a
slot that declares no default being the slot left out (§8.1). A boundary at a specific type
leaves the label to its caller's row, as it leaves an `Error` of another payload: over
`go() -> Int64 effects {Error}`, `Error.reify[T1 = Boom](lambda () -> go())` is accepted in a
caller declaring `effects {Error}` and refused in one that declares no `Error`. A payload the runtime raises with no operation behind the raise — a
pattern that fails (`MatchFailed`), a relation drained or a stream pulled
(`RelationFloundered`, `ResolveStreamFailure`) — carries its sort's evidence, a constant. A
raise entered with no evidence — from argument values that do not pin its payload's type, a
value recording the sort its constructor belongs to and none of the type arguments it was
built at — is refused before anything is raised.

There is no `handle` keyword and no per-effect typer rule: the DISCHARGE IS THE SIGNATURE
— the label present on the body side, absent from the result — so the ordinary call-site
row check does the whole of the typing. `Result.reflect` runs it the other way
(`err(e)` becomes a raise), which is what makes the two an isomorphism rather than a
one-way try/catch: the caught value is data, so it can be mapped, matched, passed on, or
put back. `Suspend` and `Branch` need continuation capture and are not yet implemented in
the surface language.

Sequencing is monadic bind:

```
bind : M_E(A) → (A → M_E(B)) → M_E(B)
bind m f = λenv.
  case m env of
    (Error err, env') → (Error err, env')
    (Ok a, env') →
      case f a env' of
        (Error err, env'') → (Error err, env'')
        (Ok b, env'') → (Ok b, env'')
```

The monad laws hold: `bind (return x) f = f x`, `bind m return = m`, and `bind (bind m f) g = bind m (λx. bind (f x) g)`.

#### Effect Categories

Effects fall into two categories:

**State effects** — thread data through computation:
- `Modify[S]` — read and update a named resource in the environment.
- `Error[Err]` — abort with an error value. The caller can catch and handle the error.

**Control flow effects** — change how computation proceeds:
- `Suspend` — the operation may suspend and resume later. This is `async`/`await` in direct style, or the continuation monad. Enables cooperative multitasking and I/O without blocking.
- `Branch` — the operation may produce multiple results via nondeterministic choice. This is the list monad / `LogicT` in monadic style, or algebraic effect handlers with multi-shot continuations in direct style. LogicalStream encapsulates branching — consumers see a sequential stream interface.

These categories are orthogonal. An operation can be both suspending and fallible (`Suspend, Error`), or branching and stateful (`Branch, Modify[S]`). The monad stack composes the corresponding layers.

#### Equivalence of Interpretations

The state-passing interpretation (§5.6) and the monadic interpretation are **isomorphic** — conversion functions `to_monad` and `from_monad` form a round-trip in both directions. The effect-env condition is preserved by the correspondence.

The correspondence holds for all effect kinds:
- `Modify` ↔ `StateT Env`
- `Error` ↔ `ExceptT Err`
- `Branch` ↔ `LogicT` (list of alternatives ↔ nondeterminism monad)
- `Suspend` ↔ `ContT R IO` (suspended continuations ↔ continuation monad)

For the formal development of both interpretations and their equivalence proofs, see `isabelleland/kernel/Anthill_Kernel.thy`.

### 5.8 Operation Attributes (Metadata)

Operations carry structured metadata that downstream tools read — markers for
recurring codegen lowering patterns, profile/dispatch hints, and verbatim
host-language escape hatches. The vehicle is the operation's trailing `MetaBlock`,
`@[...]` (§7), after its clauses and body like any declaration's:

```
operation get_values(self: GPS) -> Vec3
  @[Vec3FromConstDoublePtr3, Profile: "cpp20-stl"]

operation step(self: Robot) -> Unit
  effects Modify[self]
  @[CppName: "step", CppBody: "self->step();"]
```

Each entry is either a **flag** (a bare `Marker`, value defaults to `⊥`) or a
**key/value** pair (`Key: term`), exactly as elsewhere a `MetaBlock` appears.
Three driving uses, all on this one mechanism:

1. **Named markers** for recurring lowering patterns (`Vec3FromConstDoublePtr3`)
   — codegen has one handler per marker, reusable across many operations.
2. **Verbatim host body** escape hatch (`CppBody: "..."`) for ad-hoc glue.
3. **Profile / dispatch hints** (`Profile: "cpp20-stl"`, `CppName: "..."`).

**Why `@[`.** A block opens with the single token `@[` (WI-20260915-G9EA9). A bare
`[...]` right after the return type would be return-type application arguments
(`-> Vec3[...]`) — exactly the clauseless getter shape that most needs markers — and
WI-087 once worked around that with a leading `meta [...]` clause. `@[` cannot continue
a type, so the block trails the operation as every declaration's does, and the
`meta [...]` clause is refused with a message naming `@[...]`. An operation has one
block; a second is a syntax error.

**Representation.** The block lowers to a `meta(key: value, ...)` term (the same
shape as fact/rule metadata) carried as the `meta` field of the operation's
`OperationInfo` reflection fact. Consumers read it via the kernel helpers
`meta_has_flag` (flag presence) and `meta_value` (a key's value); an operation
with no block carries an empty `meta()` (reported as "no attributes"). Both helpers are
also declared in `anthill.reflect`, so an anthill **operation body** reads a block the way
the kernel does — **and so does a rule body**: `DeclarationMeta(meta: ?m),
meta_has_flag(?m, "internal") = true` answers DEFINITE. An earlier version of this
paragraph said the opposite — that a host operation with a *string-literal argument*
does not reduce in a rule body — and that was **wrong**, filed off a measurement taken
before these operations were host-mapped and never re-run (WI-20260914-Z73FX, corrected
by **WI-20260827-W1YKH**). The literal was never the variable.

**What a rule body actually decides is the argument's CARRIER**, and it is worth stating
because every reflect reader has to obey it. A rule body hands an operand over as an
OCCURRENCE — the resolver's σ-applied goals are deliberately not interned (see the
representation note at the top of this document) — so a host function that matches
`Value::Term` alone refuses *every* rule-body call. **The refusal is reported**: the
bridge partitions an eval error's disposition (WI-20260911-0V0F7), `TypeMismatch` lands
on `Fault`, and the search is marked incomplete — *"a goal could not be evaluated"* —
so a raise does **not** read as a relation with no rows. The value answer is still
`None`, because WI-483 substitution-transparency says a callee's failure must not break
the enclosing rule; what the reader gets is a delay it is *told* about. (An earlier
draft of this paragraph said the raise was swallowed silently. It is not — that claim
came from reading a probe's stdout with stderr discarded.) A reader must therefore go
through
`TermView`, which answers on any carrier, and not through `value_to_term`, which is for
the sites that genuinely need a `TermId` (constructing a term, unifying two, printing
one). Measured under WI-20260827-W1YKH: `term_field` residualized on every row and
`term_list_items` *panicked* the process, while `term_functor_name` — which reads the
occurrence head — answered all along. The remaining limit here is the BINDING case
already recorded in §5.3: `= ?v` suspends because `eq` never binds, which is
WI-20260822-F0HHB's question about the connective, not this one about carriers.

**`host_implemented` is a checked key too (WI-20260922-BRT4Y).** `@[host_implemented]` on an operation declares it body-less by design — its implementation is a host function some binding block's `operation_map` names — and the load holds the declaration to that: claimed with no mapping in the loaded program, mapped without the claim, claimed beside a body, and mapped twice in one language are each a load error (§10.2). It is admitted on an operation only and only as a bare flag — elsewhere, or with a value, it is refused at conversion. It is an ordinary flag in every other respect (it rides `OperationInfo.meta`, and `meta_has_flag` reads it), and it is deliberately NOT a second answer to "is this operation host-backed": nothing but that load check reads it.

**One key is not an attribute: `internal`.** It is the visibility modifier's other
spelling (§8.6), so it is decided at parse rather than left for a consumer to interpret:
a declaration written `internal` carries the flag in its meta even though no block was
written, `public` records nothing under either spelling, a contradicting pair is a load
error, and the flag is refused on a clause and when given a value. Both words are
therefore **reserved as block keys on a declaration**, under every qualification: a key is
read by its last segment (`load_meta_block` stores that, and `meta_has_flag` compares it),
so `@[acl.public]` is the visibility flag and not a project attribute.

### 5.9 Const (term-level named constant)

A name that **is** a value at every term position — `BROADCAST_CHANNEL` denoting the
integer `-1` rather than standing for a nullary operation that computes it. Not one of
the four native constructs, and not sugar either: a `const` does not desugar, it is its
own declaration with its own loader path. See proposal 039.

```
Const       ::= DescriptionBlock*
                  [Visibility] 'const' Name ':' Type ['=' BodyExpr]
                  [MetaBlock]
```

It slots into the same positions as an operation — a namespace body and a sort body —
and accepts the inline `Visibility` prefix. **Monomorphic and carrier-independent by
design**: no parameters, no type parameters, and the grammar admits no `effects`
clause.

**The declared type is mandatory, the body optional.** `: Type` is part of the name's
contract, not an inference target. A body-less `const` is **host-supplied** — its value
comes from the host language, bound by the `const_map` clause of a `provides` block,
which is the const-level peer of `operation_map` (a const is not an operation, so
`operation_map` refuses it).

**A slot the declared type leaves out is the declaration's to pick** (WI-20261001-80ZV8).
`const things: List = cons(head: 1, tail: nil)` declares *some* list: a reference to it is a
list of an unknown element — the existential a nullary operation's `-> List` is (§8.1), opened
at each reference — so `takes_strings(things)` is refused, and so is `String.length` of its
head. It loaded while a reference read the type as declared, which every instance admits. A
constant meant at one element type says it: `const ints: List[T = Int64] = …`.

**The empty effect row is the purity gate.** Because no `effects` clause can be
written, a const's anthill body must be pure, which is what makes it referentially
transparent and safe to memoize. This excludes allocators — `Cell.new` and friends
carry `Modify[result]` — so `const COUNTER: Cell[Int64] = Cell.new(0)` is a load-time
error rather than a load-time singleton. Folding is lazy (first value-demand, then
cached) and bounded by the evaluator's step cap; a host-supplied value waives the fold
check, the kernel having no body to inspect.

The value is typed as an operation body is, and the typed value is what the const holds:
it is what is folded, what the purity gate judges and what a code generator lowers. A
`@[simp]` equation fires on the calls of the value it matches (§5.3), and a dot call
becomes the call it dispatches to. So the gate judges a dot call by the effect row of the
operation it reached, `const c: Int64 = Box.mk(4).open()` being admitted where `open`
declares no effects and refused, by that operation's name, where it declares one; and the
text an equation put in the place of a call is judged as if it were written there. A
value a compile-time macro leaves where its call stood is a value, so a const may hold a
relation built with `where`. A dot call the typer could not dispatch is refused. The
declared type is compared with the typed value, so an equation whose right-hand side is
not of that type is a load error at the const.

A call in the value is refused where the same call in an operation body is: a spec
operation, defaulted or body-less, at a carrier that provides no such spec is a load error
at the const.

**A const may hold a dictionary** (proposal 074 §2). `const ints: Additive[T = Int64] =
Dictionary.instance[Additive[T = Int64]]()` holds the dictionary of `Additive` at `Int64`,
built where the value is typed, as at a call at a known type (§8.2), so `add2(ints, 2, 3)`
over `add2(x: Additive, a: x.T, b: x.T) -> x.T` answers 5. The value is written as anywhere
else: its bracket may be left to the declared type (`= Dictionary.instance()`), and a key
names a provider (`Dictionary.instance[Tag[T = Leaf], Tag = Alt]()`). An application
`Dictionary.instance` refuses in an operation body is refused in a const, in the same
sentence. The dictionary is used only where the const is passed: a call that does not name
it is decided as if the const were not there. It has no value in a data slot (below): a fact
and a rule-body goal naming the const are refused as for a computed body, and a query naming
it is refused too, naming the const. A rule body or a query reaches the dictionary through an
operation that hands it on, or in a compound form, which is evaluated where it is written.
The code generators refuse such a const until they emit dictionaries (proposal 074 stage 7).

**A const in a clause's DATA SLOT is its value, folded when the clause loads**
(WI-20261001-KDMQS). A data slot is an argument of a `fact` or rule head, of a rule or
constraint body goal, or of a query pattern, and anything nested inside one. A data slot is
*matched*, not evaluated: the index holds what the loader stored. If a const stayed a
symbol there, `fact f(v: D_MIN)` would never be found by `f(v: 1.5)` or by a join on a
computed `1.5`, while every reference in an operation body has its value. So the loader
stores the value, and every walk that builds one side of a match folds alike: the fact,
the rule-body goal, and the query pattern. `:- f(v: D_MIN)` and `fact f(v: D_MIN)` still
meet, as value against value. The spelling does not matter: `infinity` imported, or
`Float.infinity` written dotted, is the same value (§6.7).

The value must be known when the clause loads, before any operation body is typed or
evaluated, and that bounds which consts a data slot may name:

| the const | its value in a data slot |
|---|---|
| a LITERAL body (`= 1.5`, `= -1`, `= "x"`) | the literal |
| a body that NAMES another const (`= D_MIN`) | that const's value; a cycle is refused |
| host-supplied, with a `language rust` `const_map` entry | the interpreter's registered value (`Float.infinity`) |
| host-supplied, its entry naming a host function that performs an effect (`time_now`, which asks the `Clock` handler) | refused, naming the effect: a load performs none |
| a COMPUTED body (`= 2.0 * D_MIN`, a call) | **refused**, naming the const and the slot |
| host-supplied with no interpreter binding | **refused**, the same way |

A refused slot is a load error, not a stored symbol: a stored symbol matches only another
occurrence of the same symbol, never the value the const denotes, so it would be a silent
miss. The repair is to write the value, or to move the computation into an operation body.
A constructor application (`= Point(x: 0, y: 0)`) is a computed body under this rule.

A **query pattern** is the exception to the table, because it converts against a LOADED
program: a const with no load-time value is evaluated there, as an operation body would
evaluate it, and the slot holds its value — a literal, or a value built of constructors,
lists and tuples, at the const's declared type. So over `const origin: P = pt(x: 4)`,
`at(p: origin)` finds `fact at(p: pt(x: 4))` and `getX(origin)` is 4. That matters because
a fact can hold such a value without naming the const, for example when it was asserted at
run time or reloaded from a store. A const whose value no slot can hold is refused there,
naming it: one that holds a dictionary, as above or inside its value, one whose value is a
function, and one this runtime cannot evaluate (a host-supplied const with no interpreter binding).

A goal is not a data slot, but a `Bool` const named as one is folded by the same table,
to the search its value is (§5.3). A const of another type there, or one the table
refuses, is a load error.

Some positions are NOT data slots and keep the symbol:
- An **operation body** folds the const when it is evaluated. That is also what keeps a
  program loadable when its binding layer is not the interpreter's.
- A **compound expression** (`if`, `let`, `match`, `lambda`) is evaluated wherever it is
  written, even inside a clause, so the same rule applies to it.
- A **type argument** (`Vector[Int64, N]`) is not a data slot.
- A **quote** (`anthill.reflect.quoted(term: …)`) holds what is written. A field declared
  `anthill.reflect.Term` is a data slot like any other (proposal 068 §1.3, WI-20261128-XFD17).
- The subject and replacement of an **equation** clause head are rewrite sides, matched
  against and spliced into operation bodies, which keep the symbol.

A const name is declared at most once per scope, and the loader refuses a second
declaration, naming both: a scope maps a name to one symbol, and a const keeps one
declared type and one value under it. A `fact` or a rule clause whose head names a const
is refused for the same reason, at any arity: a goal naming the const reads its value.
So is an equation whose subject names a const (`rule c(1) <=> 2`): a const is a value, not
a function an equation rewrites.
Consts of the same name on different sorts are distinct symbols. A bodyless const and the
`const_map` entry that supplies its value are one declaration and its binding.

A const is named by its one-segment name where that is in scope, or dotted from its sort
or namespace — `S.c`, `Float.infinity` — in an operation body and in a const's value as in
a data slot.

A const is a receiver as any value is. Over `const origin: P`, `origin.x` reads a field of
its value and `origin.getX()` calls a member on it, in an operation body and in a const's
value; the const may be named dotted (`Q.origin.x`), and further members and arguments
follow as they do after a local. A local or a parameter of the same name is the receiver
in its scope.

**Description blocks are admitted, identically to operations** — §4.1 position 1.

### 5.10 Proof declarations, in-body proofs, and provides blocks

Proof syntax names an existing rule/obligation and records how it is to be
discharged (proposals 025, 025.1, 030, and 031). The parser admits a single
tactic/query form and a structured sequence of tactic-checked rule steps:

Design records: [proposal 025](proposals/025-proof-constructs.md), [proposal
025.1](proposals/025.1-z3-tactic-dsl.md), [proposal
030](proposals/030-theorem-registry.md), and [proposal
031](proposals/031-structured-proofs.md).

```
Proof ::= DescriptionBlock* 'proof' Name
          (SingleProof | StructuredProof) 'end' [Name]

SingleProof ::= ['using' NameList] ['by' ProofStrategy] [ProofBody]
ProofBody ::= ':-' RuleBody
            | 'query' StringLit ['mapping' MappingBlock]
ProofStrategy ::= Identifier
                | Identifier '(' FnArg (',' FnArg)* ')'

StructuredProof ::= ProofStep+ [ProofConclusion]
ProofStep ::= 'rule' [Name ':'] RuleShape [MetaBlock]
              ['using' NameList] 'by' ProofStrategy
ProofConclusion ::= ['using' NameList] 'by' ProofStrategy

MappingBlock ::= '{' MappingEntry (',' MappingEntry)* [','] '}'
MappingEntry ::= Name '->' (Name | StringLit)
```

The strategy name is an open syntactic dispatch key; parsing a strategy does
not imply that a given proof executor implements it. `using` cites previously
discharged positive rules through the theorem/ProofRecord registry. A denial
headed by `⊥` has no conclusion to lift and is not citable (§5.3). Structured
proofs accumulate the checked step rules and optionally use a final tactic to
discharge the enclosing target.

An operation/const body may put a proof in control flow (proposal 025, WI-538):

```
ProofStatement ::= 'proof' Name ['using' NameList]
                   ['by' ProofStrategy] ['conclude' Term]
                   'end' Expr
```

The proof is checked in the body's local logical context and scopes over the
continuation expression after `end`. `conclude` supplies a local proposition
when no named rule supplies the goal; successful derivation feeds the conclusion
back into that continuation's context. The conclusion is typed as the body is and proved
as typed: an `eq` in it is its carrier's member, so `conclude eq(some(Green), some(Red))`
is `Option`'s `eq` at `Color`'s.

A rule body may not hold one: it is itself a derivation, and a rule is proved by a
proof declaration. An in-body proof written in a rule body is a load error. An
equation's right-hand side may hold one, since it is spliced into the bodies it rewrites.

`provides` has two surfaces. A clause on a sort claims a spec, optionally under
per-provision spec conditions (proposal 058 / WI-869). A standalone host block
records realization artifacts and name mappings (proposal 025):

```
ProvidesClause ::= 'provides' SpecInstantiation
                   [':-' SpecInstantiation (',' SpecInstantiation)*]

ProvidesBlock ::= DescriptionBlock* 'provides' Type
                  'language' Identifier ProvidesItem* 'end' [Name]
ProvidesItem ::= 'artifact' StringLit
               | 'carrier' Bindings
               | 'namespace_map' Bindings
               | 'operation_map' Bindings
               | 'const_map' Bindings
               | Rule | RuleBlock | Fact | Proof
```

The conditional tail accepts spec instantiations, not arbitrary rule goals: it
describes dictionary dependencies of this one provision. `const_map` is the
value-level peer of `operation_map` (§5.9). Provides blocks are namespace/file
realization declarations and are not admitted inside a sort body; a
`ProvidesClause` instead takes its provider from the sort address where it is
written (§5.1, §8.7, §10.2).

## 6. Syntactic Sugar

Readable shorthand that desugars to kernel constructs. The reasoning engine only sees rules and sorts.

### 6.1 Fact (bodyless rule)

A ground assertion — the most common way to add knowledge to the KB.

```
Fact ::= DescriptionBlock*
           'fact' Term
           [MetaBlock]
```

A fact is written with no label; it takes a generated one (§4.1), which its
`DescriptionBlock*` describe and which cites its clause. A block about the relation itself
goes on the body-less `rule` DECLARING it (§5.3).

**Desugars to:**

```
fact parent("alice", "bob")
→  rule parent("alice", "bob") :- true
```

The `:- true` is load-bearing (proposal 061): since a rule with **no body declares** its
predicate (§5.3), an assertion must say so with a body, and `true` is the empty
conjunction. `fact` is therefore the body-less *assertion*'s spelling and the only one
whose head may be ground-and-silent about it.

**A `fact` head declares its predicate at the scope it is written in**, exactly as the
`rule p(…) :- true` spelling of the same clause does — the desugaring above is the whole
of the reason, and there is no exception to state (§5.3, *A rule-introduced functor is
scoped where it is written*).

It did not, until WI-20260821-RDGQC. This paragraph used to record a **known gap**: the
head reached the bare global intern, so two scopes writing one fact name shared one
uncitable predicate, and `fact p(…)` and `rule p(…) :- true` were **not** the same
program — only the second gave its predicate a name its own scope could cite. MEASURED,
with the `rule`-shaped control beside it: two namespaces each writing `fact pp(…)` and
reading it back answered **2 each**, each reading the *other's* fact, where the same
program written `rule pp(…) :- true` answered 1 each, its own. One clause, two spellings,
two programs — the defect class WI-20260821-P85Z7 and WI-20260902-CZJ2N each closed for
another pair of spellings. It holds at **every arity**: `fact holds` and `fact holds()`
are alike in declaring, as they were alike in not declaring.

An author who wants a fact-only predicate still writes one — `fact parent("a","b")`
introduces `parent` in the scope it is written in and needs no other declaration. What
changed is only *which* scope: its own, rather than a global one every file shares. Where
two scopes should contribute to ONE predicate, the declaration is a body-less `rule
p(…)` in the owning scope with a named import of it in each other contributor (proposal
061), and a `fact` joins it like any other clause.

**A fact head's two nullary spellings are ONE TERM** (WI-20260902-CZJ2N), which is the
half of "alike" that was not true before: they were alike in what they *introduce*
(nothing) and different in what they *assert*, so `fact holds` was invisible to the goal
`holds()`. And where the head names a registered **entity**, the bare spelling is §8.3's
all-fields-fresh pattern: `fact account` is `fact account()`, the universal claim, where
it used to assert a phantom `account/0` atom that no spelling could query.

### 6.2 Constraint (headless rule / denial)

An integrity-invariant declaration. The quantified subset is enforced by the
KB guard engine; the current boundary for ordinary denials is stated below.

Design record: [proposal 023](proposals/023-kb-guards.md).

```
Constraint ::= DescriptionBlock*
                 'constraint' [Name ':'] ConstraintBody
                 [MetaBlock]

ConstraintBody ::= RuleBody [':-' RuleBody]
                 | QuantifiedConstraint
                 | AggregationConstraint
QuantifiedConstraint ::= Quantifier Variable ':' RuleBody '-:' ConstraintBody
                       | Quantifier Variable '-:' ConstraintBody
Quantifier ::= 'forall' | 'some' | 'one' | 'lone' | 'no'
AggregationConstraint ::= Aggregate '(' Variable ':' RuleBody '-:' RuleBody ')'
                          Comparison Term
Aggregate ::= 'count' | 'sum' | 'min' | 'max'
Comparison ::= '<=' | '>=' | '<' | '>' | '=' | '!='
```

The label is defined as a `Constraint` symbol in the declaring scope and is the
`DescriptionInfo.target` of a leading description. A constraint written without one takes
a generated one (§4.1), named after its invariant — for a quantified form, its innermost
consequent — and its `@[…]` block is recorded under it.

**A report names and locates its constraint.** A constraint the facts violate — and one the
guard engine cannot lower, cannot decide, or whose goals are refused — is reported by its
label, at the place it is written; a violation also carries the constraint's descriptions:
``integrity constraint 'big-MXPH78PX' is violated by the loaded facts at row1.anthill:7:3 —
every p is big``. A guard a host registers at run time has no text, and is reported
without either.

In the denial form, the invariant (head) states what must be true; the guard (body after
`:-`) states when it would apply. A quantified form has no head in this sense: what follows
its `-:` is the quantifier's body, counted with its condition (below), and is what must
hold only under `forall`. This is the logical reading and the desugaring
below. **Current execution boundary:** an ordinary denial/invariant constraint
is stored but not registered with the guard engine, so it is inert today. Only
the quantified forms described next are enforced. **Do not rely on a plain
constraint as an operation precondition** — use an operation `requires` clause
(§5.4) or a guarded effect row (§5.5). The standard library used to break this
rule in twelve places and no longer does; see §8.4 for what each one turned out
to be, and note that two of them were not merely inert but *wrong*, which an
inert channel is very good at hiding.

A constraint's goals — its invariant and guard, a quantifier's condition and body —
are held to what a rule body's goals are held to (§5.3), an ordinary denial's
included. A constraint types its variables as a rule head types its columns: a variable
written with its type, `?a: T`, has it as its bound wherever in the constraint it is
written, once, as a head's is, and a call at it is read at that type. So a spec's law over
its own parameter says so — `WeakOrd`'s `eq(compare(?a: T, ?b: T), 0) :- eq(?a, ?b)` — as a
call at a type the constraint does not write is a type no head column reaches (§5.3), and is
refused. In a quantified form a typed variable is read by the guard as without its type:
`forall ?n: num(v: ?n) -: gt(?n: Int64, 0)`. Without a label, the name before `:-` is the invariant; a labeled denial
with no invariant is `constraint name: false :- guard`.

The quantified forms from proposal 023 are enforced through KB guards. The
condition selects bindings for the variable; `some`, `one`, `lone`, and `no`
require respectively at least one, exactly one, at most one, or zero satisfying
bindings. `forall` requires the body for every selected binding.

The delivered `forall` guard can negate a single body atom. A multi-atom
`forall` body is currently refused as an unsupported constraint form because
negating a conjunction atom-by-atom would be unsound. Likewise, the grammar
recognizes `count`/`sum`/`min`/`max` aggregation constraints, but the loader
refuses them explicitly: aggregate enforcement remains future work alongside
the aggregation design in WI-712. These
parse-only forms are not executable language capabilities, and the refusal is
part of the current contract rather than a silent no-op.

**Desugars to:**

```
constraint non_negative: gte(balance(?a), 0) :- balance(?a, ?b)
→  rule non_negative: ⊥ :- balance(?a, ?b), lt(balance(?a), 0)
```

### 6.3 Entity (single-constructor sort)

A standalone entity declaration is sugar for a sort with one constructor. This is the most common case — a named record type.

```
Entity ::= DescriptionBlock*
             [Visibility] 'entity' Name ['(' FieldList ')']
             [MetaBlock]
```

**Desugars to:**

```
entity Account(id: AccountId, balance: Money)
→  sort Account { entity Account(id: AccountId, balance: Money) }

entity Marker
→  sort Marker { entity Marker }
```

**An eponymous constructor IS its sort** (WI-926). A constructor that carries its
enclosing sort's own name declares no second name: `sort Project { entity
Project(…) }` writes `Project` once and defines **one** symbol — there is no
nested `Project.Project`. The field schema, the `EntityInfo`, and the head functor
of a `Project(…)` fact are all that one name, so a reader that resolves `Project`
finds the declaration a writer wrote. This is what makes the desugaring above an
*equivalence* rather than a rename: the sugar and the long form denote the same
thing, and a `.toml`/`.json` store, a codegen backend, or a reflect query naming
`Project` gets the same answer either way.

A constructor named *differently* from its sort is unaffected — `sort Status {
entity Open, entity Closed }` and `sort Person { entity mk(…) }` keep their nested
`Status.Open` / `Person.mk` symbols. The rule is keyed on the name matching, not
on being a sole variant. Only a **sort** body collapses; `namespace Project {
entity Project(…) }` does not, since a namespace is not a single-constructor sort.

Consequences worth stating, because they are what the rule buys:

- Such a sort **is its own constructor**, not the parent of a separate one — one
  name fills both places. What answers "is this constructible" is the declared
  **field schema**, the same question for both spellings.
- **Every entity belongs to a sort, and that is what the wrapping is for**
  (WI-925). Since `entity E` *is* `sort E { entity E }`, the belongs-to relation
  must answer for the wrapped case too, or the wrapping buys nothing. It does: the
  sort of a wrapped entity is **itself**, so the relation is **total** and, for
  this shape, reflexive. A fact whose head is a free-standing entity is therefore
  filed under that entity. (Reading the relation as a chain to *climb* — a variant
  to its enclosing sort — one takes the strict step, which is simply absent here;
  a name that is its own sort has nowhere further to go.)
- **A name carries a SET of categories, not one** (WI-925). Such a name plainly
  *is* a sort and *does* construct, so it records both: `{Sort, Entity}`, from
  either spelling. A single category could not say that — it kept whichever
  keyword was declared first, which made the answer depend on source order rather
  than on meaning. Ask whether a name **plays** a role. Beside the set, the name
  keeps one further fact, the keyword its first declaration was written with:
  what a diagnostic and reflect's `kind` report, and nothing else; it decides no
  reading (WI-974). Two symbols report a fixed kind instead: a type face — a
  constructor's type, or a sort-named operation's (§4.4) — reports `Sort`, and the
  name of a sort that shares it with an operation reports `Operation`, being only
  ever the operation (WI-20261022-7EXEY).
- A **bare** `Project` still denotes the *type* (it is passable where a `Type` is
  expected); an **applied** `Project(name: …, language: …)` constructs. Position
  decides, as it already did for a free-standing entity.
- The **written surface** decides which reading an *applied* eponymous name gets
  (WI-927): `Box[T = Int64]` is a type application whose arguments bind the sort's
  declared **type parameters**, `Box(value: 1)` is a construction whose arguments
  fill the entity's **fields**. Both lower to the same `Term::Fn`, so only the
  brackets-vs-parens distinction separates them — the functor's *kind* cannot,
  since an eponymous sort is one symbol that is both. Each surface keeps its own
  error: a stray `Box[W = …]` reports `no type parameter named 'W'`, a misspelled
  `Box(valu: 1)` reports `'Box' has no field 'valu'`, and neither is reported
  twice. This holds in every position — a rule body, a fact, an operation body, and
  a type annotation.
- **The declaration record is one record** (WI-928), and this is what makes the
  equivalence hold at LOAD time rather than only at run time. Both spellings emit
  the same `SortInfo` — one constructor, itself — so both are reached by the
  load-time passes that walk declared sorts. The consequence that matters:
  **a fact of a free-standing entity is type-checked against its declared field
  types**, exactly as one of a `sort`-written entity is. `entity Thing(count:
  Int64)` followed by `fact Thing(count: "hello")` is a located type error, and was
  silently accepted while the two spellings emitted different records. The
  single-constructor **induction principle** is emitted for both, likewise.

  The one field that differs is `SortInfo.kind`, which reports the keyword actually
  written — `entity` here, `sort`/`enum` for the long form — the same rule the
  category set's head follows above. It is a record of the surface, not of a
  difference in meaning: `name`, `definition` and `constructors` agree, and no
  reader may branch on it to decide what a declaration *is*.

- **Every reader of the belongs-to relation answers for both spellings**
  (WI-946). WI-928 made the *record* reachable; this is the same equivalence for
  the checks that then read it, and each was a place where the two spellings had
  disagreed on whether a program is accepted. A value of a free-standing or
  eponymous carrier in a field declared some *other* sort is a type error, as the
  nested spelling's is (it was silently accepted); an eponymous *parametric*
  sort's destructure binds `T` from the scrutinee, and its construction builds
  `Box[T = …]` rather than a bare `Box`, so a wrong declared binding is caught
  (`case Box(v)` was falsely rejected, and `-> Box[T = String] = Box(x)` on an
  `Int64` field was accepted); an eponymous variant is a *sibling* of the other
  variants of its sort, so a `match` arm naming it is a definite non-match.
  Reading the relation as a chain to CLIMB stays the strict step — that is what
  §4's subtype walk and provider search want, and it is genuinely absent here.

- **A field declared `anthill.reflect.Term` accepts any value, so any value conforms.** It reads
  as any other field: nothing in it is quoted unless it is written in `quoted(term: …)`, and a
  quote of a name is the name (proposal 068 §1.3, WI-20261128-XFD17). Reflection (value → Term) is total, so `entity Holder(pat: Term)`
  accepts `Holder(pat: Thing(id: "z"))` whatever sort `Thing` belongs to.
  Reification (Term → value) stays partial and explicit (`term_as_entity`), so the
  reverse is *not* accepted, and `Term` is therefore **not** a top type.

- **A `Symbol` slot of a clause holds a NAME, so a bare name conforms whatever
  declaration it names** (WI-930). A `Symbol` is stored as the `Ref` of what it names,
  and a constructor's name is that very term — the one its nullary instance is (§4.4,
  *A name has a reading in each context*) — so over `entity Holder(s: Symbol)` the
  clause `Holder(s: red)` holds the name of a constructor `red`, as it holds a sort's or
  an operation's. This is so wherever a clause writes the slot: a fact's field, a field
  of a construction inside one (`L(xs: [red])` at `xs: List[T = Symbol]`), a rule head
  and a goal of a rule's own term (`MemberInfo(name: red, kind: ?k, parent: ?)`). A
  literal and a construction are no names, nor is the empty literal: `Holder(s: "red")`,
  `Holder(s: rgb(r: 1))` and `Holder(s: ())` are refused, so `Symbol` is not a top type.
  A const or a parameter reads as its value there (§4.4), and is judged as that value.
  An OPERATION BODY does not store what it writes but evaluates it, and `red` there is
  the instance of its sort, which is no `Symbol`: `operation mk() -> Holder =
  Holder(s: red)` is refused, as is the same text under a `let` or a `match` of a rule
  body.

  This is what holds the loader's own **declaration records** to their declared fields
  like any other fact. `SortInfo`, `EntityInfo`, `MemberInfo`, `OperationInfo`,
  `DeclarationMeta` and `DescriptionInfo` name a declaration, and before this rule each
  record naming a constructor in a `Symbol` slot was refused — 756 on the standard
  library — so the check skipped every fact of a reflect or realization functor
  (WI-928). It skips none now, the loader's or a program's: a hand-written `fact
  EntityInfo(name: "Thing", fields: [])` is a type error, and so is an `Implementation`
  whose `language` is not a `String`. A record's slots declare what the loader writes
  in them: `OperationInfo.requires` and `ensures` hold the contract's goals, each a
  quoted `Term` (proposal 048 §F), and were declared `List[NodeOccurrence]`, to which
  the record of `requires Full(t)` did not conform. A record that carries an occurrence — a value
  head, such as `OperationParamDefault`'s `default` — is checked at the fields it holds
  as terms. A record writes a declaration's name as its `Ref` — `SortInfo`'s `name`,
  `constructors`, `operations` and `parameters`, the `name` of `EntityInfo`,
  `MemberInfo`, `OperationInfo` and `DeclarationMeta`, `DescriptionInfo.target` — and so
  names the three reflect collection forms, whose nullary application is the empty
  literal and not their name (§5.3, *A name with two readings*): `MemberInfo` holds
  `TupleLiteral`, not `()`. A goal does not tell the two apart (`MemberInfo(name: (), …)`
  answers the row too); the check does.

- **A free-standing entity is a CONCRETE carrier, so its provisions are checked**
  (WI-931). `entity EulerAngles(roll: Float, pitch: Float, yaw: Float)` is as instantiable as the
  `sort` spelling, so a provision naming `Vec3` carries the same obligation any other
  concrete carrier's does: every operation `Spec` declares must be backed for it by
  something the evaluator can dispatch to (§5.3 / WI-818 — a rule is *not* backing).
  Before the records agreed, such a carrier emitted none and read as abstract, so
  the obligation was skipped by omission.

  A free-standing entity has **no body to write the claim in**, so its provisions are
  written in a `namespace <Entity> … end` SECONDARY ENTRY at its address (059 R2/R3) —
  the one position available to it, and the spelling since WI-20260917-S8JYF retired
  `fact Spec[Carrier]` (§5.1).

  It follows that **a provision belongs in the closure where its backing exists**
  (proposal 038): if a spec's operations are host primitives, the entry carrying
  `provides Spec[…]` is written in that host's binding layer, not beside the carrier in
  the language-agnostic library, where nothing backs them. An entry may stand anywhere
  the address can be spelled, which is what makes that possible. A host implementation
  named for a **spec** op says that operation has an implementation; it never says a
  given **carrier** is realized — that is a separate declaration, and conflating the
  two lets any carrier claim the spec (WI-876, WI-931).

  **The obligation follows the claim, not which declaration came first** (WI-978). It
  reaches a provision written in `X`'s own body and one written in a `namespace X`
  entry identically. The loader files the provision by asking whether the enclosing
  scope **names a type** — a category *membership* question, since a name carries a
  SET of categories (the rule above, WI-925/WI-956) — never by reading whichever
  category was registered first. That made a claim beside a free-standing `entity X(…)`
  record no provision at all, so it loaded clean with nothing backing it, while
  moving the same text one line out refused it.

  *The history here is worth keeping, because the shapes it refused are what the
  retirement made unwritable.* A `fact Spec[Carrier]` at a namespace or a file's root
  scope derived its carrier from a binding, and one that named **no carrier the loader
  could read** — nothing after the spec's name, or brackets whose contents name no type
  — was about nothing and was refused (WI-933/WI-1106). Two bracket-less lines shipped
  in the stdlib and neither produced a provision while their bracketed neighbours did.
  The tempting repair, reading the carrier off the enclosing namespace's entity
  declaration, was rejected on the ground WI-978 states above: a namespace may declare
  more than one, so proximity would put declaration *order* back in charge of what a
  claim is about. A secondary entry answers the same question by ADDRESS, which is why
  the retirement could drop both the derivation and its refusals together.

- **Operations move a free-standing entity to the long form — or arrive in a
  secondary entry** (proposal 059 R5). The sugar has no body in which to write one, so
  `sort Box { entity Box(v: Int64); operation unwrap(…) = … }`
  is how a free-standing entity gains members — still one symbol, per the rule above,
  and the fields and operations therefore belong to one type in every backend
  (a C++ backend emits one `struct`, not a data struct beside a traits struct).

  The **second route** is a `namespace Box … end` at the entity's own address, which
  is a secondary entry to its scope (§5.1): the operation declared there is a member
  of `Box` exactly as one written in the long form is, and it dot-dispatches on a
  `Box` receiver. Use the long form to keep an owned interface together; the
  secondary entry is what remains available when the type's declaration cannot be
  edited, and it is the only route to a member of a type one does not own. Both
  produce one symbol, and neither may redeclare an operation the entity's scope
  already owns (§8.7 *One name, one operation*) — nor, in the secondary entry, may
  it declare one without a runnable body (§5.1).

  What every backend owes is that the **type is one declaration**; where the members
  go is the host language's to answer (WI-940). C++ can put them in the same
  `struct` because a member declaration needs no definition there. Scala cannot: a
  `case class` admits no abstract member, so a signature-only backend emits the one
  `case class` and leaves the members on the separate `<Sort>Ops` contract it
  already uses for every sort with constructors — which is not the forbidden
  shape, since that contract does not bear the type's name. The defect the rule
  names is a **second declaration of the sort's own name** — `Vec3.Vec3`, or two
  `struct Vec3` — not the existence of a companion.

  Mind the **short name** when doing this in a namespace that already has a
  rule or operation of that name: the new member is a second binding for it, and an
  `import ns.{f}` elsewhere may bind to the member rather than to the namespace-level
  `f` — silently, since both are legal (measured; WI-935).

**Distinct field names** (WI-808): an entity's field names must be distinct —
`entity mk(a: Int64, a: Int64)` is a located error naming the repeated field. A field
name is how the field is *addressed* — `x.f`, a named argument, a rule pattern — and
all of those resolve a name to its **first** match, so a second field under an
already-used name can never be read by name.

This is the same principle as §4.5's distinct tuple component names, and deliberately
*not* the same harm. A tuple component under a repeated name is unreachable entirely,
so its declared type is never checked against anything. An entity's second field is
still constructed and read **positionally** (`mk(1, 2)` type-checks both fields,
`case mk(p, q)` reads the second), so what it loses is its access path, not its type
check. It is refused anyway, because a field name is the field's public interface and
a name identifying two fields addresses neither.

**Mixing positional and named arguments — one rule, both directions** (WI-20260827-1F0QP).
A constructor's arguments may be written positionally, by name, or both. When both, each
positional argument fills the next declared field **not already given by name**, in
declaration order — the same *rank-among-not-named* rule §5.2 states for sort bindings
and §5.4 for operation calls. So for `entity two(a: Int64, b: Int64)`:

```
two(1, 2)        -- a = 1, b = 2      (all positional)
two(a: 1, b: 2)  -- a = 1, b = 2      (all named)
two(b: 2, a: 1)  -- a = 1, b = 2      (all named, in another order)
two(2, a: 1)     -- a = 1, b = 2      (mixed: `a` is named, so 2 takes `b`)
```

The order in which named arguments are written is not part of the value. `two(b: 2, a: 1)`
and `two(a: 1, b: 2)` are one value and one term, in an operation body as in a rule: they
are equal, and a pattern, the left-hand side of an equation or a precondition that matches
one matches the other. A named tuple is not this: the order of its components is part of
its type's identity (§4.5).

**A constructor PATTERN reads the spelling its application writes.** The rule above is
one rule, not two: `case two(y, a: 1)` binds `y` to field `b`, because that is the field
`two(2, a: 1)` would have put a value in. A pattern is how a value is taken apart and an
application is how it is put together, so one spelling means one thing in both positions.
This holds wherever a constructor pattern is matched — a `match` arm, a `let`
destructuring, a lambda binder list — and on every path that matches one: the runtime
matcher, the SLD case-split over an unground scrutinee, and the compile-time
specializer alike.

Prior to WI-20260827-1F0QP the pattern side ranked positional sub-patterns among **all**
fields rather than the unfilled ones, so a mixed pattern collided with its own named
argument, the arm silently did not match, and a later arm answered in its place.

**Over-arity is a load error on the TERM side only, and that gap is known.** More
arguments than there are unfilled fields is a located load error naming the constructor
and its declared fields — for a constructor *term*. The **pattern** spelling of the same
over-arity is not yet refused anywhere: `case two(p, q, r)` on `entity two(a, b)` loads
clean and is then declined by whichever consumer notices first, no two of them the same
way (the matcher silently does not match; the SLD unfold declines the case-split, so the
goal residualizes; the specializer prunes the arm as a definite non-match). It *should*
be the same load error, in the same words — WI-20260829-QBNKY.

**An OPERATION CALL reads it the same way** (WI-20260827-1F0QP). `add2(2, a: 1)` on
`add2(a: Int64, b: Int64)` binds `a = 1` and `b = 2`, exactly as the constructor
spelling of the same shape does — one rule for arguments, whatever the head is. Until
that ticket the call half marked the first `pos_count` *parameters* filled and then read
the labels, so the call was a **load error** (`named argument 'a' binds a parameter
already given`) where the constructor was legal: one shape with two answers, and two
models for an author to learn. (§5.4's own `pair(b: 2, a: 1)` example is **all-named**
and never spoke to mixing.) Over-application is still the ordinary arity error of §5.4,
counted against the parameters a named argument has **not** already taken.

> **Omitted optional fields (surface semantics, WI-716).** Omitting an
> `Option[…]`-typed field is position-dependent: in a **value position** (a
> `fact`, or the head of an entity-deriving rule) the absent field denotes
> `none()`; in a **pattern position** (a query, or a rule-body atom) it denotes
> "matches anything". A reflect `Term`-typed field holds a *quoted pattern*, so
> its content is pattern position even inside a fact — an entity omitted-field
> there stays a wildcard (e.g. `fact FactHolds(pattern: E(id: ?x))`). So a rule
> that matches an optional field structurally (`some(?x)`, `nil()`, `cons(…)`)
> does NOT match a fact that omits the field — add a `none()` case when the
> domain intends omitted to mean empty/absent (see WI-717).
>
> **See also — runtime representation.** How an entity value crosses between the
> interpreter's `Value::Entity` and the hash-consed `Term::Fn` at runtime (fact
> load, materialization, optional-field defaulting, 0-ary constructor storage) is
> an internal-representation concern, documented in
> [`docs/design/entity-term-mapping.md`](design/entity-term-mapping.md).

### 6.4 Operation and Rule Blocks

Multiple operations or rules can be grouped under a single keyword using block syntax. Each entry inside the block has the same grammar as the standalone form minus the leading keyword, and desugars to an individual `operation` or `rule`.

```
OperationBlock ::= 'operation' Body[OperationEntry*]
OperationEntry ::= DescriptionBlock*
                     [Visibility] Name [TypeParamList]
                     '(' [ParamList] ')' '->' Type
                     OperationClause* ['=' BodyExpr] [MetaBlock]

RuleBlock      ::= 'rule' Body[RuleEntry*]
RuleEntry      ::= [Name ':'] RuleShape [MetaBlock]
```

**Desugars to** individual declarations:

```
operation {
  add(a: T, b: T) -> T
  sub(a: T, b: T) -> T
  div(a: T, b: T) -> T
    requires neq(b, zero)
}
→  operation add(a: T, b: T) -> T
   operation sub(a: T, b: T) -> T
   operation div(a: T, b: T) -> T
     requires neq(b, zero)

rule {
  add_comm:  add(?a, ?b) <=> add(?b, ?a)
  add_assoc: add(add(?a, ?b), ?c) <=> add(?a, add(?b, ?c))
}
→  rule add_comm:  add(?a, ?b) <=> add(?b, ?a)
   rule add_assoc: add(add(?a, ?b), ?c) <=> add(?a, add(?b, ?c))
```

Block and individual forms can be mixed freely — use blocks for groups of simple declarations, individual form when you want visual separation:

```
operation {
  add(a: T, b: T) -> T
  sub(a: T, b: T) -> T
  mul(a: T, b: T) -> T
}

operation div(a: T, b: T) -> T
  requires neq(b, zero)
  ensures eq(mul(result, b), a)
```

Since `meta: { ... }` has clear delimiters and `requires`/`ensures`/`effects` are keyword-prefixed, the parser always knows where each entry ends — there is no ambiguity.

### 6.5 Requires / Ensures (scoped constraints)

The `requires` and `ensures` clauses in operations are scoped constraints — they generate denials tied to the operation's input/output bindings. When an `Implementation` fact (from the `anthill.realization` standard namespace) pairs with an operation, the kernel generates corresponding obligation rules.

This is the obligation-generation half only. **§5.4 is canonical for what a `requires` clause means and which machinery checks it** — the per-conjunct split into a call-site-proved value precondition and a dispatch-filled type precondition — and §8.5 for what an implementation must then discharge.

### 6.6 Infix and Prefix Operators

Operators are sugar for `Fn` terms. The tree-sitter grammar parses them as flat chains; a Pratt resolver in the converter applies precedence and associativity to produce nested `Fn` calls. Adding a new symbolic operator requires only a dictionary entry — no grammar change.

**Operator tokens.** Any sequence of the characters `+`, `-`, `*`, `/`, `%`, `^`, `|`, `&`, `=`, `<`, `>`, `~` is a valid operator symbol. The character `!` is excluded from operator symbols and reserved as a prefix-only token; `!=` is an explicit two-character infix token. The unification operator `<=>` is a single token lexed **greedy-longest before `<=`** (proposal 049): `a <= b` is `lte`, `a <=> b` is `unify`. Likewise `===` (structural identity, proposal 051) is a single token lexed greedy-longest before `=`: `a = b` is the semantic `eq`, `a === b` is `struct_eq`. `!==` (structural inequality) is a single token lexed greedy-longest before `!=`: `a != b` is the semantic `neq`, `a !== b` is `struct_neq`.

**Infix operators** appear between terms. Since WI-20260825-KD9SW the **Functor** column
names the operation, not the token the desugar mints: an operator carries its target's
ADDRESS (`..anthill.prelude.Additive.add` for `+`), so `Functor` × `Origin` read together
are that address. §5.5 has the rule and its consequences; `parse::pratt::SPEC_OP_FUNCTORS`
is the list. Since WI-20260825-P9Y67 the boolean connectives carry addresses too, at
`anthill.kernel` rather than a prelude spec (`parse::pratt::CONNECTIVE_FUNCTORS`), and
since **WI-909** so do `<=>`, `===` and `!==` (`parse::pratt::EQUALITY_FAMILY_FUNCTORS`, at
`anthill.kernel` beside them); only `pow` still mints a short name, because no spec owns
it. That last clause was written before this was true — `unify` and `struct_eq` were
minting short names when it was first set down, and resolved through the implicit
prelude's lowest rung instead.

| Operator | Priority | Assoc | Functor | Origin |
|----------|----------|-------|---------|--------|
| `\|` | 1 | Left | `..anthill.kernel.or` | `anthill.kernel` (goal) / `Bool` (value) |
| `or` | 1 | Left | `..anthill.kernel.or` | as `\|` (word form) |
| `&` | 2 | Left | `..anthill.kernel.and` | `anthill.kernel` (goal) / `Bool` (value) |
| `and` | 2 | Left | `..anthill.kernel.and` | as `&` (word form) |
| `=` | 3 | None | `eq` | `PartialEq` (semantic equality **test**, dispatched) |
| `!=` | 3 | None | `neq` | `PartialEq` |
| `===` | 3 | None | `struct_eq` | `anthill.kernel` (structural identity **test**) |
| `!==` | 3 | None | `struct_neq` | `anthill.kernel` (structural inequality **test**) |
| `<=>` | 3 | None | `unify` | `anthill.kernel` (structural **unification**) |
| `<` | 4 | None | `lt` | `PartialOrd` |
| `<=` | 4 | None | `lte` | `PartialOrd` |
| `>` | 4 | None | `gt` | `PartialOrd` |
| `>=` | 4 | None | `gte` | `PartialOrd` |
| `+` | 5 | Left | `add` | `Additive` |
| `-` | 5 | Left | `sub` | `Additive` |
| `*` | 6 | Left | `mul` | `Multiplicative` |
| `/` | 6 | Left | `div` | `Divisible` |
| `%` | 6 | Left | `mod` | `EuclideanDomain` |
| `mod` | 6 | Left | `mod` | `EuclideanDomain` (word form) |
| `div` | 6 | Left | `div` | `Divisible` (word form) |
| `^` | 7 | Right | `pow` | `Float` (**not** a spec — see below) |
| `->` | 8 | Right | `arrow` | type arrows |
| `.` | 10 | Left | `field_access` | `anthill.reflect` |

**Every operator names a SYNTAX CATEGORY — a spec owning exactly the operation that
operator mints** (WI-20260825-1WBZT). Reading down the Origin column: `PartialEq` owns
`eq`/`neq`, `PartialOrd` the four comparisons, `Additive` `add`/`sub`/`neg`/`zero`,
`Multiplicative` `mul`/`one`, `Divisible` `div`, `EuclideanDomain` `mod`/`rem`. A carrier
claims the categories whose operations it can honestly back, and nothing more; a bundle
that wants several — `Numeric`, `algebra.Ring` — reaches them by `provides`, never by a
second declaration of the same short name.

A category holds its operator's operation **and the companions that operation cannot be
stated without** — the identity it needs (`Additive.zero`, `Multiplicative.one`), the
sibling its laws pair it with (`EuclideanDomain.rem`, and `Additive`'s `neg`, which no
operator mints since prefix `-` would collide with negative-literal lexing). What it does
*not* hold is an operation belonging to a different operator: that is the bundling this
rule exists to undo.

The rule is what makes `+` claimable alone. Before it, `+` minted a bare `add` whose tier
target was `Numeric.add`, and `Numeric` declared five operations and required four more —
so a `Money(cents: Int64)` carrier had to claim a `mul` that is meaningless for it (cents
times cents is cents-squared). Driven at the time, both available answers were bad:
implement the lie, or omit it, which loads clean and dies at run time with "expected
matching Int, BigInt, or Float, got Entity". `fact Additive[T = Money]` is the third
answer, and a `Money` declaring `add`/`sub`/`neg`/`zero` alone now answers
`Money(700) + Money(25)` through a minted `+`.

**One declaration per short name is the load-bearing half**, and it is a *resolution*
constraint rather than a taste. It USED to be the implicit tier's doing — that tier mapped
one short name to exactly one qualified name — and WI-20260825-KD9SW removed the tier for
these twelve, so the surviving reason is the carrier's own table: a carrier providing two
specs that both declare `add` gets two
`sort_ops` entries whose winner is HashMap-iteration order. `Numeric.add` and
`algebra.Ring.add` *were* two such operations under one spelling until this rule; the
additive identity was worse, carried under two NAMES (`Numeric.zero-val`, `Ring.zero`),
which do not collide and so were never diagnosed. Nothing enforces the discipline yet —
a spec redeclaring a provided base's operation still loads clean, and with two such specs
over one carrier the answer follows source order (WI-20260825-EBMG8).

**`^` has no category, and the rule is the reason to restate that rather than change it**:
"a category per operator that HAS one", not "invent a spec so the table is uniform".

**The division rows are a tower, and `^` is not in it** (WI-20260824-VT8CF). `/` resolves
to `Divisible.div` — a spec whose *only* content is that operation, with no law and no
`requires`. It exists so that a minted `/` has ONE target: a `div` that were a member of
two specs would leave the operator with no single operation to name unless resolution
consulted the operand's carrier. (The reason was first written as the implicit tier's
one-short-name-one-address rule; WI-20260825-KD9SW retired that tier for the twelve and
the operator now carries `..anthill.prelude.Divisible.div` outright — which needs the
single base spec just as much, and for the same reason.) **The single base spec is
the alternative to carrier-dependent name resolution.** The laws live on the two branches,
each of which reaches `div` by `provides Divisible[T = T]` rather than by declaring a
second one: `EuclideanDomain` adds `mod`/`rem` and the division identity (`Int64`,
`BigInt`), `Field` adds `recip` and the inverse law (no carrier of the library: `Float`
provides `Divisible` itself, its division not being the inverse of multiplication,
WI-20261117-V0RPW). A carrier providing either branch thereby provides the base, so
`10.0 / 4.0` and `7 / 2` both resolve with no import and dispatch to their own carrier's
operation.

`^` has no such spec: `pow` is declared on `Float` alone, nothing owns it parametrically,
and a bare `^` is a diagnostic naming the carrier and the repair. That is deliberate —
inventing a spec for one operation with no second carrier would assert a structure nothing
satisfies.

Higher priority binds tighter: `a + b * c` desugars to `Additive.add(a, Multiplicative.mul(b, c))`. Left-associative: `a + b + c` desugars to `Additive.add(Additive.add(a, b), c)`. Right-associative: `a ^ b ^ c` desugars to `pow(a, pow(b, c))` — `pow` short, since no spec owns it. None-associative: `a = b = c` is an error. (The eleven reachable spec-op targets are minted as absolute addresses; the shape is what these examples are about.)

**Ternary operator.** The `->` operator has an optional continuation with `@` for effect annotation:

```
?a -> ?b               →  arrow(?a, ?b)
?a -> ?b @ ?c          →  arrow_effect(?a, ?b, ?c)
```

**Prefix operators** appear before a term:

| Operator | Priority | Functor | Origin |
|----------|----------|---------|--------|
| `!` | 9 | `..anthill.kernel.not` | `anthill.kernel` (NAF) / `Bool` (value) |
| `not` | 9 | `..anthill.kernel.not` | as `!` (word form) |

Prefix binds tighter than all infix operators: `!?a + ?b` desugars to `add(not(?a), ?b)`.

**Boolean operators are position-directed** (WI-529). `not`, `or`, and `and` each name a dispatched **value** operation on `Bool` (`Bool.not` / `Bool.or` / `Bool.and`) inside an **operation body** (evaluated), but a **goal** form in a **rule body** (resolved): `not(goal)` is negation-as-failure (`anthill.kernel.not`), `or(g1, g2)` is disjunction (`anthill.kernel.or`), and `and(g1, g2)` is conjunction (`anthill.kernel.and`, over the `push_and` primitive). Resolution is by syntactic position, not by a distinct glyph or operand type — in BOTH directions (WI-1046). For `not` the pair are two SYMBOLS and not two readings of one, because they are two different functions: `Bool.not` takes a Bool **value** and returns one, while `kernel.not` takes a reified **goal** and is three-valued (succeed / fail / DELAY on an unbound variable — a quantifier's binder, which the quantifier binds, is not one: §5.3, *A negated quantifier is decided*), and a failed goal is not the value `false`. `sort Bool`'s own laws measure the gap — `not(true) <=> false`, `not(not(?a)) <=> ?a` and de Morgan are each false of negation-as-failure — which is also why proposal 052's uniform `eq(op(args), true)` routing for a bare Bool goal is not available for it (052 §Open questions 7). An operation body redirects the primitives to the `Bool` ops; a rule body redirects the `Bool` ops to the primitives, at every GOAL position (the body's atoms, and the goal slots of the connectives above them). A goal's ARGUMENT is **not** redirected in either direction: it is a data slot, it keeps whatever spelling the name ladder gave it, and that is a rule about TERM IDENTITY rather than an omission (WI-20260825-P9Y67). A fact head, a rule head and a query pattern are not redirected either, so redirecting the body alone would make `rule r() :- holds(not(true))` stop matching `fact holds(not(true))` — measured, with no diagnostic. A consumer that knows it is reading a **condition** resolves the position itself and accepts both spellings; `anthill-smt-gen`'s condition lowering is the worked example. The loader cannot, because it cannot tell a condition from a reified goal being stored. Position-directedness cannot rest on the implicit-prelude fallback alone, which sits below scope resolution: before WI-1046 an ordinary `import anthill.prelude.Bool` captured `not` and `|` in that namespace's rule bodies, and every negated or disjunctive rule silently stopped answering — a wrong answer for `not`, whose whole job is to succeed where its goal fails.

**A COMPUTED slot is a value expression, and there the primitives are the `Bool` ops** (WI-20261127-ZMT3F, decided with the user 2026-11-28). A rule body, a constraint and a query evaluate the operands of a COMPARISON — `=`, `!=`, `<=>`, `===`, `!==`, `<`, `<=`, `>`, `>=` (proposal 068 §1.1) — and an equation's replacement; inside either, an argument of an operation's call — a method call's receiver and arguments among them — is computed too, and a construction's field takes the reading of the slot the construction stands in. In such a slot a goal connective has no value to give — a reified goal is not a `Bool` — so `not` / `!`, `or` / `|` and `and` / `&` are redirected to `Bool.not` / `Bool.or` / `Bool.and`, as in an operation body: `rule a :- not(true) = false` answers, `?r <=> not(true)` binds `false`, `?x <=> some(not(true))` binds `some(false)`, and `or(not(?p), not(?r)) = true` decides each assignment. Before, the connective was carried as an UNREDUCED call — a conditional answer with residual `eq(not(true), false)`, silent — while `(true | false) = true` was refused naming `Bool.or`. A PREDICATE's argument is still data, whatever encloses it, and so is a quote's content: `holds(not(true))`, and `?x <=> Witness(goal: quoted(term: not(true)))`, keep the reified goal. A field declared `Term` is no quote of its own, so `?x <=> Witness(goal: not(true))` over `entity Witness(goal: Term)` binds `Witness(goal: false)` (proposal 068 §1.3, WI-20261128-XFD17). A goal slot of a connective (a negand, a branch, a quantifier's body) is a goal, and keeps the primitive. **An operation's GOAL keeps its arguments as data**: at load it may be a relation its clauses define — a body-less operation written by its facts — and which it is is known only once every clause is loaded, so `known(not(true))` keeps matching `fact known(not(true))`. The cost is that `:- id(not(false))` over a bodied `id` is still the residual `eq(id(not(false)), true)`; `id(not(false)) = true` answers. An argument of a call whose parameter is typed `Term` is computed like any other call's argument, so `term_to_string(not(true))` is `"false"`; written in a quote it is held as written, and `term_to_string(quoted(term: not(true)))` is `"not(true)"` (068 §1.3).

`a & b` in a goal position **is** goal conjunction, and the comma stays its other spelling: `a, b` and `a & b` are the same conjunction, refuse the same dead conjunct, and answer the same. Watch the precedence, since `&` binds looser than `=` and `?r = ?a & ?b` is `and(eq(?r, ?a), ?b)`. Until WI-20260822-J38JE this was **refused at load** on the ground that "there is no `kernel.and`" — which was a missing primitive, not a rule about the language: `not` and `or` each had one to be redirected to and `and` did not. Adding `push_and` (§ the kernel primitives) made the three symmetric and retired the refusal; a statement elsewhere that `kernel.and` does not exist predates it. The conjunction reading also **subsumes** the boolean-value one wherever both apply: a `Bool` expression in goal position is a condition (§5.3), so "`?a` succeeds" is "`?a` is true", and `true & false` fails as a conjunction exactly as it is false as a value — with the unground case resolved as a goal rather than required to evaluate. Unlike `not`, `and` needs no separate account of the two functions: goal conjunction and value conjunction agree wherever both are defined, so one symbol chosen by position is enough. Negation of a numeric value is written `neg(x)` → `Additive.neg` (`neg(?a) <=> sub(zero, ?a)` is its law, inert); negative literals (`-1`, `-0.45`) are lexed directly. A prefix `-` *operator* on non-literal expressions is not provided (it would collide with negative-literal lexing — WI-529).

**Desugaring examples:**

```
?a + ?b * ?c        →  add(?a, mul(?b, ?c))
!?a + ?b            →  add(not(?a), ?b)
?a | ?b & ?c        →  or(?a, and(?b, ?c))
?a != ?b            →  neq(?a, ?b)
?a !== ?b           →  struct_neq(?a, ?b)
?a -> ?b @ ?c       →  arrow_effect(?a, ?b, ?c)
?a ^ ?b ^ ?c        →  pow(?a, pow(?b, ?c))
```

**Extensibility.** The operator dictionary is currently hardcoded. A future phase will allow sorts to declare operators via meta annotations (e.g. `@[infix: "+"]` on `Additive.add`), extending the dictionary at load time.

### 6.7 Field Access (Dot Projection)

**Syntax:** `term.identifier` — dot projection for field/component access. Desugars to `field_access(term, identifier)`, a 2-arg `Fn` term, following the same pattern as `a + b` → `add(a, b)`.

```
?x.y             →  field_access(?x, y)
?x.y.z           →  field_access(field_access(?x, y), z)
f(?a.b, ?c)      →  f(field_access(?a, b), ?c)
```

**Precedence.** `.` has the highest precedence (10), above all other operators including prefix `!` (9). Left-associative: `a.b.c` desugars to `field_access(field_access(a, b), c)`.

**Three dispatch modes** (runtime):

1. **Entity field access:** if the object is a `Fn` term whose functor is a registered entity constructor, extract the named field from the entity's arguments. E.g., `env(fs: ?fs).fs` extracts `?fs`.

2. **Sort component access:** if the object is a `Fn` term whose functor is a sort symbol, look up the field identifier in the sort's scope. E.g., `Monoid().Carrier` resolves to the `Carrier` sub-sort.

3. **Named-tuple component access** (WI-638): if the object types as a **named tuple** (its functor is `named_tuple`, so the receiver sort is `None` and modes 1–2 never reach it), resolve the identifier against the tuple's `(name, type)` components — by short name (`t.x`) or by positional `_N` (`t._1`, 1-based, since positional tuples desugar to `_N` names). Access is name-keyed on both the type and the runtime `Value::Tuple`, hence independent of the order **the value** wrote its components in — a value conforms to its type BY NAME and may present them in any order (permutation is a `<:` rule, §4.5), and nothing reads that order. This does **not** say the TYPE has no order: a positional reading takes its order from the type's label list, which is also what `_1.._n` numbers — see "Destructuring binds by LABEL" below, where position selects *which label*, never which value. (Measured: two operations declared `-> (a: Int64, b: String)`, one written `(a: …, b: …)` and one `(b: …, a: …)`, return `Value::Tuple`s in their two written orders — the value is not normalized — while `.a`, a positional `let (p, q) = …`, and `eq` read both identically.) E.g., `(x: 10, y: 20).x` evaluates to `10`; `t.x` on a param typed `(x: Int64, y: Int64)` type-checks and evaluates.

**Destructuring binds by LABEL, like access** (WI-803). `lambda (p, q) -> …` and
`case (p, q) ->` bind `p` to the component named **first in the binder list's
expected tuple type** and `q` to the second — by *name*, so whatever slot the
value put that component in is where it is fetched from. `lambda (p, q) -> p - q`
applied to a value typed `(x: Int64, acc: Int64)` computes `x - acc` whether the
value was written `(x: 3, acc: 10)` or `(acc: 10, x: 3)`.

The label comes from the **type**, never from the binder's name: a tuple pattern
has no way to *spell* a label (its elements are patterns or `name: Type` typed
binders), so a binder name is a fresh binder rather than a selector — matching
binder names against labels would leave `lambda (a, b)` no meaning at all over a
named tuple. Position still selects *which label*; it no longer selects which
value. (A lambda's binder names do name its ARGUMENTS where its own value is applied, §4.4: a
named argument is placed at its binder's position before the pattern reads the tuple.)

Two consequences:

- A **wider** value destructures fine. Width subtyping (§4.5) lets an
  `(a: A, b: B, c: C)` value meet a binder list typed `(a: A, b: B)`; a by-label
  fetch ignores the component it was not asked for, exactly as an `.a`/`.b` reader
  would.
- Where no tuple type is known for the pattern, the binder list falls back to the
  value's own component order, which is then the only reading available. The same
  applies to a **positional** tuple, whose labels are the synthetic `_1.._n` — for
  it the two readings coincide by construction.
- A pattern whose value's type is **not yet known where it is bound** — a tuple nested
  in a lambda's binder list with no type around it (`lambda ((a, b), c) -> …`), or one
  a `let` or a `match` takes apart from an un-annotated binder (`lambda p -> let (a, b)
  = p …`) — takes its type from the value's **uses** (WI-20260904-34J8Z). Each
  application that decides the value's type is held to the pattern there: a value that
  is no tuple, or a tuple of another width where the pattern is irrefutable, is refused
  at that application (a `match` arm of another width does not match it), and each
  component meets its binder as an argument meets a parameter — a binder's annotation
  refuses a component it does not admit, and an un-annotated binder takes the
  component's type for that application, as a binder of the list itself does (§4.7). The
  pattern then reads by the labels the uses' tuples carry: over `f() -> (x: Int64, y:
  String)` returning `(y: "s", x: 1)`, `g(f(), 3)` with `g = lambda ((a, b), c) -> a`
  binds `a` to `x`'s `1`. A positional use says no labels and is read by slot. One
  pattern reads **one** set of labels: the first use that labels its tuple says them,
  a later one carrying the same labels in another order is met by name (`g((y: 20, x:
  10), 3)` hands `a` the `10`), and two uses handing it tuples labelled differently —
  `g((x: 1, y: 2), 3)` beside `g((p: 10, q: 20), 3)` — are refused at the second,
  naming both. A component is not coerced: a `some(…)` wraps an argument, and a
  component of a value taken apart has none of its own, so a nested binder annotated
  `Option[T = Int64]` refuses an `Int64` component where a binder of the list itself
  is wrapped. A pattern written after a call that decided its value's type reads that
  call's type, as if the type had been known. Nothing here makes the pattern a
  positional tuple type: a named value is admitted, read by its own labels.
  A lambda written in a rule body is not in that fallback either: as a call's argument it
  is typed with the call, as in an operation body (§5.3), and in a data slot that is no
  call's the declared type of the slot is carried to it as its expected type, so the
  binder list is labelled from the declaration. The fallback is for a pattern nothing
  declares a type for — not for one whose type was merely never passed along.

A binder list whose length differs from its expected tuple's component count is a
**mismatch**, reported where it occurs; it is not silently narrowed to the
components that do line up. An irrefutable pattern — a `let`'s, or one nested in a
lambda's binder list — over a known tuple of another width is refused at the pattern
(`let (a, b) = (1, 2, 3)` loaded and raised `match_failed` until WI-20260904-34J8Z),
and one over a type the uses decide at the use. A `match` arm of another width does not
match, and the next arm is tried (WI-20261012-80259), whether the width is known where
the arm is written or given by a use.

This reader is what lets `<:` be name-keyed at all (§4.5). While it read by
**slot**, a permuted value conforming by name bound a binder to one component
while the checker had typed it from another, and an operation declared `-> Int64`
could return a `String` on a clean load (WI-788).

An arrow's parameter list is not read by this reader: it is the target of an
application, met by the application match (§4.4, "Every arrow is a `Function`").
Its binder names are not free where a function value meets another function type:
the two tuples must carry the same labels in the same order, or one of them be
positional (§4.4, "A function value at another function type"), so a value typed
`(p: A, q: B) -> R` does not stand where `(x: A, y: B) -> R` is expected.

**Disambiguation from qualified names.** At parse time, `a.b` in term position is parsed as `field_access(a, b)` — a variable or identifier followed by `.identifier`. Qualified names (`Namespace.Sort`) continue to be parsed as `name` nodes within `fn_term` and `instantiation_term`, which require `(...)` or `{...}` to follow the name. There is no ambiguity: `A.B(x)` parses as `fn_term(name: A.B, args: [x])`, while `A.B` alone in term position parses as `field_access(A, B)`.

**A dotted paren-less name in a LOGICAL position is the name it spells** (WI-20260901-719FJ). `A.B` alone lowers to the `field_access` chain above in *every* position, so what it lowers to does not say what it means — the POSITION does, and the qualification never does. Where a term states a **proposition** — a rule head, a `fact` head, a rule-body goal, a query pattern, a structured proof step's head or body goal — there is no projection to read, so the chain is the qualified name `A.B` and resolves exactly as the applied spelling `A.B(…)` resolves its functor: `rule nsx.tgt :- b(1)` joins the predicate `nsx.tgt`, `:- nsx.tgt` runs it, `fact nsx.tgt` asserts it, and `anthill query 'nsx.tgt'` answers it. Where a term denotes a **value** — an operation body, and any DATA slot inside a proposition — the chain stands: it is the dot projection of §6.7's three modes, or, when it names a rule in a statically-known scope, the `Relation[T]` value (proposal 052 §6.7), or — in a **rule body** — when it names a **nullary operation**, that operation's CALL wherever the chain is reduced as an operand: `?v <=> Box.zero` binds 0 and `0 = Box.zero` holds, as they do for `seven` (§5.4, *The two readings of a bare operation name*), and a type alias in the chain is read as the sort it stands for, so over `sort CA = Box[V = Int64]` `?v <=> CA.zero` binds 0 too, and at a type parameter it is the call as well, `?v <=> idv(Box.zero)` binding 0. A chain that names an operation and stands at a parameter its callee declares a FUNCTION type is, in a rule body and in a query, that operation's function value, as its one-segment name is there (§5.4) — the reading is type-directed, decided where a function is expected (WI-20261030-4BXDW): over `apply1(f: (n: Int64) -> Int64, n: Int64) -> Int64 = f(n)` the goal `apply1(S.twice, 3, ?r)` and the value `?r <=> apply1(S.twice, 3)` answer what the operation body's `apply1(S.twice, 3)` does, `applyThunk(Box.zero, ?r)` hands over the thunk where the call's result is no function, a generic function parameter (`applyG[A, B](f: (a: A) -> B, x: A)`) is one, and in a rule body, whose typer checks them, a member through a type alias is read at the bindings the alias fixes and an operation with no body (`Int64.max`) is refused at the argument as `max` is; a query has no typer, reads only the parameter's declared type, and applies `Int64.max` as it applies `max`. At a parameter that declares no function type, a chain naming an operation that takes arguments denotes nothing, as its one-segment name does, and is refused naming it; alone in a value slot it is the name, as `succ` is (`?y <=> S.succ` binds `succ`). The member of the chain is read as a name, in a clause's body and in a fact alike, never as what that name denotes where the chain is written — not the call `seven()` beside `import S.{seven}`, nor the value of a const `seven` imported. The term itself still stands, which is what keeps a fact storing it matchable: a relation goal's argument and a fact's column are data, and keep the chain; a fact pattern's field keeps it as its term, and is typed as the one-segment name is. In an operation body a chain that names an operation is that operation's call, the one `Box.zero()` makes, the sort's parameters inferred at the call as the applied spelling infers them; a chain that continues past it reads the call's value, `Box.origin.x` as `Box.origin().x`. In an operation body a chain that names a sort is that sort's type value, as its one-segment name is: `which(Outer.Inner)`, `let t = lib.t.Far`, `(lib.t.Far).k()`. A chain that names an entity constructor is that constructor, as its one-segment name is, in every position: a name and its qualified spelling are one reference to the constructor's symbol, so `pc(Colour.red)` and `pm(Colour.method.proof)` pass the entities `red` and `proof`, and `fact holds(Colour.red)` holds `red`, which the goal `holds(red)` finds. In a rule body it is so as the receiver of a dot, `?x <=> (Outer.Inner).deep()`, as the argument of a call in a value slot, `?x <=> which(Outer.Inner)` (§5.3), and in every data slot, by the exception below. This is the same split the ONE-SEGMENT spelling already has — `person_row` is a relation value in an operation body and a nullary goal in a rule body (§8.6, *A PAREN-LESS nullary head is an application of arity 0*) — and until 719FJ the dotted spelling had only the value half: the other three lowered to a `field_access` application that heads no clause, so a head's rule was dropped in silence, a goal answered nothing (and `not(…)` of it *succeeded*), and a query pattern came back as the undischarged residual `eq(field_access(nsx, tgt), true)`. A data slot is deliberately NOT collapsed: `fact holds(nsx.tgt)` and the query `holds(nsx.tgt)` must build one term, and normalizing one side of a match is never a repair. The exceptions are a chain that names a const (`Float.infinity`), which is the const, in a data slot its value (§5.9), a chain that names an entity constructor, which is the constructor's symbol, as its one-segment name is, and a chain that names a sort, which is the type value its one-segment name is: `fact holds(Outer.Inner)` is found by `holds(Inner)`. A chain through a type alias that fixes parameters reads its member at them, in every position: `CA.T` over `sort CA = P[T = String]` is `String` (§8.1). That keeps the one-term rule, because the fact, the body goal and the query pattern all fold. A chain that stands prints as the dotted name it spells (`Option.none`, not `field_access(Option, none)`), on the KB side and the parse side alike, so a stored chain and the text that wrote it key the same. Three gates keep the reading off everything else — the chain must be the converter's own (a HAND-WRITTEN `field_access(a, b)` is a call to whatever that name denotes at that scope — §8.6, *the short spellings remain ordinary identifiers*), it must carry no named arguments, and it must be rooted in a NAME rather than a value (`?x.f` is a projection and has no name to be).

**And once it is the name, it is the name's READING** (WI-20260902-VNWAW). Deciding *which symbol* is only half of a goal: what a symbol MEANS in a rule body is §8.3's and §5.4's question, and both of their answers apply unchanged under a dot. A dotted bare **fielded entity** goal is the all-fields-fresh pattern (`:- ns.account` searches what `:- ns.account()` searches, §8.3 *the POSITION decides whether the bare spelling is that pattern or a reference*), and a dotted bare **nullary operation** goal is that operation's call, because a predicate goal is answered by matching and an operation goal by reducing (§8.6, *A PAREN-LESS nullary head is an application of arity 0*). Neither was true when 719FJ shipped: the dotted branch returned the bare leaf, so `:- ns.flag` over `operation flag() -> Bool = true` answered nothing and `:- not(ns.flag)` **succeeded** — the same free proof, one qualification over, that 719FJ removed for a dotted predicate and WI-20260902-CZJ2N for a one-segment operation. The four other logical positions already read it this way, sharing one expansion; only the rule-body goal had forked.

**Well-formedness rules:**
- `t.f` requires `t` to have a known sort `S` with an entity that has field `f`
- Single-constructor sorts: field lookup is unambiguous
- Multi-constructor sorts: field `f` must appear in all constructors with the same sort
- Abstract sorts (`sort T = ?`): field access is ill-formed (no fields)
- Named tuples (mode 3): `t.f` requires `f` to be a component name of `t`'s named-tuple type, or a positional `_N` within its arity

### 6.8 Distributive Dot Projection (member list)

**Syntax:** `x.(m1, …, mn)` — a member LIST after the dot, generalizing the
single-field `x.f` of §6.7. It **distributes** the receiver `x` over the members
and desugars (at parse/convert time) to the **ordered/named tuple**
`(m1: x.m1, …, mn: x.mn)`. Each `x.mi` is an ordinary §6.7 dot access (any member,
not only a field), so no new typer/eval machinery is involved.

```
x.(f1, f2)        →  (f1: x.f1, f2: x.f2)       -- bare: member is BOTH key and dot-member
x.(a: f1, b: f2)  →  (a: x.f1, b: x.f2)         -- rename: `a:`/`b:` are the result keys
x.(f)             →  (f: x.f)                    -- one member is still the named tuple
x.(a: f)          →  (a: x.f)                    -- and a single rename still keys by `a`
```

Two properties are load-bearing:

1. **The result is the ordered/named tuple, never positional.** Labels are
   preserved from the member names (or the rename), never auto-named `_1/_2` —
   this is what lets a projected relation keep its column schema and re-join by
   name. The member ORDER is the source order.
2. **Members resolve at TYPING, not at name-resolution.** Each `mi` lands in the
   §6.7 `field_access(x, mi)` dot position, resolved against `x`'s type at the
   typer — so a member is never a value-position scope symbol. Both keep
   (`x.(f1, f2)`) and rename (`x.(a: f1)`) are therefore free of any
   free-identifier hazard.

**No arity-one special case (revised: 052 OQ5, option A).** `.( )` builds the named tuple at
every arity, one member included, so a projection's result type is always the tuple of its
keys and a computed one-column result is `(a: A)` rather than the bare `A`. `Concat` and
`Without` are therefore inverses at every arity, and a relation SCHEMA is the named tuple of
its columns at every arity too (§4.5): `Relation[(board: Board)]`, whose rows are
`(board: …)` and whose column reads as `row.board`.

This **replaces** the earlier 1-collapse, under which a single member yielded the scalar
`x.m` — arity-based, so a single *rename* `x.(a: f)` collapsed as well and dropped its label.
That was a paired **type-and-value** convention: the term half here, the schema half in the
typer, and the row half in materialization. This section recorded the cost of revising it as
"moving both halves together", and that is what was done — the term desugaring above, the
schema (`relation_schema_type`) and the materialized row all changed in one step, so no two
of them can disagree at arity one.

**What the collapse cost, and why it was dropped.** It erased the schema's *arity*, not
merely a name. A collapsed schema no longer said how many columns it came from, so three
readings became indistinguishable at the type level:

- **one column** — its name was gone, so a derived schema could not name it: `Concat`,
  `Without` and `Project` each *refused* a one-column operand, and `Concat`/`Without` were
  not inverses at arity one ("nothing downstream can supply the lost `a`");
- **zero columns vs one `Unit`-typed column** — both spelled `Unit`, so `Membership` accepted
  a relation that still had a column and only the drain refused it;
- **n columns vs one column whose type is an n-field tuple** — both spelled that tuple.

The third was the one that decided it, because it was a **silent wrong answer** rather than a
refusal. The collapsed reading is spelled identically to an ordinary working one, so the two
schemas were the *same type* and no checker could tell them apart; refusing one would refuse
the other. A construct needing the arity had only two options — recognise and refuse the
shapes it *could* name, or carry its own check against a relation value's column list, the
one place the arity survived. `Concat` had neither: merging is name-free, so there was no
runtime question to ask, and a `join` over a tuple-typed column type-checked against a merged
schema with more columns than the row it materialized. The other three members survived the
same ambiguity only because each asks the value "is there a column of this name?".

What the collapse bought was one line — `queens.head : Board` instead of `(board: Board)` —
and no shipped source used it. That is a measurement, not a survey: dropping the collapse
changed the type, the row and the term all at once, so any source draining a one-column
relation as a *value* would have failed to load. None did — every `.anthill` file under
`stdlib/`, `examples/` and the project's own program still loads and runs unchanged, and the
only edits the change forced were in per-feature test fixtures. (A static count agrees:
of the ~49 rule names with exactly one head variable, the citations are all rule-body goals,
where the schema type never arises.)

**What did not change.** A one-component named tuple type was never a broken spelling of its
component: per §4.5 its inhabitants arrive both from the one-component literal `(a: v)` and by
width subtyping from a wider tuple, in any position — `operation narrow() -> (a: Int64) =
(a: 1)` and `operation narrow() -> (a: Int64) = wide()` over `wide() -> (a: Int64, b: String)`
are each well-typed. Under the collapse that type was simply never what a *computed*
one-column result had.

**Consequences elsewhere in the surface**, each stated where it lives:

- a bare row binder in a `where` / `join` condition is a **loud error**. The row is a named
  tuple at every arity, so `c` names no column variable and `eq(c, 30)` becomes
  `eq(c.age, 30)`; joining a one-column relation reads `q.who`, not `q`.
- a **membership** (`Unit`) operand merges as zero columns, because `Unit` now means zero
  columns and nothing else. Joining one is a filter, and types as one.
- `stdlib/anthill/prelude/relation.anthill` records the per-operation surface.

**Grammar note.** The opener is a single fused `.(` token (a `.` immediately
followed by `(`, no interior space). `.(` is otherwise-free syntax, so the
receiver may be any atom **including a bare/dotted `name`** (`t.(x, y)`,
`a.b.(x, y)`) — unlike single-field `x.f`, whose bare-name receiver rides the
`name` rule — with no grammar conflict against qualified names (`Ring.one` uses
a plain `.`).

**Well-formedness (loud errors, checked at convert):**
- **Named-only.** A projection key may not be `_`-prefixed (the positional-tuple
  convention): `x.(_1, _2)` is rejected — positional selection is written out as
  `(x.f1, x.f2)`. Renaming a positional member is fine: `x.(a: _1)`. This applies at
  **every arity**, one member included: `x.(_1)` builds `(_1: x._1)` and is rejected with
  the rest (before the arity-one case was unified it desugared to the plain access `x._1`
  and was exempt).
- **Distinct keys.** Duplicate result keys are rejected: `x.(a, a)` and the
  rename collision `x.(k: f1, k: f2)` are errors (a duplicate-key tuple would
  silently drop the later column). This is one instance of the general rule that a
  named tuple's component names are distinct (§4.5, "Distinct component names"),
  kept here as its own check because a projection builds its result tuple from keys
  the surface never writes as a tuple literal.

Expression/call members (`x.(count(), y)`) and a positional projection variant
are deferred (see proposal 052).

**The desugaring is MARKED, and the mark is what "is a projection" means.** The
tuple built above is structurally identical to the same tuple written by hand —
`x.(f1, f2)` and `(f1: x.f1, f2: x.f2)` are the same term — so the desugaring
records its own provenance and downstream passes read that mark rather than
re-deriving projection-hood from the shape (WI-762). This is observable, and
deliberately so: **only a written `.( )` projects.** Over a relation, `r.(f1, f2)`
is the projection `Relation[T = (f1: …, f2: …)]`, while a hand-written
`(f1: r.f1, f2: r.f2)` is what it says — an ordinary named tuple whose two
components are two independent single-column relations, evaluated separately.

**A projection that names no column is reported as a projection.** Over a relation, a member
that resolves to *nothing* — neither a column nor any member reachable on the receiver, as in
`r.(nosuch)` — fails, and the failure names the projection and lists the schema's columns.
Both readings are live at that surface at once (select a column; access any member, above),
and reporting only the missing *member* answers the one the author is least likely to have
meant. The rule is narrow on purpose: it applies to a **member lookup that found nothing**,
never to a member that exists and whose *use* is wrong — `r.(takeN)` is missing an argument,
not missing a column, and keeps its own error. A hand-written tuple and a non-relation
receiver likewise keep the ordinary member message, which is the accurate one for each.

That is the same distinction §4.5 draws elsewhere: a projection is an *operation
on* a relation that happens to yield a tuple-shaped schema; a tuple literal *is* a
tuple. Per-row computation is not projection at all (a computed column is out of
the distribute-dot, above) — it is written functionally with `.map`, which yields a
`Stream` rather than a `Relation`. Proposal 052 originally had the typer recognize
a name-keyed row tuple as `projected` directly, stated there as the stopgap "until
`.( )` lands"; `.( )` is §6.8, so that reading is retired.

## 7. Metadata

Every fact in the KB carries metadata. `Meta` is an **entity** in the `anthill.prelude` namespace — not a special grammar production. It is a regular Fn term with named arguments.

> **Canonical source:** `stdlib/anthill/prelude/meta.anthill`

```
namespace anthill.prelude.Meta
  import anthill.prelude.Option

  -- Meta is an open-keyed entity: it has well-known fields,
  -- but any Name : Term pair is allowed as an entry.
  -- Unknown keys are stored as-is and available for queries.
  --
  -- Well-known keys have semantic meaning to the kernel:
  --   trust      — verification status (see Trust sort below)
  --   agent      — who asserted this fact
  --   timestamp  — when it was asserted
  --   iteration  — which iteration of the project
  --   source     — file, line, language
  --   supersedes — which previous fact this replaces
  --
  -- Additional keys are project-defined:
  --   Meta(trust: axiom, agent: "author", reviewer: "rssh", priority: 3)

  entity Meta(entries: Term)
    -- entries is an open structure: any named arguments are accepted.
    -- In practice, Meta is constructed with named-arg syntax:
    --   Meta(trust: axiom, agent: "author")
    -- The kernel recognizes well-known keys; all others pass through.

  -- Trust: verification status of a fact
  sort Trust {
    entity proved                        -- formally proved (Lean/Isabelle kernel)
    entity verified                      -- mechanically verified (Z3, ctproof)
    entity tested(n: Int64)                -- passed n test runs (Hypothesis, sbt-test)
    entity empirical                     -- observed but not formally checked
    entity proposed                      -- asserted by agent, not yet verified
    entity stale                         -- was valid, environment changed
    entity axiom                         -- ground truth (domain knowledge)
    entity decision                      -- architectural choice
  }

  -- ProofResult: outcome of discharging an obligation
  sort ProofResult {
    entity Proved(witness: Term, solver: String, duration: Duration)
    entity Disproved(counterexample: Term, solver: String)
    entity Timeout(strategies: Term)
    entity Unknown(reason: String)
  }
end
```

**Usage in terms.** `Meta` is a regular `Fn` term, used anywhere a term is expected:

```
-- As an argument in generates:
generates: [Fact("cps2.matchSupported", Meta(trust: tested-47))]

-- As part of an Implementation fact:
fact Implementation("banking", artifact: "src/bank.scala",
                    Meta(trust: proposed, agent: "llm-coder"))
```

**Surface.** A block is written `@[...]` — the single token `@[`, entries, `]` — and
trails what it annotates: a fact or rule (its clause metadata), or a declaration (§5.8,
and "Declaration metadata" below). On a clause it stands for the `Meta(...)` term the
clause carries:

```
fact parent("alice", "bob") @[trust: axiom, agent: "author"]
-- the fact parent("alice", "bob"), carrying Meta(trust: axiom, agent: "author")
```

There is no `meta:` surface form; the second line is a conceptual reading, not syntax.
The retired spellings — a bare trailing `[...]`, the operation `meta [...]` clause, and
`@ [...]` with a space — are refused with a message naming `@[...]` (WI-20260915-G9EA9).
In a term, `@` is the arrow-effect infix, and no effect is a list, so `?a -> ?b @ [simp]` is
refused on every parse rather than read as an arrow whose effect is `[simp]`.
A bare `[...]` competed with type arguments (`sort Ids = List [M]` read as `List[M]`)
and with a following rule entry's collection literal (WI-893), and lost the block
silently in both.

**Declaration metadata** (WI-20260914-DV7DP). A sort, enum, `sort X = ?` declaration,
entity constructor, `const`, labeled `constraint`, or operation publishes an ordinary
`anthill.reflect.DeclarationMeta(name: Term, kind: MemberKind, meta: Term)` fact. Its
`meta` field holds the lowered `meta(key: value, …)` block, or empty `meta()` when no
block was written. These facts use the standard KB store and resolver; there is no
parallel symbol-to-metadata table. `name` is the declaration's symbol reference, the
shape `SortInfo.name` has, so the two join:

```anthill
rule sort_attributes(?s, ?m) :- SortInfo(name: ?s), DeclarationMeta(name: ?s, kind: Sort, meta: ?m)
rule member_attributes(?s, ?m) :- MemberInfo(name: ?s, kind: ?k), DeclarationMeta(name: ?s, kind: ?k, meta: ?m)
```

`kind` says which declaration the row is for, in `MemberInfo`'s vocabulary: `Sort` for
a `sort … end` or a `sort T = …`, `Enum`, `Constructor` for an entity (free-standing
or in a body), `Const`, `Operation`, and `Constraint` for a labeled constraint. A rule
names it directly (`kind: Sort`, with `MemberKind`'s variants imported from
`anthill.reflect.MemberKind`). So `sort_attributes` answers a `sort … end`'s block
only — not an enum's (`Enum`), nor a free-standing `entity Free @[M]`'s, which is its
sort but declared as a `Constructor`; `member_attributes` joins each member to its own
row, whatever its kind.

A rule body cannot write a sort, operation or constraint label in the `name` slot — the
name has no value reading there, as in `SortInfo(name: …)` — so a reader binds it by a
join, or passes a particular name in through a fact: `entity Subject(name: Term)`,
`fact Subject(name: MySort)`, `Subject(name: ?s), DeclarationMeta(name: ?s, kind: ?, meta: ?m)`.

Import `DeclarationMeta` from `anthill.reflect` to use it in a rule. A sort's or enum's
block is lowered in its own scope, so `sort Box … end @[Elem: T]` names `Box.T`.
An operation's row contains the same term as `OperationInfo.meta` (§5.8).

Each declaration contributes its own row, keyed by name AND kind. An eponymous
constructor and its sort share one symbol (§6.3) and keep two rows, `Sort` and
`Constructor`, even when their blocks are equal; a constraint label that shares an
entity's name likewise. Neither overwrites nor conflicts with the other. The empty
`meta()` row stands for "no declaration of this name and kind wrote a block": a type
parameter declared in `sort Box[T]` and again as `sort T = ? @[M]` (or an HK
`sort Spec[F[E]]` with a written `sort F … end @[M]`) is one parameter with the one row
`meta(M)`, not `meta()` beside it. A rule's or fact's tags remain clause metadata. A
constraint's block is recorded under its label, written or generated (§4.1).

A bracket right after a type is that type's arguments, never a block:
`sort Ids = List [Int64]` is `List[Int64]`, and `sort Id = Int64 [M]` is refused as
over-application. The block is `@[...]` in every position, the four that end in a type
included — `sort Id = Int64 @[M]`, `effects E = ? @[M]`, `operation f() -> Int64 @[M]`,
`const K: Int64 @[M]` (WI-20260915-G9EA9).

The `tested-N` surface syntax (e.g., `tested-47`) is sugar for the `tested(N)` constructor:

```
-- Sugar:        tested-47
-- Desugars to:  tested(47)
```

### 7.1 Trust Levels

Trust is attached to **facts**, not to agents. The system does not ask "who produced this?" — it asks "is this verified?"

Ordering: `proved` > `verified` > `tested(N)` > `empirical` > `proposed` > `stale`.

`axiom` and `decision` are outside the ordering — they represent ground truth and choices, not verification results.

### 7.2 Open Keys

`Meta` accepts any `Name : Term` pair as a named argument. The kernel recognizes well-known keys and gives them semantic meaning:

| Key | Type | Kernel behavior |
|---|---|---|
| `trust` | `Trust` | Determines verification status; affects what can participate in proofs |
| `agent` | `String` | Recorded as provenance |
| `timestamp` | `String` | Recorded as provenance (when fact was asserted/loaded) |
| `last-modified` | `String` | When the fact's content last changed (distinct from `timestamp` — does not update on re-load if content is unchanged). Used by codegen to detect stale implementations (see [rust-forward-mapping.md §3.5](rust-forward-mapping.md#35-staleness-detection-via-timestamps)). |
| `iteration` | `Int64` | Tracks project evolution |
| `source` | `String` | File/line reference |
| `supersedes` | `Name` | Links to previous version of this fact |

Additional keys are stored and queryable but have no built-in kernel behavior:

```
Meta(trust: axiom, agent: "rssh", reviewer: "team-lead", jira: "PROJ-123")
```

This makes metadata extensible without changing the kernel — projects define their own conventions.

### 7.3 Proof Results

When an obligation is discharged, the result is recorded as a `ProofResult` term (see sort definition above). The solver field identifies which agent or tool produced the result.

## 8. Semantics

### 8.1 Type System

The kernel enforces a **structural type system**:

- **Unspecified sorts** (`sort T = ?` inside a sort body) introduce type parameters without representation. Can appear in operation signatures and fields within the enclosing sort, but have no constructors until a carrier binding is provided.
- **Type aliases** (`sort Money = Int64`) introduce a name equivalent to an existing type. The alias is interchangeable with the aliased type — a clause naming a spec through one names the spec (§5.1).

  An alias carries a declaration default as the direct application does: `sort F = Function[A, B]`
  is the pure function type `Function[A, B]` is, and an alias that writes the slot (`Function[A, B,
  ?]`, `Function[A, B, {Error}]`) keeps what it wrote. A slot the definition left out is left out
  for the carrier rule (§5.2) too: under `sort MyBox = Box`, `b: MyBox` is no carrier of `Box`'s
  parameter, as `b: Box` is not.

  A variable an alias's definition writes by a name is a parameter. In a member of a sort it is
  the sort's parameter of that name, as `sort A = ?` declares one: under `sort Holder  sort P =
  Pair[?A, ?B]  entity holder(p: P)  end`, `Holder[A = Int64, B = String]` holds `pair(a: 1, b:
  "s")`. A variable a parameter is declared with (`sort T = ?X`) is that parameter, and a name the
  sort declares as anything else is refused. Outside a sort the variable is a parameter of the
  alias, which an application gives by its name, or by position in the order the variables
  stand in the type the alias stands for, a sort's slots in the order the sort declares them:
  over `sort PureFunction = Function[?A, ?B, {}]`, `PureFunction[A = Int64, B = Int64]` and
  `PureFunction[Int64, Int64]` are `Function[Int64, Int64, {}]`, and over `sort Sw = Pair[?B,
  ?A]`, `Sw[A = Int64]` is `Pair[B = Int64]` and `Sw[Int64, String]` is `Pair[A = Int64, B =
  String]`. A parameter the application leaves out is open at each use, as `?` is. An argument
  whose name is a parameter of the alias and a slot its definition leaves out is refused. An
  alias of a tuple or an arrow, written where a type is, takes its own parameters only
  (`Cb[A = Int64]` over `sort Cb = (?A) -> ?A`). `?` and `?_` declare no parameter.
- **Sorts with constructors** (`sort S { entity C₁(...), entity C₂(...) }`) introduce closed algebraic data types. All constructors are enumerated; pattern matching in rules is exhaustive.
- **Operations** have typed signatures: `operation op(x: A, y: B) -> C`. Parameters are named bindings; the kernel type-checks that actual arguments match declared types.
- **Terms** are typed: `Const` carries its type, `Var` declares its type, `Fn` has the type of its sort's constructor, `Ref` refers to a named type.

**Expansion during unification.** A parametric sort referenced as a type with some or all of its declared parameters unbound unifies as that sort applied to a **fresh variable for each unbound parameter**. The four ways of leaving a parameter unwritten — a bare reference, a partial application, an explicit `?`, and an operation type parameter — all mean the same thing and are checked alike (WI-1056), on a slot whose parameter declares no default; a defaulted slot is below. A bare reference is the all-unbound case — `Stream` ≡ `Stream[T = ?, E = ?]` — and a partial one fills the rest — `Stream[T = Int64]` ≡ `Stream[T = Int64, E = ?]`. A `requires` clause reads the spec it applies the same way: `requires Pair[P = T]` is `Pair` at `P = T` and any `Q` — and so does a provision's condition, `provides … :- Pair[P = T]` (WI-20261020-DNX0E) — and how such a requirement is met — by the provisions that answer the bindings it writes, or a caller's `requires` — is §5.2's requirement supply. The typer performs this expansion at **every sort application** — wherever a parametric sort appears as a type, including a bare reference unified against another bare reference — so the parameters participate even when the source writes no binding for them. The expansion covers **every** declared parameter: ordinary type parameters and effect-row parameters (`effects E`; proposal 045 §2) alike. It is the type-level counterpart of the partial-entity-pattern expansion (§8.3), and follows directly from "types are terms" (§4.4) — the same generalize-missing-arguments-to-fresh-variables mechanism, applied to the type sublanguage. Its effect is that a signature written against a bare sort still threads bindings: a parameter declared `s: Stream`, unified against an argument of type `Stream[T = Int64, E = {}]`, binds the expanded `T` and `E`, so both the element type and the access effect ground at the call instead of silently dropping. Without it, a bare `Ref(Stream)` carries no slots and unification binds nothing. In **type position** a bare parametric sort name is always an instantiation, so — unlike entity *data* terms, where bare `account` stays a reference and only `account()` expands — no parentheses are needed to trigger it. A *cross-sort* case, where the argument's sort merely *provides* the expected spec (a `List` used as a `Stream`), is the complementary mechanism: provider admissibility (§8.2) supplies the parameter bindings from the provider fact. See proposal 045 §5.1.1 for the effect-row instance and `docs/proposals/library/002` for the `Stream`/`iterator` walk.

**A slot left out of a written type takes its declared default.** Where a sort's parameter declares a default (§5.2, *A parameter may declare a default*), a written type that leaves the slot out — a bare reference, a partial application — holds the default there instead of a fresh variable, and the default is the same in every position: a parameter, a result, an entity field, a const, an annotation, a rule's written bound, a binding of a `requires` or `provides` clause, an alias's definition, and a bracket written as a value (`idt(Box[])` in a body, `fact holds(Box[])`). So under `sort Box[T = Int64]` the parameter `b: Box` is `Box[T = Int64]`, and the rule head `r(?b: Box)` matches the `Int64` box only. An explicit `?` is the opt-out and keeps this paragraph's open reading (`Box[?]`, `Function[A, B, ?]`): the four spellings agree on a slot that declares no default, and on a defaulted one omission takes the default. A default naming an earlier parameter is that slot as the use has it — what the use writes there, the default filled there, or, where the use leaves out a slot that declares no default, one fresh variable written into both: under `sort AsymmetricPair[T1, T2 = T1]`, `p: AsymmetricPair` is a pair whose two slots are one variable and `AsymmetricPair[Int64]` an `Int64` pair. Polarity (below) still decides the quantifier of a non-defaulted omitted slot and of an explicit `?`, never whether a default applies. Inside a sort's own definition a reference to the sort is read as anywhere else (proposal 070 §1.3), so a left-out slot takes its default there too, and this instance is written `Self`. Three things take no default: a bare sort name written as a value in a term (`idt(Box)`, a data slot's `Box`), which is the sort's name; a constructor in a rule's pattern, whose sort's parameter stays the clause's variable for a query or a citation to bind (`rule same(?p) :- ?p <=> box(a: ?x, b: ?x)` answers a `String` box); and a bare sort written into a higher-kinded slot (`F = List`), which is the unapplied constructor. A construction leaves its sort's parameter free, for whatever consumes the value to fix — a call's parameter, another constructor's field, an annotation, an `Option`-coerced slot, a generic slot a sibling argument fixes — and a `let` that binds it with no annotation is the boundary, the binding's type taking the default in each slot nothing fixed: under `sort Tag[T = Int64]  entity tag(n: Int64)`, `let t = tag(n: 1)` is a `Tag[T = Int64]`, and a later use of `t` at another `T` is refused, while `wantS(tag(n: 1))` over `wantS(x: Tag[T = String])` is at `String`, and so is `some(tag(n: 1))` under `Option[T = Tag[T = String]]`. A call's own type parameter takes its default where the call's inference is done (§5.4, *A declared type parameter may carry a default*).

**A type parameter bound by several arguments takes their join (WI-20260926-NEKR0).** When an operation's own type parameter `A` occurs in more than one parameter and no occurrence is invariant (below), each argument at a **covariant** occurrence of `A` contributes the type it gives `A`, and the call instantiates `A` at the **join** of those contributions — the same join as `if`/`match` arms and collection literals (§8.2; WI-20260829-WBXGX), so one relation answers "several expressions, one type" wherever it is asked. An occurrence is covariant when the parameter type *is* `A`, when `A` sits under a sort parameter declared `Covariant` (`xs: List[T = A]`), or when it is an arrow's **result**. So `cmp2[A](x: A, y: A)` called as `cmp2(c, s)`, with `c: Circle`, `s: Shape` and `Circle provides Shape`, instantiates `A = Shape` in either order, and so does `addAll[A](xs: List[T = A], y: A)` given a `List[T = Circle]` and a `Shape`. An **invariant** occurrence — `A` under a sort parameter with no declared variance — does not join: its argument **fixes** `A` outright, and the covariant arguments are checked against it, so `put[A](b: Box[T = A], y: A)` given a `Box[T = Shape]` and a `Circle` is `A = Shape` in either order, while a `Box[T = Circle]` beside a `Shape` is refused (`Box[T = Circle]` is no `Box[T = Shape]`); invariant occurrences that disagree are refused as before. A **contravariant** occurrence — a callback's parameter (`f: (v: A) -> Int64`) — contributes nothing and is checked against the result: a `Circle`-only callback cannot take `A = Shape`; nor does a bivariant (phantom) sort parameter, which relates nothing. A single covariant contribution instantiates `A` too, so a callback written *first* no longer decides it. A parameter the call already fixes — an explicit `op[A = …]` bracket, a receiver, the caller's `requires` — is not joined; what was written wins. Nor is one an argument reaches through a relation other than a shared head: `push[A](s: Stream[T = A], x: A)` given a `List[T = Shape]` meets `Stream` through `List provides Stream`, so `A` is pinned through that provision (`A = Shape`) as before, not joined from the `Circle` beside it alone. The join reads subtyping only, not the conversions an argument check accepts, so `same(some(1), 5)` — `Option[T = Int64]` beside `Int64` — has no join and is refused in both orders (it used to load in that order, the `5` some-coerced, and be refused in the other). Contributions with **no** join (`Int64` and `String`) are refused naming the parameter and each contribution: ``no common type for type parameter `A` of `same`: Int64 (x), String (y)``. A rule **citation** whose columns share one variable (`rule via(?a, ?b, ?c) :- cmp2(?a, ?b, ?c)`) joins its arguments the same way, and so does the dictionary route of a rule-body call (§5.4), so the three cannot disagree about `A`. It used to be the **first** argument's type, with every later argument required to be its subtype, which showed as an order-dependence: `cmp2(s, c)` loaded and `cmp2(c, s)` did not.

**A parameter of the callee's SORT joins the same way (WI-20261001-80ZV8; user decision 2026-10-04).** A data sort's parameters are type parameters of its operations and of its constructors (§5.4), and a call instantiates them as it instantiates `[A]`: at an invariant occurrence where there is one, else at the join of the covariant ones. It used to let the FIRST argument naming the parameter decide — the receiver, or a constructor's first field — and hold every later one to that, so `List.append([1], acc)` loaded over a list of nothing `acc` (`let acc = nil`, §5.4) and `List.append(acc, [1])` was refused, `expected List[T = nothing], got List[T = Int64]`. Both are a `List[T = Int64]` now. With `Circle provides Shape`, a `List[T = Circle]` appended to a `List[T = Shape]` is a `List[T = Shape]` in either order, and a constructor is a call like any other: `cons(head: c, tail: ss)` over a `Circle` and a `List[T = Shape]` is a `List[T = Shape]`, as the literal `[c, s]` is — it was refused, `cons.tail (entity-field): expected List[T = Circle], got List[T = Shape]`, the first field deciding. Over a sort that declares no variance the invariant occurrence says the parameter wherever it stands: with `sort Stack … entity push(top: T, rest: Self)`, `push(top: c, rest: shapes)` over a `Circle` and a `Stack[T = Shape]` is a `Stack[T = Shape]` — it was refused, `push.rest (entity-field): expected Stack[T = Circle], got Stack[T = Shape]` — and so is `put(x: T, s: Self)` called as `Stack.put(c, shapes)`; a `Shape` on a `Stack[T = Circle]` is refused naming the shape, `push.top (entity-field): expected Circle, got Shape`, in either order. Invariant occurrences that disagree fix nothing, and are refused as they were: two `Bag`s of different elements do not merge.

Three things differ from `[A]`. Where the arguments have **no** join nothing is bound here, the first argument decides as before, and the one that disagrees is refused by name with the message it always had (`append.ys (op-arg): expected List[T = Int64], got List[T = String]`) — not the `no common type` refusal — so this rule only ever admits: a call that loaded before has every later argument a subtype of the first, whose type is then the join. (What a refusal *names* can move: where a covariant argument stands before an invariant one, the invariant one now says the parameter, so `mcons(head: 1, tail: strings)` over an invariant list is refused at the head, `expected String, got Int64`, where the tail used to be.) Each parameter is instantiated by itself, so one with no join does not keep another from its own. And the rule is a **data** sort's — one that declares a constructor, which nothing can provide (§5.1, *A sort with constructors is a DATA sort*): a *spec's* parameters are a provision's, read off the receiver's carrier or off the enclosing `requires` clause, whether or not anything provides the spec yet, and the provider that runs is the receiver's. `Cmp.cmp(c, s)` over a `Circle` and a `Shape` is refused at `b` under `Cmp[T = Circle]`; joined at `T = Shape` it would hand a `Shape` to the `cmp` that `Circle` provides. The rule is applied at an operation-body call, at a constructor, and in the hint a lambda argument is typed from — the binder of `Stack.each(c, shapes, lambda (v) -> area(v))` is a `Shape` whichever argument stands first, since the call checks the lambda against the instantiation it made. A rule citation's columns already joined every variable they share (the paragraph above).

A collection literal in an argument is typed by its slot before the call is instantiated (§4.6). Where the slot's element type holds no parameter the call instantiates, as the call has it, that type is the literal's element type and each element is checked against it: two providers of one spec fill a slot of the spec, `total([car(n: 1), van(n: 2)])` over `xs: List[T = Sp]`. Where it holds one, the literal's element type is the join of its elements, and that is what the literal contributes to the parameter: `List.append(spList, [car(n: 1), van(n: 2)])` is refused, the two elements having no join, and so is `spList.append([car(n: 1), van(n: 2)])`, a receiver that is a value fixing no parameter of a data sort; `List.append[T = Sp](spList, [car(n: 1), van(n: 2)])` declares `Sp`. A call of a function value reads its slots off the value's arrow, as a call of an operation reads them off its signature, so its arguments take the same expected types: with `f: (c: Colour.red) -> Int64`, `f(red(v: 1))` classifies its argument at `red` (§8.2) and `f([car(n: 1), van(n: 2)])` over `f: (xs: List[T = Sp]) -> Int64` declares `Sp`.

A row parameter written in the rows of several callback parameters is bound to the union of what their arguments raise beyond their slots' own labels — the least row every argument's row fits under. `two[Rho](a: () -> Int64 @ {Rho}, b: () -> Int64 @ {Rho})` given a pure `a` and a `b` writing `c` binds `Rho = {Modify[c]}`, whichever argument is written first, and a caller declaring less than that union is refused at its own effects. A slot whose row holds two row parameters (`@ {E, EffP}`) is solved once the other slots fix all but one of them; where none does, the call states them in a bracket.

**A variable frees its own SLOT, not the head above it (WI-RKMD4).** A parameter type carrying a type variable is checked at a call like any other; the variable makes free only the *slot it occupies*. `sum(m: Text[Trust = ?t]) -> Text[Trust = ?t]` applied to a `Message[Trust = Untrusted]` is refused at `Message`/`Text`, because no instantiation of `?t` could repair a disagreement at the **head constructor**. The refusal descends through the parameters two instances of one sort share, so `List[T = Message[…]]` against `List[T = Text[Trust = ?t]]` is refused one level beneath a `List` both sides agree on, and it reaches a **callback's parameter** — `f: (m: Text[Trust = ?t]) -> Int64` given a `Message`-taking arrow — by the same rule. Heads are compared by the ordinary nominal relation, so entity subtyping, `refines`, an alias's shape and provider admissibility all still accept — a carrier is usable where a bare spec it *provides* is declared, exactly as it is anywhere else (§8.2), and the head rule adds no second opinion about when two sort identities are one. What is *not* decided is a pair that is not a nominal head on both sides — an arrow, a tuple, an effect row, a neutral projection, a variable, or a head that is itself a parameter (`sort Spec[F[T]]`'s `F`, which unification FILLS) — and, at the ARGUMENT position only, a declared `Option[T]` or a reflect `Term`, since a bare `T` at the first is the some-coercion and the second takes a value of any sort. Those two are conversions the argument position performs, so they excuse a head disagreement *there* and nowhere deeper: a wrong sort against a nested `Option` slot is refused like any other.

This is stated as a rule rather than left to the checker because accepting such a mismatch is not a neutral outcome. The variable it fails to reject stays **unbound**, and an unbound variable is the *maximally permissive* value, since the consumer instantiates it to whatever it wants. Where the variable carries an information-flow label the effect is laundering: measured on `examples/guardians`, a `Text[Trust = ?t]` summarizer handed a `Message` left `?t` free, the sink bound it to `Public`, and the exfiltration was accepted. A wrong program being admitted is the smaller half; the constraint the variable existed to carry being discarded is the larger one.

**An unwritten parameter is fresh at each call, so the BODY must hold for every instantiation of it.** The expansion above says what an unwritten parameter means at a call — a fresh variable, bound there from the argument. That is also what it means for the declaration: `s: Stream[T = Int64]` is `s: Stream[T = Int64, E = ?]`, and `?` is a *new* variable per instantiation, so the operation is universally quantified over it. A body may therefore only do what holds for **every** `E`:

```anthill
operation takes_pure(s: Stream[T = Int64, E = {}]) -> Int64   -- demands NO effects

operation feed(s: Stream[T = Int64]) -> Int64 = takes_pure(s) -- REFUSED: E is any row, not {}
```

`feed` is refused at its own declaration, not at its callers: it claims to accept a stream at any row and then hands it to something that accepts only the empty one. The two spellings that say the same thing are refused the same way — `feed[E](s: Stream[T = Int64, E = E])` names the quantification explicitly, and a bare `feed(s: Stream)` leaves both parameters unwritten. An author who means the empty row writes it:

```anthill
operation feed(s: Stream[T = Int64, E = {}]) -> Int64 = takes_pure(s)   -- accepted
```

Inside a body, then, an unwritten parameter is **rigid** — a skolem that unifies with nothing but itself — exactly as an operation's own `[T]` and its enclosing sort's parameters already are. At a *call* it is flexible again, and binds from the argument. Same variable, two positions, and confusing them is what the rule exists to prevent.

**A type WRITTEN inside a body names those same rigids (WI-20261001-89WZR).** A signature's types reach the body with each type parameter in scope made rigid; a type the body itself writes — a `let` annotation, a lambda parameter's, a call's bracket — names the same parameter, and is read as that rigid: for the value's expected type, for the conformance check, and for what the binder is bound at. So `operation same[T](y: T) -> T = let x: T = y  x` loads, and so do `let xs: List[T = T] = cons(head: y, tail: nil)`, an operation's own parameter inside a sort, the enclosing sort's parameter written by its name (`get(b: Box[T = T]) -> T = let x: T = b.v  x`), and `let same: Self = b`. Each was refused while the annotation was compared as written — the parameter's variable against the rigid standing for it, `expected ?T, got ?T` — and a wrong one still is: `let x: T = u` with `u: U` names both parameters. The same reading is what makes a `-R` in an annotation's row the OPERATION's `R`: `let h: (x: Int64) -> Bool @ {Error[Foo], -R} = g`, where `g` may raise `Error[Foo]`, claims `g` lacks a row nothing shows it lacks, and is refused as the same callback handed to a parameter requiring `-R` is — it loaded while that `R` was a row variable of the annotation's own. And a lambda's annotated parameter holds its body to the parameter: `lambda (x: T) -> x + 1` pins `T` and is refused, as an operation body that pins its parameter is. One binder of a destructuring `let` is held to its annotation the same way — `let (a: U, b) = (y, 1)` with `y: T` is refused naming both parameters, where the per-binder check used to compare concrete types only and let the false annotation load. The rigid is minted per body check, so the stored annotation keeps what the author wrote. A MULTI-parameter lambda's per-binder annotations are its own tuple where no arrow is expected (§4.7), so `let f = lambda (a: Int64, b: String) -> a` followed by `f(1, 2)` is refused at `b` (WI-20261104-6HVXM; it loaded before), and a nested one's are held to each use (§6.7, WI-20260904-34J8Z).

**A call's bracket is such a written type, in both spellings (WI-20261001-89WZR).** The value a bracket binds — the callee's (`id[A = U](y)`) or a companion receiver's (`Box[T = …].empty()`, §5.4) — names the caller's type parameters as the argument types beside it do. So `id[A = U](y)` with `y: T` is refused naming both parameters; bound as written, the bracket's `U` was a variable the argument then pinned to `T`, and the bracket said nothing. A row is held the same way: over `s: Strm[E = {R}]`, with `each[EffP](s, f: (x: Int64) -> Bool @ {EffP, -s.E})`, the call `Strm.each[EffP = {R}](s, pure1)` writes the callback's row as `{R, -R}` and is refused as that uninhabitable row is wherever it is written — it loaded, charging nothing, while the bracket's `R` was a row variable of its own. And a call at ANOTHER instance can be written in terms of this one: inside `sort Box[T]`, `Box.empty[T = Option[T = T]]()` — or `Box[T = Option[T = T]].empty()` — is `empty` at the instance whose element is an `Option` of this body's `T`. It was refused as cyclic while the callee's `T` and this instance's were one variable, and still is where the sort's parameter is in scope by name without being the body's own — in an operation of a namespace or a sort nested in `sort Box[T]`, which has no instance for that `T` to name.

**A variable the author WRITES in a parameter type is the same rule, spelled out (WI-1FKR2).** `operation via(b: Box[?t]) -> Box[?t] = id(b)` names its quantified parameter instead of leaving the slot open, and §5.4's *"Which variables the ∀ quantifies"* is what says `?t` is quantified: a variable named in a parameter type binds, exactly as an omitted slot does. So it is rigid in the body and flexible at a call like every other family above — and the tie the author wrote is what carries the caller's variable through, so `via` returns *its own* `?t` rather than something derived from `b`. This is what lets a generic operation be implemented in terms of another one, which is otherwise impossible: every generic operation would have to be a primitive. While the body left such a variable flexible, the unwritten-slot filler (§"How the slot is named", just below) reached it — that filler reads *any* still-flexible variable as an omitted slot — and rewrote the parameter to `Box[T = b.T]` while the return still said `Box[T = ?t]`, so the two stopped naming one thing. The **anonymous** spelling `?` is not this case and keeps the filler: it names nothing and ties nothing, which is exactly what makes it the omitted slot rather than a variable.

The same rigidity is what refuses a body that *pins* such a variable. `operation leaky(x: ?t) -> Int64 = sink(x)` with `sink(n: Int64)` is refused at `sink.n`, for the reason `feed` above is refused: `leaky` claims to accept every `?t` and then hands it to a slot that accepts one. It refuses a body that pins it through a **`requires`** for the same reason and with the same words (WI-K88TN): `relay(t: Text[L = ?m]) = send(t)`, where `send` demands `flows_to(?l, Public)`, claims to accept every `?m` and then hands it to a sink that accepts one — decided by §5.4's value-precondition rule rather than by type unification, but the same quantifier deciding it. The repair there is to declare the clause, which passes the obligation to the callers who choose `?m`.

**How the slot is named (WI-1059).** The skolem an unwritten slot takes is the *projection off the value that carries it* — `s: Stream[T = Int64]` is checked as `s: Stream[T = Int64, E = s.E]` — and not a fresh anonymous variable. `s.E` is already rigid by §"path-dependent types" (a neutral equals only an identical neutral, never a concrete type), and it is the name a signature can already write: `operation collect(s: Stream) -> List[T = s.T]` says `s.T` in its own return, and the body must resolve the parameter to the *same* thing that return does. A *self*-sort reference is named the same way: `append(xs: Self, ys: Self)` declared inside `sort List` names *this* sort's `T` in both — one instance, no slot left to name — while a slot the sort's own reference leaves out, or writes `?` (§5.2), is a variable of its own, named like any other sort's (`ys: List` is `ys: List[T = ys.T]` in the body).

**A field read off a path is named by the path (WI-20261003-P1PVT).** What a field leaves open — a slot it leaves out, or writes `?` — is the holder's unknown (§5.2), and read off a stable value path it is named as a parameter's is, by the projection off that path: over `entity hold(s: Stream[T = Int64, E = ?])`, the read `h.s` is a `Stream[T = Int64, E = h.s.E]`, and a written `h.s.E` is the same neutral. A path read twice denotes one value, so it has one unknown there; `same(h.s, h.s)` against `same(a: Stream, b: Stream[E = a.E])` is accepted and `same(h.s, k.s)` refused. A `let` alias reads the path it names (`let t = h` makes `t.s.E` `h.s.E`), and at a call a parameter's path is the argument's (`use(k, g)` reads `use`'s `h.s.E` as `k.s.E`) — for an argument the call wraps in `some(…)`, the payload's path is (`o: Option[T = Hold]` given `k` reads `o.value.s.E` as `k.s.E`). A read off what no path names — a call's result, `mk().s`, a bare nullary operation being a call too — opens a fresh rigid at each read, as the call's own result does; and at a call whose argument is no path (`use(mk(), g)`), the parameter's `h.s.E` names no value of the caller's and opens to an unknown of the call's own, one for every place the call reads it: an unannotated lambda for `f: (x: h.s.T) -> …` is typed and checked at the same `h.s.T`. A path is opened once in its body. A slot nested inside a written binding (`s: Stream[T = List[T = ?]]`), which no projection spells, is one unknown for every read of `h.s` and every written `h.s.T`. A named variable the holder's constructor writes is one unknown for the holder: in two top-level slots of a field (`a: Pair[A = ?x, B = ?x]`) it takes the first slot's projection, so `h.a.B` is `h.a.A`, and in two fields (`two(a: Box[T = ?x], b: Box[T = ?x])`) `t.a.T` and `t.b.T` are one type. A pattern binder over a stable path is the path's field, as a `let` of it is: `match h case hold(s)` makes `s.E` `h.s.E`. A field the holder's constructors type apart (`node(next: Box[T = ?])` beside `same(next: Self)`) has no type at the path: a pattern that takes one out reads none of its fields at the path, and its binders' unknowns are the pattern's own, named by the binder (`n.T`). Before this, a written `h.s.T` over `s: Stream[T = ?]` read the declaration's own variable, which every use bound — a parameter `x: h.s.T` was taken for an `Int64` in the body and given a `String` by the caller.

A type member that is no parameter is projected off a value as a parameter is, and is its definition at the parameters the value's type binds: over `sort Q { sort A = ?  sort L = List[T = A] }`, `x.L` with `x: Q[A = Int64]` is `List[T = Int64]`, and with `x: Q` it is `List[T = x.A]`. Read as a value, `x.L` is that type's type value where the value's type determines it, and is refused where it does not. An `internal` member is not projected off a value.

**One principle, two engines (WI-20260911-RS2G4).** A sort's type parameter read inside a member is a **projection off the receiver's instance**, and where that instance comes from is what the two engines differ on. An **operation** READS it: Γ decides at the call — from an argument, from a companion receiver's bracket, from the callee's own bracket, or from the enclosing frame for a bare sibling call — and the body sees a rigid, input only. A **rule** UNIFIES it: an unwritten parameter of a bound variable's sort (`p(?x: List)`) is a rule-scoped type variable, de Bruijn-bound like a value variable and opened fresh per resolution, and it flows *both* ways — from a value's runtime type, from a body goal, from a citation's bracket. Within the sort's own definition `Self` holds the sort's own parameter, which is that instance and not a projection; the sort's bare name there is another instance, its slots at `?` (§5.2). Both halves are delivered (WI-20260911-5G28A for the rule), with one piece of the rule half still open. A citation of a relation declared in a parameterised sort reads its instance **at the citation**, as an operation call does: the receiver bracket (`Wrap[T = Colour].dom`), an applied argument, the expected type, or — inside the sort's own members — the enclosing instance. A parameter none of them fixes is a load error naming the `Wrap[T = …].dom` spelling, and so is one no column mentions that a read of the sort's requirement names: under `sort GSat[C, E] requires Pc2[C = C, Element = E]`, `GSat[C = Bag].model(…)`. A citation is held to this through each goal of the cited clause, as if the goal were cited with the arguments it writes: under `sort Wrap[T]` with `rule dom(?x: Wrap[T = T]) :- true` and `rule again(?y) :- dom(?y)`, `Wrap[T = Colour].again` is refused, since `?y` has no type and the goal reaches `dom` with `T` free, while `Wrap.again(wrap(red))` loads, and so does `Wrap[T = Colour].again` over `rule again(?y: Wrap[T = T]) :- dom(?y)`. A citation also passes the caller's **requirement dictionaries** into the clause: each requirement the cited relation declares, or takes as the condition of a call it makes (§5.3), whose instance the citation's types decide is filled from the caller's own `requires` slots — or built from provisions, at a concrete instance — so `viaRule[A](x: A, y: A) requires WeakOrd[T = A] = cmp(x, y)` answers through the provider its caller selected rather than one re-derived from the value. Where nothing provides the instance a read of the cited sort's requirement is at, or the caller's `requires` does not cover it at a parameter of the caller's, the citation is refused, as a call is (§5.2): under `sort Sat[C] requires Pc2[C = C, Element = Bit]`, `Sat[C = Foo].model(foo())` with no provision of `Pc2[C = Foo, Element = Bit]`. A read the clause's typing makes the requirement of a named slot of a variable's type is filled from that slot as the citation fixes it, as a call reads the slot off its argument: in `sort Box` with `requires O: WeakOrd[T]`, `rule order(?p, ?c) :- ?p <=> box(a: ?x, b: ?y), WeakOrd.compare(?x, ?y, ?c)` types `?p` as `Box[T = t, O = o]` and its read as `WeakOrd[T = t]`, what `O` states there, so `Box.order(mk()).head.c` with `mk() -> Box[T = Int64, O = Ascending]` answers through `Ascending`, also where the caller holds a requirement of its own at `Int64`. A read at another type (`WeakOrd.compare(1, 5, ?c)` in the same clause) is not the slot's, and a witness the slot is fixed to that does not answer the read at the citation's types is refused at the citation, as the call is. Two such slots that the citation fixes to two providers — `rule two(?p, ?q, ?c) :- ?p <=> box(a: ?x, b: ?y), ?q <=> box(a: ?x, b: ?y), WeakOrd.compare(?x, ?y, ?c)` cited with an `Ascending` box and a `Descending` one — leave the read naming neither, and the citation is refused, as a body's read that two parameters of one carrier answer is (§5.2's collision). So is a read that two requirements of the citing operation answer, one spec at one type under two names: under `requires up: WeakOrd[T = A], down: WeakOrd[T = A]`, the citation `cmp(x, y)` of `rule cmp(?a, ?b, ?c) :- WeakOrd.compare(?a, ?b, ?c)` is refused, as the call `WeakOrd.compare(x, y)` in that body is. A slot fixed to the caller's own parameter is read from that parameter's slot of the caller's frame. A read that arrives filled is checked against the clause's own derivation: where that derivation is not unique, the passed dictionary decides; where it is unique, the two must agree. What is still open is the instance of the sort's parameter itself — its domain — which will travel the same way (`docs/design/060-implementation.md` §7.3).

**What the rule engine's "unifies" is, concretely (WI-20260911-5G28A).** A type variable in a rule-head bound is an ordinary clause variable. It rides the rule's own **frame** — collected at the assert beside the head's and the body's variables, de Bruijn-closed with them, and opened fresh per firing — so two citations of one rule are two instantiations, exactly as two firings are. In a relational clause the enclosing sort's parameter is such a variable too — opened per activation and pinned by the value; an equation's stays the receiver's, read at match time. Three things follow, and they are the whole of the rule half:

* **It ties columns.** `rule my_rule(?x: List[T = ?t], ?res: List[T = ?t])` makes `res`'s element type whatever `x`'s is. A citation opens the bound per citation, so an argument PINS the variable and the surviving columns narrow with it: a concrete `List[T = Int64]` argument gives `res : List[T = Int64]`, and a **rigid** one (`operation op(x: List, y: List)`, where `x`'s type is the projection `List[T = x.T]` of §"How the slot is named") gives `res : List[T = x.T]` — so `-> List[T = x.T]` is accepted and `-> List[T = y.T]` refused, by ordinary σ-equality of one neutral. No receiver re-keying is involved: in a rule the tie IS a variable, not a path.
* **It is read off the value, never guessed.** A value's type is functionally determined by the value, so a bound with a free variable is decided in mode **(in, out)** — the value is the input, the type the output. `my_rule([1, 2], ?r)` answers `[1, 2]` definitely, and `my_rule([1, 2], ["a"])` fails, because the first column pins `?t := Int64` and the second is then checked against it. With the value unbound and the type still free there is nothing to range over: the goal **delays** and residualizes, loud at the drain, rather than enumerating one choice point per sort in the KB.
* **An unwritten parameter is a variable that was not written.** `?x: List` means `?x: List[T = ?t]` with a fresh rule-scoped variable, recursively at every depth (`List[T = List]` writes the inner one too) and per occurrence, so two bare `List`s in one bound are two element types unless the author ties them. This is §"How the slot is named"'s expansion on the rule side; the projection spelling (`?res: List[T = x.T]`) is not admitted in a rule-head bound, since a rule has no receiver to project off.

What a citation's arguments leave of such a variable is unknown, not a variable a later use may bind. The solutions of one relation may stand at different instances of a column's sort: over `fact holder(h: wrap(1))` and `fact holder(h: wrap(red))`, `rule tag(?x: Wrap[T = ?t]) :- holder(h: ?x)` has one solution at `Wrap[T = Int64]` and one at `Wrap[T = Colour]`, each `?t` read off its value. So a variable inside a free column's type that no argument of the citation fixes is opened as one unknown type for that citation, as a call's result opens a slot it leaves open: `tag.head.x` is some `Wrap`, accepted where nothing asks for its element (`-> Wrap`, `tag.takeN(5).length()`) and refused where it is assigned a `Wrap[T = Colour]`, returned or passed, and so is the citation itself at `Relation[T = (x: Wrap[T = Colour]), E = {Error}]`. A use after the citation does not fix it, since the type an operation body gives an expression is not revised by a later statement. The same holds for a variable the clause's own typing leaves open: an unwritten slot or a `?` in a bound, an entity field's parameter (`holder(h: ?x)` with no bound), a constructor's parameter nothing in the clause fixes (`?x <=> wrap(?y)` over a `?y` nothing types, `?x <=> none`). Once the clause is typed, a column has one type, written or inferred: a head's bound is unified with the type the body gives its variable, and a column the body types at a data sort with a variable in it is given that type as its bound, with the check a written one gets. Where an argument fixes such a variable (for a rule of a sort with parameters, also its bracket or the expected type), the citation reads the solutions at that instance and no other: `rule p(?w, ?x) :- holder(h: ?x), ?z <=> same(a: ?w, b: ?x)` over `sort Same[T] { entity same(a: T, b: T) }`, cited as `p(wrap(red))`, has the one solution at `Colour`, as the clause with both columns written `Wrap[T = ?e]` has; `rule tag3(?w: List[T = Wrap[T = ?t]], ?x: Wrap[T = ?t]) :- holder(h: ?x)` cited as `tag3(e)`, with `e: List[T = Wrap[T = Colour]]`, has the one at `Colour` for `e = []` too, since the check is handed the instance the citation fixed. A value with free parts stands for its instances at its type, so where nothing fixes the type it cannot be read: `rule gen(?w, ?d, ?ed) :- ?ed <=> Dictionary.sub(?d, 0), ?w <=> wrap(inner: ?i)`, reached from a rule goal that never reads `?w`, answers conditionally. *Not reached*: a bound at the caller's own type parameter `A` is checked only where the caller holds `requires SortDomain[T = A]`; a variable passed to a spec's operation (`Bag.first(?x, ?r)`), which the clause reads as the spec, is given no bound, since a bound is a type the value has. A column of some type (§5.3) is read at an unknown of its own at each citation, and a column nothing in its clause names, which is of every type, at the type its use asks for.

A **rule-bracket** introducer (`rule g[A](?a: A) :- Spec[A]`, WI-582) is a different construct and keeps its own reading: its guard records the **spec**, so the bound is nominal and the annotation is proposal 060 §3's requirement anchor. An introducer with no bounding guard stays a load error — merging the two would let one spelling mean "same type as" in one clause and "provides this spec" in another, decided by whether a guard happens to be written elsewhere.

**Enforced throughout a parameter's type (WI-1059 at its top level; WI-1061 nested inside a binding).** Each program below is refused at its own declaration, naming the row it may not assume — never at the caller that exploits it, since refusing there would make every legitimately row-polymorphic signature unusable:

```anthill
-- top level (WI-1059): the row is missing from `s`'s own type
operation feed(s: Stream[T = Int64]) -> Int64 = takes_pure(s)
--                                              ^ refused: expected E = {}, got E = s.E
operation caller(s: Stream[T = Int64, E = {Error}]) -> Int64 = feed(s)   -- not refused here

-- nested (WI-1061): the row is missing one level down, inside a written binding
operation feed(l: List[T = Stream[T = Int64]]) -> Int64 = takes_pure(l)
--                                                        ^ refused: expected E = {}, got E = ?E
operation caller(l: List[T = Stream[T = Int64, E = {Error}]]) -> Int64 = feed(l)
```

Note that a *bare* reference says strictly less than a partial one: `Stream` leaves `T` unwritten too, so `feed(s: Stream)` may no more hand its stream to an `Int64`-element slot than it may assume a row. The four spellings are one type only in the parameters they all leave unwritten.

**Which skolem, by depth (WI-1061).** Only the *filler* differs. At the top level the slot takes the projection above, because the language already spells that name. A nested slot has no name at all — nothing spells the inner row of `List[T = Stream]` — so it takes a *fresh* rigid, one per slot. A reference to the *enclosing* sort is no exception (proposal 070): `o: Box` inside `sort Box` is any box, and its slot is `o.T` like any other parameter's. This instance is `Self`, whose slots are written.

Depth means the parameter type's whole structure, not only its sort-application bindings: a callback's **result** (`f: (x: Int64) -> Stream[T = Int64]`) and a **tuple component** (`p: (s: Stream[T = Int64], n: Int64)`) each carry unwritten slots too, and each is rigid in the body. Two children are excluded, each for its own reason. An **effect-row** binding or an arrow's **effects** (`Stream[T = Solution, E = Error]`) is a row whose labels are compared by structural identity against the effects a body incurs, so materializing a label's own parameters would make two spellings of one effect unequal. A callback's own **parameter** is excluded because the quantification faces the other way there: an unwritten slot in `f: (a: Cell) -> Unit` says `f` accepts *every* instantiation, so the body may hand it whatever it has — rigidifying it would say `f` accepts one fixed unknown instead.

The `effects` clause is likewise **not** a position for this rule. An effect atom is a row, a projection, a value-in-type denotation or a concrete label, and where a parametric sort is written there the effects check already refuses a body that incurs a *more* specific instance than the declaration names (`effects Box` against an incurred `Box[T = Int64]`) — strict in the safe direction, so the laundering this rule prevents cannot be built through it.

**In a RETURN the quantifier flips to ∃ (WI-1063).** Read the quantifier off the arrow's polarity. A parameter's unwritten slot stands in *negative* position and is **universal**: the caller instantiates it, which is the same fact the paragraphs above state from the two ends — flexible at a call, rigid in the body. A return's unwritten slot stands in *positive* position and is **existential**: `-> Stream[T = Int64]` declares `∃E. Stream[T = Int64, E]`. So the two halves are

- the **body packs** — it exhibits a witness, and that is all an existential asks. A body whose inferred type is *more specific* than the declared return is doing existential introduction, not making a mistake;

- **each use opens** — it mints a **fresh** skolem per opening, so the result of `widen(s)` is `Stream[T = Int64, E = ρ]` with `ρ` rigid. Freshness per opening is load-bearing: two calls may legitimately return different rows. *Use*, not *call*, is exact: a nullary operation named without parentheses is a use, and so is naming an operation where a function is expected — the eta arrow's result opens as well. That last one opens once per lift rather than once per application, because an arrow type has nowhere to write `∃`; it is why an operation with type parameters has no function-value form either.

```anthill
operation widen(s: Stream[T = Int64, E = {Error}]) -> Stream[T = Int64] = s
--                                                                        ^ correct: packs E := {Error}
operation exploit(s: Stream[T = Int64, E = {Error}]) -> Int64 = takes_pure(widen(s))
--                                                                        ^ WRONG: ρ is not {}
```

Where the skolem is minted is the whole design. It is minted **at the call**, so `widen` is left alone and `exploit` is refused at `takes_pure`'s parameter. Minting it in the *body check* instead demands the body be good for every instantiation — universal quantification in a positive position, the wrong quantifier — which refuses `widen` itself and costs 40 tests across thirteen delivered tickets; that reading was built, measured and rejected.

Three of the four spellings are existential here — a bare reference, a partial application and an explicit `?` all leave the slot for the body to witness. The fourth is not: an **operation type parameter** in a return (`mk[E]() -> Stream[T = Int64, E = E]`) is the *caller's* to instantiate, and a call that pins it from nothing is already the loud `expected a type for 'E', got unconstrained`. That is the same asymmetry the whole section rests on, read at one more position.

**A named variable is existential unless the SIGNATURE binds it (WI-1078).** `?name` is the fifth spelling, and it opens like the other three: `-> Stream[T = Int64, E = ?E]` launders exactly what the omitted and `?` spellings do. What the name buys is what §"Sort composition" says it buys — it **binds across the term** — and that is a question about the whole signature, not about the return:

- a variable the declaration *also* uses where the caller supplies or instantiates it is **bound**, an ordinary universal, and nothing opens it — this call's arguments are what pin it. Three binders count: a **parameter** type (`mplus(a: LogicalStream[?A], b: LogicalStream[?A]) -> LogicalStream[?A]`), the operation's own **`[A]`**, and a **`requires`** bound, since `-> List[T = ?C] requires Eq[T = ?C]` is a universal *with* a bound;
- a variable used **only in the return** is **unbound** — the existential the polarity rule describes — and opens at each use.

The declared `effects` are not a fourth binder: a row the operation incurs stands on the same side of the arrow as the return, so it relates two positive positions and binds neither. The **enclosing sort's** parameters need no entry either, though a foreign return may name one without any parameter type mentioning it (`toPair(h: Holder) -> Pair[A = T, B = T]` writes `Holder` bare): a sort parameter *written* in a type is a reference to its own symbol, not a logical variable, so it is not something this rule can open. Only a variable **written in the declared return** is a candidate at all — one that reaches a call's result by eliminating a projection (`takeN(s: Stream, n: Int64) -> List[T = s.T]` against a receiver whose element type is a variable) belongs to the receiver, not to the callee's signature.

**What opens is a sort-parameter SLOT**, here as throughout this section — a binding inside a sort application, an arrow's result, a tuple component. A return that *is* a bare variable (`-> ?A`, with no sort applied around it) is not a slot and is not opened; that is the same scope the omitted and `?` spellings have always had, not a carve-out for names.

**Sharing survives the opening**, which is the half of the spelling that was real. `?` is fresh at each occurrence and takes a rigid per *slot*; a named variable is opened once per use and shared by every slot it appears in, so `mk_same() -> Pair[A = ?t, B = ?t]` opens to `Pair[A = ρ, B = ρ]` and still says its two components agree. A consumer may rely on the agreement and on nothing else: `needs_same(p: Pair[A = ?u, B = ?u])` is accepted, `needs_ints(p: Pair[A = Int64, B = Int64])` is refused.

A reference to the **callee's own sort** is read as a reference to any other: a slot it leaves out is a `?` (§5.2, proposal 070 §1.3), and what a slot holds says what it is. The sort's own parameter — `Self`, or `E = E` written out — is this instance's: the call binds it as it binds any type parameter of the operation, from a bracket, the arguments or the expected type, and within the body it is rigid. A `?`, or a named variable the signature binds nowhere else, is a variable like any other: in a parameter any instance, in a return the type the operation picks, opened at each call exactly as on a foreign sort.

*What that replaces* (WI-1063, WI-1082; proposal 070). A self reference could once leave a slot out, and the elided slot was the §3 parametricity tie of `docs/design/type-parameter-scoping.md` — first an absence the unifier's canonical channel was trusted to bind, then rewritten at load to the sort's own parameter in the three positions §3 names, because an absence claims nothing: `operation widen(s: MyStream[T = Int64, E = {Error}]) -> MyStream[T = Int64] = s` declared *inside* `sort MyStream` loaded, and its result satisfied a parameter declaring `E = {}`. A `?` written there took the same tie, which left a sort's own operations no way to say *any instance* but a type parameter of their own. The author writes it now. `-> MyStream[T = Int64, E = E]` is this instance's row, and `widen`'s body — pinned to `{Error}` by its own parameter, where it must hold for every `E` — is refused at `widen.return`. `-> MyStream[T = Int64, E = ?]` is a row the operation picks, and the refusal is at the consumer, as for a foreign sort; `-> MyStream[T = Int64]` is the same type, the row left out. The machinery of the tie — the load-time rewrite, the unifier's canonical channel it replaced, the call-time check that the sort's parameter was bound consistently, and the slot the loader wrote a `?` into for one stage so that none of them met a slot left out — was deleted at proposal 070's stage (e): a slot left out reaches every reader as it is written, open.

An operation with **no parameter naming its own sort** returns `Self` like any other — `List.empty() -> Self`, `LogicalStream.empty() -> Self`. Nothing at such a call binds the sort's parameter unless a bracket or the expected type does, and where nothing does the slot is left open in the result (above: a parameter a call fixes by none of these fills no slot of its result), so `mplus(empty(), pure(1))` is a stream of `Int64`; bound to a name, the open slot is closed there (§5.4). A variable written in the return alone (`-> LogicalStream[T = ?A]`) is not that spelling: it is the operation's to pick, and no caller can name it. `PolyType` (WI-1083) does **not** change that: it is inferred where an operation becomes a **value** (§5.4) and there is still no way to *write* a ∀ in a return, so `empty[T]() -> List[T = T]` — which loads today — remains the only spelling of the universal here, and it says it with a **declaration's** binder rather than with a quantified type.

Opening is what erasure *is*. A consumer may rely only on what the type carries, so a value whose element type the signature never wrote cannot have it recovered downstream, not even by an annotation: `makeList() -> List` is `∃T. List[T]`, and `let l : List[T = Int64] = makeList()` is refused.

**How the opened slot is REPRESENTED (WI-1079).** The ρ an opening mints is a logical variable of the *rigid* kind, and reflect names it: `anthill.reflect.extract` reports it as `TypeExtractor.Skolem(name, id)`, beside `FlexVar(name, id)` for a still-flexible one. The two are separate forms because they answer opposite questions — a skolem unifies with **nothing but itself** (it is the opaque constant a consumer may assume nothing about, which is what makes the opening sound), while a flex variable unifies with **anything** (an instantiated `∀`, the type `empty()` has before its context pins it). `id` is the identity and `name` is only what a diagnostic prints: two skolems minted for one parameter name render alike (`?E` vs `?E`) and are different types, so a consumer comparing them must compare `id`. Distinguish all three from `TypeVar(name)`, which is neither — it is the *placeholder* for a type the extractor could not name, carries no identity, and is not a variable at all. **An un-annotated lambda binder is NOT one of these (WI-20260904-50B2K).** Its type is *to be inferred*, and the two want opposite behaviour — a placeholder must not commit, inference must — so it is a real flexible variable and reports as `FlexVar`. What stays a `TypeVar` is a type nothing will *ever* supply: the carried type of a runtime value whose typing was never decided, and a sub-pattern of a constructor that declares no field types (`case SetLiteral(a, _, _)`), where the missing thing is the declaration and no enclosing type can supply it. The distinction is by *reason for the absence*, not by position: a component of a binder list whose own type is still an inference variable is itself to be inferred, while the same component under an undeclared constructor field is not. The **bound** variable of a `∀` arrived with WI-1083's binder: it is an element of a `TypeExtractor.PolyType`'s `binders` list (§4.4, §5.4), which is a list of variables precisely so that `id` says which occurrences of the quantified body it binds. Instantiating a `PolyType` turns each binder into a fresh `FlexVar`; opening an existential turns a slot into a `Skolem`. The three forms are one lifecycle.

The language already implements this rule for the *carrier* of an existential return, explicitly spelled: `ensures Spec[C]` (§"path-dependent types", WI-402) has the body witness `C` while the caller sees only the spec. The **members** are opened by the same rule as a bare return's, and had to be: the loader rewrites `-> C ensures Spec[C]` to a bare `-> Spec`, so before WI-1063 the same `openOne(m) -> C ensures KVStore[C]` whose witness binds `K = String` satisfied a demand for `K = Int64`. Writing `ensures` bought nothing there — it was one gap in two spellings, not a bare-return quirk. `docs/design/type-parameter-scoping.md` §5's informal "erased" is this existential said without the word.

### 8.2 Entity Subtyping

Constructors (entities) of a sort are subtypes of that sort. If `sort S { entity C₁(...), entity C₂(...) }`, then `C₁ <: S` and `C₂ <: S`. A term classified as sort `C₁` is also of sort `S`.

This relationship is **always 1-level** (entity → parent sort, non-transitive). When an entity is declared inside a sort body, the loader emits an `EntityOf(entity, parent)` fact in the KB. This is the only source of entity subtyping.

- Each constructor name is a sort in its own right.
- The `EntityOf` relationship is registered when a sort with entity constructors is declared.
- Entity subtyping is **1-level only**: if `C <: S`, that's because `C` is declared directly inside `S`. There are no multi-level entity chains.
- Querying by sort `S` returns facts of sort `S` and all entities of `S`.

```
sort Color {
  entity red
  entity green
  entity blue
}

-- This establishes (as EntityOf facts in the KB):
--   EntityOf(red, Color)
--   EntityOf(green, Color)
--   EntityOf(blue, Color)
-- A query for sort Color matches terms of sort red, green, and blue.
```

**Which sort a constructor application is classified at (WI-JSFHG).** "Each constructor name is a sort in its own right" is a claim about the type a term may have, and both readings of a constructor application satisfy the sentence above it — a term classified `C₁` is also of sort `S`. Which one the checker uses is decided by the **checking direction**: where the expected type at the position names a constructor, the application is classified at that constructor; everywhere else it is classified at the parent sort.

```anthill
operation takeRed(r: Colour.red) -> Int64 = r.v
operation takeAny(c: Colour)     -> Int64 = c.v

takeRed(red(v: 1))                                   -- classified `Colour.red`
takeAny(red(v: 1))                                   -- classified `Colour`
operation join(b: Bool) -> Colour = if b then red(v: 1) else blue(v: 2)
                                                     -- both arms `Colour`, so they join
```

So a signature written with a variant type is **satisfiable**, which it was not before. The positions that admit one are a parameter — of an operation, or of a function value's arrow — an operation return, an entity field, a named-tuple component, an annotated `let`, a parametric variant (`Option.some[T = Int64]`), and an entry of a type's bracket, in a type written as a value as elsewhere (`Box[V = Option.some[T = Int64]]`); both constructor spellings reach them, including a **fieldless** constructor named bare (`takeRed(red)`, the spelling the example above is written in). A value so classified stays a variant onward — it satisfies the next variant-typed slot — and it still widens to the parent wherever one is asked for. A parametric variant widens to its sort at the same arguments: a value typed `Option.some[T = Int64]` is an `Option[T = Int64]`, the sort's own operations take it, a spec called at it is answered by the sort's provision, and two branches typed `Option.some[T = Int64]` and `Option.none[T = Int64]` join there. One variant at two sets of arguments is compared as its sort is — by the variance the sort declares for each parameter, a parameter left out standing for any type. The parent-classified reading is what lets two arms returning different constructors join at a return declared with the sort, so neither reading can be dropped in favour of the other.

A constructor's type arguments are its sort's. A constructor declares no type parameters of its own; the arguments of a parametric variant bind the parameters of the sort that declares it — by name (`Option.some[T = Int64]`) or by position (`Option.some[Int64]`, the same type), a positional taking that sort's next unfilled parameter in the order the sort declares them (§5.1). What does not fit is a load error where it is written, as it is on the sort itself: a name the sort does not declare (`Option.some[Zork = Int64]`), a parameter bound twice, a positional past the sort's parameters (`Option.some[Int64, String]`) — and so any argument at all on a constructor of a sort that declares none (`Colour.red[Int64]`). What the sort requires of a parameter it requires of the constructor's argument too: where `Dict` declares `requires Eq[T = K]`, `Dict.dict[K = Float]` is refused as an unlawful key exactly as `Dict[K = Float]` is. A construction in an operation body writes the same bracket on the constructor, `Option.some[Int64](5)`, and it binds the same parameters (§5.4).

A **sibling** constructor is refused — `takeRed(blue(v: 1))` is classified at `blue`, its own constructor, not at the expectation — and the diagnostic names both variants rather than the parent.

**Members reach through the variant.** A `Colour.red` receiver is a `Colour`, so `r.shout()` resolves an operation declared on `Colour`, exactly as the named `Colour.shout(r)` and the widening `takeAny(r)` do. The constructor's own **field** wins over a same-named operation on the parent: with `entity red(v: Int64)` beside `operation v(c: Colour)`, `r.v` is the field.

A **list or set literal** carries the variant to its **elements**, in an argument slot and at a declared return alike (and an element type that is *callable* rather than a variant is pushed the same way, which is what makes `head_apply([inc], 41)` agree with its `cons`-spelled twin) — `takeReds([red(v: 1)])` and `-> List[T = Colour.red] = [red(v: 1)]` both admit it, and a sibling element is refused naming its own constructor (`expected red, got blue`). That position was excluded when this section was first written, and the exclusion was about the *element check*, not about variants: a literal took its element type from the declaration without the elements being read, so pushing the variant in would have replaced a correct refusal with a silent accept. §4.6 now checks every element against the declared type, which is what makes the push sound (WI-20260826-7JDWY). A constructor's field typed by its sort's parameter reads the variant at the instance the construction is expected at: `-> Bag[V = Colour.red] = bag(xs: [red(v: 1)])` over `entity bag(xs: List[T = V])` classifies its element at `red`, as `-> Box[V = Colour.red] = box(x: red(v: 1))` does. A construction in an argument is expected at the slot's type where that reaches such a field, so `takeBox(box(x: red(v: 1)))` over `takeBox(b: Box[V = Colour.red])` is typed as the declared return is.

Two positions do **not** yet admit a variant, and each has its own reason rather than being an omission:

- an **inference** position has no expected type, so it keeps the parent — `let r = red(v: 1)` binds `r : Colour`, and `takeRed(r)` is then refused. Write the annotation where the variant type is wanted;
- the automatic `some` **coercion** for an `Option`-typed field does not fire at an `Option.some`-typed one, so `holder(o: 5)` is refused where the field demands the variant.

Entity subtyping does **not** arise from nesting. A sort `T` declared inside a namespace or sort body is a **parameter**, not an entity. Only the constructor-of relationship creates entity subtyping.

Spec refinement (`requires` chains) is a separate relationship handled by `refines()` rules in `stdlib/anthill/reflect/typing.anthill`. A sort that refines another is a subtype of each instance of it that its `requires` clauses give it, read as `type_admits` reads them (§5.4): `sort Narrow requires Wide[W = Int64]` is a `Wide[W = Int64]` and not a `Wide[W = String]`. What a sort refines has no constructors, a spec or a marker — a `requires` naming a data sort is refused (§5.1) — while the refining sort may be a data sort, as `enum Shape requires Desc[T = Int64]` below is. A call's type argument is read through the same instances: `takeAt[Y](x: Wide[W = Y])` called with a `Narrow` is at `Y = Int64`. Where two instances fit the argument, it fixes none (§5.4). A `requires` is read one way, as this subtyping and as a demand at once: a requirement passes the dictionary of the sort it names, whatever the requiring sort is, and a requirement of a sort with a dictionary and no parameter (`requires Ticker`) passes its provider as one with a parameter does. So a value of a refining sort used where a sort with a dictionary is expected holds the provider its requirement finds at load: with `enum Shape requires Desc[T = Int64]` and `IntDesc provides Desc[T = Int64]`, `probe(circle(r: 1))` over `probe(t: Desc[T = Int64])` hands `probe` IntDesc — the one provider with no conditions, else the default, as a construction's requirement is found — and one with no provider found, or two and no default, is a load error. Provider admissibility is the demand/supply twin of refinement: a value whose sort provides a spec is usable where a value of a sort that requires the spec is expected. Providing `F[X]` lets the operations of `F` be used on a value of `X`; it does not make a value of `X` a value of `F`. (`requires X` and `fact X[Y]` are the two ends of one relation: a position demanding the spec is discharged by the supplying fact.)

How a position asks for a provider depends on which class of sort the spec is. A sort with constructors is a data sort (§5.1); an **abstract sort** is one with no constructors: declared `sort X = ?`, or with a body that declares none. Which of three a sort is, is read off its declaration alone — its secondary entries included — and never off who provides it:

- A **data sort**'s values are its own, built by its constructors, and its operations are called on them: it has no dictionary of its operations, only the dictionary of its own `requires`, which its operations are handed, and the dictionaries of the specs it provides.
- An abstract **sort with a dictionary** is one whose chain declares operations — its own, or those its `requires` and its conversions reach (a `provides` binding a spec's parameter to the sort's own parameter, `Ord provides WeakOrd[T = T]`) — none of which receives on the sort itself, and which is not declared opaque: `Additive`, `Convert`, `Ord`, and `sort Default { sort T = ?  operation default() -> T }`, whoever provides it. Its dictionary holds those operations, and it has no values of its own.
- Every other abstract sort has **values of its own**. It is declared opaque (`sort Handle = ?`); or an operation of it returns it (`operation unit(x: Int64) -> Self`), making values of it; or an operation receives on it — its own, or one a `provides` binding a spec's parameter to the sort itself brings (`Symbol provides PartialEq[T = Symbol]`; a provision of a sort whose chain declares no operation, as `Error provides Effect[T = Error[?]]`, brings none) — which makes it its own carrier: `List provides Stream`, a `List` is a `Stream`, and a position typed `s: Stream` takes one, with or without bindings; or nothing in its chain declares an operation (`sort KVStore { sort K = ?  sort V = ? }`, `anthill.cli.Main`, `anthill.logic.Classical`), so there is nothing a dictionary of it could hold: its values are its providers', `openStore() -> KVStore[K = String, V = String] = memStore(n: 3)` returning a `MemStore`, and a requirement of it passes nothing at run time.

A value typed at an abstract sort is an instance of it: of a sort with values of its own, the value with its dictionary (§5.2); of a sort with a dictionary, the dictionary. A dictionary holds operations — a provider's, with the dictionaries its chain reaches — and no types. Which one a position holds is fixed by its type, the sort applied with every parameter written (`Convert[X = Int64, Y = Float]`), since no value chooses a type. A sort with a dictionary and no parameter (`Ticker`, `anthill.prelude.Time`) has one type, and its dictionary is its provider, chosen as any provider at one type is: the one the operation is handed — a parameter typed `c: Ticker`, or a `requires Ticker` — and otherwise the one provider with no conditions, the default, or one a bracket names (`Dictionary.instance[Ticker, Ticker = SysTicker]()`, `Ticker.now[Ticker = SysTicker]()`); two and no default is a load error naming them. A call two handed providers answer — two parameters, or a parameter and a clause, its own call of the sort's operation or a requirement of a callee — is refused, naming both: the way out is a helper handed one, `nowOf(c: Ticker) -> Int64 = Ticker.now()`, or a bracket. A sort with a dictionary that nothing provides is its own provider, the dictionary of its own bodies: a module (`Time`, a program's `Prog`) wherever it is asked for, and a sort with a parameter where `Dictionary.instance` names it, its own `requires` resolved as its sub-dictionaries (`Dictionary.instance[ProjAdditive[X = Int64, Y = Meters]]()` is `Dictionary(Dictionary(impl: Int64), Dictionary(impl: MetersIso), impl: ProjAdditive)`); one of whose operations has nothing to run is refused. A provider chosen for a sort with no parameter supplies a member that runs for each of its body-less operations, or it is refused where it is chosen (`Mid provides Sp` and supplies no `name`). The operations keep their effects, which their callers declare as any call's. A later load's entry that moves a sealed sort from one class to another (§8.3) — `namespace Ticker provides Default[T = Ticker]` over a sealed `Ticker` — is refused.

A sort that provides a sort with a dictionary is not that sort: providing `Tagger[C = B]` lets `Tagger`'s operations be used on a `B`, the `C` of a `Tagger`. So a position typed at the spec takes no value of a provider's sort, and a value typed at the spec is refused where its member is expected:

```anthill
sort Tagger
  sort C = ?
  operation probe(x: C) -> Int64
end
sort B
  entity b(k: Int64)
  provides Tagger[C = B]
  operation probe(x: B) -> Int64 = 7
end

operation direct(w: Tagger) -> Int64 = Tagger.probe(w)   -- refused: `w` is no `Tagger.C`
operation go() -> Int64 = direct(b(k: 0))                -- refused: a `B` is no `Tagger`
```

The position that takes any provider is typed by the provider's sort, with the spec required of it — a type parameter under a clause, or the spec's member, which is the same thing spelled shorter (§5.4):

```anthill
operation bound[P](w: P) -> Int64 requires Tagger[C = P] = Tagger.probe(w)
operation member(w: Tagger.C) -> Int64 = Tagger.probe(w)
```

Both refusals name this spelling. The rule holds wherever a type is written for a value: an operation's parameters and return, an entity's fields — in a construction and in a fact alike — an annotated `let`, a member that backs a spec operation (§8.7), and a rule variable (§5.3).

A value typed at a sort with a dictionary is that dictionary: `t: Tagger` holds the operations of `Tagger`'s provider at `t.C`, and a call at `t.C` takes its dictionary from `t`.

**Which dictionary a call uses** (proposal 074 stage 9). A call of a spec's operation uses the first of: the provider its bracket names (§5.4), a provider with constructors included; a dictionary its operation is handed at the call's spec and types — a parameter typed at the spec, read at its own members (`x: Additive` at `x.T`) and at the types its type writes (`t: Tag[T = Leaf]` at `Leaf`, `t: Tag[T = X]` in `f[X]` at `X`), a lambda's binder, or a clause; and the provider §8.7's order selects. The handed dictionary answers before the provision of the arguments' own sort: over `Leaf provides Tag[T = Leaf]` and a second provider `Alt`, `viaParam(t: Tag[T = Leaf]) = Tag.tag(leaf(k: 0))` handed `Alt`'s dictionary answers `Alt`'s. It answers every requirement a call in the operation owes at that spec and type, a callee's clause as the operation's own (`f(d: Additive[T = Meters], a: Meters, b: Meters) = sum2(a, b)` and `= a + b` add through `d`) and through its chain (`o: Strict[T = Big]` answers `Cmp.cmp` where `Strict provides Cmp[T = T]`). A call two handed dictionaries answer — two parameters, a parameter and a clause, a lambda's binder beside the operation's parameter, or one and a dictionary its chain reaches — at its own spec or at a requirement of its callee is refused at load, naming both: no dictionary shadows another (§8.7), and the way out is a helper handed one or a bracket. One parameter's members and the types its type writes are one dictionary, not two: under `d: Additive[T = U]`, `Additive.zero()` is `d`'s. Two clauses at one spec are §5.4's (*A call through a requirement's name*). A dictionary is written `Dictionary.instance[Tagger[C = B]]()` (`anthill.realization.runtime.Dictionary`), a built-in typed by its spec application: at a carrier the program names it is the provider §8.7's order selects, or the one a key of the bracket names by the spec's short name (`Dictionary.instance[Tagger[C = B], Tagger = OtherB]()`); under `requires Tagger[C = P]` it is the clause's own. The spec application is the bracket's one positional entry, or the type the call is expected at (`let k: Tagger[C = B] = Dictionary.instance()`). A spec application is a type wherever it is written: where a dictionary is expected it is refused, the message naming the dictionary's spelling, and where a `Type` is expected it is the type. `Dictionary.instance` is refused at an application that leaves a parameter of the spec unwritten or that nothing fixes, at one no provision answers, at a data sort, and at a sort with values of its own — one whose chain declares no operation among them. A rule body reads no bracket on a call (§5.4), so it reaches a dictionary through an operation that returns one. A const may hold one (§5.9). A host call is typed as the same call written in an operation body, each argument a local at the type the host holds it at: the type the call that returned it answered, or, for a value passed bare, the type its value reads as (`2` at `Int64`, a construction at its sort with the arguments its fields fix). What the typer refuses there is refused before the call runs, in the same sentence: `zeroOf()` over `zeroOf[X]() -> X requires Additive[T = X]` names `X`, and `add2(7, 2, 3)` over `add2(x: Additive, a: x.T, b: x.T)` names `x`. The result is at the type the typer gave the call. A host that has decided the callee's value preconditions itself, on the values it passes, calls through the entry that vouches for them (`Interpreter::call_assuming_requires`, `call_bracketed_assuming_requires`; WI-20261126-7BJGQ): the call is typed as if each of its `requires` value goals were established — the callee's, and those of a default spliced into the call, which follow from the callee's; a call a `@[simp]` equation rewrites it into is proved as in a body — so `guarded(3)` over `guarded(n: Int64) requires small(n)` runs where the plain call is refused, nothing at a host call establishing a precondition over a parameter. Nothing checks a vouched goal when the call runs. A requirement over a spec is no value goal, and is owed through either entry. Before any call, a host asks whether a call selecting `W` for a spec can be built (`typing::dictionary_at_selection`; WI-20261127-3R78F), the rest of the call's bracket written beside the selection — the spec's own arguments, as a call's arguments fix them, and a provider for a requirement of the spec: it is answered by the call's own reading of the bracket and its dispatch's search at `[Spec = W, …]`, with no operation and no argument — the dictionary the call is handed, or the refusal the call makes: `W` writes no provision of the spec (one only through another spec is none) or none at those arguments, a condition of its provision or a requirement of its frame does not resolve, or a parameter its `requires` reads is fixed by nothing — answered at what `W` writes of its own parameters (`W[T = Int64]`), as the call is. A parameter of the spec the bracket leaves out is read from `W`'s provisions of the spec where they all say it alike (`Box provides Holder[C = Box]` says `C`), the one type a call at `W` runs at, and is refused by name where they do not, as `Dictionary.instance` refuses one. A dictionary prints as the value it is, `Dictionary(impl: B)`, its sub-dictionaries positional before `impl`:

```anthill
operation probeAt(t: Tagger, x: t.C) -> Int64 = Tagger.probe(x)
operation viaB() -> Int64 = probeAt(Dictionary.instance[Tagger[C = B]](), b(k: 0))   -- 7
operation viaP[P](x: P) -> Int64 requires Tagger[C = P] =
  probeAt(Dictionary.instance[Tagger[C = P]](), x)
operation typeOnly() -> Int64 = probeAt(Tagger[C = B], b(k: 0))                      -- refused: a type
```

A member that backs a spec operation and types its receiver by such a spec takes an instance, where the spec passes the carrier, and is refused (§8.7).

**A dictionary of a spec over a constructor** (proposal 074 stage 8, H1). It is written at the constructor, as a provision is (§5.2, *A higher-kinded parameter takes a constructor*): `Dictionary.instance[Mon[M = Option]]()`. At a constructor that leaves another count of parameters open it is refused: `Mon[M = Pair]` leaves two, `Mon[M = Option[Int64]]` none. A parameter typed at the spec is that dictionary, and its member applied, `m.M[Int64]`, is the constructor the dictionary is at:

```anthill
sort Mon[M[T]]
  operation pure[A](a: A) -> M[A]
end
sort OptionMon
  provides Mon[M = Option]
  operation pure[A](a: A) -> Option[A] = some(a)
end
-- ListMon provides Mon[M = List]

operation lift(m: Mon, x: Int64) -> m.M[Int64] = Mon.pure(x)
                         -- is lift[P[T]](m: Mon[M = P], x: Int64) -> P[Int64]
operation outer(d: Mon, x: Int64) -> d.M[Int64] = lift(d, x)

operation viaOption() -> Option[Int64] = lift(Dictionary.instance[Mon[M = Option]](), 7)   -- some(value: 7)
operation viaList() -> List[Int64] = outer(Dictionary.instance[Mon[M = List]](), 7)        -- [7]
```

A call fixes `P` by the dictionary it hands, and `m` answers the body's `Mon.pure(x)`. A dictionary handed on carries its constructor with it: in `outer`, `lift`'s `P` is `outer`'s own. A constructor parameter handed on does the same (`lift2(x)` under `outer2[G[T]] … requires Mon[M = G]`). The spelling holds in another parameter's type (`same(m: Mon, v: m.M[Int64])`) and in the body (`let y: m.M[Int64] = Mon.pure(x)`). Where the parameter's type writes the member, `m.M[Int64]` is the constructor written there, applied: `Option[Int64]` for `m: Mon[M = Option]`, and `Pair[Int64, Int64]` for `m: Mon[M = Pair[Int64]]`. A written constructor that holds a variable of its own occurrence (`m: Mon[M = Pair[?]]`) is refused, since each `m.M[…]` would read a different one.

**A clause the parameter's provider holds** (proposal 074 stage 6).

```anthill
sort Num
  sort T = ?
  requires TypeValue[T]
  operation add(a: T, b: T) -> T
end
sort NumInt
  provides Num[Int64]
  operation add(a: Int64, b: Int64) -> Int64 = a + b
end
sort NumFloat
  provides Num[Float]
  operation add(a: Float, b: Float) -> Float = a + b
end
operation ni() -> Num[Int64] = Dictionary.instance[Num[Int64]]()
operation nf() -> Num[Float] = Dictionary.instance[Num[Float]]()
operation ai() -> Additive[Int64] = Dictionary.instance[Additive[Int64]]()
operation af() -> Additive[Float] = Dictionary.instance[Additive[Float]]()

operation numOf(x: Num) -> Type requires TypeValue[x.T] = x.T
operation addOf(x: Additive) -> Type requires TypeValue[x.T] = x.T

operation viaNum() -> (Type, Type) = (numOf(ni()), numOf(nf()))     -- (Int64, Float)
operation viaAdd() -> (Type, Type) = (addOf(ai()), addOf(af()))     -- (Int64, Float)
operation mapNum() -> List[Type] =
  let l: List[Num] = [ni(), nf()]
  l.map(numOf).collect()                                            -- [Int64, Float]
operation mapAdd() -> List[Type] =
  let l: List[Additive] = [ai(), af()]
  l.map(addOf).collect()      -- refused: `TypeValue[T = x.T]` cannot be supplied
                              --   for `addOf` used as a function value
```

`addOf(ai())` passes two providers: `ai()`'s, for `x`, and `TypeValue` at `Int64`, which the call finds where it is written, for the clause. `numOf(ni())` passes one, `NumInt`, for `x`. `Num` states `requires TypeValue[T]`, so `NumInt` holds `TypeValue` at `Int64`, and `numOf` takes the clause's provider from it; the call passes nothing for the clause. `mapNum` answers for the same reason: `map` passes `numOf` each element alone, and each element holds its own `TypeValue`. `mapAdd` is refused because `map` passes `addOf` no `TypeValue`, and `Additive` holds none.

This holds for any clause written at a parameter's own member that the parameter's provider holds through its chain, not only `TypeValue`:

```anthill
operation same(o: Ord, a: o.T, b: o.T) -> Bool requires PartialEq[o.T] = PartialEq.eq(a, b)
operation go() -> (Bool, Bool) =
  (same(Dictionary.instance[Ord[Int64]](), 2, 2),
   same(Dictionary.instance[Ord[Int64]](), 2, 3))                  -- (true, false)
```

Here `same` takes `PartialEq` at `Int64` from inside `o`'s provider. A clause written at another type is passed by the call, as `addOf`'s is. So is a named clause (`requires tv: TypeValue[x.T]`).

**A type member read as a value** (proposal 074 stage 6). A provider holds no types, so `x.T` read as a value, where `x`'s type leaves the member open, is a type read at run time: the call `TypeValue.type_value[x.T]()`, as a type parameter read as a value is (§5.4). It is a load error unless the operation writes `requires TypeValue[x.T]`. The clause is written, not inferred, even where `x`'s provider holds it: without their clauses, `numOf` and `addOf` above are each refused, naming `requires anthill.reflect.TypeValue[T = x.T]`. A member the receiver's type fixes is that type: `fixedOf(x: Num[Int64]) -> Type = x.T` reads `Int64`, with no clause. A member the type writes as a type parameter is that parameter, read as a value: in `rigidOf[X](x: Num[X]) -> Type requires TypeValue[X] = x.T`, `x.T` is `X`, and without the clause the read is refused naming `requires anthill.reflect.TypeValue[T = X]`. A clause can name only a parameter of the operation, so a member left open off anything else is refused, the refusal saying to hand the value to an operation that writes the clause at its parameter: off a lambda's binder (`l.map(lambda (y: Num) -> y.T)`), a `let` or `match` binder, and a field path (`k.s.T`), since a contract clause carries a single reference.

The reflect `provides()` rule in `typing.anthill` is provider-keyed — it joins on `SortProvidesInfo(sort_ref:)` — so it answers only for a self-providing carrier; the carrier's own question has a separate reflect spelling, `provision_carrier`, built on the `provision_carrier_of` builtin.

### 8.3 Rule Evaluation

The kernel's reasoning engine supports:

**Forward chaining (bottom-up):** When a new fact is asserted, the engine checks all rules whose body might be newly satisfiable. If a rule's body is fully satisfied, its head is derived as a new fact.

**Backward chaining (top-down):** Given a query `?- goal`, the engine searches for rules whose head unifies with the goal, then recursively proves the body terms.

**The clauses are tried in CLAUSE ORDER, facts first** (WI-20260911-SXZ3G): the clauses whose heads match a goal are tried in the order they were asserted, those with no body before those with one, so a relation's answers come in an order the program fixes — three facts declared `red`, `green`, `blue` answer in that order on every run, at a variable position as at a bound one. A sort's derived domain (§5.3) is tried in clause order alone inside each round of its generation: its order within one size is the derivation's, base constructors first. (The index the candidates are looked up in kept no order before, and the answers came in one that changed from run to run.)

**A search has two limits, its depth and its fuel** (WI-20261115-0WT09). A goal's *depth* is its NESTING: the query's goals are at depth 0, and a goal of the body of the clause that answers a goal at depth `d` is at `d + 1` — as is a goal a quantifier opens for one of its instances. Every other goal keeps its own depth: the two operands of a conjunction or a choice stand where the goal stood, as do the goals a builtin puts in its place and a goal lowered to a call of the relation it names, and a goal moved behind the others to wait is no deeper for it. So a conjunct's proof is never charged to the goals beside it: two walks of one list need the depth of one. A goal deeper than the search's depth limit (`--max-depth`, default 100) is not asked, and since a derivation that never ends opens clauses without end, the depth limit stops every such descent. A search's *fuel* is the number of steps it may take, counting every branch and the sub-search of each negation it decides (`--max-steps`); out of it, the search stops. A typed column's `apply_domain` dispatch to the `fill` its dictionary names (§5.3) is asked in the step that lowered it, so the dispatch costs no fuel as it costs no depth (WI-20261115-YR3N7); other lowerings — a predicate variable applied — take a step. The depth bounds how deep a proof goes, the fuel how much work a search does, which a shallow search can still make exponential: a rule that calls itself twice per level is as deep as its argument and takes twice as long at every level. A search cut by either limit is *incomplete*. Its answers are answers, but its end is not the claim that they were all: a negation over it is undecided, never a refutation, and a stream or relation over it raises `search_truncated(limit)` where it would have ended (§5.2), its `limit` naming the limit that cut it — `depth(max_depth)`, or `steps(max_steps)` where its fuel ran out. A carrier's `eq` decided in a closed sub-proof (below), and a search an operation's body runs, have budgets of their own and are not charged to the search that asked; one of them cut ends that search as cut at its depth limit, whichever of its own limits cut it.

**A query yields ANSWERS; a relation yields PROOFS** (WI-FFPGD). Backward chaining enumerates *proofs*, and one answer can have many: a body variable written `?` is **existential**, so `rule tagged(?t) :- check(t: ?t, witness: ?)` over three `check` rows two of which agree on `t` is proved three ways and answers **twice**. A query's result is therefore projected onto the query's own goals — two proofs agreeing on every query variable are ONE solution, however differently they were derived, and two disagreeing anywhere in the query are two, however much of the proof they share. The projection is over the whole goal **vector**, not any one goal: `a(?x), b(?y)` over two facts each still has four answers. A **query** variable is part of the answer however it is spelled, `?` included — the caller can read its binding, so it distinguishes.

Two cases deliberately do **not** collapse, both fail-open (a duplicate answer, never a lost one): a solution whose substitution *bears an opaque* anywhere — a closure, a stream, a `Map`/`Cell` handle, or one nested inside a tuple or entity — since such a value has no structural fingerprint and two genuinely distinct external rows would key alike; and a goal with an opaque spliced into it directly, which no scan of the substitution can see.

The other face is the **relation** (proposal 052): `Relation[T]` is an unordered **bag** whose multiplicity is the number of proofs — `union(r, r)` yields each row twice, a zero-column membership relation counts its derivations, and `Relation.set` is the explicit operator that collapses them. A head slot every clause fills with a constant is no column, and each clause's constant restricts that clause alone: over `rule mixed(1, ?y) :- ?y <=> 10` and `rule mixed(2, ?y) :- ?y <=> 20`, `mixed` has two rows. Relation consumption takes the resolver's stream as-is and is not projected. The two faces ask different questions of one engine, and each says which at its entry point.

A clause that waits on the caller is asked again, alone. A clause whose body puts to an unbound variable of the caller a question only the caller's binding answers — `nonvar`, `ground`, the call of a predicate variable — does not run while the variable is unbound. Once the goal's other clauses have answered, the goal is asked again of that clause alone, after the caller's remaining goals, each such clause on its own; the clauses that answered are not asked again, so each proof is yielded once. If the caller has bound the variable by then, the clause runs. If nothing binds it, the clause's answer is conditional on its body: over `fact ans(v: 5)`, `rule inner(?x) :- ans(v: ?x)` and `rule inner(?x) :- nonvar(?x), ans(v: ?x)`, the query `inner(?x)` answers `?x = 5`, and conditionally `nonvar(?x), ans(v: ?x)`.

**Unification:** Standard first-order unification. `Var` terms unify with any term of the same type. `Fn` terms unify if their names match and all arguments unify pairwise. Its user-facing surface operator is `<=>` (see below).

**Equality: test vs. bind, structural vs. semantic** (proposals 049 + 051). Equality-shaped notions differ on two axes — *test* (compare, never bind) vs. *bind* (unify), and *structural* (raw term structure) vs. *semantic* (the carrier's `Eq` instance) — and the language gives each cell its own operator:

|                | test (no binding)  | bind (unify) |
|----------------|--------------------|--------------|
| **structural** | `===` (`struct_eq`) | `<=>` (`unify`) |
| **semantic**   | `=` / `eq`         | E-unification *(future engine)* |

- **`=` — the semantic equality *test*** (`PartialEq.eq`, a dispatched operation returning `Bool`). It evaluates both operands (*An operation application in a rule body is a computation*, below) and compares them **through the carrier's `PartialEq` instance** (WI-616): a carrier's own `eq`, its member or a provision's binding, decides, identical operands included, unless the carrier provides `Eq` unconditionally, whose law `eq_refl` makes identical operands equal. The law is the call's, read at the instance it is typed at: `some(pt(x: 1)) = some(pt(x: 1))` holds by it where `Pt` provides `Eq`, and an operation with type parameters of its own bound as a carrier's `eq` keeps it at an equality call at that carrier, not at a call of the operation by its own name. Structurally identical operands of a carrier with no `eq` of its own are equal by reflexivity — `Set` and `Map` are the first non-structural instances (`eq({1,2}, {2,1})` holds: membership equality, decided by `Set`'s provider — a set literal is a `HashSet`, and `=` at two `Set` values is `Set.sameElements`, dispatched on the first). A scalar carrier supplies its own `eq` — `Int64`, `String`, `Bool` and `BigInt` compare two literals, `Float` by IEEE `==` — and a symbol's and a type's `eq` is identity (`===`); a typed call is the call of that member. **An equality no type reached is an error where it runs** (WI-20261105-CBRD2): a `PartialEq.eq` the typer chose no member for — a goal built at run time by host code, or one a library operation assembles untyped — is not compared by its operands' values, at any carrier, `Int64` and `String` included. The resolver leaves the goal residual and records the error, and the interpreter raises it; each says to write `===` for structural equality. A written query is typed where it is read, and a rule body's `=` at load, so neither reaches it. A composite with no `eq` of its own is given one by its derived equality (below). **Partial vs. total (proposal library/004, WI-644):** `eq`/`neq` live on the base **`PartialEq`** spec — a plain `Bool` test with *no* reflexivity law. **`Eq`** `provides PartialEq[T = T]` — a conversion, so it is a chain entry AND a derivation (WI-1110: it was `requires PartialEq` until the two clauses were told apart, and a carrier writing `provides Eq[X]` now gets `provides PartialEq[X]` derived rather than writing it, under the provision's own conditions — WI-20261121-TV0PA) — and adds the checked law `eq_refl: eq(?a,?a) <=> true`; requiring `Eq[T]` (what `Set`/`Map` keys, dedup and sort demand) means "a *lawful*, reflexive equality." IEEE **`Float` provides only `PartialEq`** (plus the witnessed `NonEq`) — `eq(nan, nan)` is *false* (IEEE), and `Float` cannot discharge `eq_refl`; the wrapper `TotalFloat` provides the lawful `Eq` (it is **not** `Ord` — a functional total float order needs host support). So the interpreter, resolver, and C++ codegen all agree on `Float` (IEEE), while `nan === nan` (`struct_eq`) stays structurally true. **That requirement is enforced where a container type is written**: instantiating a sort that `requires Eq` or `requires Hash` at a parameter with a type that does not provide that spec is a **load error** — `Map[K = Float]` / `Set[T = Float]` are refused *wherever the type is written* (an entity field, an operation parameter or return type, a `const`'s type, a sort alias, a body `let` annotation, a typed lambda binder, a binding value inside a `requires`/`provides` clause, and nested inside any of those), naming the sort, the parameter, the type and the required spec; `Map[K = TotalFloat]` / `Map[K = Int64]` load. The refusal is positive: the key type as written must provide `Eq`, so `Map[K = OpRef]` and `Set[T = Function[A = Int64, B = Int64]]` are refused as `Map[K = Float]` is. `Hash` provides `Eq` and adds `hash(x: T) -> Int64`, equal values hashing alike. `Map` requires `Hash[T = K]`: a map keeps the instance `Map.empty()` is handed, reads a tuple key at the labels `K` names, and compares a key through `eq` only with the stored keys of equal hash. `Hash` is derived where `Eq` is structural; a sort that writes its own `eq` writes its `hash` beside it, or is no key: over a `Pt` whose `eq` and `hash` read `x` alone, `pt(1, 2)` and `pt(1, 9)` are one key. It is decided at the whole written key, so a key whose unlawfulness is in its argument is refused too: `Map[K = List[T = Float]]` and `Set[T = Option[T = Float]]` are load errors naming the whole key, while `Map[K = List[T = Int64]]` loads. A tuple provides `Eq` when each of its components' types does, and `()` always does, so `Map[K = (Int64, Bool)]` loads and `Map[K = (a: Float)]` is refused. A `Symbol` provides `Eq`, its equality being identity; a `Term` provides `PartialEq` and not `Eq`: two terms are equal when they are the same structure, and two that are `Float`s compare as `Float.eq` does, so `as_term(nan) = as_term(nan)` is false. A tuple provides `PartialEq` when each of its components' types does, through a derived `eq` that compares the components through their own members. Its dictionary holds one per component and is passed as any dictionary is: over a `Pt` whose `eq` compares `x` alone, `(pt(1, 2), 3) = (pt(1, 9), 3)` holds, and so does `same((pt(1, 2), 3), (pt(1, 9), 3))` under `same[A](a: A, b: A) requires PartialEq[T = A]`. A type parameter written as the key is not checked where it is written. A key with a type parameter as a part is judged at its other parts, as if the parameter provided `Eq` and the declarations the key is written in held their `requires`: no type for the parameter can make `Set[T = (a: F, b: Float)]` or `Set[T = Pair[A = F, B = Float]]` lawful, so they are refused, and `Set[T = (a: F, b: Int64)]` loads. A projection written as the key is read as the type it stands for: `Set[T = x.E]` is judged at the member the declared type of `x` — a parameter of the operation the key is written in — fixes, so it is refused over `x: Leaf[E = Float]` and loads over `x: Leaf[E = Int64]`; `P.Key` is judged at what the `requires` bounding `P` fixes, and `MemStore.Key` at what `MemStore`'s provision does. Where nothing fixes the member, the projection is such a part, as a type parameter is. A projection that does not read where the key is written — off a binder of a body, or naming a member nothing declares — is refused: its key cannot be judged. **A composite DERIVES its classification, both ways** (WI-664 / WI-1098): an entity or named tuple whose fields are all lawful is a `Total` composite and the loader asserts `provides PartialEq` + `provides Eq` for it, so `List.contains(colours, red)` discharges its `requires Eq[T]` with no provision line written — before this, such a program loaded clean and died inside the evaluator at the first requirement it reached. One whose field reaches an IEEE `Float` is `Partial` and gets `provides PartialEq` + `provides NonEq` instead where every field's equality is decided, which is what makes a user `provides Eq[Point]` over a `Float` composite a load error (`Eq` ⊥ `NonEq`). The two are one fixpoint over the field-reference graph, so a *recursive* composite (`node(l: Tree, r: Tree)`) is classified too, and a lawful-`Eq` **boundary** — a carrier whose `eq` is dispatched, `TotalFloat` being the shipped one — is neither classified nor overwritten: its `eq` is the author's. A **parametric** sort derives its equality *conditionally* (WI-20260918-CKD4J): `List`, `Option`, a user `Box[T]` get `provides PartialEq[S] :- PartialEq[T]` and `provides Eq[S] :- Eq[T]` over the parameters their fields mention, so `List[Int64]` is lawful and `List[Float]` is not — an unconditional claim would make it lawful. A composite whose field is a parametric sort at concrete arguments (`holder(o: Option[T = Int64])`) is decided through that sort's conditions at those arguments, so it is `Eq` exactly when they are. A composite that is itself a **witness** of another sort's equality is not thereby given one of its own, nor denied one: its provision `PartialEq[T = Other]` or `Eq[T = Other]` is about `Other`'s values, and its own values derive theirs as any composite's do, whichever of the two it writes, and `Eq` ⊥ `NonEq` is judged at its own values: a `W` with a `Float` field that witnesses `Other`'s `Eq` derives `PartialEq` and `NonEq` for itself, where it was refused as providing both (WI-20261126-DHB0C). Read as its own, `W provides PartialEq[T = Other, eq = W.oeq]` left `W` with no equality — `eq(w(n: 1), w(n: 2))` refused — while writing `provides Eq[T = Other]` beside it gave `W` one, through a `Hash` the derivation then read `W` as owed. A field of a sort whose equality a **witness** gives is decided by the witness's provision as by the sort's own (WI-20261121-DBR8V): beside `sort W { provides Eq[T = C]; operation eq(…) }`, `d(c: C)` derives `Eq` and compares `c` through `W.eq`, and a `Float` inside `C` does not make `D` `Partial`, `C`'s `eq` being the witness's. A witness at a parametric sort is read through its binding: `W2 provides Eq[T = Box[T = A]] :- Eq[T = A]` decides a field `Box[T = X]` under `Eq[X]`, and what `W2` requires of `A` it requires of `X`. A witness at one application (`provides Eq[T = Box[T = Int64]]`), one whose condition is over anything but the parameters its binding names, or one writing the spec at several carriers under a condition, leaves the field undecided, and the holder derives nothing. A sort with a field whose equality nothing decides — a function, a parameter its type leaves unwritten, a higher-kinded parameter applied (`xs: F[T = A]`), a sort whose `eq` is declared and not implemented (`Map`) — derives nothing; a field typed by a tuple, or by a sort applied to one (`List[T = (String, String)]`), derives through the tuple's instance. Each composite given `PartialEq` is also given the `eq` member a program would write: it compares the constructors, then each field through the `eq` the field's type supplies — a known type's own (`box(p: pt(1, 2)) = box(p: pt(1, 9))` holds where `Pt`'s `eq` compares `x` alone), a parameter's through its dictionary, a recursive composite's by calling itself. A composite whose every field compares by structure is compared by `===`, the same answer. Writing the provision by hand stays legal and is not duplicated — the derivation skips a carrier that already provides for its own values (`Pair` writes its own) — and a provision written with no `eq` is given the derived member: over a `Color` that writes `provides Eq[T = Color]` and no `eq`, `Green = Red` calls it. One that cannot be given it is refused: a field whose equality nothing decides (`h(f: (x: Int64) -> Int64)`), a field typed by a parameter the provision states no condition for (`provides PartialEq[T = Bx[T = T]]` over `bx(v: T)`, which needs `:- PartialEq[T]`), or one conditioned at another spec than `PartialEq` (`provides Eq[Self] :- Eq[T]` over `bx(v: T)`, whose member's frame holds an `Eq[T]` and no `PartialEq[T]`). And so is a **witness** whose equality no `eq` answers (`EqualityReachesNoEq`, WI-20261121-TV0PA): `sort W { provides Eq[T = C] }` with no `eq` of `W`'s speaks for `C`, so `C` derives none, and a comparison of two `C`s would reach no member — it used to load and die at the first one. The `NonEq` half is mirrored: a composite whose `Float` sits in a field type's **arguments** (`holder(o: Option[T = Float])`, `hp(p: Pair[A = Float, B = Int64])`) is `Partial` like one holding a `Float` directly, and a parametric sort's `eq` compares a field typed by its parameter through the parameter's `eq`, so `eq(some(nan), some(nan))` is false. A parametric sort also derives the conditional `NonEq` row itself (WI-20260919-9KYPA): `provides NonEq[List] :- NonEq[T]`, **one clause per parameter** — a conjunction decides `Eq` (*every* argument lawful), a disjunction decides `NonEq` (*any* argument unlawful) — each clause also carrying the `PartialEq` conditions that `NonEq requires PartialEq` obliges it to. Only a carrier whose conditional `Eq` was *derived* is mirrored; one that writes its own (`Pair`) is not, since its `eq` is the author's and may be total at an argument its clause declines to claim. Consequently `Eq` ⊥ `NonEq` now admits a **conditional pair** at one carrier — the two hold at different arguments — while an unconditional claim on either side still contradicts the other. A non-parametric boundary still shields (`some(TotalFloat(nan))` equals itself). A `Partial` composite's `PartialEq` is visible to the typer, so `requires PartialEq[X]` at it loads. `=` **never binds** a logical variable: `eq(7, ?p.x)` succeeds once `?p.x` reduces, but `eq(?v, ?p.x)` does **not** bind `?v` (a flex `=` that is never discharged is carried as an undischarged residual, not counted as a solution — WI-519). Use `=` for body-goal tests, operation contracts (`ensures eq(result.balance, …)`), and constraints — a postcondition must *test*, never bind. `neq` (`!=`) pairs with it: `neq(a,b) <=> not(eq(a,b))`, the negation of the *dispatched* equality. (Ordering mirrors this, and since **WI-1109** it has THREE floors rather than two — `gt`/`lt`/`gte`/`lte` are the base **`PartialOrd`** surface, IEEE-partial for `Float`; `compare` and the order laws live on **`WeakOrd`**, which `requires Eq, PartialOrd` and is TOTAL but whose kernel may be strictly *coarser* than `Eq`, so it partitions a carrier into equivalence classes; and **`Ord`** adds only the converse law — `compare(a,b) = 0` implies `eq(a,b)` — making the kernel exactly `Eq`. `Ord provides WeakOrd`, so a carrier writes one provision and the loader derives the floor below; since **WI-1110** that clause is `Ord`'s *whole* content — a spec's `provides` is a chain entry as well as a derivation, so `WeakOrd`'s `requires Eq, PartialOrd` reach the carrier through it and `Ord` restates neither (§5.1). The practical consequence is stated at `sortedset.anthill`: a `SortedSet` keyed by a `WeakOrd` that is not an `Ord` stores CLASSES — it collapses members that compare equal, and its `union` keeps the left operand's representative, so it is not commutative. Requiring `Ord` is what buys a set of elements.)
- **`!=` — the semantic inequality test** (`PartialEq.neq`). Its body in `PartialEq` is `Bool.not(eq(a, b))`, and no carrier supplies its own (below), so `a != b` is the negation of the carrier's `eq` at every carrier: `nan != nan` is true. A call runs the body with the carrier's dictionary. A goal is read as `not(eq(a, b))`, at the `eq` the body calls: the member of the dictionary the goal was typed at, the `eq` its requirement holds where it was deferred to one (a contract's `neq` at an operation's type parameter), and, where it was typed at no instance (a goal built by hand), an equality no type reached — the error above. It has the verdicts of `eq`: in a proof of `wrap(x: Int64)`'s contract, `x != 1` is undecided and `x != x` is false, as `x = x` is true there; at `x: Float`, which provides no `Eq`, `x = x` and `x != x` are both undecided.
- **`===` — the structural identity *test*** (`anthill.kernel.struct_eq`, a resolver builtin; WI-615). Total, carrier-agnostic, **never dispatches**, and needs **no `Eq` instance**: it answers "are these two values literally the same structure" for every value (opaque handles compare by identity). Two membership-equal sets in different spellings are `=` but not `===`. Use it for term/symbol/reflected-structure identity — comparisons that must not suddenly depend on a carrier's custom equality. It is also the equation a rule solves through a call's body: `append(?a, [3]) === [1, 3]` answers `?a = [1]`, the call that cannot run yet split into its arms. A `=` is split so only where its `eq` is `===` itself — at `Int64`, `BigInt`, `String` and `Bool`, which compare two literals, and at `Type` and `Symbol` — so a `Bool` condition `member(?x, l)` enumerates `?x`. At any other carrier, `Float` included, a `=` waits for its arguments, as does a three-place equality, whose third place is its verdict. Being a *test*, it is **not a defining connective**, and a **`lhs === rhs` rule with no body goals is refused at load** (WI-1090) naming `<=>` as the substitute — a `fact lhs === rhs` too, a fact being a bodyless rule (§6.1), and a rule whose only goal was a folded `Spec[T]` bound, that guard being a bound rather than a goal: the builtin answers every `===` goal itself, so no clause of it is ever consulted, `@[simp]` never fires it (the normalizer reads the `<=>` equations), and its subject would be left naming no callable. A rule with a real **body goal** is untouched — that is not an equation (§8.3) but an ordinary law about the operator, and `totalfloat.anthill` writes one (`rule eq(?a, ?b) :- ?a === ?b`). Being carrier-agnostic, `===` is also **not shadowable**, on the same rule and for the same reason as `<=>` below: a namespace declaring its own `struct_eq` does not capture the operator, and only a *written* `struct_eq(a, b)` call reaches such a declaration. **`=` is held to the defining rule too** (WI-888): it is the other half of the test column, so a bodyless `=` head is refused too, and for the same reason rather than a second one. The two refusals *replace* different things and their messages differ accordingly — a `===` head was silently useless, an `=` head fired — so the `=` message names the substitute spelling and withholds the "give it a body goal" remedy, a guarded `=` equation being a **different**, conditional rule rather than the same one (§5.3, WI-20260820-8RJK8) — not a dead one, but one that fires only where its guard is proved.
- **`!==` — the structural inequality *test*** (`anthill.kernel.struct_neq`). The negation of `===` wherever `===` decides (`nan !== nan` is false, while `nan != nan` is true), and undecided wherever `===` is: `?x !== 1` with `?x` unbound waits for `?x`, and is a conditional answer if nothing binds it. It follows `===`'s two rules above: a `lhs !== rhs` rule or fact with no body goals is refused at load naming `<=>`, and a namespace declaring its own `struct_neq` does not capture the operator.
- **`<=>` — structural *unification*** (`anthill.kernel.unify`, a resolver primitive). It binds via a substitution effect on the resolver frame: `?v <=> ?p.x` binds `?v` to the projected value; `some(?x) <=> some(3)` binds `?x ↦ 3`. It is **occurs-checked** (`?v <=> f(?v)` is a loud failure, never a cyclic term), **symmetric** (either side may be the variable side), and **structural-only — it never dispatches**. Its operands are **evaluated first** (proposal 068 §1.1, WI-20260926-K4JGC): every operation application in them, at any depth, is replaced by its value, and the unification is structural over what is left — "never dispatches" is about the comparison, not the operands. `?v <=> box(v: C.tag(red()))` binds `?v = box(v: 1)`. A call that cannot run yet is **never bound as data**: where a binding would hold it, it becomes a fresh variable and a pending equation `unify(?t, call)` that joins the goals and runs once its arguments are bound — `?v <=> box(v: C.tag(?c))` binds `?v = box(v: ?t)`, a conditional answer until something binds `?c`. A mismatch anywhere still fails definitely, and two identical stuck calls unify by reflexivity. It is the connective of equational rule heads — the **only** one, §5.3 — and the substrate of `let`. Because it never dispatches, it is also **not shadowable**: a namespace that declares its own `unify` does not capture the operator, so a `<=>` written there still means this primitive (WI-888; `anthill.reflect` declares one, for the term-level face below). Only a *written* `unify(a, b, kb)` call reaches such a declaration. `=` is deliberately the opposite — a carrier's own `eq` **is** meant to override it. That override is a **member** under a provision; a *free-standing* `operation eq(…)` is not one — it declares an unrelated operation of the same spelling, which since WI-20260825-KD9SW **loads** (§5.1) and captures no operator, because `=` names `..anthill.prelude.PartialEq.eq` outright.

**Declaring a non-structural `Eq` instance.** A carrier declares the instance with `provides Eq[T = <Carrier>]` and supplies its own operation short-named `eq` (the same short-name override convention as every spec-op dispatch), backed by relational rules — see `Set.eq` / `Map.eq` in the prelude. Dispatch reads the operand's head at resolution and proves the carrier's `eq` in a closed sub-proof, three-way honest:

- Only **fully ground** operand pairs dispatch — `=` never binds, so a compare containing an unbound variable *suspends* (undecided) rather than proving-by-binding or deciding structurally.
- A carrier's own `eq` inside a composite is reached through the composite's: `some({1,2}) = some({2,1})` compares the sets by `HashSet`'s `eq`. One inside a value with no `eq` of its own still suspends; a tuple's components are compared each by these rules.
- The sub-proof is bounded; a compare too large for the budget degrades to *undecided*, never to a wrong verdict.
- Caveats: write relational base cases with a **body** or on a helper op — a bodyless 2-ary rule whose head is short-named `eq` is currently classified as an equational law and never fires at resolution (WI-627). Supply `eq` only: `neq`/`!=` is the negation of the dispatched `eq`, its body in `PartialEq`, so an own `neq` member is never consulted — and since **WI-1125** a carrier that supplies one is a **load error** (`CarrierSuppliesNeq`), through any of the three supply routes (own member, `fact PartialEq[T = C, neq = …]`, witness sort) and whether or not it also supplies an `eq`. It was accepted and ignored before: with no `eq` beside it the equality answered *structurally*, against the very inequality the carrier had written, at all four `prove_from_gamma` consumers and in the interpreter; with an `eq` beside it the `eq` decided (correctly — it is the authority the law names) and the `neq` was dead text that could only disagree, which nothing checked and nothing can, since `∀a,b. neq(a,b) = not(eq(a,b))` is not decidable at load. Refusing the member makes that disagreement unrepresentable rather than partially checked. The repair is the same equality one member over: `operation neq(a, b) = false` is `operation eq(a, b) = true`. A **spec** declaring the family for its own type parameter (`sort MyEq { sort T = ?; operation neq(a: T, b: T) -> Bool }`) is a declaration, not a carrier override, and is untouched. And the instance dispatches at **SLD resolution** — an *evaluated* operation body reaches it through the typeclass dispatch machinery, while the interpreter's raw `eq` fallback is still the structural compare pending the SLD→eval bridge (WI-625).
- **Closed by the load that defines the carrier (WI-20261006-SZKV7).** What decides a composite's equality — who supplies its `eq`, and which provisions of `PartialEq`, `Eq` and `NonEq` are about it — is fixed by the load that defines the composite. That load **derives** the equality from what it finds: where no `eq` is supplied, from the fields (`Eq` if every field is, `NonEq` if one reaches a `Float`, conditionally on its arguments for a parametric sort), and nothing at all for a sort a provision already speaks for — a provision being about the sort it binds to the spec's type-var (`T`: each of `PartialEq`, `Eq` and `NonEq` has one), so that a witness writing `Eq` alone speaks for its carrier (WI-20261121-TV0PA); it derives the same for every composite holding it, and resolves every call against the result. Those readings are negations — nothing supplies an `eq`, nothing speaks for the sort — sound within one load and false across loads. So a **later** `load_all` into the same KB may change **neither** for a composite an earlier load defined: it may not supply an `eq` for it (as a member of the sort, as a member of a witness — a new one or one the earlier load declared — or by a binding), may not add a provision of the three specs about it that it does not already have, with or without an `eq` and for whichever instantiation, and may not attach a condition to one it has — conditions being filed per provider and spec, a clause a later load adds to an earlier load's witness counts for every sort that witness provides for. Any of them is a **load error** (`EqualityOfEarlierSort`), decided by comparing the two with what the previous load left recorded; `KB.loaded` is such a load. One `load_all` over both sources is accepted and unchanged, the derivation seeing everything at once; a later load supplies the equality of its **own** sorts as any load does; and a source an earlier load accepted may be presented again. So may a provision the sort already has: the same spec at the same instantiation, under the same conditions and binding the same `eq` if it binds one, written again by a later load adds nothing and changes nothing the earlier load read — whether that load wrote the provision or derived it (WI-20261102-YX17K). The comparison is of what decides the equality, not of who wrote it. What the earlier load did about the sort's equality does not enter — derived it, wrote it, or left it alone: in the last case too `=` over the sort's values was structural, and a late `eq` changes that for every rule already loaded. Nor does it matter whether that load succeeded: a sort defined by a load that failed for another reason is held like any other. A load refused by this rule does not unwind, so the knowledge base it leaves behind is refused again by any later load until it is repaired or discarded (`KB.loaded` discards). **What the rule does not cover:** it is about composites, the sorts a load derives equality for — an `eq` for an abstract sort, which is what a host's bindings do for the primitives, may arrive in any load, and a composite holding such a sort may then have an equality derived for it; and it is about WHO supplies an `eq` and which provisions exist, not what a supplier computes or what shape the sort has — an operation or a sort declared again by a later load is a redeclaration, with its own rules. Measured before the refusal, `reading(v: Float)` loaded and then a witness sort's `eq … = true` for it left the KB providing both `NonEq` and `Eq` for the one type, and `eq(reading(1.5), reading(2.5))` answered **false** where one load of the two sources answers **true**. It is refused rather than repaired because an earlier load's facts are not a later load's to change: taking the derived rows back would mean re-deriving every dependent and re-resolving every call that read them.
- **A sealed load's declarations are not made again (WI-20261009-4ZRTG).** A load can be **sealed** when it ends. A later load into the same knowledge base may then not declare an operation, a const, a type (`sort`, `enum`) or an entity that the sealed load declared: it is given the refusal one load of both sources gives — an operation or a const declared more than once in its scope, a type declared more than once — with the sealed load's site named first. The declared-once rules are otherwise judged per load, so that a source may be presented again; a seal is what carries them across. **Behind a seal there is no presenting again**: every later declaration of a sealed name is a second one, the sealed source itself included. A declaration presented again is not skipped — it is loaded again, and although an identical ground fact merges with the first, a record that mentions a type parameter is stored a second time under fresh variables and every rule is stored again; a knowledge base holding two operation records for one operation is what "declared once" excludes. (So a standard library handed to the loader as program files beside the sealed one is refused, as one load of both refuses it.) A NEW name written into a sealed scope (an operation added under a library sort's namespace) is not a redeclaration; it is a secondary entry, with that rule's own limits. **Nor may a later load give a sealed sort an operation of its name** (WI-20261022-7EXEY; user, 2026-10-22): an `operation` declared under the name of a sort the sealed load declared, in that sort's scope, is refused when the sort has no constructor of its name (`OperationBesideASealedType`). One load may hold such a pair, and its type is then named by a type face (§4.4); the sealed load named the sort without one, so every type it wrote under the name would stop being the type the later load names. Measured before this rule: `operation Cell(…)` declared in `anthill.prelude` by a program left an ordinary cell program refused, `Cell[V = Int64]` "not `Modifiable`". The other order is accepted — a later sort beside a sealed operation, or a later operation beside a sealed constructor — because every sealed term then reads as it did: the sealed load wrote the name only as the operation, or already named its type by its face. So are one load of both sources, and two loads with nothing sealed, where the earlier load's stored terms are not protected (a `requires S[…]` it stored names `S` plainly, and reads as the call once the later load pairs it). **The seal is explicit.** A load nothing sealed is not protected: a later load may declare its names again, and a source may be presented to it again, as before — `KB.loaded` among them, whose callers gate a candidate on the record of what it declared. Measured before the seal, with the standard library loaded first: a file that declared `anthill.prelude.Option.isEmpty` again loaded clean and ITS body was the one every library caller reached, and a file that declared `enum Trust` again added a variant to a closed type; one load of both refuses each. *Who seals:* the reference implementation seals the standard library's load wherever it loads one before a program — its CLI, `anthill-todo` and a generated Rust bundle (WI-20261009-AN6CQ, below) — and so do its test recipes, so that a test's file is judged as the product judges a program. *Not covered:* a `const` and an alias declared again, which one load of both sources accepts as well.
- **A sealed load's bodies are typed once (WI-20261010-9BKZ4).** The operation bodies, the written rule bodies and the const values of a sealed load are typed by that load, and not again. One load over two sources types every body with both in view, so the second source can reach into the first's bodies; a load made after a seal cannot, and each way it could is a **load error** (`ChangesSealedCode`) rather than a silent difference from the one load. *A `@[simp]` rule that reaches a sealed body.* A `@[simp]` equation fires where a body is typed (§5.3), so a later rule whose left-hand side matches a call in a sealed operation's body, or in a sealed const's value, would rewrite it in one load; after a seal it is refused, naming the rule's head and the sealed operation or const. The test is exact — each sealed body that calls or constructs the head is typed once more, and one that comes back rewritten, or that no longer types, is the finding — so a rule over a sealed operation that matches no sealed call loads: `rule fact_monotonicity(Mine) <=> …` for a sort of the program's own is one. A **dot rule** cannot be asked that way, a stored body holding no dot call any more; it is refused when it is written for a sealed sort's members. *A provision that changes who answers a sealed dispatch.* An unselected dispatch is answered over every provision loaded (§8.7, *Instance coherence*), and a sealed body is a call site already answered. A later provision is judged when **all its elements are a sealed load's** — the spec; every type its head mentions, an alias read as what it stands for; and its carrier where that is not in the head, a spec dispatched by its receiver having its provider for carrier. It is then refused when it is written *into* a sealed sort beside a provision of the spec that sort already makes there (the two read as one candidate, and one load of both meets the tie between their members); when, at its own head, the unselected answer over the sealed provisions is not the answer over all of them — it is strictly more specific than the sealed one, or it ties with it where no default arbitrates; or when it **overlaps** a sealed provision with neither the more specific — `Desc[T = Pair[A = Leaf, B = B]]` beside `Desc[T = Pair[A = A, B = Leaf]]` — the two tying at the types both describe (refused on the overlap itself, which is stricter than one load: that objects only at a call that meets the tie). A provision with a type of the later load's own among its elements answers no goal a sealed body can write, and loads — a more specific one included; it reaches a sealed generic body through the dictionary that body's caller passes, as an override of a spec's default does. A second provider that leaves the unselected answer where it was — a named instance beside the carrier's own provision, `ByLength provides Ord[T = String]` — loads, and the calls that name it select it; so does a spec of the later load's that *converts* to a sealed one (`provides Additive[T = T]` at its own parameter), which provides at no type. *An operation added to a sealed scope under a name a sealed body reads* was refused already, sealed or not, by the capture rule (§5.2, proposal 059 R4). *A clause that changes how a sealed relation's columns read.* A goal on a relation reads its columns from its clauses (§5.3), so a later clause on a relation a sealed load wrote could change what the sealed bodies that goal on it read; it is refused where the relation's columns over every clause are not those over the sealed load's clauses alone — `fact tagged("a")` beside a sealed `tagged` whose column is an `Int64`, which leaves the column of some type and a sealed reader handing it to an `Int64` parameter. A clause at the columns' own types adds rows and loads. *An effect row written at a sealed spec's member.* A parameter of a higher-kinded parameter is an effect row by use (§5.2), and a sealed load's bodies and provisions were checked with the kinds its own uses gave. An operation that a later load adds to a sealed spec's scope, and that writes an effect row at a member the sealed load read as a type, is refused: `namespace anthill.prelude.Monad` with `operation weird[A](m: M[T = {}]) -> Int64 = 0`. Writing an effect row where the sealed spec already has one loads (`M[T = A, E = {}]` added under `anthill.prelude.DelayMonad`). **The refusal is of the knowledge base, not of one load**: a refused load does not unwind, and every load made after it is refused for the same rule or provision. **Typed once is not never**: a load sealed without having run its typer has its declarations sealed and its bodies typed by the next typer run. Measured before this rule, a library file sealed with the standard library and then a program, against one load of both: the program's `@[simp]` rule over a library operation rewrote the library bodies calling it in both; its provision of a library spec at library types, more specific than the library's own, answered every call in one load and in two answered neither the library's call nor the program's own, only a call through a generic body. **The seal is explicit**, as above: with nothing sealed every body is typed at every load, and an unsealed earlier load's bodies follow what a later load adds. *Not covered:* a sealed load's own *guarded* `@[simp]` equation fires where its guard is provable when a body is typed, and a later load's facts can make it provable — one load of both rewrites the sealed body and nothing here looks for it; a type no source declares is in no seal, so a provision whose head mentions one is taken for the later load's. A sealed load's **derived** clauses — the induction axioms, the derived provisions — have no source to be known by and are typed at every load, which costs time and skips nothing.
- **The standard library is an earlier load than a program, and a sealed one (WI-20261009-AN6CQ).** The standard library — with the host bindings of the implementation that runs it — is loaded FIRST and on its own, that load is **sealed**, and the files a program is made of are a **later** load. So the three rules above hold of every program, not only of one loaded into a running knowledge base. A program may not supply the `eq` of a composite the standard library defines (`List`, `Option`, `Pair`, …), and may not add, or attach a condition to, a provision of `PartialEq`, `Eq` or `NonEq` about one; a program that wants its own equality over such values declares a sort of its own that holds them and says what equality THAT sort has. It may not declare a library operation, const or type again — a new name written into a library scope is still the secondary entry it was. And it may not reach into a library body: with a `@[simp]` rule that would rewrite one, or with a provision of a library spec at library types that changes who answers a dispatch written there. The standard library's sorts with no constructors (`Map`, `Set`) are outside the first rule, as every abstract sort is. Before this, what a file was held to depended on how it reached the loader: handed over together with the library, a file that supplied an `eq` for `List` loaded and a `@[simp]` rule over a library operation rewrote the library's bodies, and each was refused where the file was loaded after the library; measured over the reference implementation's own suites, one fixture in 7 951 tests was a program of the first kind. A loader may still be handed any set of sources in ONE call. That is how the library's own files are loaded together, and one call over a library and further files is the library's load, with those files part of it and judged as part of it — which is what the reference CLI's `--no-stdlib` makes of a library named on the command line. *Status:* the Rust implementation's CLI, `anthill-todo` and generated Rust bundle load this way (`load::load_program`); the Scala loader provides the same order and explicit declaration seal through `Loader.loadProgram`, and closes a composite's recorded equality suppliers and provisions across loads (WI-20261009-S723J). Scala has no equality derivation or operation-body typer, simplifier, member dispatch or provision dictionaries; the sealed-body verdicts therefore have no executable counterpart there.

**`let ?v = expr`** is directed sugar for **`?v <=> expr`** — one primitive, two surfaces: `<=>` for symmetric equations, `let` for introducing a named binding in a goal sequence. (`:=` is *not* this — it is reserved for the mutable-cell `Cell.set`, `c := v`, which overwrites state rather than binding a logical variable once.)

**An operation application in a rule body is a computation, at any depth** (proposal 068 §1, WI-20260926-K4JGC). Under an entity constructor, a tuple, a collection literal, or as the argument of a goal, `C.tag(red())` denotes its value exactly as it does in an operation body, and `box(v: 1)` is data. ONE evaluation strategy serves every consumer that reads a value — `<=>`, `=` / `neq`, `===`, the comparisons, the arithmetic relations, and a goal's arguments before its head is matched: evaluate strictly, arguments first, until what is left is a variable or a STUCK call, then work structurally. So `box(v: C.tag(red())) = box(v: 1)` holds, `p(C.tag(red()))` meets `fact p(1)` as `p(1)`, and `1 + 2` computes wherever it is written. A call that did not produce a value is in one of four states, and no consumer compares it as data:

- **BLOCKED** (blocked by a variable; called SUSPENDED until 2026-11-29) — its evaluation reads an unbound variable: it matches on it, compares it, computes with it, hands it to a host function (one of the default kind — below), branches on it, dispatches on its carrier, calls through it, or needs a dictionary its type has not decided yet. An unbound variable that an argument holds and the evaluation only passes along does not block it: `List.splitFirst(cons(head: f(), tail: ?t))` is `some(pair(f(), ?t))`, and `List.insert(nil(), ?r)` is `[?r]`. The goal waits, and is asked again as soon as one of its variables is bound, before the goals that are ready, so a check that waits on a variable a generator binds prunes the generator at that binding. Left over, the answer is conditional.
- **UNREDUCED** — no implementation is reachable (none of any kind, or a body-less spec operation whose ground carrier no provider supplies): the comparison is **undecided** (`UnknownCause::Unreduced`), never false, and `not(...)` over it proves nothing. The goal is PARKED: kept behind its siblings, so a sibling that fails still refutes the clause, and never asked again — unless another call in it still waits on a variable, since that call may yet turn out ABSENT or raise (`Int64.div(1, ?z) = Conv.tag("km")`, `?z` later bound to `0`).
- **SYMBOLIC** — an argument is a rigid eigenvariable (`add(n, 1)` inside a proof): kept as a term, equal only to itself.
- **ABSENT** — it ran and has no value (an operation whose body reads a requirement its arguments fix at a type no provider answers): whatever reads it fails, as its relation fails, and `not(...)` over it holds.

**A host function that sees variables** (WI-20260827-1ZG70). A host function reads whatever it is handed, so one of the default kind that is handed an argument holding an unbound variable *anywhere* waits, whatever part of the argument its answer depends on. A host function may instead **see variables**: it is handed its arguments as they are, and waits only where a position it READS is an unbound variable, so that its answer holds whatever the variables it did not read are bound to later. It binds nothing. The reflection readers `as_term` (it reads nothing), `term_functor_name`, `term_as_int`, `term_as_string` (the head) and `term_field` (the field's name and the head; the field itself it hands back unread) are of this kind: `term_functor_name(as_term(some(?x)))` is `some("some")` and `term_as_int(as_term(some(?x)))` is `none()`, while `term_functor_name(as_term(?x))` and `term_as_int(as_term(?x)) = none()` wait — answered, the second would claim that `?x` is no integer with `?x` free. `term_field(as_term(some(?x)), "value")` is `some(?x)`: the field handed back is the variable itself, and binding it binds `?x`. So a rule reads a provision whose spec carries an open effect row (`SortProvidesInfo`'s `E: {?_, ?_}`) down to the `open` tail, where it waited at its first step before. A reader of the WHOLE term stays of the default kind — `term_to_string` prints it, `term_eq` compares it, `nonvar` and `ground` ask what a later binding changes — and so, for now, does `term_list_items`, whose spine may end in an unbound tail; so is every host function an embedder registers. The kind is a property of the function's IMPLEMENTATION — which positions it reads — not of its declared parameter types: keyed on a parameter declared `Term`, the exemption missed `as_term`, whose parameter is a type variable, and `term_functor_name` then read the un-run inner call and answered `some("as_term")` (measured 2026-08-27). A call that cannot run yet is still never handed to a reader of either kind (above): `term_field(as_term(some(Int64.add(?x, 1))), "value")` waits for `?x`, and the variable it would leave in the field's place is a position a later reader waits on. *Implementation:* in the reference implementation the kind is the host function's signature (`BuiltinFn::Ground` / `BuiltinFn::SeesVars`, the table `HOST_FNS_SEEING_VARS`), and a function that sees variables asks a `HostEnv` whether the variable at a position is filled.

A call that RAISES has no value either, and its error propagates rather than failing the goal: a zero divisor (`Int64.div(1, 0)`, `Int64.rem(1, 0)`), an `Error` a host function returns, a raise in a body. The resolver reports it, the answer set is marked incomplete, and `not(...)` over the call proves nothing — `?r <=> div(1, 0)`, `div(1, 0) = 3`, `p(div(1, 0))` and `div(1, 0, ?r)` answer nothing, and `not(div(1, 0) = 3)` is undecided. A rule that means to skip a zero divisor tests it first, `?b != 0`.

A goal-only builtin written as data (`prove(nonvar(?x))`), a dotted NAME in a data slot (`holds(ns.rel)`, `stored(Box.zero)`) and an operation's name in a field of type `Term`, written alone or dotted, are not computations and stay the terms they spell: the fact patterns `held(t: twice)` and `held(t: S.twice)` find the facts holding them. An operation's own `Term` parameter is no such field — a call evaluates its arguments — so there the name of an operation that takes arguments denotes nothing, as at any slot with no arrow (§5.4). `PartialEq.eq`, `neq` and `===` are operations, and in a value slot each is its `Bool` value: `?t <=> (Int64, PartialEq.eq(1, 1))` binds `(Int64, true)`, and `flag(PartialEq.eq(1, 1))` meets `fact flag(true)`.

A call held as data is the entity `anthill.reflect.quoted(term: …)`, and no evaluation goes into one. A value a call returns takes that shape, each call-shaped part of it quoted too: `make_fn("anthill.prelude.Int64.add", [as_term(1), as_term(2)])` is `quoted(term: add(1, 2))`. A quote written in a clause holds what is written, and a quote of a NAME is the name: `quoted(term: tagged)` is `tagged`, `quoted(term: K)` the name `K`. That strips one level, the name's own, asked of what is written inside: `quoted(term: quoted(term: K))` is `quoted(term: K)` (proposal 068 §1.3, WI-20261128-XFD17). The code readers read the code inside a quote (over `quoted(term: Int64.add(1, 2))`, `term_to_string` gives `"add(1, 2)"` and `term_functor_name` gives `some("add")`), two quotes unify as data, and a query whose goal is a quote runs the call; a quote inside a goal stays data, as in the same goal written in a rule body. A head is data: a call written bare in one is a law about the operation, stored as written — `fact Item(code: Int64.add(1, 2))` holds `add(1, 2)` — which a goal, computing the call, does not meet. Until WI-20261129-37RSR, an expression that reads such a stored call computes it (`term_to_string` of it gives `"3"`). A construction in a body computes its fields, as in an operation body, and so does an equation's head.

A compound expression in a value slot — an `if`, a `let`, a `match` (§5.9) — is a computation too: it is typed and evaluated as the same text is in an operation body, once every variable it names is bound, and until then it is BLOCKED. So `?r <=> (if ?c then 1 else 2)` waits for `?c`, and `p((let a = 5  a + 1))` meets `fact p(6)`. A lambda is a value; it runs where it is applied, and so does an operation's name a rule passes as data: over `apply1(f: (n: Int64) -> Int64, n: Int64) -> Int64 = f(n)`, `apply1(inc, 4, ?r)` applies `inc`, as does `apply1(?f, 4, ?r)` where `?f` is bound to the name by a fact or a column, and so does its dotted name at such a parameter, `apply1(S.inc, 4, ?r)` (§6.7). A query pattern reads these forms as a clause does: `?y <=> (if 1 = 1 then 10 else 20)` gives `?y = 10`, and `applyThunk(lambda () -> "x", ?r)` answers `"x"`. It reads a nullary operation's name as a clause does too: `?v <=> seven()` binds 7 and `seven() = 7` holds; with no typer to read the slot, the bare `seven` is the function value (§5.4) at a parameter its callee declares a function type, so `applyThunk(seven, ?r)` answers 7, and so is a dotted operation name there: `apply1(S.twice, 3, ?r)` answers 6. Elsewhere a dotted nullary name is its call, as in a clause: `?v <=> S.seven` and `?v <=> idv(S.seven)` bind 7. And one that takes arguments is its name there, as its one-segment name is: `?v <=> idv(S.twice)` binds `twice`. With no typer, the converter refuses a call whose arguments do not fill its operation's parameter list — `S.twice()`, `S.twice(1, 2)` — by the verdict the clause spelling gets at load; folded to the name, `apply1(S.twice(), 3, ?r)` answered 6. It refuses two forms a clause reads and a query cannot: a parameter left out for its default, which the typer fills (`g()` over `g(n: Int64 = 5)`), and a goal's `result:` label — a query takes the result as one more positional argument. Inside the form `?x` is still the clause's variable, also under a binder spelled `x`: `?x <=> 10, ?r <=> (let x = 3  x + ?x)` gives `?r = 13`. A dot is dispatched as in a clause, by its receiver's type: `?v <=> (S).seven()` binds 7, as `S.seven()` does. On a query variable the dot has no type to be dispatched by, and is refused: write the qualified call.

A body-less spec operation at a ground carrier **dispatches** in a value slot as in a goal (`WeakOrd.compare(1, 5) = -1` holds). Heads stay patterns and are never evaluated; `@[simp]` does not fire inside this evaluation (it fires at resolve time, as before). One consequence is stated so it is not rediscovered: `Set`'s symbolic `insert` / `empty` algebra has no implementation, so a comparison over an `insert` chain is undecided rather than answered by matching the unevaluated terms (WI-20260926-QCJ0B owns `Set`'s route).

**Negation.** Because `=` never binds, `not(eq(…))` is always safe. A `<=>` under `not` needs a **static allowedness** check: any variable occurring in a `<=>` under negation must be bound by an earlier positive goal, or the loader raises a load-time error (WI-525).

**The proof of a goal: `SLDProof.of`** (WI-20261121-G8E02, proposal 075). The search can give back the proof it makes, as a value of `anthill.reflect.SLDProof`. `SLDProof.of(goal, ?p)`, a relation declared in that type's scope, takes a goal `g` or a negation `!g` — its first argument is a goal position, as a negation's is, so the goal is read and checked as a goal and never computed as a value — and answers as the search for it does:

- **For `g`**, one answer per proof of `g`, which are the proofs a relation yields (above): each binds `g`'s variables as the query `g` does, and `?p` to `by_clause(goal, clause, body)`, the clause that answered by its label (§4.1) and a proof of each of its body goals in order. A fact's body is `[]`. A builtin that holds is `by_builtin(goal)`, a goal answered by an assumption of an enclosing discharge (an induction hypothesis, say) is `by_assumption(goal)`, and a discharge `(forall(?x…), A -: C)` is `by_discharge(goal, fresh, assumed, proof)`: its fresh constants, held as data and never as the rigid variables they are inside it, `A` with them filled in, and `C`'s proof. Over `rule big(?x) :- ?x > 5`, `SLDProof.of(big(6), ?p)` binds `?p = by_clause(big(6), some(big-…), [by_builtin(6 > 5)])`.
- **For `!g`**, the proof of `!g` the search finds, and no other: `refuted(g, steps)`, where for each clause whose head matches `g`, on each branch, a `Step(clause, failing, because)` names the body goal at which the branch failed, with its values filled in, and `because` proves `!failing`. No clause's head matching `g` is `refuted(g, [])`. A builtin that fails is `builtin_false(goal)`, and where `failing` is itself a negation `!q`, `because` is `q`'s proof. The goals after the one a branch failed at are not asked: `SLDProof.of(!good(1), ?p)` over `rule good(?x) :- pos(?x), big(?x), even(?x)` is refuted at `big(1)` alone, `refuted(good(1), [Step(some(good-…), big(1), refuted(big(1), [Step(some(big-…), 1 > 5, builtin_false(1 > 5))]))])`. It is decided as `!g` is: it waits while `g` has an unbound variable; it has no answer where `g` has one; and where the search for `g` is undecided, its answer is conditional and holds no proof.
- A goal a builtin turns into another — a predicate argument applied, `?P(x)` — is proved as the goal it turns into. A `forall`, a `some` and an `|` are proved or refuted through their instances and sides, whose `clause` is `none`, as is a fact a program asserted while running, which has no label. A goal the loader added to a body (a typed column's domain check, a requirement's dictionary lookup) is proved or refuted as the loader wrote it. An answer of `g` that is conditional on residual goals has a leaf `residual(goal)` for each, and `SLDProof.of`'s answer is conditional on the same goals. A goal that raises leaves `!g` undecided, as it leaves `not`, and the error is reported.
- The search for a proof runs on the fuel the asking search has left and is charged back, as a negation's inner search is. A search not asked for a proof keeps none and costs what it did. Only the SLD resolver's proofs are these: an obligation discharged by `anthill prove` (§5.10) is not one.

**Partial entity patterns:** When an entity term appears with fewer named arguments than the entity declares, the missing fields are automatically generalized to fresh anonymous variables. This means `account(owner: "Alice")` is equivalent to `account(id: ?, owner: "Alice", balance: ?)`, and `account()` is equivalent to `account(id: ?, owner: ?, balance: ?)`. The expansion applies whenever the functor is a registered entity — including the zero-argument case.

**And the CONTEXT decides whether the bare spelling is that pattern or the type** (WI-20260902-CZJ2N, WI-20260902-JB6RS; §4.4, *A name has a reading in each context*). This sentence used to read "bare `account` without parens remains a reference to the entity/sort", full stop, and that was true of every position — so `fact account` asserted a phantom `account/0` atom that `:- account()` could not see and no other spelling reached either. Now:

- In a **logical position** — a rule head, a fact head, a rule-body goal, a query pattern, a proof step — a bare entity name **IS** the expansion. `fact account` is `fact account()`, the universal claim; `:- account` searches what `:- account()` searches. This is what the type level already did one rung up: `fact Monoid` is `fact Monoid[?]`, a bare spec name auto-bound.
- In a **data slot** it is the expansion too, because a data slot is a data context: `fact p(account)` is `fact p(account())`, and over a fieldless `entity Foo`, `p(Foo)` is `p(Foo())`. The entity's TYPE as a value is written `account[]`, and that is what `facts_of(kb(), WorkItem[])` reads. This bullet used to say "in a data slot … it remains the reference to the entity/sort". That made a bare name's reading depend on whether it stood at the top of a clause or one level below it, and the matcher never honoured it: `fact p(Foo())` was found by `:- p(Foo)` (measured 2026-10-17).
- In a **type slot** it is the type.

This convention avoids requiring the user to explicitly list unneeded fields with `?`. (Its type-level counterpart — fresh variables for the unbound *parameters* of a parametric sort used as a type — is **expansion during unification**, §8.1.)

**Termination:** The kernel uses stratification and loop detection to ensure rule evaluation terminates. Recursive rules must be stratifiable (no negation through recursion in the basic mode; stratified negation is supported for constrained cases).

### 8.4 Constraint Enforcement

Only **registered quantified guards** are currently enforced. Each such guard is
checked once after the complete source set has loaded and again when a fact that
matches one of its trigger sorts is asserted:

1. The post-load check blocks the load when the guard is violated, cannot be
   lowered, or cannot be decided within the resolver budget. A constraint whose
   text the load refuses is not checked.
2. The per-assert check retracts and rejects a newly inserted fact when the guard
   is violated or undecidable.
3. A labeled violation identifies the source constraint in its diagnostic.

An ordinary denial/invariant constraint is currently stored as reflected
structure but is **not** registered as a guard and therefore does not reject a
load or assertion. Aggregation constraints and unsupported quantified shapes are
refused loudly instead of being accepted without enforcement. See §6.2 for the
exact surface boundary.

The standard library no longer states an operation precondition this way
(WI-882). Twelve plain denials across `int64.anthill`, `float.anthill` and
`division.anthill` were deleted: three duplicated a live guarded `Error` row,
two (`Int64.mod_positive`, `Division.mod_nonneg`) were *false* — they forbade
every negative divisor, and Euclidean `mod` is defined for one — six on `Float`
were false for the same kind of reason, since every operation they restricted is
total under IEEE, and one (`Int64.in_bounds`) was guardless and undecidable. The
one plain denial that remains, `WeakOrd.compare_congruent`, is a **law** about an
implementor rather than a precondition on a call site, so neither live channel can
address it — `requires` is a call-site obligation and an effect row is a per-call
guard — and it waits on the verifier layer.

### 8.5 Operation Contracts and Obligations

**This section is about the IMPLEMENTATION side of a contract, and it is not the
whole story of `requires`.** §5.4 splits an operation's `requires` list per conjunct
into a **value precondition** — proved at the *call site* from what the caller knows,
an unproved one being a load error — and a **type precondition**, which names a spec
and is never proved from the caller's Γ. Read §5.4 first for which clause is which
and what checks it; what follows is what the kernel does with a contract once an
implementation claims to satisfy it. (This section predates that split and used to be
cited as though it covered the call site too.)

When an operation has `requires`/`ensures` clauses and an `Implementation` fact links code to it:

1. The kernel generates **proof obligations** — facts of entity type `Obligation` (from the `anthill.realization` standard namespace, see `stdlib/anthill/realization/`).
2. The obligation states: "prove that the implementation satisfies the contract."
3. Agents attempt to discharge the obligation. The kernel verifies submitted proofs.
4. Successfully discharged obligations elevate the implementation's trust level.

The kernel recognizes `Implementation` as a **well-known entity type** and triggers obligation generation automatically.

### 8.6 Name Resolution and Visibility

This section is the canonical description of how a name resolves to a symbol.
Both implementations (`rustland`, `scaland`) follow this single algorithm. (See
[proposal 044](proposals/044-unified-name-resolution.md) for rationale and
migration. The registration of unlabeled-rule *head functors* as dispatchable
symbols is a separate, implementation-specific concern and is **not** part of
name resolution.)

**Symbols and scopes.** Every defined symbol has a `short_name` (last segment)
and a `qualified_name` (full path); the global `by_qualified_name` index maps
the latter to the unique symbol. Each scope holds:

- **locals** — names defined directly in the scope;
- **imports** — local aliases introduced by `import`;
- **exposed** — the scope's entity-variant names, filtering its *variant
  exposure* link alone (see below);
- **parents** — included scopes, each carrying the CLAUSE THAT WROTE IT:
  *enclosing* (the lexical sort/namespace body it sits in), a `requires`, a
  `provides`, a wildcard `import`, or a *variant exposure*. The four
  non-enclosing kinds resolve differently, so the kind is recorded rather than
  inferred from the shape (WI-M460D); a link two clauses justify carries both,
  and the more permissive one governs — a restriction such as the enclosing stop
  below therefore holds only where *every* writer of the link imposes it;
- **type parameters** — `sort T = ?` names, which do not leak to parents.

**The top-level scope.** A file's top-level declarations land in one synthetic
scope, shared by every file and by the host-supplied and command-line names that
read at the top level. It is not a declaration, so it has no qualified name; a
diagnostic calls it by the name it is interned under, `<global>`. That spelling
is deliberately **outside the identifier token** (§2.3): were it inside, as
`_global` was, `namespace <that name>` would *define a second scope* — a
declaration is registered by qualified name and does not consult the interned
one — and the two would then be indistinguishable in every message that names a
scope. The angle brackets make the second scope unrepresentable rather than
merely refused, which is the same argument `..` rests on (§2.3). Declaring
`namespace _global` is therefore ordinary and means nothing special.

The guarantee is exactly as wide as the identifier token, which is why it is
stated here rather than left to the implementations. §2.3's **quoted
identifier** (`"my weird name"`) admits arbitrary text and would readmit the
collision; neither implementation parses one today, and whichever adds one must
either exclude this name from it or move the sentinel out of its reach.

**How a diagnostic names a scope (WI-977).** Wherever a message reports the scope a
name was resolved in — `unresolved name`, `unresolved type name`, `ambiguous
symbol`, the duplicate-declaration refusal of §5.1, the forbidden-internal
refusals below — it spells that scope by its **qualified** name:
`in scope 'demo.User'`, never `in scope 'User'`. A short name does not say *which*
scope among siblings, and the reader chasing the diagnostic has only the name to go
on: the two `sort User` bodies of a two-namespace program otherwise produce
byte-identical refusals. Qualification also keeps a nested scope's rendering
distinct from its parent's, a child's qualified name strictly extending the
enclosing one. The top-level scope, having no qualified name, renders `<global>`
as described above.

The scope named is the one the offending code is **written in** — for code in an
operation body, that operation's own scope, not its enclosing sort. Diagnostics
raised by different subsystems (name resolution, type checking) must agree here;
naming the sort in one and the operation in the other reports two scopes for one
line of code.

This is a single rule with a single implementation per port rather than a
convention re-applied at each raise site: rustland answers it at
`KnowledgeBase::scope_display_name`, scaland at `KnowledgeBase.scopeDisplayName`.
It is **total** — a scope is identified by a scope id, whose owner projection
cannot fail — so no message needs a placeholder for a value that names no scope,
and none may invent one.

**Visibility model.** A name is **visible by default**, across namespace and
sort boundaries, to importers and requirers. The modifiers adjust this:

- **`internal`** — hides the name from cross-scope resolution (it remains
  resolvable within its own scope, and within scopes that reach it by *enclosing*
  links — a nested sort or namespace body, and an operation's own scope inside
  it). This is the only hide gate.
- **`public`** — visible everywhere, including without an `import`.

**Top-level code is outside every declaring scope but the global one (WI-977).**
The top-level scope encloses nothing, so an `internal` name declared in any
`namespace` or `sort` is hidden from a top-level declaration exactly as it is from
a sibling namespace — there is no "no scope, so no gate" case. This applies to
field projection as much as to construction: a top-level operation reading `b.v`,
where `v` belongs to an `internal` constructor of another sort, is the same
forbidden-internal access as naming that constructor directly. An `internal`
name declared *at* the top level is unaffected, the global scope being its own
declaring scope.

A member reached by a dot on a value is hidden as its written name is. `b.peek()` is the
call of the operation the dot resolves to, and an `internal` operation is reached that way
only from where its name is visible: outside `Box`, `b.peek()` is refused as `Box.peek(b)`
is. The operation asked about is the one the dot settles on, whichever way it was found —
the receiver's own member, a spec's operation reached through `provides`, through
`requires` or through a clause on a type parameter, the parent sort's. A hidden member is
not passed over for another of its name: where `Box` declares an `internal operation v`
beside a public field `v`, `b.v` outside `Box` is refused, and where `Leaf`'s own `label`
is `internal` and backs the public `Desc.label`, `l.label()` outside `Leaf` is refused and
the caller writes `Desc.label(l)` — on a receiver typed at a spec that carries the member
as on one typed at a concrete sort.

The text of a rewrite is asked from the scope its rule is written in, wherever the rule
fires. A `@[simp]` rule written in `Box` reaches `Box`'s `internal` operations and fields
with a dot from every call it rewrites, as it reaches them by name. The same rule written
in another scope is refused at a call it rewrites in an operation or a rule body — the
dot is resolved there, once its receiver has a type — and the refusal names the rule's
scope. The arguments of the rewritten call are the caller's text.

`<global>` serves a namespace's **references** — body goals, types, calls — through the
enclosing chain like any other enclosing scope. It does not serve a **rule head** written
inside a namespace: such a head never binds to a name whose only home is `<global>` (§5.3,
"`<global>` is not a party to any of it").

**A type alias is no more visible than what it names (WI-20260924-R97NK).** An alias is
read through wherever it is used (§5.1) — in a type position, a spec clause, a member
path — so a public `sort PubAlias = Hidden` over an `internal sort Hidden` would hand every
scope the sort whose direct spelling is refused. It is therefore **refused at the
declaration**: a public alias whose definition names an `internal` name hidden from
outside — at any depth (`sort Hs = List[T = Hidden]`), by any leading part of a path, and
from any scope that can see it (a namespace nested in `Hidden`'s owner) — is a load error
naming the alias and the hidden name. The alias the owner writes is `internal sort PubAlias
= Hidden`: it works inside the scope, and outside it is refused as the internal name it
is. An alias is not a re-export, as an import is not.

The former `export` statement and `export` visibility prefix (no-ops under this
model) were removed in WI-291.

**Two spellings, one statement (WI-20260914-Z73FX).** A visibility modifier may also be
written as a flag in the declaration's meta block (§5.8): `internal entity text(raw:
String)` and `entity text(raw: String) @[internal]` are the same declaration, decided at
parse. Whichever is written, the name is hidden the same way and the declaration's meta
carries `internal` — so a reader over `DeclarationMeta` (or `OperationInfo.meta`) sees
the mark for both spellings. `public` is the default and records no flag.

Three refusals keep the two from drifting apart. A **contradiction** is a load error
naming both spellings (`internal … @[public]`, `public … @[internal]`, `@[internal,
public]`) — the modifier does not outrank the flag, and the flag does not outrank the
modifier. A **value** on the flag is refused (`@[internal: false]`), because flag
presence is what every reader tests, so a false-valued flag would hide the name while
reading as a disclaimer. And the flag is refused **wherever the modifier is not legal** —
on a rule, fact, constraint, rule entry or proof step, each of which declares a clause
rather than a name. Predicate visibility is a feature that has not been designed (two
clauses of one predicate could disagree, and a clause may extend a predicate declared
elsewhere); the refusal can be lifted when it is, where a permission could not be
withdrawn.

**Asking the question from a program.** `anthill.reflect.visible_from(s, scope)` answers
whether code in `scope` may name `s` — the same filter resolution applies, over the mark
the declaration set, never over a fact a loaded program could write. It is the read for
rendering "the declarations a candidate may program against"; `meta_has_flag(meta,
"internal")` says only that a DECLARATION was marked, which is not the same question
where one symbol carries two declarations (an eponymous sort and constructor).

**`resolve_in_scope(name, scope)`** — the resolution order:

1. a **local** of `scope` → resolved (a local shadows everything below);
2. an **imported alias** in `scope` → resolved, **if the asking file wrote it**
   (WI-995): an alias written by another file is not there at all, and resolution
   continues to the parents as if the import had never been written. Aliases
   belonging to no file — `-i` invocation flags, and formerly the implicit prelude,
   which WI-909 emptied — are
   read by every asker;
3. otherwise recurse into the **parent** scopes. A *non-enclosing* parent is
   skipped when the name is (a) a type parameter of that parent, (b) marked
   `internal` there, or (c) absent from a non-empty **exposed** set of that
   parent **across a variant-exposure link, and only there** (below).
   *Enclosing* parents are never filtered;

   (c) is a property of the **link**, not of the scope at its far end. A
   `requires`, a `provides` and a wildcard import are non-enclosing links too,
   and they see the target whole — so a spec that acquires an entity constructor
   does not thereby hide its operations from the clauses that reach in for them.
   Where one link is justified both ways — a `requires` on a nested sort that
   also exposes variants — the reaching clause wins and nothing is filtered;
4. collect and de-duplicate by symbol: zero matches → unresolved, one →
   resolved, two or more distinct symbols → **ambiguous** (a load/query error).

**Dotted names — the fallback ladder.** When `resolve_in_scope` leaves a name
unresolved and it is a *path* — it contains a `.`, or carries the `..` marker —
which reading applies is decided by **how the path is spelled** (Rust; `scaland`
implements the absolute reading only):

- `a.b.c` — **relative**, and only relative (**head-qualification**): resolve the
  *first* segment in scope, append the remaining segments to its
  `qualified_name`, look that up in `by_qualified_name`. This is what makes
  `Map.empty` work for an imported `Map`. A hit whose kind is **`Field`** is
  refused: entity fields are indexed under their constructor's path, and a field
  is reached by dot dispatch on a value, never by a path. A **miss** under the
  head the path bound is **loud**; the path is never re-anchored elsewhere.
- `..a.b.c` — **absolute**, always: the name *is* some symbol's own
  `qualified_name`, looked up directly — the same channel `import` uses, so
  nothing can shadow it. `..` is a marker, not an identifier, so it burns no name
  and cannot itself be shadowed (unlike Scala's `_root_`). A single segment
  counts: `..top` asks for the top-level `top`. The `internal` gate still
  applies — `..` escapes **shadowing**, not visibility.

The relative reading is not reached when the head resolves **ambiguously**: the
ladder answers with that ambiguity instead (below). An absolute path has no head
to contest. The relative reading admits no name without a dot — a short name is
not a path, and resolving one that way would reinstate the global short-name scan
removed in WI-476; the marker is what lifts that for `..top`, which is an exact
lookup of the name written rather than a search.

**A relative path still reaches the root**, which is why `..` is rarely needed:
the scope walk goes out to the top-level scope, where a top-level namespace is
an ordinary local, so with nothing shadowing `outer` the head of `outer.inner.g` binds the
top-level `outer` and the whole path resolves relatively. `..` is needed **only**
where something shadows the head.

**Why the absolute reading needed its own spelling (WI-1075).** Until then both
readings shared one, as an unconditional second rung under head-qualification,
and that rung's two jobs were indistinguishable at the point of decision — head
resolves locally, rung 1 misses, rung 2 hits. Measured: with both `outer` and
`inner` shadowed by members of the enclosing sort, `outer.inner.g(…)` still bound
`outer.inner.g` (the capability — an FQN needed no `import` and survived
shadowing of even its outermost segment); but a *relative* `inner.g` in that same
body, where a top-level `inner.g` also existed, bound the **top-level** one, and
with the two returning the same type nothing complained. The only difference is
whether the author meant the path absolutely, which is not in the text — a
relative path can *coincide* with some other symbol's fully-qualified name — so
every rule keyed on the old syntax picks one side and loses the other. Two
spellings, one meaning each, is the separation.

The marker **replaces** the implicit absolute reading rather than joining it:
leaving an unmarked path absolute-when-it-has-to-be would give one meaning two
spellings differing only in a rare corner, and the safe one is the one nobody
writes, because the unmarked one appears to work — the defect proposal 059 R4
refused for a `fact Spec[X]` beside a `provides Spec[X]`, back when the two were
two spellings of one claim. Migration was **zero**,
measured: an instrumented rung 2 over stdlib, `anthill-stl`, the examples and
`anthill-todo` fired **zero** times, and the count is kept executable.

**One implicit-absolute route survives, and only one:** a head-qualified hit
**hidden by `internal`**. Such a hit has not *bound* the path — the citing scope
may not see it — so the descent continues to the absolute reading, which is a
different question from a miss (WI-752). It is stood down under a **namespace**
head, which owns every path beneath it: an `internal` member there is a member
the citing scope is forbidden, reported as such, not a licence to bind a
same-spelled top-level path instead.

**There is no lowest rung. The implicit prelude is empty.** WI-909 finished what its
earlier passes began: `PRELUDE_QUALIFIED` held four constructors — `cons`, `nil`, `some`,
`none` — and now holds none, so **every** name resolves through scope, imports and the
dotted ladder, with nothing beneath them. Importing a SORT does not bring its members into
scope, so a program that pattern-matches a list writes
`import anthill.prelude.List.{cons, nil}` like any other name it uses.

The rung existed so a user name could shadow a prelude name without conflict — it sat at
the bottom, so a local declaration or explicit import was found first and could never go
*ambiguous* against a member. That property is now free: there is no member to be
shadowed.

**What has left it, and the rule that decides.** A name belongs on this rung only if a
PERSON writes it bare. A functor the CONVERTER supplies for a surface form that names
none takes an *address* instead — see **Synthesized forms** below, which owns that rule
and its consequences. `not` / `or` / `and` left in WI-20260826-XED22 once their
operators carried addresses, so a written `or(…)` / `and(…)` takes an import. The twelve **operator targets** (`add`, `eq`, `gt`,
`div`, …) left in WI-20260825-KD9SW on the same rule, so a written `gt(a, b)` takes an
import too. `find_dictionary` and `cut` left in WI-909 and cost no import at all: `!` is
the way to mean `cut`, and a written name still works under an explicit import;
`find_dictionary` is the read a requirement guard makes, which a program does not write.
`unify` and `struct_eq` followed in the same ticket, and they are the case where the
distinction bites: `<=>` and `===` are likewise ways to mean them that cost nothing, but
unlike `cut` these two also have a WRITTEN spelling people had been using — so a bare
`unify(?r, e)` in a rule body now takes `import anthill.kernel.{unify}`, and without it
WI-1034 refuses the goal by name. A rule HEAD spelled `unify` or `struct_eq` changes with
it: a head is resolved, not declared (§8.3), so one that used to add a clause to the
kernel primitive now introduces a local name unless the connective is imported. With
those two the rung holds no converter mint at all, which is what makes the rule above
exact rather than approximate.

**And a second rule narrowed it again: bare *where*.** The `BigInt` conversions,
`push_choice` and the eight reflection result sorts left in the same ticket, on a
distinction the first rule does not draw. A person did write them bare — but only ever in
a **CLI query pattern**, never in a source file: a corpus census over the stdlib, the
examples and both embedded projects found no `.anthill` file naming any of the eleven
without an import. A query has an `-i` flag and a source file does not, so the rung is
justified for names written bare in SOURCE and merely convenient for the rest. A bare
`anthill query 'SortInfo(name: ?n)'` is now refused, naming `-i anthill.reflect.*` as the
remedy.

**And the constructors went last, on a third rule: whether a miss is LOUD.** They were
the only rows the first two rules justified keeping — written bare, in source. What
removed them is that keeping four rows cost a whole resolution rung, five accessors and a
body of doc, to save an `import` line in eleven files. Measured: of 38 corpus files using
a constructor, 27 already wrote the member import.

THAT MIGRATION CANNOT BE DRIVEN BY LOAD ERRORS, and this is the trap worth recording. A
constructor in a rule-body goal is refused by WI-1034 and in a body term by WI-1058, but a
constructor in a rule- or fact-HEAD ARGUMENT has neither check. Driven, in the stdlib
itself: `reflect/typing.anthill` writes `rule list_contains(?x, cons(head: ?x, tail: ?))`
and imported only the `List` *sort*, so removing the rung made `list_contains` answer
**no solutions** where it had answered `true` — while the file loaded clean with an
identical fact and rule count. The sites had to be found by reading, not by running.
WI-20260904-B8ESG closed the position: a head argument that names nothing is now refused
too (§5.3 "Naming one from elsewhere").

That refusal is a *consistency*, not a loss, and the reflection sorts are the case that
shows it: `MemberInfo` and `DescriptionInfo` belong to the same vocabulary — the same
result sorts, emitted by the same loader — and were never on the rung, so they have always
been refused exactly this way. The rung covered eight of ten members of one vocabulary,
and the two it missed are what the eight now match.

**A member reached through a `provides` CONVERSION answers to its head's address**
(WI-20260825-X9RRN). A spec's `provides` is a conversion — "hold a `Numeric[T]` and you
can obtain an `Additive[T]`" — so what it converts to is the head's to offer under its own
name: `Numeric.add(a, b)`, `Eq.eq(a, b)`, `Field.div(a, b)` and `Ring.add(a, b)` all
resolve to the DECLARING spec's operation (`Additive.add`, `PartialEq.eq`,
`Divisible.div`, `Additive.add`), and dispatch from there. This is the rung *below* the
declared-member join, so a head that declares the name itself still answers with its own.
It is what library proposal 004 asked for — "keep `Eq.eq` resolving to the inherited
`PartialEq.eq` … so most call sites are source-compatible" — and until X9RRN it held for
only ONE of the two spellings: `import anthill.prelude.Numeric.{add}` resolved and the
written-out address was *"unknown functor"*.

**A conversion is a clause about the sort's own parameters**, which is what makes it a
claim about an abstract thing rather than about a value. `TotalFloat provides
PartialEq[T = TotalFloat]` binds a concrete carrier, so it brings no names and
`TotalFloat.neq` is not an address — the member import refuses it too. A hit the citing
scope may not see is **refused**, reported as the forbidden `internal` access it is, and
never re-read as a top-level path.

**Exactly one edge kind is followed, and the two it is not are the point.** A `requires`
is a demand, not an offer, so `Numeric.lt` names nothing even though `Numeric requires
PartialOrd[T]`. That costs nothing, because what a requirement brings is reachable **bare**
inside the requiring scope, which is where a requirement's contents belong — measured on a
name nothing can rescue (the implicit prelude that once might have is empty since
WI-909): with `Mid provides Base[T = T]`, a sort writing
`requires Mid[T]` calls `Base`'s `zug(x)` bare, and writes `Mid.zug(x)` only because the
`provides` is there. The enclosing namespace is not followed either: `Numeric.List` names
nothing, `List` being a *sibling* of `Numeric`. Each hop asks the same qualified-name
question the head asks, at the provided sort's own path, so a sort answers with what it
declares and nothing it merely has in view. Two same-named members reached at one level
are an **ambiguity**, reported with both candidates rather than settled by clause order.

**The address's population is therefore a strict subset of the member import's**, and
since WI-20260826-NB88H the difference is exactly ONE edge kind rather than two:
`import anthill.prelude.Numeric.{lt}` resolves and `…{List}` no longer does. The
enclosing chain was never a rule about what a conversion conveys — it was an over-hit of
the import's own walk, the `Sort.{Sibling}` case being WI-751's shape one clause over —
and the import form now stops it for the same reason the address does. What the two
spellings still disagree about is `requires`, which the address refuses as a demand
rather than an offer and the import keeps as contents of the thing imported.

**A TYPE reference reads it too** (WI-20260826-XFTC7), so `x: Mid.Inner` names the nested
sort `Base` declares exactly as `Mid.f()` names its operation. The type position asks its
own question first — is this a type PROJECTION (`P.Key`, `List.T`)? — and only a name that
denotes nothing *as a type* reaches that path and is refused there. Which is why this is
not a claim about what a type HAS: a qualified child reference is a NAME, and the head's
own child still wins over a provided one.

**What a qualified child may denote in type position is a sort or an entity**, on either
reading. A member of some other kind is refused where it is written rather than minted
into a type: `operation Zero()` on `Base` makes `x: Base.Zero` a load error, and so does
the operation *parameter* an eponymous `sort Foo` / `operation Foo(X: …)` pair registers at
`Foo.X`. Both used to load and surface as a nonsense type at whatever call site happened
to be checked. A sort's type PARAMETERS are sorts and stay nameable through both readings.

**Synthesized forms do not use that rung, and are not names to be resolved.** `match`,
`if`, `let`, `\`, member access, the `[…]` / `{…}` / `(…)` literals, `!`,
the discharge `(forall(?x), A -: C)` and the bounded
quantifiers `(forall ?x in xs: B)` / `(some ?x in xs: B)` are *desugared*: the converter
builds a term whose functor is the target's absolute path —
`..anthill.reflect.Expr.if_expr`, `..anthill.reflect.field_access`,
`..anthill.kernel.cut`, `..anthill.kernel.find_dictionary`,
`..anthill.kernel.forall_impl`, `..anthill.kernel.forall_in`,
`..anthill.kernel.some_in` — so it is resolved by qualified name, with no scope walk at
all. The read a requirement guard makes, `..anthill.kernel.find_dictionary`, is built by
the typer under the same address. The namespace follows what the form denotes: a reified
*shape* is reflect vocabulary, while `!`, the requirement guard, the discharge and the
quantifiers are kernel *control*. The mechanism does not vary with it.

*Target*, not *declaration*: most of these addresses name a declaration, but
`find_dictionary`, `forall_impl`, `forall_in` and `some_in` name symbols the bootstrap
mints and no `.anthill` file declares, so they carry no signature and no arity. The
distinction matters when asking what a rename would break — for those, nothing in the
library is holding the name up.

Three consequences follow, and each of them used to be a rule of its own:

- **A user's same-spelled name cannot capture a desugaring.** `entity wildcard(…)` or
  `operation field_access(…)` in scope is simply a different name. The stakes are
  clearest at the control primitives, where a capture changes an answer instead of
  producing an error: under the short spelling a namespace declaring `operation cut()`
  took the `!`, which then loaded clean and stopped cutting. **The `..` marker is
  what buys this, and an unmarked path would not**: an ordinary `a.b.c` takes the
  relative, head-qualified reading, so its *head* segment runs `resolve_in_scope` and a
  namespace or sort named `anthill` is exactly the rung at which the desugaring would be
  shadowed. The marker is unspellable by any identifier, so a marked head can collide
  with no declaration. Under the older *reserved short name* scheme (WI-040) the
  desugaring sat **below** scope resolution and a same-spelled declaration won outright.
- **A missing target fails where it is used**, rather than falling quietly to an
  unresolved bare name that a later pass misreports.
- **No name is reserved.** There is no list of spellings the resolver treats specially,
  so a program may declare and call any of these names without touching the desugaring.
  (The addresses themselves must still name declarations that exist — that is an
  ordinary dependency, not a second encoding of which form is which.)

The short spellings remain ordinary identifiers a program may declare and call —
`field_access(?o, ?f)` written by hand is a call to whatever `field_access` denotes at
that scope, which is nothing unless the file imports it. What it is *not* is the
desugaring: provenance, not spelling, decides that. **Reflection code imports what it
names**, exactly as every other file does: a meta-rule matching an occurrence writes
`import anthill.reflect.{occurrence_term}` and `import anthill.reflect.Expr.{int_lit}`
before it can use them. There is no vocabulary that resolves from anywhere.

**One of these names does have a written surface form** (WI-20260901-92VA4). §5.3 gives the
author `dot_apply(?receiver, member, ?x)` as the applicative spelling of a sort-scoped dot
rule, so a term of exactly that *shape* — two or more positional arguments with an
**identifier** in the name slot — **is** that form. `field_access` has no such surface form,
so a hand-written `field_access(o, f)` is an ordinary call and nothing more, whether it is
spelled short or qualified. The asymmetry is about which forms the language gives an author
a way to *write*: the loader reads **provenance** for the accessor and a **shape** for the
dot rule, and neither reads a list of reserved spellings.

The shape rule is *only* a shape rule, and it does not defer to a declaration. A program
that declares its own `operation dot_apply(a, b)` still cannot reach it by writing
`dot_apply(x, y)` with identifiers in both slots — that spelling is the dot rule form and
dispatches as `x.y`; the declaration is reachable at any other shape (`dot_apply(1, 2)`,
whose name slot is not an identifier). This is a wart, not a design: it is the one place
where the third bullet above holds only up to a shape. Recorded here rather than smoothed
over, because the spelling is a documented surface and its exception is what an author
writing a dot rule would otherwise discover by accident.

This reaches **persisted facts** too, and the obligation is the reader's. A store writes
bare `fact …` lines with no header of its own — no `namespace`, no `import` — so a fact
whose term carries reflection vocabulary reloads correctly only into a scope that
imports it. (The persisted text keeps the *short* spelling deliberately: the
content-addressed retract key compares a parse-side print against a KB-side print, and
qualifying one side alone stops the two matching, which leaves the retracted fact on
disk silently.)

**An ambiguity ends the ladder.** The rungs below `resolve_in_scope` — the dotted
readings, then the implicit prelude — are for a name that
means *nothing* at this scope. A name that means *several* things has an answer
already, so no lower rung may be consulted: descending past a conflict picks a
symbol that is not even among the candidates, and picking one candidate decides
in the author's favour a conflict the author has to see. A position that only
asks *whether* a name denotes, such as the rule-head mint guard, counts an
ambiguity as denoting for the same reason.

A **dotted path** ends the ladder the same way, on its **head segment** (WI-917):
the head is the only part resolved in scope — the tail is appended to whatever it
denotes and is never looked up on its own — so a contested head is a contested
path, and the candidates reported are the head's. The relative reading would
stand down under one anyway; what the ambiguity adds is that standing down is no
longer silent. (An **absolute** path has no head to contest: it is resolved by
qualified name, with no scope walk.)

The ambiguity is then **reported wherever the name is written**: as a load error
at a reference, as a refused mount for a host-supplied name, and as a refused
query naming the candidates at a pattern. A query pattern is refused *anywhere* in
the pattern, including the positions that tolerate an **unresolvable** name (a
bare disjunction branch, a quantifier body, a data slot). That tolerance does not
transfer, and its own reason is why: it holds because an absent name's branch has
no solutions to lose, whereas a contested name's branch answers under either
reading — so tolerating one silently *drops* solutions, the corruption the
tolerance exists to avoid.

**The `internal` gate applies to the ladder, not to a rung.** The qualified index
bypasses step 3's filter, so visibility is checked explicitly on each hit — but a
hit hidden by `internal` **skips to the next reading** rather than ending the
descent. A path therefore keeps whatever reading it has: a shadowing declaration
carrying a hidden member of the right name does not break an otherwise-valid
`..` path. Only when *nothing* has a visible answer is the hidden one reported,
as the (load-blocking) forbidden-internal access — a precise diagnostic that
outranks the generic unresolved-name error it replaces.

This binds the *qualified child reference* in type position too, which until
WI-20260826-XFTC7 it did not: `x: Base.Inner` for an `internal` nested sort loaded
clean from another namespace, because that reading carried its own
`by_qualified_name` join with no gate. Both readings of a child — declared, and
reached through a `provides` conversion — now report the forbidden access by name.
Reporting it is the load-bearing half: a hidden child that merely fell through was
answered by the type-projection path as *"type 'Base' has no member 'Inner'"*, which
tells the author their name denotes nothing when it denotes something they may not see.

**The ladder is position-independent.** The same readings, decided the same way,
resolve a dotted name wherever one is written — a term functor, a type or sort
reference, a rule citation, a proof target, and a query pattern all consult one
definition (WI-752). The *spelling* is admitted per position by the grammar, and
every position that can write a path admits both: a position given only the
relative one would have no way to say what `..` says. A name supplied by the
**host** rather than by source text reads the same way, at the top-level scope
(WI-908): the functor an extent mount owns is the one that spelling would name in
a program written outside any namespace, so a short host name must be *in scope*
(or in the implicit tier), an `internal` member is no more mountable than it is
citable — and a host that means the root regardless of what is in scope there
spells it `..a.b.c`, as source does. A name a **running program** supplies as a
`String` value — `reflect.lookup_symbol`, `reflect.make_fn` / `make_apply`,
`persistence.Store.monotonicity` — reads the same way, at the same scope (WI-913):
the string is data, with no source occurrence and so no enclosing namespace to be
relative to, which is what the top-level reading means. It follows that the
loader's qualified-only kernel registrations (`Sort`, `Fact`, `Member`, `meta`, …)
answer to `..Member` and not to `Member`: they are delocalized precisely so that
name resolution cannot surface them, this is name resolution, and `..` is the
spelling that says otherwise. A **command-line**
name reads the same way, at the same scope (WI-914): `anthill query --mode functor`
and `--mode domain` name what the same text names in `--mode pattern`, and `-i`
therefore bears on all three — every mode `query` has, since WI-921 removed the
one whose argument was not a name. (One reserved ARGUMENT still is not: `--mode
domain '<global>'`, the loader's raw-interned tag for the top-level domain, which
no declaration owns and the ladder can never return. Its spelling is deliberately
not an identifier, so no declaration can contest it — see *The top-level scope*
above. WI-923.) A name that denotes
something in one position denotes the same thing in every other; before this was
unified, `util.f()` resolved by head-qualification while `util.T` in the same
scope reported an unresolved type name, and `anthill query` could bind a dotted
text to a different symbol than the program it queried.

There is one deviation, and it is a different *question* rather than a different
*answer*:

- The **dot-call re-route** asks *"does this path have an answer?"* — not *"which
  symbol does it denote?"* — before deciding whether to peel a name apart into a
  member chain. It therefore counts a hidden-`internal` hit, and an ambiguity, as
  resolving: both are real findings with precise diagnostics, and decomposing the
  name would bury them under an invented member miss.

Any future deviation belongs in this list, with its reason stated at the
deviating site.

**Import forms.** `import` introduces visibility into the current scope; it does
not by itself add a sort's contents (use `requires` or wildcard for that):

Every form is scoped to the file that writes it (WI-995), on **both** of the things
an import writes: the alias, and — for the wildcard form — the parent link. A parent
link a `requires`, an enclosing body or variant exposure also justifies stays
visible, since those belong to a declaration at the address rather than to one
file's text.

- `import a.b.C` — alias `C`, and **nothing else** (WI-1089). Not `a.b`, and not
  `C`'s members: the line binds the one name it writes, exactly as it does in
  Scala, Java and Rust. `C.member` reaches through the bound name; `import
  a.b.C.*` or `requires` brings `C`'s contents in.
- `import a.b.{C, D}` — alias each name, resolved by: direct `a.b.C`
  qualified lookup, then a resolution in `a.b`'s scope *from below the import
  edge* (WI-20260826-NB88H — the same walk as step 3, entered with the enclosing
  chain already stopped), then a one-level nested lookup (`a.b.<segment>.C`,
  taken only if unique) so an entity declared inside a sort/enum of `a.b` is
  importable by its short name.
- `import a.b.*` — include `a.b` as a non-enclosing parent (every visible name).

A name an operation's signature declares — a parameter, a type parameter, `result` — is
in scope in that operation only: no import names it, and no path names it from outside
the operation.

**A clause opens what it names, and not the module around it** (WI-1089,
WI-20260825-N2865, WI-20260906-6BX85). The parent walk of step 3 above does not
leave such a parent through that scope's *enclosing* links, and stays stopped
for the rest of the path. **Three** clauses name a target and therefore stop it:
a wildcard `import`, a spec's `provides` conversion, and a `requires`. So
`import a.b.*` brings `a.b`'s names and not `a`'s, `import a.b.C.*` brings `C`'s
and not `a.b`'s, and `requires a.b.C` likewise brings `C`'s and not `a.b`'s.

The other links out of a named scope — *its* own `requires` and `provides`, a
variant exposure, its own imports — are contents of the thing named and stay
reachable: `requires Mid` reaches whatever `Mid requires Deep` declares, which is
what makes `import anthill.prelude.Ord.{gte}` resolve through `Ord provides
WeakOrd` and `WeakOrd requires PartialOrd`. The stop is on the **enclosing** link
alone, and the two link kinds that do not take it are that one — it *is* the
chain — and a *variant exposure*, which runs from a scope to a sort declared in
it and so leads only back where the walk came from.

Without this stop each such clause also delivered the whole declaration chain
above its target. For an import that is what made the plain form *look* like
"include `a.b`": the reach was an artifact of the walk, and it disappeared
whenever the imported name had no scope of its own (WI-993). For a `requires` it
was a shadowing hazard as wide as the target's namespace — measured at **78 of
the 79** one-segment `anthill.prelude` names going `ambiguous symbol` at a
consumer that declared its own sort of that name beside one `requires
anthill.prelude.Field[T]`, the 79th being `Field` itself, which the consumer
imports and so resolves at step 2 before the walk runs. None of the 78 was named
by the clause. A sibling the author genuinely wants costs one `import
lib.{Sib}` line, which also states the dependency; qualifying the *use* site
does not help, the collision being on the unqualified name.

**The selective form's own resolution obeys it** (WI-20260826-NB88H), and until
that ticket it did not — because it crosses no edge to be stopped at. Its second
strategy calls the resolver *at* the base scope, so the walk began unstopped and
`import a.b.C.{n}` answered out of `a.b`, and out of whatever encloses that:
`import anthill.prelude.Numeric.{List}` bound `List`, a **sibling** of `Numeric`,
and `import anthill.prelude.Pair.{Pair}` bound `Pair` itself. Such a line
documents a membership that does not exist and would silently bind something else
the day the enclosing namespace gained a shadowing sibling. The stop is a
property of the **path**, not of one hop, so it holds past a `requires` too: a
name reachable only out through the constraint's own container is refused as
well. What the sort genuinely reaches is untouched — `import
anthill.prelude.Ord.{gte}` still resolves through `Ord provides WeakOrd` and
`WeakOrd requires PartialOrd`, and `import anthill.prelude.{some}` still reaches
`Option`'s exposed constructor. Narrowing the form further, to the members a sort
*offers* (§8.6's conversion rung), would make the import agree with the qualified
address outright; that is a separate decision, because a `requires` is contents
of the thing imported under the rule above.

**A parent link needs a scope to link.** The wildcard form's path must name a
**namespace** (§5.1) or a **sort** (§5.2) — the two declarations that *can have*
contents — and a `requires` must name a **sort**, since it names a spec and a
namespace declares no operations to dispatch against. A path naming anything
else (an operation, a const, an entity declared *inside* a sort) is **refused,
naming the kind it turned out to name** (WI-988, WI-993), because neither thing
it would otherwise do is what the author asked for: the link either resolves
nothing at all, or — where the named declaration's own scope is enclosed by the
sort that declared it — brings in every name of that sort and of the namespace
above it, none of which the author wrote. "This line did nothing" is not a
diagnosis a reader can act on, so the kind is part of the message.

The test is on the **kind**, not on whether the scope currently holds anything:
an empty namespace, a spec with no operations, and §6.3's eponymous constructor
(`entity Point(…)` at top level, which *is* a sort, so it passes on either of
the two roles its one name plays) are all admitted. Refusing on emptiness would
make the same program load or not depending on declaration order — a sort's
rule-introduced members are registered *after* imports are wired, and a
`namespace X … end` secondary entry may add members from another file entirely.

Since WI-1089 the plain form links no parent at all, so this refusal is the
wildcard form's and the `requires` clause's.

**Variant exposure.** A sort that declares entity constructors exposes **only
those constructor (variant) names** to its enclosing scope, by linking its
scope as a non-enclosing parent whose `exposed` set is exactly the variant
names. So bare `Open` resolves to `WorkStatus.Open`, while the sort's
*operations* never leak as bare names (they are reached via `Sort.op`,
`requires`, or wildcard). Two sorts exposing the same variant name make that
bare name **ambiguous** rather than letting one silently win.

`exposed` filters **this link and no other**. It says what a sort leaks
*outward* to the namespace around it, which is a different question from what a
`requires` clause or a wildcard import reaches *inward* — and the two are told
apart by which clause wrote the link, since all three are non-enclosing. Read as
a property of the far scope instead, adding one unrelated `entity` to a spec
made its `exposed` set non-empty and hid every one of its operations from every
`requires` caller, one line apart, and made the last clause of the paragraph
above false (WI-M460D). Invisible until then only because no stdlib spec
declares a constructor.

**Exposure reaches the enclosing scope, not the types inside it.** A constructor
leaked this way is written unqualified *in that namespace*; it does not reserve
its short name against the **members** of the other types declared there. Two
types in one namespace may name their operations, consts and constructors freely
against one another — see §8.7, *members and constructors are named per type*.
This is why 059 R4's capture rule does not follow the exposure link: the leak is
automatic, so the presence of an exposed `merge` says nothing about whether any
body inside a sibling sort reads a bare `merge` (WI-999).

An **import** spends that exemption. `import a.Colour.*` or `import a.*` is the
author asking for those bare names at this address, so a declaration taking one
*is* a capture and is refused. The PLAIN `import a.Colour` is not: since WI-1089
it binds the name `Colour` and brings no variant into view, so nothing at this
address was asking for a bare `Red`. This holds along the whole path, not just at the
imported hop: `import a.*` brings in the namespace, and the constructor arrives
one exposure hop further on — it is still a name the import put in view.

A `requires` or `provides` link is not the exposure link at all, so the capture
walk follows it like any other — and every name it reaches is then excused by
the relation itself, a sort being free to name its own members beside the spec
it requires (§8.7). It therefore yields no refusal either way. Said as a rule
rather than as a case, so the two questions stay apart: what a link filters is
decided by which clause WROTE it, and never by whether the scope it lands on
happens to declare a constructor (WI-M460D).

**Constructor patterns resolve against the scrutinee, not the scope.** A
constructor name in a `match` case (`case Red`, `case some(?x)`, `case nil()`) is
**not** resolved through the general scope order above. It is resolved
**type-directedly against the scrutinee's own constructors**, by short name:
`match c case Red` with `c: Color` binds `Red` to `Color.Red` because `Red` is one
of `Color`'s constructors. A `case`-name that matches **none** of the scrutinee's
constructors is instead a plain **variable binding** (`case x`) — so `case` on a
bare name is inherently ambiguous between "nullary constructor" and "binder", and
only the scrutinee's constructor set decides. Because that set is known only from
the scrutinee's *type*, this resolution happens during **type-checking**, not at
load; the loader carries the pattern name unresolved (as a fresh binder symbol), and
the typer **rewrites** each resolved one into a constructor pattern before the body
is stored. The rewrite is what makes the two spellings one language rather than two
(WI-20260827-EJ5F5). While the resolution was read only by the exhaustiveness check
and the arm's Γ fact, everything that *runs* — the evaluator, `folded_call_match`'s
case split, the C++ backend — still read the stored pattern, where a bare name was a
binder: `case red -> 1` matched **everything**, every later arm was dead, the
operation returned a wrong value, and no pass said so.

**An ill-typed scrutinee is an error for the whole `match`.** Because the arms' pattern
resolution, exhaustiveness and Γ facts are all read off the scrutinee's *type*, a
scrutinee that does not type leaves the match with nothing to resolve against — so its
error is the match's error, reported and not swallowed, and the arms are not checked
against a scrutinee of unknown type. This is worth stating because the typer once did the
opposite: it type-checked the arms against no scrutinee type at all and dropped the
scrutinee's own diagnostic, so a program with an ill-typed `match` subject **loaded
clean** and failed (or silently misbehaved) at run time instead. One consequence of that
is why a `match` supplies **no expected type** to its subject, which matters for the
author: a callee whose type parameter appears only in its *return* has nothing to pin it
in scrutinee position, and must be written with the argument — `match
term_as_entity[WorkItem](t)` rather than `match term_as_entity(t)` (WI-20260829-1SSXM).

**Nullary only, and at every depth.** A bare name denotes a constructor only when
that constructor takes **no fields**. `case cons` over a `List` names one that takes
two, so the written text is not a value, cannot be one arm of a case split, and stays
a binder — hence a catch-all, which is also what the exhaustiveness check and the Γ
fact read it as, so the three cannot disagree. Every position asks its **own** type,
not just the outermost one: a nested `case some(red)` resolves `red` against the
field's constructors exactly as the whole pattern resolves against the scrutinee's. A
written annotation opts out — `case (red: C)` is a binder, and that is the repair when
a binder's name collides with a constructor. The annotation answers the question for
**every** reader at once, not just for the matcher: an annotated arm covers nothing, so
the exhaustiveness check still counts the constructors it does not name, and its Γ carries
no ground pattern fact. The rule belongs to the **`match` arm** alone: a `let` or `lambda`
binder is irrefutable, so a bare name there binds whatever the surrounding scope calls its
constructors.

**The arm's own text follows the rewrite.** `case red -> red` means `case red() -> red()`:
the body and the guard name the constructor, not a binding, because the arm no longer has
one. This is a *consequence* of the rewrite rather than a separate rule, but it has to be
stated because the loader gets there first — it puts an arm's written binder names into a
local frame before any type exists, so the body's `red` was already pointed at a binder the
rewrite then removes. The typer re-points those references as it rewrites the pattern. The
parenthesized spelling never needed it (`case red() -> red` reads `red` through the
ordinary scope order, since the loader opens no frame entry for a constructor pattern), and
that is the point: without the re-pointing the two spellings would differ again, in the
opposite direction.

It is a name **lookup** scoped to the scrutinee's constructors —
distinct from the general `resolve_in_scope` above (which ignores the scrutinee and
could pick a different sort's same-named constructor) and from sort *identity*
comparison. No ambiguity arises within one match: a sort's constructors have
distinct short names, and the constructors compared for exhaustiveness are the
resolved scrutinee symbols, compared by identity.

A pattern is typed at the position it is written at. A literal pattern is admitted where
a value of the literal's type is; an applied constructor pattern where a value that
constructor builds is — at a position typed at the constructor's sort, at the entity
itself, or at a sort the constructor's sort provides; a tuple pattern at a tuple type, and
`()` at `Unit`. Anything else is a load error naming the position's type and the
pattern's. Over `sort Box { entity box(v: Int64) }` and `sort Shape { entity circle(r:
Int64) }`, with `b: Box`:

```anthill
match b case 0 -> 1 case _ -> 2              -- refused: expected Box, got Int64
match b case circle(r) -> r case box(v) -> v -- refused: expected Box, got Shape
match b case (x, y) -> 1 case _ -> 2         -- refused: expected Box, got a tuple
let circle(r) = b                            -- refused, as the arm is
match b case box(v: "a") -> 1 case _ -> 2    -- refused at the literal: expected Int64, got String
```

The rule is asked of every sub-pattern at the type threaded to it, and wherever a pattern
is written: a `match` arm, guarded or not, a `let`, a lambda's parameter. A position typed
at a sort that others provide admits their constructors — over `s: Stream[T = Int64]`,
`case cons(h, t)` is admitted, a `List` being a `Stream`. A position typed at a type
parameter of the enclosing operation or sort, or at a projection off one, admits none of
the three: inside a body the parameter is rigid (§8.1), so `operation f[T](x: T) -> Int64
= match x case 0 -> 1 case _ -> 2` is refused as `if x then …` is. A position whose type is
still to be inferred is not judged, and the pattern is a run-time test there.

The count of a tuple pattern's components is not part of the rule: a tuple-typed position
admits a tuple pattern of any count, and one whose count differs does not match. A
lambda's binder list is its parameters and not a tuple pattern; how many a slot takes is
said where the lambda is passed. A lambda parameter with no annotation and no expected
type takes the type its pattern states, where that is a literal's or a constructor's of a
sort without parameters: `lambda circle(r) -> r` is a function of a `Shape`.

An applied constructor's name is read as a bare one's is: a name the scope does not
resolve is looked up among the position's own constructors, so a case needs no import —
over `x: X`, `case e1(v)` is `X.e1`. The stored pattern names the constructor that was
found, and a value matches it only when that constructor built it: two constructors whose
names end in the same segment are two constructors. A name that denotes no constructor is
a load error. The marker of a `{…}` or `[…]` literal is no case of `Set` or `List`. A set
is read through its operations and not matched: `Set` is a spec its providers implement, and
a pattern over a set's value — `anthill.reflect.SetLiteral(a, b, c)` included — is refused, as
a pattern over any value of a sort with abstract values is. `SetLiteral` remains the form a
set literal is written in, matched where a term holds it as data.

**Named-argument labels and field selectors resolve by short name, too.** The same
lookup-not-identity principle governs other *written names matched against a known
set*. A **named argument** (`op(label: v)`) resolves its `label` against the callee
operation's parameter names; a **record/tuple field selector** (`t.field`, or a
destructuring `let (field, _) = …`) resolves `field` against the aggregate's declared
field names. Both match by short name, because the written label is a bare source
identifier while the parameter or field it names is registered under a *qualified*
name (`Iterable.find.pred`, `Point.x`). Within one candidate set the members have
distinct short names, so the lookup is unambiguous. This scoped **name lookup** is
legitimate exactly as constructor-pattern resolution is — and categorically distinct
from **sort identity** comparison, which is always by the resolved (canonical) symbol
and *never* by last segment: a top-level `sort Ring` and `anthill.prelude.algebra.Ring`
are different sorts even though they share a short name. Short-name matching in the
kernel therefore survives only for name resolution against a scoped set, never as a
test of whether two sorts are the same.

**The subtype relation's nominal leg is inside that rule** (WI-872). "Is this type that
type" is a sort-identity question wherever it is asked — at an argument, a field, a
return, or when deciding whether a provision is *about* a carrier — so it is answered by
the resolved symbol. A user sort may therefore be named for a library sort freely: a
local `sort Pair` beside `anthill.prelude.Pair` is a different sort, and neither shadows
nor reserves the other. Reading identity by last segment here is not a locally-wrong
answer but two opposite ones at once, which is how such a violation shows itself: at a
*value* position it **accepts** a foreign sort of the same short name (a silent wrong
value), while at a *dispatch* it **refuses**, the foreign sort's provision being offered
and its condition then failing at that sort's own parameter — reported as an
implementation mismatch rather than as the name collision it is. Because both sides of a
type mismatch render by short name, such a pair prints as `expected T, got T`; the
diagnostic names the two qualified sorts, since those are the repair.

**Distinct labels within one argument list** (WI-809). A named-argument list may not
repeat a label, whatever the callee is: an operation, an entity constructor, a
function value, a `fact`, or a rule-body atom. The second occurrence names a slot the
first already bound, so it cannot be read back by name and the slot it displaces is
left unbound — measured, `mk(a: 1, a: 2)` against `entity mk(a: Int64, b: Int64)` used
to build a value with two `a` fields and no `b`, with `.b` failing only at run time.

This is checked as **syntax**, since whether one list repeats a label needs no type
information; one rule therefore covers every callee shape at once, and it is the same
distinctness principle as §4.5's tuple components and §6.3's entity fields. Two
related checks remain *semantic*, because neither is decidable from the argument list
alone: an **unknown** label (it must be matched against the callee's parameters), and
a label that re-binds a parameter already filled **positionally** (`f(3, acc: 10)`).

**Named arguments to a function value.** Where the callee is not a named operation
but a **value of function type**, a label meets the component of that type's `A`
that carries it (the application match, §4.4): with `f: (acc: Int64, x: Int64) ->
Int64`, both `f(x: 10, acc: 3)` and `f(acc: 3, x: 10)` give `acc = 3` and `x = 10`,
and so do they with `f` written `Function[A = (acc: Int64, x: Int64), B = Int64]`,
the same type. The value's **type** governs, not the parameters of whichever callable
is finally passed: that callable met the type where it became a value (§4.4), by
label where the two tuples carry the same labels and by position otherwise, so an
operation whose own parameters read `(a, b)` remains a legal argument for
`(acc, x)`. An unknown label is a load error, as for an operation call; a
duplicated one is refused earlier still, by the syntactic rule above.

A function of **one** parameter has no binder name in its type, so a label naming it
is rejected with a located error rather than resolved: `(v: Int64) -> Int64` is
`Function[A = Int64, B = Int64]`, and `f(v: 1)` is refused. Where that parameter's
type is a tuple, a label meets its components: over `(t: (a: Int64, b: Int64)) ->
Int64`, `f(a: 1, b: 2)` is `f((a: 1, b: 2))`.

**Inherited operations.** When a sort gains an operation through `requires`
(spec auto-binding, §8.7), a derived rule it supplies for that operation binds
to the **inherited** operation symbol — it does not mint a new shadowing symbol.
So `Ord`'s `eq` law contributes to `Eq.eq`, and a scope that reaches both
resolves `eq` to a single symbol, not an ambiguity.

Visibility is enforced during resolution (load/assert) and at query time.

### 8.7 Algebras

An algebra is not a separate syntactic construct — it is the **typing structure that emerges** from declarations within a sort body:

- **Unspecified sub-sorts** (`sort T = ?` inside a sort body) define the type parameters of the algebra.
- **Entity constructors** define concrete inhabitants (ADT variants).
- **Operations** define typed behaviors with contracts.
- **Rules** (including constraint sugar) express laws.

A sort-with-body that contains unspecified sub-sorts, operations, and laws IS an algebra. When an `Implementation` fact provides carrier bindings (`carrier: { Scalar = float, Vector = CudaDeviceBuffer[float] }`), it instantiates the algebra for a specific host language.

**Parametric structure:** Unspecified sorts inside a sort body serve as type parameters. A sort with unspecified sub-sort `T` is a parametric module — instantiated via inline type expressions `List[T = Int64]`. For example, `anthill.prelude.List` has unspecified sub-sort `T`; using `List[T = Int64]` inline produces a list-of-integers.

This also supports type class-like patterns: a sort declaring `sort A = ?` and `operation combine(x: A, y: A) -> A` with laws is a specification that any type with a `combine` operation must satisfy. Using `MyType` in place of `A` via inline binding instantiates the specification for a concrete type.

**Spec satisfaction:** To declare that a concrete type satisfies a parametric spec, write a `provides` clause — in the carrier's own body, or in a `namespace <Carrier> … end` secondary entry at its address when the carrier is declared elsewhere:

```
-- Int64 satisfies Eq, Ord, and Numeric
namespace anthill.prelude.Int64
  provides Eq[T = Int64]
  provides Ord[T = Int64]
  provides Numeric[T = Int64]
end
```

A provision **binds** the spec's type parameters and its operations, by name (`provides PartialEq[T = Color, eq = ceq]`); an operation of a spec the spec provides is one of its names too, and the binding goes to the floor that declares it (§5.1, WI-20261126-DHB0C). A binding of any other name is a **load error** naming the spec's parameters: `provides PartialEq[T = Other, foo = W.oeq]` binds nothing anything reads, and it used to load and leave `Other` with no `eq`, refused downstream "none is written".

For built-in types, the operations are primitive (provided by the runtime). For user-defined types, the `eq` family may be given by rules — as **predicate heads on a member the carrier binds as its equality**:

```
sort Color
  entity red
  entity green
  entity blue
  operation ceq(a: Color, b: Color) -> Bool
  rule ceq(red, red)
  rule ceq(green, green)
  rule ceq(blue, blue)
  provides PartialEq[T = Color, eq = ceq]
  provides Eq[T = Color]
end
```

Every part of that is load-bearing, and each was measured (WI-1092). The clauses are **predicate heads**, so they are indexed under `ceq` and the eval→SLD `eq` bridge (WI-625) can prove them; written as equations (`rule ceq(red, red) <=> true`) they index under the connective instead, `ceq` owns nothing, and the operation is unrunnable — §5.3. There is no `rule ceq(?_, ?_) <=> false` catch-all beside them: the sub-proof is a closed test over a complete search, so an unmatched pair is unequal by absence. And the **binding** is what points the carrier's equality at those clauses: the same rules under a bare `provides Eq[T = Color]`, with no member bound as `eq`, are never consulted — nothing dispatches to them and structural equality answers instead. The binding may also be written from outside the sort's own declaration, in a `namespace Color … end` secondary entry, as `provides PartialEq[T = Color, eq = Color.ceq]`.

**Only `eq` may be bound (WI-1125).** Every binding form on this page — a member of the carrier, `provides PartialEq[T = Color, eq = ceq]`, a witness sort's member, the same clause written in a secondary entry — supplies `eq` and only `eq`. Supplying the carrier's **`neq`** through any of them is a **load error** (`CarrierSuppliesNeq`), because `neq` is a body in `PartialEq`, the negation of the carrier's `eq`: such a binding would be a second answer, and beside an `eq` it could only contradict the equality that decides. §8.3 states the rule and the two shapes it covers; write the `eq` and `neq` follows. A member merely *named* `neq` that does not compare the carrier's own values — an abstract spec's `neq(a: T, b: T)` for its own parameter, or an unrelated helper on a witness sort — supplies nothing and is untouched.

This rule-given shape is specific to the **predicate-shaped** `eq`/`neq` family. It does **not** generalize to value-returning operations: under WI-818 ("Backing is executable", §8.7) a rule is a law, not backing — a concrete carrier providing a spec must back every other declared operation with a runnable body or a builtin, or the load is rejected. A host-realized carrier and a witness provision are held to the same rule (§5.4, *A body-less operation must have something that can run it*).

Different namespaces may declare different providers of the same spec for the same type (e.g. different orderings). An `import` governs **visibility** — which names one file's text may write — and nothing else: it does not choose among providers, and it does not gate the rule below, which is **global**. Whether a second provider is admitted is decided at load from what every loaded file declares, not from what one file imports; and among the providers so admitted, the **call** selects, by binding the requirement slot (§5.4). That is the subject of *Instance coherence*, immediately below.

**Instance coherence.** Selection is **explicit and per-call**, not per-scope (proposal 058 §8; design notes in `docs/design/spec-instance-dispatch.md` and `docs/design/058-implementation.md`).

*At most one default per carrier.* A spec has at most one **default** provider for a given carrier: the carrier's own provision where one exists — inferred, so the existing library needs no marks — or the provider a `DefaultProvider` row names, written either as the `default provides Spec[…]` modifier on the provision or as a by-reference `fact DefaultProvider(spec: …, provider: …)` (§5.1; which of a spec's parameters is the *carrier* is settled there too). Two default rows for one carrier are a **load error naming both**, each by its provider, its carrier, and whether it was *declared* or *inferred* — the inferred row has to be named because the author never wrote it, and would otherwise read the error as firing on a single declaration. That is `AmbiguousDefaultProvider`, raised by the `one_default` check, which compares rows at carriers that **overlap** rather than at carriers that are equal, so a ground row beside a parametric one for the same family collides while two disjoint ground rows coexist. A carrier may be a tuple or an arrow as well as a sort, and two such carriers overlap as a call is matched to a provision: two tuples where their labels are one, position by position, and their components overlap; two arrows where their parameter lists pair as two arrows are related (§4.4: the names line up, or one list is written without names), their parts overlap, and their rows can be one row — the same row, or either open at a row parameter, which a call binds to its own row (§5.2). That pairing is not transitive, and it is asked of two carriers at a time. Marks at `(a: Int64, b: Int64) -> Int64` and at `(x: Int64, y: Int64) -> Int64` therefore coexist, since those two lists do not pair, and a call at `(Int64, Int64) -> Int64`, which both answer, takes neither and is refused as a tie; a mark at either named list beside one at the unnamed list is the load error. Nothing *displaces* a default; a rival only collides with one, because a self-providing carrier already holds the inferred row: **fill silence, never overwrite speech.**

*A second provider is permitted, gated on nameability.* Two providers of one spec for one carrier may coexist — if and only if **every** candidate can be *named*, since the repair for an unselected call is to write a name. A witness sort has one, its declared sort name; an instance fact has none — its identity *is* the bindings it asserts — so a group containing one keeps the load-time refusal (`MixedProviderKinds`, or `AmbiguousInstanceFact` for two facts). A provider that must coexist with another declares its name, by being written as a witness sort. Two *texts* naming **one** provider are one candidate rather than a group of two — see *One carrier declaring one spec twice* below. Nameability buys coexistence only where a **call site** exists to spend the name at. Semantic equality has none — `eq` dispatches from **unification** (§8.3), so no written call could carry a bracket — and it is therefore coherent permanently: two `eq` suppliers for one carrier are a load error (`AmbiguousEqDispatch`, `build_eq_dispatch_index`) however nameable each is, and the same holds of the `neq` beside it (§8.3, WI-1125). The general form of that rule: a read asking whether a provider **exists** stays boolean, while a read that **selects** one goes loud on the second candidate — at load where it has no later site to complain from, at the use site where it has one, and never by first match.

*Which one a call gets.* Against a carrier with two candidates a dispatch says **which**, by binding the requirement slot at the call — `fold[Monoid = AddM](xs)`, §5.4, whose validation rules are stated there. An **unselected** dispatch takes the **default** when exactly one of the *tied most-specific* candidates is it. Specificity ranks first, where the candidates are *provisions*: one head is more specific than another where the other's provision answers at it and its own does not answer at the other. At a `Dog`, a provision at `Dog` is more specific than one at `Animal`, and that one than one at `Being`; one at `Box[B = Int64]` than one at `Box[B = B]`; one at a variant than one at its sort. Such a candidate wins outright, so a default is a fallback and never a competitor. Two heads neither of which is more specific than the other are tied, whatever each one fixes: provisions at `Tri[A = Dog, B = Animal, C = Animal]` and at `Tri[A = Animal, B = Dog, C = Dog]` are tied at a `Tri[A = Dog, B = Dog, C = Dog]`. `Nothing` is below every type, so a provision at any head answers at it — at a sort, an application, a tuple or an arrow — and they are ranked as at any other type. A provision whose conditions, or whose sort's own `requires`, ask about a parameter of its head that `Nothing` leaves open is no candidate there, since which of its instances answers would be a guess: `ListDesc provides Desc[T = List[T = E]]` under `requires Desc[T = E]` does not answer `Desc[T = Nothing]`. Inside a provider's dictionary, a requirement the provider itself provides is answered by its own provision where no candidate is more specific, in both halves of the dictionary: the one that holds the spec's own `requires` at the provider (`TOrd requires POrd[T = T]`) and the one that holds the provision's own conditions. A witness `AscW` that provides `TOrd` and `POrd` at `Animal`, used at a `Dog` that provides its own `POrd`, takes `Dog`'s; and under `Animal provides Desc[T = Animal] :- Desc[T = Dog]`, with `Dog` a subtype of `Animal`, the condition is answered by `Dog`'s provision and not by `Animal`'s again. Where they are supply **routes** rather than provisions — a carrier's own member, an instance fact's binding, a witness sort's member — there is no specificity relation between them to rank by, so all of them are tied and the default arbitrates directly. And *exactly* one, never the first — two tied candidates naming one provider leave the tie standing, since a default names a **provider** and does not arbitrate between two of that provider's own texts. Otherwise the dispatch is an error naming **every** candidate. Which *repair* the message offers depends on the route the tie was reached by, and only the dispatch routes offer the bracket: a tie raised while a requirement **dictionary** is being constructed names its providers and asks for the element to be pinned, since that is what its own site can act on — the bracket is still the fix, but that message does not spell it. *Where the ambiguity error is raised* below says at which phase each route refuses, and by which route each rival is named.

*A call that names its witness.* `Spec.op[Spec = W](…)` runs `W`'s instance whether `op` has a body or not: `W`'s member where it writes one, the spec's body where it does not, and that body's own calls read `W`'s instance (proposal 073 §3). Nothing the carrier finds decides it — not the carrier's own member, not another witness's, not the carrier's own provision: beside `A`'s `viaRecv` answering 7, `Mk.viaRecv[Mk = W2](a(n: 9))` answers `W2`'s 8, or the default's 5 where `W2` writes none. The instance is the one `W` provides at the call's types. A receiver that leaves a slot no type decides is read at the instance `W` provides covering it: beside `OptIntBoxH` at `Box[V = Option[T = Int64]]` and `OptStrBoxH` at `[… = String]`, `Holder.size2[Holder = OptStrBoxH](box(v: none))` answers `OptStrBoxH`'s, where the unselected call is refused (§5.2). A call that says nothing of the carrier — `Mk.viaDefault[Mk = W2]()` as a `match` scrutinee — is at the carrier `W`'s provision writes. A witness with no instance at the call's types is a load error naming it: `Holder.size[Holder = IntH](box(v: none))` over `IntH provides Holder[C = Int64]` (WI-20261003-FFY4R).

*A provider named with its type arguments* (proposal 074 stage 4). A bracket that names a provider may write the provider's own type parameters, by name or by position (`Additive.add[Additive = ProjAdditive[X = Int64, Y = Meters]](…)`, `ProjAdditive[Int64]`), and `Dictionary.instance`'s key names one the same way (§8.2): those arguments fix the parameters the call's goal does not, and a parameter the goal fixes keeps the goal's type, so `ProjAdditive[X = Int64]` at `Additive[T = Meters]` is `Y = Meters` from the call, and a bracket that writes another type there (`ProjAdditive[X = Int64, Y = Tens]`) is refused, naming both. `ProjAdditive` derives `Additive` at `Y` through an `Iso` from `X` — `requires Additive[T = X]`, `requires Iso[A = X, B = Y]`, `provides Additive[T = Y]` — and named at `X = Int64` its construction is `Int64`'s `Additive` and the `Iso` from `Int64`, finite: `m(v: 2) + m(v: 3)` through it answers `m(v: 5)`. The arguments are part of what the call selects, so two calls naming one provider at two `X` each answer through their own. A provider whose `provides` leaves unbound a parameter its `requires` or its conditions read, and which has no values of its own, is **chosen only where a bracket writes it**, with that parameter fixed: the order above passes over it, since nothing at an unselected call says which `X` its dictionary is built at — before this rule such a provider was a candidate at every `Y`, and every call that reached it was refused as a cyclic construction. A goal it alone would answer is refused, naming it and the bracket that chooses it (`Additive = ProjAdditive[X = …]`); a bracket that names it without the parameter is refused, naming the parameter to write; a goal no provision could answer even named (`Additive.add(true, false)`, no `Iso` reaching `Bool`) is refused about its own type. A parameter nothing reads leaves no construction open (`sort P { sort A = ?  sort B = ?  provides Apply[F = (A) -> A] }`), and a provider with values of its own takes its parameters from the value's type: both are chosen as before. A named requirement slot is no such parameter: a sub-goal or a bracket's value position answers it (§5.2).

*Embedded requirements: named or anonymous, not scoped.* A sort's own `requires` slots are decided by whether the slot is **named** (§5.2), not by the scope the sort was written in. A **named** slot is an ordinary type parameter, so the chosen provider is part of the sort's **type identity** and every value of that type carries it: `SortedSet[T = String, O = ByLength]` and `SortedSet[T = String, O = Alphabetical]` are *different types*, and merging them is a type error before it is a wrong answer. An **anonymous** slot is a **constraint** — solved, not recorded — so it fixes nothing about the type and is re-answered at each dispatch, which is why two `Map[K = Int64]`s cannot differ by which `Eq` satisfied them, and why a container's key requirement stays outside its type's identity — the `Map[K = Float]` repair is the **newtype** `TotalFloat`, which changes the *type*, where selection changes only the *witness* (§8.3).

*Consequence.* Two routes to `A[X]` agree unless a call site deliberately says otherwise — the coherence a diamond needs is a property of the calls, not of the importing scopes. Implicit scope-directed selection — a nearer provider silently winning, or providers ranked by the caller's imports — is deliberately **not** the rule (proposal 058 §7). It cannot express the need at all (`fold[Monoid = AddM](xs)` beside `fold[Monoid = MulM](ys)` wants both providers in one body, and a `SortedSet` chooses its order per *construction site*), and it would let an added `import` change what a program computes.

*And the whole premise is WHOLE-PROGRAM, which is what makes all of this decidable at load.* A dictionary layout is defined over the whole knowledge base (WI-857), so is provider search, and so is the member set a receiver dispatches against — every load sees every file, nothing is compiled separately, and therefore **no declaration anywhere can invalidate a previously compiled call site, there being none**. Under that model a secondary entry (§5.1) is exactly as consequential as an edit to the type's own declaration: there is no boundary for anything to cross, which is why the entry rules are argued from *who a declaration binds* rather than from any layout cost — there is none to charge. What the premise does not reach are the questions a compilation module would own: two units that each declare an orphan provision and are **never loaded together** are a pair neither `one_default` nor any load check ever sees, and whether a `namespace X` is an ordinary namespace or a secondary entry depends on which other units are loaded (§5.1). Those are recorded rather than answered; proposal 059 §*Where this leads* argues they are one mechanism — package openness — and not three.

*Where the ambiguity error is raised.* A tie reaching this paragraph is one the default rung did not arbitrate — no default row names any candidate, or two of the tied candidates name the same provider. Such a tie is refused before anything runs, where the call that meets it is typed. A carrier that provides a spec *itself*, beside a second sort providing the same spec for it, is no tie: the carrier's own provision is the default (*At most one default per carrier*, above), so an unselected call takes it and a call naming the second sort takes that. A tie at a **requirement** is refused where its dictionary is built: with witnesses `W1` and `W2` each providing `Desc[T = Leaf]` and no default, `f(leaf)` over `f[A](x: A) -> Int64 requires Desc[T = A]` is a load error naming the requirement and both providers, rather than proceeding without the dictionary, and `f[Desc = W2](leaf)` answers by `W2`. Choosing which impl runs for a spec-op call is a separate step, and it is refused the same way (WI-842): when the receiver's carrier has two suppliers of the operation — its own member, an instance fact's binding, a witness sort's member — the refusal names the operation, the carrier, and each candidate *by its supply route*, since the three are written in three different syntaxes and the author must know which text to delete. Which repair the message offers depends on whether any rival can be *named*: a `[Spec = Witness]` bracket names a provider — a body-less operation's dispatch, a defaulted one's instance (*A call that names its witness*) — so it separates rivals only when one is a witness sort; a carrier's own member and an instance fact have no name (*A second provider is permitted, gated on nameability*, above). When nothing is nameable the message says to keep exactly one text rather than suggest a spelling that would be refused. **Where** the tie is raised is a separate question, and it is answered before anything runs: when the carrier is pinned *statically*, the refusal is a **load** error, since the span, the carrier and the candidate list are all in hand at the moment dispatch declines to select (WI-1012 for a **defaulted** operation, WI-1027 for a **body-less** one). Nothing waits for the call. A value typed at an abstract sort is its instance and holds that sort's operations (proposal 073 §2), so two suppliers there are the same load refusal; a call whose carrier is a type parameter is answered by the dictionary its caller builds, and a tie there is refused where that caller is typed, as above. The two halves refuse *different* counts, and the difference is not an inconsistency. A defaulted operation's suppliers are counted with no dispatch resolution — a call that names its witness is answered by that witness's instance and counts none — so two suppliers of an unselected call are always a tie. A body-less operation's call is resolved first, so a call site *can* choose — with a `[Spec = Witness]` bracket, or by one provision being strictly more specific than another — and those choices are made by the dispatch resolution before any tie is counted. What that resolution cannot weigh is a supplier which is not a provision at all (the carrier's own member), or one whose operation binding a same-named member of the carrier overrides (an instance fact's). Two suppliers with one of those among them were never chosen between, and that is what the load refusal on this half names. Inside SLD resolution a tie that reached the runtime would *delay* the bridged evaluation instead of aborting the enclosing rule, so a rule would report it by not answering; nothing a program writes reaches it. A rule-body goal whose dictionary the provider facts do not determine is refused at load (WI-20260922-0DK3H, §5.4), a rule body's call that meets a tie is refused at load as an operation body's is, and a host call is typed as the same call in an operation body (§8.2). A **top-level query** is the one runtime call site that does have a moment to be loud at — its own, the moment the pattern is converted — and it uses it: a query naming a spec-op call whose carrier has two suppliers is refused before it runs, in the same wording and naming each rival by the same supply route (WI-1044). A query has no enclosing rule to protect, and belonging to none is also why no load pass sees it. A rule body that names the spec operation *directly* is type-checked through the same call path on **both** halves — defaulted (WI-1026) and body-less (WI-1043) — so the load refusal and the override rule reach it there, wherever the call names the operation. Such an atom is then type-checked in full (WI-1056), so an ordinary type error inside one — a `String` argument where `Int64` is declared — is a load error wherever it is written, rule body and operation body alike; the one failure deliberately not reported there is a dot whose receiver has no static sort, which an untyped rule-head variable always is (WI-282). The general rule-body call is decided too (WI-1058), and what decides it is the **position** it is written in rather than its functor alone: at *goal* position an atom is a connective, a resolver builtin, a fact pattern, an instance claim, or a **subgoal** — and a subgoal is checked against the clauses its functor heads (a goal no clause can match by shape, e.g. the wrong arity, is refused naming the rule and both shapes) rather than against a signature it has not got. At *data* position a term is not type-checked at all, deliberately and by measurement: the call ladder is expectation-directed and scope-sensitive (a sort name denotes a `Type` only in a slot that expects one; a node under a `lambda` needs its binder), and type-checking a data slot also *rewrites* it, which changes what the rule means. A data slot gets the one context-free check it can have — that its functor names something — described under §5.3 "Naming one from elsewhere". An implementation supplied only by an instance fact's binding (`namespace Leaf provides Desc[T = Leaf, describe = otherDescribe] end`) is reached from a rule body as from an operation body: the call is decided at load. A call written as a **dot on the receiver** (`x.describe(?r)`) resolves the member on the receiver's sort by name, before any spec is consulted — but that resolution is now asked the same question the named spellings are asked (WI-1035): where the member it finds backs a spec the receiver provides, and that operation has a second supplier for this carrier, the dot is refused too. This holds on both halves and in an operation body and a rule body alike. On a *concrete* carrier the call is still dispatched to the member, and what a rival changes is only that route order no longer decides silently. On an *abstract-spec* receiver there is no static carrier to count for, so the dot instead hands the call to the spec operation and the receiver's instance decides it (proposal 073 §2) — the same reader the qualified spelling reaches, refusing at the call when two texts supply one implementation (WI-1038). A receiver typed as a **`requires`-constrained type parameter** is the third case and reads the same way (WI-1119): the parameter names no sort whose members could be searched, so the dot resolves the member against the specs that **constrain that parameter** — the clauses on the enclosing operation and on its sort alike, transitively through their `requires` graphs — and hands the call to the spec operation for the dictionary the constraining clause holds to decide, exactly as the named spelling `Spec.member(x)` does under the same clause (§5.4). A clause lends its spec's members only where it constrains *this* parameter: `probe[A, B](x: A, y: B) requires Desc[B]` does not resolve `x.describe()`, and refusing it is the same rule that stops the clause from licensing the named spelling there. Two constraining specs declaring one member name are refused naming both, rather than settled by the order the clauses are written — the requires-*refinement* rule below already settles the orderable case, and unlike the two ladders above there is no distance between a clause on an operation and a clause on its sort for a first-match to mean anything. They are rivals only where the *call* cannot tell them apart: a candidate the dot's own argument list could not reach is not counted, on the same ground the shadowing rule below starts from (equal arity), and for the same reason a tie must not be reported by suggesting a spelling that is itself refused. A member no constraining spec declares is refused as an unresolved member, naming the parameter and *every* spec that constrains it — including one whose operations receive on nothing, since the author wrote that clause and must not be told to add it. A requirement that is merely *unpinnable* at the argument types is a different case, and **WI-20260921-3G1YT settled it: a declared `requires` is owed by the caller *because it is declared*** — never because the callee's present body happens to read it. The verdict at a call is therefore readable from the two signatures and the caller's scope, and the obligation is discharged by any of three routes. (1) The caller's own `requires`, the ordinary forward: the dep is projected as a read of a slot the caller's frame already holds — the slot of a clause that states it, or, where a clause the caller declares is over a spec that itself requires the dep, a read through that clause's dictionary, which contains its spec's chain. So `total(c: FiniteCollection.C) = size(c)` owes `Iterable[…]` at `c`'s sort and has it, in the dictionary it is handed for its own requirement of `FiniteCollection`. A value in scope holds nothing: one typed at a sort that provides the spec has a provision the caller can name, and the requirement is constructed from it; one typed at the spec itself is not a value of a provider's sort (§8.2). A requirement is constructed at what the call states. A sort written with parameters left out, the type of a result nothing has named (`size(MutableStack.new())`), is that sort at an open slot in each, in whichever element it stands: a provision that leaves those parameters open answers and a dictionary is built, two such provisions are a tie, and a provision at one instance of the sort does not answer. An element the call leaves unconstrained is the load error of §5.2, and where the call fixes the carrier at a sort no provision of the spec can answer for — another sort than each provision names, or a tuple or an arrow no provision is at — the call is refused naming the requirement. (2) A requirement the clause declares, and (3) provider facts that uniquely determine one. A rule body has no `requires` clause of its own; route (2) is its head introducer's guard (§5.3), a contract the clause holds, which discharges that spec's direct `requires` chain at the type parameter it is at — under `FiniteCollection[C = C]`, `size(?ls, ?n)` at `?ls: C` has the `Iterable[…]` that `FiniteCollection` itself requires — and covers the elements its goal leaves unconstrained. Route (3) asks the provider facts whether they leave one answer: where the call pins some elements and exactly one provision could answer at the rest, that completion is the dictionary, and where two survive, or one provision leaves an element abstract so that it answers at more than one completion, nothing is determined.

**A rule-body goal no route discharges is refused at load** (WI-20260922-0DK3H). There used to be two further routes here, both appeals to what evaluation would recover: *value-direction* — the spec declares an operation receiving on its own carrier, so a runtime value can name a provider — and a *searchable pin*, the call pins some concrete element so the resolver has a key to match on at fire time. Both are gone. They answered a load-time question with a runtime one, and what they bought was that a program missing its evidence loaded clean and then reported by **not answering**: a query returning nothing is indistinguishable from a search with no solutions, so the author learned at a query rather than at the call they wrote. A tie among providers is the sharpest case and is now refused where it is written, which is the rule §4.3 already states for every statically-pinned carrier. So is a requirement written at a parameter nothing in the clause fixes, however many providers are loaded, as in an operation body (§5.2): under `sort Ghost` with `requires Zeroable[T = U]`, `Ghost.probe(5, ?x)` over `probe(n: Int64) -> Int64` is refused, and `Ghost.probeAt(?v, ?n)` over `probeAt(x: U) -> Int64`, `?v` a `Leaf`, is at `U = Leaf`. Two exemptions are *not* appeals to evaluation and remain: a callee that is a **resolver builtin** never enters the default body carrying the `requires`, so the slot is never read; and a **marker spec** — one declaring no operations at all, such as `Eq` — has no dictionary to read, so an unfilled slot for it costs its callers nothing. A call whose requirement the clause takes as a condition (§5.3) is not such a goal.

`Error.reify` in a rule body is held to this rule as any call is, and neither exemption applies to its `requires TypePattern[T = T1]`. `TypePattern` is no marker: it declares `admits`, and the boundary calls it. And the provider facts cannot choose the instance: `TypePattern`'s only row, `TypeValuePattern provides TypePattern[T = T] :- TypeValue[T = T]`, is written for every `T`, so it says nothing about which `T1` a call means — only the call can, by fixing the payload's type. So a rule-body call that builds no pattern evidence is refused at load, whether the callee is `Error.reify` or an operation that reifies at its own parameter and declares `requires TypePattern[T = P]`. It builds none when the payload's type is a rule variable's that the clause does not type (§5.3), or there is no payload type at all; a slot the payload's type leaves open, a collection's element, is open in the pattern (§5.4); and a tuple payload, which has no instance, gets the structural former's refusal (§5.4), as in an operation body. A thunk that raises at a payload the clause leaves open is refused at the raise first: the raising call requires the payload's `TypeValue` (§8.7's `Error`), which the clause pins no more than the pattern. Where the slot is filled when the call runs, from the arguments' values — a host's call — arguments that do not pin the payload leave it unfilled, and the boundary refuses to run. A boundary catches every payload only where its pattern is `?`, and none catches by a written row: no row of `TypePattern` may be written (§5.4). (Until proposal 071's stage (c) the boundary required `ErrorTag`, a marker spec whose one row was `Error`'s, and a gate keyed on its name refused the call.)

Where no route discharges it the refusal is still **parked** rather than raised at the call, and that is now about *when* the answer exists rather than about what the question is: an operation is routinely called before its own body is classified, so the refusal is **built** at the call — where the σ that proves the element unpinnable is alive — and **reported** once every body is typed. What was deleted is the gate that then asked whether the callee's body reads the slot. A caller admitted on the strength of a body it does not own breaks when that body changes, with nothing at the call site having moved; and the gate had to be exempted case by case for a callee with no body to walk — **WI-20260921-28TAT** did exactly that for `Error.reify`, whose backing is a frame the interpreter installs by symbol and which reads its `requires` dictionary on every call (`ErrorTag[T = T1]` then, `TypePattern[T = T1]` since proposal 071). That exemption is subsumed rather than kept: there is no walk left to be wrong about a body-less operation. A callee that declares a clause and ignores it is repaired by **deleting the clause**, which is what the measurement behind the old gate — 29 stdlib bodies declaring a chain they never read — was really recording.

*One carrier declaring one spec twice.* A provider may provide a spec many times at **different applications** — its binding of every type-var of the spec: `sort Console` provides `Effect` for each of `ConsoleOutput` / `ConsoleError` / `ConsoleInput`, and a witness `WB` may provide `Coll[C = Foo, Elem = Int64, first = f1]` beside `Coll[C = Foo, Elem = String, first = f2]`, two carriers (§5.1) that a call tells apart by what it fixes (§5.4) as it tells two providers' apart. What is refused, at **load**, is two provisions by one provider that are one carrier and disagree about a binding: two at one application that bind an operation two ways; and, for a self-representing spec, any two that bind a type-var apart, since both are at the provider and `Self.C` would have two readings (`Bag` writing `Holder[C = Box]` and `Holder[C = Crate]`). A provider's OWN provisions of a spec with a dictionary (§5.1: it heads one of their bindings) that bind a type-var apart are two carriers, as a witness's are, and load: `C provides Iter[Carrier = C, Element = Int64]` beside `[Carrier = C, Element = String]`, or `Box provides Show[T = Box[E = Int64]]` beside `Show[T = Box[E = String]]`. A call tells them apart by what it fixes (§5.4). The provider's one view of the spec — what a projection and the provider's bindings at a call read — holds what such provisions agree on and leaves out what they bind apart, so no reader takes the one written first; a projection of a member they bind apart (`c.Element` off a `c: C`) is refused, naming each type. Provisions that agree are merged into one view, so a parameter bound by a later provision and omitted by an earlier one is still read. The dispatch side follows the same rule (WI-1032): two provisions that agree in everything dispatch consults — the carrier and the spec's *type*-parameter bindings — are **one candidate**, not a tie. A carrier writing `provides Spec[…]` in its own body beside the same clause in a secondary entry has said one thing twice, and a call on it resolves rather than being refused. An *operation* binding is not a type-parameter binding and so does not make two provisions differ here; when such a binding rivals an implementation the carrier already supplies, the conflict is reported as the supplier tie above — naming each by its supply route — rather than as two providers.

**One name, one operation (WI-1049; proposal 059 R4 clause 1).** An operation name is declared at most once per scope, and the loader refuses a second declaration, naming both. Anthill has no signature-keyed overloading: a scope maps a name to one symbol, so a second `operation` of that name does not introduce a second operation — it merges into the first and its signature is lost, leaving *which* signature the kernel reports to depend on which was written first. Same-named operations on **different** sorts are not overloading and stay legal: they are distinct symbols chosen by carrier, per the ladder below. A `rule` whose head names an operation is not a second declaration either — for an operation with a body the equational and relational views are *derived* from that body (WI-580), and for a body-less one the rules are what give it meaning (WI-818, WI-881).

**The rule crosses entry boundaries with no special case, and a DECLARATION RESERVES THE NAME whether or not it has an implementation.** Two secondary entries may not declare one operation, and a secondary entry may not redeclare one the main entry declares (§5.1). A body-less declaration is not silence another `operation` may fill: it is the one declaration of that interface, and it may be backed by a resolver builtin or by an `operation_map` in another file or host package (§10.2). So the admission decision never asks whether a body, a mapping or a builtin exists, and never changes when a realization package is added or removed. Measured against `sort String`'s body-less, host-mapped `isEmpty`: a secondary entry supplying `operation isEmpty(s: String) -> Bool = false` used to load clean and its body never ran, the registered host implementation winning before body lookup; it is now refused as a duplicate declaration. That is not a corner case — the host carriers deliberately declare body-less operations whose implementations live in `operation_map` blocks. A separately-written implementation of an existing declaration would need a construct of its own, arbitrated against Anthill bodies and per-language host mappings; it is not an exception to this rule.

**Members and constructors are named per type (WI-999).** *Per scope* above means per **type**, and a namespace is not one flat name space for every member of every sort in it. Two types declared in one namespace may name their operations, consts and constructors freely against one another — `sort SortedSet` may declare `merge` while a sibling `enum EffectExpression` declares an `entity merge`, and those are different declarations, chosen by carrier at the call site. §8.6's *variant exposure* does not change this: it leaks a constructor's short name to the **enclosing** namespace so it can be written unqualified there, and reserves nothing inside the sibling types declared alongside. The alternative would make every constructor name in a namespace a reserved word for every sort in it, which is why proposal 059 R4's capture rule stops at the exposure link.

**Operation coherence across *different* specs.** The ambiguity rule above is about two providers of the *same* spec for one carrier. A distinct question is when a carrier provides several *different* specs that each define an operation of the same short name (e.g. a `List` provides both `FiniteCollection`, which defines a finite `map`, and — transitively — `Iterable`, which defines a lazy `map`). The kernel resolves this in two stages (`find_spec_op_for_provided_sort`):

1. **Provision-graph distance (primary).** It walks the carrier's provided specs breadth-first, *directly*-provided specs ahead of *transitively*-provided ones, and keeps the definers at the **nearest** distance. A `List` provides `FiniteCollection` directly (depth 1), so `FiniteCollection.map` beats `Iterable.map` (depth 2, via `Stream`) outright.

2. **`requires`-refinement (tie-break).** When two or more definers sit at the *same* nearest distance, the one that (transitively) `requires` all the others wins — a spec that requires another is its *refinement*, hence more specific. A `Map` provides `Iterable` **and** `FiniteCollection` *both directly* (a `Map` is not a `Stream`, so it cannot reach `Iterable` transitively the way a `List` does); the tie breaks toward `FiniteCollection` because `FiniteCollection requires Iterable`, so `Map.map`/`filter` are the finite ones too.

A tie with no single most-refined definer is a genuine ambiguity (resolution falls back to first-match and should be avoided — give one a distinct path or name). To deliberately invoke a non-winning op, qualify the call (`Iterable.map(xs, f)`).

**Operation auto-binding.** Operations of a sort another sort provides are implicitly parameterized — like type parameters (`sort T = ?`), they are logical variables bound at instantiation, whether or not the sort takes a type parameter (§5.3). When a sort satisfies a spec via `provides S[T]`, operations with matching names and compatible signatures are **automatically unified** — no explicit binding needed. (The clause was spelled `fact S[T]` until WI-20260917-S8JYF; a `fact` is now an ordinary fact and provides nothing — §5.1.)

The binding gradient:

```
-- Full auto-binding: T=T and all same-named operations unified
provides Monoid

-- Explicit type, auto-bind operations (preferred style)
provides Monoid[T]

-- Explicit rename when names differ
provides Monoid[T, combine = add]
```

When `provides S[T]` appears inside a sort body, it means both spec satisfaction AND operation inheritance: the sort gains all operations defined in the spec. Defaulted operations (a spec-level `operation … = body`) carry over automatically; the satisfying sort only provides the primitive operations. For example, `Stream` defines `head` by a default body over `splitFirst`, so a sort declaring `provides Stream[T]` inherits `head` without redeclaring it.

The sort's name reaches an inherited operation as it reaches its own. `A.op(…)`, for an `op` that `A` does not declare and a spec `A` provides does, is that spec's operation called at `A`'s instance: the member a dot on a value of `A` reaches, chosen as *Operation coherence across different specs* (below) chooses it. With `sort A { entity a(n: Int64)  provides Mk[C = A]  operation e() -> A = a(n: 1) }` and `Mk` writing `operation viaDefault() -> C = e()`, `A.viaDefault()` is `Mk[C = A].viaDefault()`, and answers `a(n: 1)`. `List.isEmpty(v)` is `Stream.isEmpty(v)` at a list, so `List.isEmpty(some(1))` is refused. A sort that provides a spec as a witness (`sort W provides Mk[C = A]`) holds its instance at another carrier, which a call at that carrier alone does not reach; its name names that instance, so `W.viaDefault()` is `Mk.viaDefault[Mk = W]()` and answers by `W`'s `e`. That is an operation body's reading: a rule body reads no call-site bracket, and there the name is refused, naming the bracket.

**A NAMESPACE-level operation is not backing (WI-935).** Backing must be reachable *through the carrier* — the carrier's own member or an inherited spec default (see the next paragraph for the full list). A free operation declared at **namespace** level, with the same name and signature and sitting beside the carrier, is none of those and backs nothing: `check_provider_operations` reports one `… no own <op> on <carrier>` per declared member (measured). The refusal is not incidental. A spec member is dispatched *through* its carrier, so with two carriers of one spec there are two `vec_add`s and the carrier is the only thing that distinguishes them; a namespace-level name has no carrier dimension to distinguish by. The implementation therefore goes in the carrier's sort body. Writing it there means writing the long form `sort E { entity E(…); operation … }` where `entity E(…)` stood — the same declaration (§6.3), now with somewhere to put members, but **not** a no-op edit: it changes the parse-IR item kind, and a codegen backend reached the two spellings by different paths — scaland's `Bootstrap` emitted a `case class` for the sugar and `enum Vec3: case Vec3(…)` for the long form, which is the `Vec3.Vec3` §6.3 rules out. Fixed and pinned by byte-equality of the two emissions (WI-940).

**A `namespace` AT THE CARRIER'S OWN ADDRESS is the other side of that rule, and the discriminator is the address** (proposal 059 R2; WI-978, WI-1008). `namespace E … end` beside `sort E` is a **secondary entry** to `E`'s scope (§5.1), so an `operation show` written in it is declared at `E.show` — the carrier's own member, and backing. The rejected shape is `operation show` beside `sort E` at *namespace* level, which is declared at `ns.show`: same text, same signature, one address apart, and only the first has a carrier dimension. `op_backed` is keyed on exactly that — it looks for `{carrier}.{op}` — so the address is not a proxy for the rule here, it *is* the rule. Two records had to agree before the mechanism worked end to end, and the CLAIM's own placement is not the discriminator: a self-provision for `E` records the same provider and the same carrier whether it is written `provides Spec[E]` in the entry or in the sort body (§5.1's provider/carrier paragraph). What decides is where the **operation** is. Until a secondary entry's operations joined `SortInfo.operations`, the load-time check accepted the claim while the requirement-dictionary route substituted the spec's body-less declaration and died `OperationBodyMissing` on a program that loaded clean (WI-1008, measured); accepted by address, unreachable by record. Both reads now answer alike.

**Backing conformance: the member must fit where it is the only backing (WI-20260822-1MAGR).** `op_backed` matches a declared member by **short name only**, and until this rule nothing compared the two declarations: `fact VectorSpace[BadVec, Float]` loaded clean when `vec_add` took one argument, when `vec_sub` returned `Float`, or when `vec_scale`'s parameters were swapped, and each then mis-dispatched or died at the call (WI-935, measured). `check_override_refinement` now compares **arity**, the **parameter types** — and so their **order** — and the **return type**, with the provision's bindings substituted into the spec's declaration, **exactly where the spec operation has no implementation of its own that would back this carrier** — no default body and no resolver builtin. A host `operation_map` naming the spec's own member is deliberately not counted: that index has no carrier dimension, so it says an implementation exists somewhere and never that *this* carrier is realized (WI-876), which is the same reason `op_backed` does not count it either. The refusal names both shapes, the spec's written at this provision's bindings.

That gate is the line between two different programs, and it is not a cost dodge. Where the spec supplies nothing, the member is the only thing that can back the operation — there is nothing for it to be *distinct from* — so a mismatch makes the provision's claim simply false, and no other pass would ever say so. Where the spec supplies its own implementation, a same-named member of a different signature is a **distinct operation** and the default is what backs the provision; that is the reading §8.7 already gives the `requires` direction (WI-1048 — different arity, a provably different parameter or return type ⇒ distinct by construction), under which a call that expected the spec's shape is already a loud type error naming both types. So `operation neq() -> Bool` beside `provides PartialEq[T = Color]` still loads: `PartialEq.neq` has a body, the negation of `eq`, and a 0-ary member is not it (WI-1125).

**A member that does not fit is no supplier (WI-20260930-FB53M, WI-20261020-NNQ1S; decided 2026-11-21).** Dispatch reads that gate the same way. Where the spec operation has an implementation of its own — a default body or a resolver builtin — a carrier's member of its name supplies it only where the member fits it at that carrier: the comparison above, at each provision of the spec about the carrier's own values (the carrier's own that witness no other sort, and a witness's that names the carrier), or at the carrier itself where there is none, its spec parameter bound to the carrier at its own parameters. A member that does not fit is another operation of the same name. The carrier's **own witness provisions** are not among them (WI-20261126-DHB0C, decided 2026-11-26): they are about another sort's values, and the member is judged there for that sort (next sentence). Counted, `sort W { entity w(n: Int64)  provides PartialEq[T = Other]  operation eq(a: Other, b: Other) }` read `W.eq` as the equality of `W`'s own values — it fits at `T = Other` — so nothing was derived for `W` and `eq(w(n: 1), w(n: 2))` was refused, "no impl matches". It is `Other`'s equality, and `W`'s is derived; and since a derived `eq` is declared under the name this `eq` holds, it is the refused `eq` below, whose refusal then names the witness provision it fits and the repair: another name, bound there (`provides PartialEq[T = Other, eq = W.oeq]`). By the same rule a composite whose own `eq` fits it and that writes no provision for itself is a boundary whatever it witnesses: like `sort P3 { entity p3(x: Int64)  operation eq(a: P3, b: P3) }` it writes `provides PartialEq[T = Self]`, or its values are compared by nothing. A **witness**'s own member supplies a carrier it witnesses by the same comparison, made at each witness provision alone, for the application it is (WI-20261126-Q1WE9, WI-20261126-QG6ZR): two provisions dispatch files under one sort are two verdicts — `WB.show(x: Box[E = Int64])` answers `Show[T = Box[E = Int64]]` and not `Show[T = Box[E = String]]` beside it. So a composite that also witnesses another sort's equality — `Point` writing `provides PartialEq[T = Other]` — gives `Other` no `eq` with its own `eq`, written or derived, which takes `Point`s. The provision's binding answers `Other` (`eq = Other.oeq`), and where it binds none nothing does, which is a load error (`EqualityReachesNoEq`) naming the member passed over; before, `Point.eq` was handed `Other`'s values, and beside a binding the two were a tie. A call written against the spec runs the spec's implementation, and a call that names the member (`Car.peek(c)`, or a dot on a concrete receiver) runs the member. The verdict is reached once, at load, and every route that takes a carrier's member reads it: the interpreter's dispatch, the typer's static dispatch, a rule body, a query, a dictionary. So `sort P { entity p(x: Int64)  operation neq(a: Int64, b: Int64) -> Bool = true }` answers `neq(p(x: 1), p(x: 1))` with the derived `neq` — false — whether or not `P` writes `provides PartialEq`, and `P.neq(3, 3)` still calls `P`'s operation. `Car.peek(s: Car)` beside `Sp.peek(s: Sp, k: Int64) = 0` leaves `Sp.peek(car(v: 1), 5)` the default's 0, and a member that does fit, `Car.peek(s: Car, k: Int64) = 44`, still overrides it. Before this rule dispatch took the member by its short name whatever its signature: the first call answered true, a one-parameter `neq` died at the call ("expected 1 args, got 2"), and a member taking `k: String` was handed the `Int64`. One such member is refused at load instead of passed over: an **`eq` that does not fit `PartialEq.eq`** beside the carrier's provision of `PartialEq`. A carrier that writes no `eq` is given a derived one under that name (§8.3), so the author's `eq` holds the name and the provision would have no member — `eq(p2(x: 1), p2(x: 1))` over `operation eq(a: Int64, b: Int64)` loaded and died at the call. The refusal names both signatures.

Three things are **not** compared, and each is undecidable here rather than excused:

- **The self-receiver parameter.** A spec that types a parameter as *itself* (`splitFirst(s: Stream)`) is naming the dispatch receiver, and an override narrows it to the carrier (`splitFirst(xs: List)`) — which contravariance would refuse and which dispatch makes sound, since the receiver *is* the carrier by construction. Recognised structurally (the spec side's sort functor is the spec, the member's is the carrier), never by position: `holds(x: T, b: Bag)` puts it second. This per-position comparison passes every such parameter; only the RECEIVER is sound by dispatch, and the rule below refuses a member narrowing a SECOND one (`combine(a: Widget, b: Widget)`, `b` admitting any provider) to the carrier. An operation BOUND in the provision (`provides Holder[…, joinTwo = Bag.join]`) is held to the same receiver: the first parameter the spec types as itself may be the provider, bare or at its own type-vars — its carrier (§5.1) — and nothing narrower, so `join(a: Bag, b: Holder)` binds `joinTwo(a: Self, b: Self)`, while `join(a: Bag[T = Int64], …)` for a `Bag[T]`, which a call on another `Bag` would reach, and `join(a: Bag, b: Bag)` are refused (WI-20261122-CXR5B).
- **A type carrying an expression projection** (`s.T`, WI-376). The provision's bindings substitute the spec's *type parameters*; they cannot ground a projection off the operation's own parameter, and the two operations' receivers are different parameters, so `Stream.splitFirst`'s `s.T` and `List.splitFirst`'s `xs.T` are two distinct neutrals that no substitution over type parameters relates. The rule below relates them — the parameters and the return — reading each projection as the call reads it.
- **A non-ground pair**, which fails open here as everywhere else. Ground is a property of the type, not of how it is stored: a type carrying a literal argument (`Foo[T = Int64, N = 3]`) is ground and compared, with the provision's bindings substituted beneath it too — `-> Foo[T = T, N = 3]` under `provides Sp[T = Carrier]` is compared as `Foo[T = Carrier, N = 3]` (WI-20260923-Z1Q8B; until then every such pair failed open).

**Parameter order is a partial check and says so.** It is decidable only where the types differ: `f(a: Int64, b: Int64)` written in either order is the same signature, so a swap there is invisible and nothing claims otherwise. Where the types do differ, a permutation that *would* fit is reported as an order mistake rather than as N unrelated parameter mismatches, because that is the repair.

**The member must take every argument list the spec takes** (WI-20260929-0RP29). The per-position comparison cannot see the commonest way a member is narrower than its spec, because it lies *across* positions: inside `sort Car` every `Self` in one signature is *one* instance (§5.2), so `pick(x: Self, s: Self)` demands that `x` and the receiver share `Car`'s parameters, where `Sp.pick(x: T, s: Self)` at `Car provides Sp[T = Car[V = ?]]` admits any `Car` for `x` — and a call written against the spec reaches the member with arguments its own signature refuses. Both positions compare a `Car` with a `Car`. The spec's arguments are read as a call writes them. The **receiver** is decided per operation, as dispatch decides it — the parameter typed by the spec itself, else the first typed by a spec parameter the provision binds to the carrier (to a witness's carrier, for a witness); an operation with neither is compared all the same, since a spec call reaches its member wherever the call fixes the spec's parameters — by its arguments, a call-site bracket (`Mon2.total[U = Int64](xs)`) or an operation-level `requires` dictionary; with no receiver to fix the member's instance, the member's own parameters are bound by the first position that names them, so `pair(xs: List[T = Car], ys: List[T = Car])` behind `Mon2[T = Car[V = ?], U = Car[V = ?]]` (two independent instances, written) ties what the spec leaves apart and is refused, naming the parameter it is tied to — where behind `Mon2[T = Car, U = Car]` it is exactly the spec's. Its type is the carrier at its own parameters, which the provision's references to them denote as the call grounds them — the receiver's slots, wherever a binding names them (WI-593; user decision 2026-10-01: not variables matched against the receiver, so `C = Car[V = Int64, W = V]` receives a `Car` whose `W` is its `V`, and a permuted `C = P2[A = B, B = A]` only a `P2` whose two parameters agree) — CONSTRAINED by what the receiver's type writes: a carrier-param receiver's binding is MET with it (`Box[B = Int64]` fixes `B`; a foreign sort's unwritten slot in it is any type, so `C = Box[B = List]` receives a box of any list; a binding writing a parameter inside its own data slot — directly, `C = Box[B = List[T = B]]`, or around another, `N = List[T = E], E = Pair[A = N, B = N]` — admits no instance and is refused; a row slot naming its own row, `EC = {EC, Error[Foo]}`, is a row holding the label, and one that is another parameter's row, `EC = {EF}`, is that row), and a self-receiver written `s: Sp[T = U]` meets each written argument — a foreign sort in it fresh per occurrence, as everywhere in the spec's own text — with the provision's binding of that parameter, the operation's own type parameters bound by it as the call binds them, along the parameter's declared variance where the two are not equal (`s: Sp[T = (a: U)]` at `T = (a: Int64, b: Int64)`, `T` covariant, is `U = Int64`) — a provision whose binding does not relate to it by that variance, or only through a type holding itself, is never reached through the spec WHERE THE CALL CHECKS ITS RECEIVER AGAINST THAT TYPE — where the type is closed as written, every parameter of the spec bound and none through a variable (`s: Sp[T = Animal]` with `T` the spec's only parameter, invariant, receives no provider at `T = cat`: equal is each a subtype of the other) — and its member is not compared by this rule: the per-position comparison at the provision's bindings stays its judge, its return's included. Where the receiver's type leaves a parameter of the spec unwritten, or writes one through a variable, the call admits the receiver, the argument holds the member to nothing, and the member is compared as any other. What stays open is any type — a WITNESS's own parameter that a binding names among them: `Car provides Sp[T = Int64, J = V]` receives an `Int64`, so nothing a call passes says `V` (a caller's `requires Sp[T = Int64, J = Bool]` does), and a member typing `x: V` behind the spec's `x: String` is refused. **This instance** — the receiver's — is also every reference to the declaring sort that a binding writes at the sort's own parameters, at any depth and whichever parameter it binds (`T = Self`, which is `T = Car[V = V]`; `T = List[T = Self]`; `P2[A = B, B = A]` is not — it is the `P2` whose parameters are swapped), whether or not an operation receives on the parameter. So `both(s: Self, o: Self)` behind `Sp[T = Self]` is exactly the spec's, and the call holds `o` to the receiver's instance on the self-receiver and the carrier-param path alike — at any depth, one reading for the rule and for the call. A PROJECTION of the bound parameter reads the binding: `o: s.T` at `T = Self` is the receiver's instance, as the parameter is, at `T = Car[V = ?]` an instance of its own, and at a `?` alone (`T = ?`, or `T` left out) the call's one `T`, the type `o: T` reads — there a member typing `o` by `Self` is refused as tied while the call takes any `Car`. A binding written at other arguments (`C = Car[V = Int64]`) is that type, and an **independent** instance is the sort with a slot left open — written `?`, or left out: `T = Car[V = ?]` and the bare `T = Car` are any `Car` (an ALIAS of the sort is the sort, so `sort MyCar = Car` makes `T = MyCar` the same binding), in a `provides` clause as in the sort's own operations (§5.2) and as a **foreign** sort's bare name is — a witness's carrier, which the witness does not declare, among them (`TagRel provides Rel[A = Tag, B = Tag]` takes two `Tag`s). The carrier inside the carrier and a spec's own receiver are `Self` (`both(s: Self, o: Self)`, `pick(s: Self) -> …`); another parameter a spec types by itself is written with its slots (`o: Sp[T = ?]` — any provider at any `T`; `o: Self` — any provider at this one). The refusal prints the member's `Self` as the carrier at its own parameters (`o: Car[V = V]`) and offers `?` beside type arguments of the parameter's own. *Until proposal 070's stage (e) a binding's BARE or part-written reference to the declaring sort was this instance too — a `provides` clause read the sort's name as the sort's operations then did, by the implicit tie; the examples above were spelled `T = Car`.* Each binding is read ONCE per spec parameter, its unwritten slots shared by every parameter it types (`c: C, d: C` at `C = Box` are one `Box`, as the call ties them — the carrier-param call binds a written binding once per call for the same reason). Another parameter typed by the spec itself is **any provider** of it, so a member taking only its carrier there is narrower; a type parameter the spec operation declares (unless the receiver binds it), a written `?`, and a slot the spec's own text leaves unwritten — at any depth, fresh per occurrence (WI-374: two bare `List`s are two lists), in a type holding a value as in its twin — are any type. So is the payload of a LABEL in an effect-row slot, which is a sort application like any other: `x: Strm[E = Error]`, or `E = {Error}`, is a stream raising `Error` at any payload, so a member taking `E = Error[T = String]` takes less. A **projection** reads as the call reads it, off the type of the argument it projects: `s.Self` is that type, a parameter of the carrier's own its slot (the carrier's own `T` before the spec's `T`), and any other member the binding as written, at that argument's parameters, of the provision that LENDS it — which the receiver's DECLARATION says, as at the call (below): this provision's for a receiver the spec types (`s: Sp`, a parameter of the spec's — a witness's binding read through its carrier view at the receiver projected), the sort's own provisions' by agreement for one declared at the carrier (`c: Car`) — over this instance, an independent instance, or any provider (`o: Sp` makes `o.T` any type), on both sides; a member the lending provision binds to a `?` alone — written, or left out (`s.K` where it binds no `K`) — is the call's one slot for that parameter, as `K` is in every other position: one variable inferred at the call and one type in the member wherever the operation reads it, so `k: s.K, j: s.K` takes one type for both; and a projection that reduces nowhere — off a field path (`h.items.T`, `items` a bare `List`), or off a field of abstract type (`st.provider.K`) — is the same projection on both sides, compared by the spec's parameter names; the WI-606 fallback still validates each argument against the member at a call, the only judge of a member beside a spec default body (WI-20260930-FB53M). The member keeps its own variables — its own parameters among them, bound by unifying with the spec's arguments, the receiver first, as a call binds them — its parameters are named as the spec's (`Modify[p]`), and a foreign sort's unwritten slot is fresh per occurrence at any depth, as a call expands it. The verdict is **subtyping** — each spec argument must be a subtype of the member's parameter, so a member wider by width, order, contravariance (a callback's parameter included) or row fits — with one substitution threading the member's variables across the positions, a variable it binds two ways being the tie; where unification stops short of a wider member, its variables are bound along the relation's own decomposition first (`t: (a: X)` behind `(a: Int64, b: Int64)`). The member's **return** must likewise be a subtype of the spec's — every return, whether or not it holds a projection — each read as above, and the verdict the subtype relation's whatever unification answers (`-> (x: cat) -> Int64` behind `-> (x: Animal) -> Int64`, and `-> Sink[A = cat]` behind `-> Sink[A = Animal]` at an invariant `A`, are refused). An unwritten slot there belongs to whoever picks it: the member produces the value, so the spec's unwritten slot is the member's to pick and the member's own is a type the caller does not know (`-> List` behind `-> List[T = T]` is refused); under a returned function's PARAMETER the two turn over (`-> (xs: List[T = Int64]) -> Int64` behind `-> (xs: List) -> Int64` is refused). A slot the PROVISION's binding leaves unwritten is one type per call where a parameter reads it — the return is tied to that parameter's — and, where only the return reads it, the member's to leave open and not to fix (`-> Strm[T = Int64, E = {Error}]` behind `-> T` at `T = Strm[E = {Error}]` is refused). So: `pick(s: Sp) -> Option[T = T]` (or `Option[T = s.T]`) at `T = List[T = Int64]` is not met by `-> Option[T = V]`, `-> T` at `T = Car` not by `-> Car[V = Int64]`, and `get[W](…) -> Option[T = W]` not by `-> Option[T = Int64]`; a return naming a parameter by value is compared by the spec's names (`-> Buf[N = m]` behind `-> Buf[N = n]`), and a member returning a PROVIDER of a sort the spec's return leaves bare returns a subtype of it where that sort is its own carrier (a provider of a sort with a dictionary is not that sort — §8.2 — and a member typed at such a spec behind a parameter the spec types by a provider takes less, not more) — as does one returning its own carrier behind a view of the spec written over a parameter the provision leaves out (`-> Sp[T = s.T, E = s.E]` at `provides Sp[T = V]`: `E` is its `?` there, whatever the provider leaves it). The check is STRICTER than a call in one place and says so: a member variable a position compared EARLIER — the receiver first, then the positions holding no projection, then each projection position once what it reads is bound — binds to a subtype of a later position's argument is refused, where a call would join them; the other order is admitted, since the later subtype fits. A spec parameter the provision leaves out is the `?` written there, the spec's carrier parameter excepted, so a member takes every type the provision answers a call at (`op[W](t: Int64, x: W)`, or `x: ?W`, behind `op(t: T, x: K)` at `provides Sp[T = Int64]`; `x: Car` takes less); one the provision binds is that binding wherever it is read — in another binding that names it (`T = List[T = Sp.U]` at `U = Int64` is a list of `Int64`) and as a callback row's tail (`f: … @ {E}`) as much as in a parameter's type. The refusal names the parameter (or the return), which of these it violates, the types as compared, and the repair: type the receiver at the carrier's own parameters, as the spec writes it, or write the restriction into the spec's receiver; write a receiver binding's self-naming slot as `?` or leave it unwritten; type another spec-typed parameter by the spec; give a tied parameter type arguments of its own (`x: Car[V = W, EC = R]`) or tie the two in the spec; widen anything else to the spec's type. The same gate applies — only a member that is the sole backing is compared. MEASURED over the whole suite, as first written and as reworked: nothing in the stdlib or the examples is refused; the fixtures refused are those written to be tied or narrowed, under the any-provider reading one binary-method fixture, and under the return comparison the members that returned another type than their spec's (WI-20260929-0RP29's own fallback fixtures, one `wi_xzmgc` fixture) — each repaired.

**A projected member is read from the spec its receiver is declared by** (WI-20260929-0RP29). `r.M` over an argument whose sort declares no `M` of its own reads a spec PARAMETER of that name, and two specs a sort provides may each declare one — every entity sort provides the derived `Eq[T = <itself>]` beside whatever it writes. The receiver's DECLARATION says which: `s: Sp` makes `s.E` `Sp`'s `E`, and a receiver typed by a parameter of the spec that declares the operation (`Holder.get(c: C) -> c.T`) reads that spec's — from the argument's sort's own provision of it, or, for a witness's carrier, from the witnesses that cover it (`BoxHolder provides Holder[C = Box, T = Int64]` makes `c.T` over a `Box` `Int64`; a generic witness's binding is read at the receiver's arguments; two covering witnesses must AGREE on the member, one that leaves it unbound included — which of them a call reaches is not the projection's to say), and from no other spec: a parameter that provision leaves unbound is no member at the call. A FIELD PATH (`s.provider.K`) is declared by the `requires` entry, of the sort holding the field, that lends the member. Where the declaration names no spec (`f(c: Car, k: c.E)`), the specs the sort provides must AGREE on the member — on the TYPE, however each spells it (one row in its two spellings, an alias beside what it names) — and two binding it differently are refused, where the first written used to win; a provision binding the name, as its spec's carrier parameter, to the provider itself lends none (`c.T` is not the derived `Eq`'s `T`, which is `Car` itself; write `c.Self`). An **effect-row** binding is read at the receiver as the row it writes there: where it is ground, and — where the call is typed by the spec's own signature, the receiver's override not being read in its place (the override is read first where one supplies the operation, as above) — where it rests on the enclosing operation's own row parameter. `Car provides Sp[E = {EC}]` reads `s.E` at an argument `a: Car[V = Int64, EC = R]` as `{R}`: a rigid fixes the row as a ground one does, and nothing downstream can bind it (WI-20261020-NNQ1S; it was refused "type 'Car' has no member 'E'" where the same call at `EC = {}` ran). A row resting on a variable nothing has fixed is unwritten and lends nothing: a silent pure default would be no reading of it. A projection over an argument the call wraps in `some(…)` reads the option the parameter receives (`k.T` over `k: Option[T = Int64]` given a bare `5` is `Int64`) — in every reader of the call: its parameter types, return and effects, an operation-level `requires`, a lambda's hint. Whether the call wraps is its argument check's verdict: an argument typed by an alias of an option is not wrapped, an `Option[T]` passed for an `Option[Option[T]]` is. A parameter typed by a field-path projection (`k: s.provider.K`) is checked against its argument as one typed `s.T` is.

**Inside a spec, a projection off a value of one of its type-vars is this instance's member** (WI-20261103-95S43). In a body the spec declares, `x.M` off `x: P` — `P` and `M` two type-vars of the spec — is the spec's own `M`: the body runs at one instance, at its own `P` and `M`, so a value typed `P` is that instance's, and its `M` is the instance's `M`, as a call reads `c.Elem` from that instance's provision (above). Any type-var types such a receiver — the sort carrier is all of them ([`spec-carrier-set.md`](design/spec-carrier-set.md), decision 4) — so the reading does not depend on which one operations take or which is declared first. Every reader of the body reads it so: a `let`'s, a lambda's and a pattern's annotation, the body's own signature (its parameters, its return and its declared `effects`), a sibling call's signature, and the `Eq` check of a key written there (`Set[T = c.Elem]`, where it is an abstract part). In `sort Coll { sort C = ?  sort Elem = ?  operation first(c: C) -> Elem  operation wrap(e: Elem) -> C }`, `let e: c.Elem = first(c)`, `lambda (e: c.Elem) -> e`, `operation pick(c: C) -> c.Elem = first(c)` and `let d: e.C = wrap(e)` load and run at a provider, in either order of `C` and `Elem`, and that lambda applied to `1` is refused. Three projections are not this reading's, and are read as anywhere else — refused, where nothing else reads them: one in a sort that is no sort with a dictionary (§8.2) — a data sort, or an abstract sort with values of its own — whose carrier is the sort itself, so a type-var is the type of a part (`let y: x.T = x` beside `entity box(v: T)`, `a.B` off `a: A` beside `make(a: A, b: B) -> Self`); a type-var as a member of itself (`x.T` off `x: T` asks the `T` of `x`'s type, which a call reads off the argument's own binding); and a member a `requires` clause about the receiver's type-var binds to another type (`requires Storage[C = S, Key = Int64]` beside the sort's own `sort Key = ?` makes `s.Key` two types). A clause that binds the member to the spec's own parameter names one type, and leaves the reading as it is: `FiniteCollection requires Iterable[C = C, Element = Element, E = E]`. A call reads the same projection written in a signature off the provisions at its argument, as above, and which provisions cover an argument is still read at the ONE parameter dispatch reads (§5.1, "Dispatch still reads one parameter"): `Coll.back(7)` over `back(e: Elem) -> e.C` reads `Bag`'s `C` where `Elem` is declared first, and is refused where `C` is (`Int64` has no member `C`) — refused, never read otherwise.

MEASURED before enforcing, report-only over the whole corpus and fixture suite — 1152 distinct (carrier, spec, operation) pairs across 999 carriers. The comparison run raw flagged 67 of them; the two structural exemptions above account for 56 (42 self-receiver parameters across 32 carriers, 14 projection-carrying return types), and every one of those 56 is an ordinary stdlib or fixture declaration. The gate then splits the remaining 11 exactly: the 3 beside an executable spec operation are the three programs the language had already decided must load (WI-1125's nullary `neq` and its witness twin, WI-1042's non-parametric `provides`), and the 8 beside a body-less one are all deliberate mismatch fixtures — six in `wi347_override_refinement_test` and the two probes in `docs/measurements/guardians/` that recorded this very gap.

The **return type** is now read by two rules, and they ask different questions. This one asks whether the member fits at all, and applies only where the member is the sole backing. WI-20260822-59CDQ's asks whether a contract clause's `result` binder may be **discharged** across the two — a question about a *clause*, which stands whether or not the spec supplies an implementation. Neither subsumes the other; see *Operation override* below for the second.

**Backing is executable (WI-818).** Providing a spec obliges the carrier, per declared operation, to an implementation the *evaluator* can dispatch to: a runnable body (the carrier's own, or an inherited spec default), a registered builtin, or a **host mapping** (WI-876 — an `operation_map` entry in a `provides … language <host>` block; §10.2). A spec-level `rule` mentioning the operation is a **law** — specification the SLD world resolves against — not an implementation; it does not discharge the obligation. Neither does a `@[simp]` equation. A member a provision supplies — the carrier's own, a witness's, or the operation an instance binding names — defined by one alone is refused, not read as absent (§5.4, WI-885). The loader rejects a provision whose operation has no executable backing (`… backs no operation …`), rather than certify a program whose call fails only at run time. (Before WI-818 a rule counted, per WI-363; that reading let a spec-level `rule head(?s) <=> …` satisfy the check while `head(cons(7, nil))` died at eval with `UnknownOperation`.) The `Eq` family's relational instances (§ above: `Set.eq`/`Map.eq` given by rules) remain sound under this reading, for two independent reasons: the check's scope covers only provisions whose carrier is CONCRETE (has constructors), and `Set`/`Map` are abstract carriers, so their provisions are not gated at all today; and at eval, dispatch proves a carrier's `eq` rules through the eval→SLD `eq` bridge (WI-625) — the predicate-shaped exception, where "no proof = false" is a sound answer in a way no value-returning operation has. (A concrete carrier's own `eq` would additionally pass the check through the builtin `PartialEq.eq` spec op.)

**Conditional provisions (WI-869; proposal 058 §3.8, §4).** A provision may carry a `:- goals` tail that scopes its conditions to **that provision**:

```anthill
provides PartialEq[Pair] :- PartialEq[A], PartialEq[B] where
  operation eq(a: Pair, b: Pair) -> Bool = …   -- reads PartialEq[A], PartialEq[B]
end
provides Eq[Pair]        :- Eq[A], Eq[B]      -- no members: the one-line clause
```

Each goal is a spec instantiation over the declaring sort's own parameters (never an arrow, a tuple, or a value goal). The provision holds only where its goals resolve, so `Pair[Float, Int64]` has `PartialEq` and not `Eq`. Conditions do the same double duty a sort-level `requires` does: they *condition* the provision and they *are* the evidence that provision's member bodies dispatch through — `Pair.compare` reads `WeakOrd[A]` from a slot only `provides WeakOrd[Pair] :- WeakOrd[A], WeakOrd[B]` puts there.

**A provision's conditions are in scope exactly for the operations written in its `where` block** (proposal 066). The block — `provides X :- goals where … end`, or `where { … }` — holds operations only, each a member **the provided spec itself declares**; they remain ordinary operations of the carrier (`Pair.eq`), found by the same rules, and conform to the spec's signature unchanged. Every other body of the carrier sees only the sort-level `requires` and its own operation-level `requires`: reading a condition from outside its block is a load error naming the block, and so is reading a *sibling* provision's condition from inside one. A helper that needs a condition states it as its own `requires`. The one-line clause is a provision with no members of its own (backed by the spec's defaults, or by derived structure); its conditions reach no body. A block is admitted in a sort or enum body only, and `where` with no `:- goals` is legal.

A sort-level `requires` keeps its meaning (it conditions **every** provision, and supplies every body's evidence) and the two compose. **Each provision has a dictionary layout of its own** (066 §7): its chain is the carrier's sort-level `requires` followed by that provision's conditions, and it is the frame of the provision's members and the provider half of every dispatch through the provision; an operation outside every block has the sort-level chain alone. The sort-level slots carry one name in every chain of a carrier, so a body of the carrier calling another reads the caller's frame by name where the callee's chain is the caller's or the sort-level one; a direct call to a member of a provision the caller is not in builds that member's dictionary at the call, its conditions resolved in the caller's scope (the caller's own `requires` included). A member backs **only its own provision**: another spec of the carrier that declares a member of the same name has no such member from it, and is refused at load unless backed otherwise. Two or more clauses of one spec are **alternatives** — the provision holds where one clause's conditions resolve — and contribute no slot; such a spec may not carry a `where` block yet (a member is still named `Carrier.op`). A provision that binds an operation to a member of another sort owes that sort's `requires` at the types the provision gives the member's parameters: `namespace Leaf provides Desc[T = Leaf, describe = LeafDesc.describeLeaf] end`, with `LeafDesc requires Tag[G = L]`, owes `Tag[G = Leaf]`, as the call `lambda (x: Leaf) -> LeafDesc.describeLeaf(x)` written at the provision would. These requirements follow the conditions in the provision's chain, alternatives included, and a provision one of them does not hold for is refused at load. A provision that takes an operation's body written in the spec, writing and binding no member of that name, owes the `requires` that body states over the spec's parameters alone, at the provision's types: `Point provides PartialOrd[T = Point]`, writing `compare` and no `gt`, owes `WeakOrd[T = Point]` for `gt(a: T, b: T) -> Bool requires WeakOrd[T]`, and is refused at load where it does not hold. A call through a dictionary of the spec that its caller holds owes it nothing: `bigger[A](a: A, b: A) -> Bool requires PartialOrd[T = A] = PartialOrd.gt(a, b)` owes no `WeakOrd[T = A]`.

A condition **admits, it never ranks**: it shrinks where a provision applies, and provisions still applicable after their conditions resolve are settled by the ordinary dispatch ladder. A provider's conditions do not discharge the *spec's* own `requires`.

Conditions are recorded as `anthill.reflect.ProvidesConditionInfo(sort_ref, provided, condition)` facts — one per goal, joined to the provision by the view `SortProvidesInfo` carries — so they are observable to the same fact layer that reads the provision. One rule is checked over them (WI-1033): where a conditional provision is certified by the carrier's own conditional provision of a spec it requires, the outer conditions must **entail** the inner ones — a condition entails another when its spec is, or transitively requires, the other's at the same bindings. So `provides Ord[C] :- Ord[E]` may lean on `provides Eq[C] :- Eq[E]` (`Ord requires Eq`), while `provides Ord[C] :- PartialOrd[E]` may not: it would claim `Ord[C]` where the `Eq[C]` that `Ord` requires does not hold.

**Operation override.** A satisfying sort may **redefine** an operation the spec already supplies (a defaulted operation); its own definition then wins for that carrier — a definition that fits the spec operation at the carrier (*A member that does not fit is no supplier*, above); one that does not is another operation of the same name, and a call written against the spec runs the default. Override is carrier-driven — a call resolves to the implementation supplied *for the carrier* when there is one, otherwise to the spec's default. This is the `provides` direction. A static operation, one whose signature names no carrier (no parameter, result or effect at the spec or one of its type parameters), is the spec's own where it has a body: a provider's member of it, or a binding of it, is a load error. A value each provider supplies is a static operation with no body, which the call's bracket chooses: over `sort Tag { sort T = ?  operation tag() -> Int64 }`, each provider writes its own `tag`, and `Tag[T = Bool].tag()` runs `Bool`'s. **A default fills a gap; it never shadows a written implementation, whichever of the three supply routes writes it** (WI-1010): the carrier's own member, an instance claim's op-valued binding (`provides Desc[T = Leaf, describe = leafDescribe]`, written in `Leaf`'s own body or in a `namespace Leaf` entry), or a witness sort's member all beat the default, and they are the same three routes the ambiguity rule above (§"Where the ambiguity error is raised") counts — so whether a spec operation happens to carry a default body changes *what runs when nothing is supplied*, and nothing else. Two suppliers are that same tie, refused rather than settled by route order — at load when the carrier is statically known, at the call when only the runtime value names it. A dictionary answers every operation of its spec, so a call that builds one is refused at load where the instance's provider, or a provider one of its conditions resolves to, supplies an operation of the spec twice — whether or not the callee calls that operation. A `default provides` chooses between providers, not between two texts of one provider. The rule holds wherever the call **names the operation** — in an operation body, in a rule body, and in a **top-level query** alike, on both halves (WI-1026 defaulted, WI-1043 body-less): a rule body's `Desc.describe(leaf(), ?r)` reaches the supplied implementation, and two suppliers refuse it at load. It holds equally in a **top-level query**, which is typed where it is read (WI-1044, WI-20261105-CBRD2): the query's call reaches the implementation its argument's type names, two suppliers refuse it before it runs, and a query that leaves the carrier at a type nothing fixes is refused there — as a rule-body receiver bound only by the caller, with no requirement declared, is refused at load (§5.4). An implementation supplied **only** by an instance claim's op-valued binding is reached the same way: an operation body, a rule body and a query each answer by it (WI-1057 recorded a rule body answering nothing there). What a rule body does *not* reach is a goal whose functor names nothing at all — that fails to resolve before dispatch is a question — and a call spelled as a **dot** reaches the same rule (WI-1035): it still takes the receiver sort's own member where there is one and the carrier is concrete, but a rival supplier for that carrier now refuses the load rather than losing silently, and on an abstract-spec receiver — or on a receiver typed as a `requires`-constrained **type parameter**, where the constraining clause is what names the spec (WI-1119) — the dot is decided as the named spelling is, by the receiver's instance or by the dictionary the clause holds (§"Where the ambiguity error is raised"). A sort that merely `requires` a spec and happens to declare an operation of the same name is **not** overriding it: that operation is unrelated. Declaring one is reported as a warning that it shadows the required name — but **only where the two are not confidently distinguishable at a call site** (WI-1048): equal arity, and no parameter or return type provably different once the `requires Spec[…]` bindings are substituted into the spec's. A type parameter on either side is a **wildcard**, not a difference — an unbound spec parameter (`requires Pingable`, binding nothing) is an unknown type, which is why the plainest collision still warns. A shadow that genuinely **refines** the signature is a distinct operation by construction, is chosen by the ladder above, and is not warned about: `FiniteCollection.map` returns a `FiniteCollection` where `Iterable.map` returns a `Stream`, so a call expecting the other is already a type error naming both. An overriding operation must **refine** the spec's contract — its effect row stays within the spec's, and its `requires`/`ensures` are no stronger / no weaker respectively. All three are checked at load by `check_override_refinement` (the effect leg is described in `docs/design/spec-instance-dispatch.md`). **A guarded atom narrows an unconditional one** (WI-20261109-5VM2G, user decision 2026-11-16): an override's `E :- g` is covered by a spec atom `E :- g` with the same guard, and by an unconditional spec atom `E` — it raises `E` at fewer calls — while an unconditional `E` under a spec's guarded `E :- g` is a widening, refused. So a spec over `T` declares an effect a carrier may raise unconditionally and each carrier writes the guard in its own type: `Divisible.div` declares `Error[DivisionByZero]`, `Int64.div` guards it with `PartialEq.eq(b, 0)` and `BigInt.div` with `PartialEq.eq(b, 0n)`. Matched only by an identical guard, every carrier's was pinned to the spec's text, and the spec's could name no zero at `T` but the `Int64` literal `0`. The **effect leg is decided per atom**, and fails open only on the atoms it cannot decide (WI-20260822-1TKN0): an override effect still carrying a type parameter may yet instantiate to something the spec covers, and a `Modify` whose target is a **place** — a parameter, or `result` — is not related to a spec `Modify` over a resource **type**. That last case no longer arises. Since **WI-20260823-39AD2** the prelude reads `Modify[X]` as §5.6 does, as a resource name, and a type in that slot is refused at load (§5.6), so no spec `Modify` ranges over a resource type. 39AD2 also owned the `Modifiable[target]` obligation, enforced since WI-20260823-TR8CF (§5.6). Everything else is compared, a `Modify` **target** included, and that is what makes §5.6's frame condition survive a provision: a spec row carrying no `Modify` asserts `Env_after = Env_before` for *every* resource, so an override acquiring one is refused; and granting `Modify[a]` is not granting `Modify[b]`, the condition being per resource rather than per label — two parameters of the same type are two resources. Per **atom** is the load-bearing word rather than a detail of phrasing: while the gate was one verdict over the whole row, a single undecidable atom suppressed the check for every effect beside it, so any widening at all could be hidden behind one `Modify[c]`. Targets are compared in the spec operation's own parameter vocabulary — the same positional alignment the contract legs use, `result` included, `result` being declared per operation — so an override that renames a parameter, or restates the spec's `Modify[result]`, is not thereby naming a different resource. The contract legs compare clauses **structurally**, in the spec's own vocabulary: the override's parameters are aligned to the spec's positionally, and its `result` binder to the spec's — `result` is declared per operation as `<op>.result` (proposal 041), so without that alignment no clause mentioning it could ever match and a spec operation carrying any `ensures` would have **no possible provider**. The clauses' own variables — a written `?x`, one per name per operation, and those the loader fills an entity pattern's omitted fields with — are matched up to **one renaming** for the whole operation (WI-20261126-JR3AD): each spec variable corresponds to one override variable in every clause, `requires` and `ensures` alike, one-to-one, so clauses that share a variable are restated sharing one, and `p(?x, ?x)` does not restate `p(?a, ?b)`. A name a clause holds is compared as what it denotes (§5.4, WI-20261126-78B4M): a provider restates `requires n < lim` over the spec's const as `requires n < Spec.lim`, which is the same term, and neither another const of the same value nor the value itself restates it. A variable the signature binds — one a parameter type, the result type or an effect row writes, a type parameter, the declaring sort's parameter — is not renamed; a type parameter the two signatures pair is aligned, in both legs. A variable a spec `requires` binds stays bound: an override that drops that precondition cannot restate an `ensures` over it with a variable none of its own preconditions binds. Finding the renaming is a bounded search, and an override it cannot decide within the bound is refused. A logically equivalent but differently spelled refinement is not yet recognised. Aligning the two `result` binders is a claim about the values they denote, so it holds only where the two **return types** agree, and where it does not the override is refused naming both types rather than reported as a weakened postcondition. The condition is that the alignment is what **discharges** a clause — there is a clause pair that matches with the binders aligned and does not match without — and not merely that some clause mentions `result`. The three cases separate only under that reading and each wants a different answer: a spec and an override that both promise `P(result)` are matched by the alignment alone, so the return types decide; a spec and an override that both promise `P(x)` match either way, so a differing return type there is the general signature question *Backing conformance* above asks and this one does not; and a spec promising `P(x)` against an override promising `P(result)` matches under neither, so it is a weakened postcondition and naming the return types would send the author to a line whose repair would not load. The comparison is **covariant** — a subtype return is a refinement, and a predicate about a value of the subtype is the same proposition — and it is made only when both types are **ground**, so a return type the provision's bindings do not ground fails open. Grounding is what makes the ordinary parametric case decidable at all: a spec declaring `-> T` is compared as the carrier the provision binds `T` to, not as `T`. This rule and the *Backing conformance* rule above are the two places the return type is read, and they are not redundant: this one applies wherever a clause is discharged across the two binders — including where the spec operation carries its own default body, which the other rule's gate excludes — while the other applies with no clause in sight. A program can trip either alone.

**What a call to a supplied implementation is charged** (WI-20260930-GJW9Z, user decision 2026-10-20; WI-20260825-SKWTH, user decision 2026-11-05). Where the type checker pins a spec-operation call to the implementation that runs — the carrier's own member, an instance claim's binding, a witness sort's member, chosen for a statically known carrier — the call is charged that implementation's declared effects, read at the call, in place of the spec operation's own row: its row variables and its labels alike. The spec's row is the widest an implementation may declare (*Operation override* above), and what the implementation declares is what the call incurs; the spec's row is not judged at such a call either — neither held to the caller's guarded row (§5.5) nor refused for a `Modify` over an argument that names no place (§5.6) — and the implementation's row is, in its place. So `Sp.op(x)` and the qualified `Car.op(x)` are charged the same row, and refused for the same reasons. It includes a row the receiver carries (`EC` read at `x: Car[EC = R]` is `R`). It excludes a row the call's placement gave the spec operation: a sibling call inside the spec's own sort, placed at the caller's instance by §8.1, reads the spec's `Effect` as the caller's, and `peek(m)` over a `MutBox` is charged `MutBox.peek`'s `Modify[m]`, not the caller's `Effect`. It excludes a label the implementation narrows away: a bare `a / b` over `Float` is pure, because `Divisible.div` declares `Error[DivisionByZero]` for the carriers whose division raises and `Float.div` declares nothing, IEEE division raising none — while over `Int64`, whose `div` declares the label guarded by `PartialEq.eq(b, 0)`, a divisor the guard cannot refute is charged it, and over `BigInt` likewise with `0n`. And it excludes a row the spec reads off the receiver that the implementation does not declare: `Stream.splitFirst` at `x: Cnt[E = {Error[EmptyStream]}]`, whose `Cnt.splitFirst` declares nothing, is pure, as it is where the receiver's row is a variable. Where the implementation's row does not resolve at the call, the row the spec operation charges is kept beside it — a call may be charged more than it incurs, never less. Where no implementation is pinned — an abstract receiver, a default body — the spec operation's row is charged at the call's instance: a default body run by a sibling call nothing placed elsewhere is charged the caller's row.

Note: a provision written in a secondary entry (`namespace Int64 { provides Eq[T = Int64] }`) rather than in the carrier's own body does NOT trigger auto-binding of operations — an operation written beside it at namespace level is a standalone declaration, not a member of the carrier (059 R2 is what moves one INTO the carrier's scope).

**Namespaces** group sorts, operations, and rules for encapsulation and visibility control, but do not introduce type parameters. A namespace may contain sorts (both parametric and concrete) and type aliases, but unspecified sorts (`sort T = ?`) appear only inside sort bodies as type parameters — never directly in a namespace.

### 8.8 Persistence and Store-Aware Resolution

The KB is not purely in-memory. Facts can be backed by **persistent stores** — filesystem directories, SQL databases, or other external backends. The persistence model is defined as an abstract algebra in `anthill.persistence` (see [proposal 007](proposals/007-persistence-layer.md) for the full design).

**Store capabilities** determine how the reasoning engine interacts with each store:

- **`bulk`** stores (e.g., filesystem) — all facts are loaded into memory at startup via `pull()`. Backward chaining works entirely in-KB. The `.anthill/` directory with its `workitems/`, `tools/`, and `facts/` subdirectories is a bulk store.

- **`queryable`** stores (e.g., PostgreSQL) — patterns are translated to native queries on demand. During backward chaining, when the engine encounters a goal whose sort is routed to a queryable store, it calls `retrieve(store, pattern)` instead of searching in-memory facts. The store acts as an **external oracle** — a well-known pattern in logic programming (Datalog with external data sources, Prolog foreign predicates).

**Routing** maps fact sorts to stores via ordinary rules:

```
rule route(WorkItem(?))   <=> IndexedFileStore(".anthill", stage0)
rule route(AuditEntry(?)) <=> FileStore(".anthill/audit", by_namespace)
rule route(?)             <=> FileStore(".anthill", stage0)   -- default
```

The stores named here are the ones the stdlib actually ships. A queryable SQL store
would be routed the same way; its shape is sketched at `examples/sql-store/`, which is
where it lives because no host realizes it (proposal 038, "What the stdlib carries").

**Bootstrap.** Store configuration is itself expressed as KB facts, creating a chicken-and-egg problem. The solution: `project.anthill` at a well-known filesystem path is always loaded first (the bootstrap store). It declares other stores and routing rules. Those stores are then pulled or registered as oracles.

The reasoning engine is store-agnostic: it sees facts, some from memory (bulk stores), some fetched on demand (queryable stores). Rules, constraints, and backward chaining work uniformly across both.

## 9. Connections to Existing Systems

The kernel language connects to three traditions:

**ML-style modules.** A sort-with-body (containing unspecified sub-sorts and operations) ≈ signature (declares abstract types and operations), Implementation with carrier bindings ≈ structure (provides concrete types), inline `Name[bindings]` ≈ functor application. But anthill sorts are richer — they contain rules (logic) and contracts (requires/ensures), making them algebraic specifications rather than pure type signatures. Namespaces provide encapsulation and visibility control (like ML structures), but type parameters live in sort bodies, not namespaces.

**Maude / OBJ / CafeOBJ.** The closest match:

| Kernel language | Maude |
|----------------|-------|
| `namespace` | theory (`fth`) or module (`fmod`) |
| `sort T = ?` (unspecified) | `sort` |
| `sort S { entity ... }` | sort with constructor ops (`op ... : -> S [ctor]`) |
| `operation` | `op` (operator declaration) |
| `rule` (derivation) | equation (`eq`) or rewrite rule (`rl`) |
| `constraint` (denial) | membership axiom / conditional axiom |
| `Implementation.carrier` | view (maps theory sorts to module sorts) |
| `List[T = X]` (inline instantiation) | view instantiation (binds sort parameter) |
| sort with unspecified sub-sort | parameterized module (`fmod X{Y :: TRIV}`) |

The anthill adds: description blocks (partial formalization as KB facts), metadata (trust, provenance, agent), host-language embeddings (bidirectional mapping to Scala/Python/etc.), and the stigmergic agent layer.

**Proof assistants (Lean, Coq, Isabelle).** The kernel/tactic split: the kernel (small, trusted) checks proofs; tactics (large, untrusted) find proofs. In the anthill: the kernel grammar verifies, agents construct. The `trust` level on facts plays the role of Lean's `axiom` vs `theorem` distinction.

## 10. Examples

### 10.1 Banking Algebra

A complete algebra with type parameters, operations, contracts, and laws. Because the algebra is parametric over `Money` (an unspecified sort whose carrier is provided by an implementation), it uses `sort` — not `namespace` — as the enclosing construct:

```
sort banking
  sort Money = ?                                     -- type parameter (unspecified)
  requires Numeric[T = Money]                        -- gives us +, -, >, >=, = for Money
                                                     -- (this algebra compares as well as
                                                     -- adds, so it wants the BUNDLE; a
                                                     -- consumer that only added would ask
                                                     -- for `Additive[T = Money]` — §6.6)

  entity Account(                                    -- sugar: sort Account { entity Account(...) }
    id      : AccountId,
    balance : Money
  )

  operation deposit(a: Account, m: Money) -> Account
    requires gt(m, zero)                          -- m > 0
    ensures eq(balance(result), add(balance(a), m))   -- balance(result) = balance(a) + m

  operation withdraw(a: Account, m: Money) -> Account
    requires gt(m, zero)                          -- m > 0
    requires gte(balance(a), m)                       -- balance(a) >= m
    ensures eq(balance(result), sub(balance(a), m))   -- balance(result) = balance(a) - m

  operation balance(a: Account) -> Money

  -- Laws (as rules):
  rule deposit_positive: gt(balance(deposit(?a, ?m)), balance(?a))
    :- gt(?m, zero)

  -- Integrity constraint (sugar):
  constraint non_negative: gte(balance(?a), zero) :- balance(?a, ?_)
    -- desugars to: rule non_negative: ⊥ :- balance(?a, ?b), lt(?b, zero)
end
```

With infix sugar (once defined), the same algebra reads more naturally:

```
sort banking
  sort Money = ?
  requires Numeric[T = Money]

  entity Account(id: AccountId, balance: Money)

  operation {
    balance(a: Account) -> Money

    deposit(a: Account, m: Money) -> Account
      requires m > 0
      ensures balance(result) = balance(a) + m

    withdraw(a: Account, m: Money) -> Account
      requires m > 0, balance(a) >= m
      ensures balance(result) = balance(a) - m
  }

  rule deposit_positive: balance(deposit(?a, ?m)) > balance(?a)
    :- ?m > 0

  constraint non_negative: balance(?a) >= 0 :- balance(?a, ?_)
end
```

### 10.2 Linear Algebra with Parametric Sorts

Abstract algebra with sort variables, instantiated by different implementations. Parametric over `Scalar` and `Vector`, so it uses `sort` as the enclosing construct:

```
sort linear_algebra
  sort Scalar = ?                                    -- type parameter (unspecified)
  sort Vector = ?                                    -- type parameter (unspecified)

  operation {
    dim(v: Vector) -> Int64
    add(a: Vector, b: Vector) -> Vector
      requires dim(a) = dim(b)
      ensures dim(result) = dim(a)
    scale(s: Scalar, v: Vector) -> Vector
      ensures dim(result) = dim(v)
    dot(a: Vector, b: Vector) -> Scalar
      requires dim(a) = dim(b)
  }

  rule {
    add_comm: add(?a, ?b) <=> add(?b, ?a)
    add_assoc: add(add(?a, ?b), ?c) <=> add(?a, add(?b, ?c))
    scale_distrib: scale(?s, add(?a, ?b)) <=> add(scale(?s, ?a), scale(?s, ?b))
  }
end
```

Multiple implementations (in the `anthill.realization` standard namespace, see `stdlib/anthill/realization/`) can provide different carrier bindings. The `profile` field distinguishes them:

```
-- Rust std implementation:
fact Implementation("linear_algebra",
  artifact: "src/linalg/cpu.rs", language: "rust",
  profile: "std",
  description: "CPU-based linear algebra using std Vec",
  carrier: { Scalar: "f64", Vector: "Vec<f64>" },
  namespace_map: { "anthill.prelude.List": "std::vec::Vec" })
  @[trust: proposed]

-- Rust no_std implementation (embedded):
fact Implementation("linear_algebra",
  artifact: "src/linalg/embedded.rs", language: "rust",
  profile: "no_std",
  description: "Fixed-size linear algebra for embedded targets",
  carrier: { Scalar: "f32", Vector: "heapless::Vec<f32, 64>" },
  namespace_map: { "anthill.prelude.List": "heapless::Vec" })
  @[trust: proposed]

-- Python GPU implementation:
fact Implementation("linear_algebra",
  artifact: "src/linalg/cuda.py", language: "python",
  profile: "gpu",
  carrier: { Scalar: "float32", Vector: "CudaDeviceBuffer[float32]" })
  @[trust: proposed]
```

**Host implementations are keyed per carrier and per operation (WI-876).** A binding block maps two kinds of thing into the host: `carrier { … }` says which host **type** realizes a sort, and `operation_map { … }` says which host **function** realizes one of that carrier's operations.

```
namespace anthill.prelude
  provides Int64 language rust
    artifact "rustland/anthill-stl/src/prelude/int.rs"
    carrier { Int64: "i64" }
    operation_map { compare: "ordered_compare", gt: "ordered_gt" }
    provides Ord[T = Int64]
  end
end
```

The key on the left is the **short name of an operation the carrier declares**; the string on the right is a key into the host runtime's own registry of exposed functions. The clause says what *backs* an operation — it does not bring one into existence, so the carrier must still declare it (body-less, its body being the host artifact's). Two failures are refusals rather than silent no-ops: a `host_fn` the runtime does not provide, and a `<carrier>.<operation>` that is not declared. Mappings for another host language are ignored by a given runtime.

**A host-backed operation says so in its declaration (WI-20260922-BRT4Y).** `operation_map` answers "in this host, WHICH function", and only once that host's binding layer is loaded. The question the declaration itself must answer is a different one — *is this operation body-less on purpose?* — and it is answered by the attribute `@[host_implemented]` (§5.8):

```
sort Int64
  operation compare(a: Int64, b: Int64) -> Int64 @[host_implemented]
end
```

Without it a body-less operation is three things wearing one face — a spec member awaiting dispatch, a host-backed operation, and an unfinished mistake — and the loader could tell them apart only by whether some binding block happened to map it, which is why the stdlib loaded without its binding layer LOADED CLEAN and died `OperationBodyMissing` at the first call. The attribute is the CLAIM and a binding block's `operation_map` is the EVIDENCE, and the load holds them to each other, both ways:

* **claimed and unsupplied** — `@[host_implemented]` and no `operation_map` entry in the loaded program, in *any* language, realizes it: a load error naming the operation and the `provides <owner> language …` block that would supply it. The binding layer is part of the program; leaving it out is refused at load rather than at the first call;
* **supplied and unclaimed** — an `operation_map` entry realizes an operation whose declaration does not carry the attribute: a load error (the drift check), so reading the declaration keeps answering the question;
* **claimed and bodied** — the attribute beside a body is a contradiction, and a load error; and so is **supplied and bodied**, a mapping for an operation an anthill body already defines, which the attribute would not fix;
* **supplied twice** — two `operation_map` entries in ONE language realizing the same operation are a load error (WI-20260923-9R5HN). A runtime registers one implementation per operation, so it would otherwise run whichever binding block happened to load last. One mapping per language is the shape: a `language rust` and a `language cpp` entry for one operation are two hosts, not a conflict.

All four judge what the current load phase declared or asserted, so a later `load_all` into the same KB does not re-report an earlier batch. The attribute is a bare flag, admitted on an operation only: a value (`@[host_implemented: false]`) and any other declaration or clause are refused at conversion, since nothing would read them (a const's host value is `const_map`'s).

The evidence is language-agnostic, like every *load* question about host backing (a `language cpp` mapping is an implementation). The attribute has no other reader: dispatch, the typer's backing check and the rule-body gate keep asking the mappings (`is_host_mapped_op` / `is_interpreter_mapped_op`), so the claim can never become a second, disagreeing answer to "is this host-backed". Two body-less shapes stay unmarked because no host FUNCTION backs them: a resolver primitive the kernel bootstrap supplies (`anthill.kernel.unify`, `push_choice`, `domain_member`, …) and a frame the interpreter installs by symbol (`Error.reify`). A primitive that ALSO has an eval face is marked and mapped like any host operation — `struct_eq` (`===`) and `not` (a reified goal, answered by a one-shot NAF search) — and its resolver primitive, the goal reading, is untouched by the mapping.

A mapping counts as *executable* backing for §8.7's check, **and only for the carrier that wrote it**. That path is live since **WI-880**, which retired the coarser exemption it used to hide behind: the check skipped any host-realized carrier *wholesale* — "it is a host carrier, so assume every operation is backed", a claim about the carrier answering a question asked about an operation — so a `provides Widget language rust` carrier with a body-less, unmapped, unimplemented `compare` plus a `provides Ord[Widget]` loaded clean (measured). Backing is now asked per operation there, and being host-realized buys a carrier exactly one thing the general rule withholds: a mapping written on the **spec's** own member counts for it. That leg has a carrier dimension the flat mapping index lacks — the `Implementation` fact naming this carrier — and it is what a genuinely polymorphic host implementation needs, where one function serves every carrier of a spec and there is nothing per-carrier to name (the filesystem stores' `retract`/`update`/`retrieve`). A carrier with no such fact is still refused, which is the measurement that made `op_backed` drop the spec-op mapping leg in the first place. The exemption carries **no language filter**, deliberately: a load check asks whether the *program* declares an implementation, which a `language cpp` mapping answers, while eval asks whether *this runtime* can call it and reads the rust-only index instead (§ below). That per-carrier keying is the point of the clause: without it a host implementation has nowhere to live but the **spec** operation, where one implementation serves every carrier that never wrote its own — including carriers it cannot handle. The ordering surface was exactly that: `Ord.compare` and `PartialOrd.gt`/`gte`/`lt`/`lte` compared host scalars only, yet backed every provider, so a structural `Ord` carrier loaded clean and died at eval. Keyed per carrier, the spec's own default bodies are no longer shadowed and a structural carrier needs only `compare` — `PartialOrd` derives the four comparisons from it and `Ord` derives `max`/`min`. It also lets one spec operation have genuinely different host implementations per carrier: `Float`'s comparisons are IEEE (a `NaN` operand answers false), the other scalars' are total, and each names its own function in its own binding.

Each entry reaches the KB as an `anthill.realization.OperationMapping` fact (`carrier`, `operation`, `host_fn`, `lang`) — the flat, queryable form the realization tables use, so the runtime's registry reads facts rather than a hardcoded list. **The SLD engine's registry reads them too (WI-879).** A carrier member is a goal in its own right — a bare `gt(?a, 0)` written in a rule inside `sort Int64` resolves to `Int64.gt`, not to the spec op — so it needs a resolver primitive of its own or it stops computing, silently. What that primitive is follows from the clause and is not a separate choice: the member overrides a spec op that already has one, so the tag is **mirrored** from the spec op, and adding an `operation_map` entry to a new carrier's binding is the whole of what a carrier does to get the resolver behaviour. Mirrored only where the spec op is reached **through a spec the carrier provides** and only where the member is **host-mapped**: a member with an Anthill body keeps it (a primitive would shadow it), and a same-short-name kernel builtin is not a spec op (`Bool`'s mapped `not` is not negation-as-failure). A spec op with no primitive behind it mirrors nothing — `Ordered.compare` has none, so a mapped `compare` gets none.

**What `host_fn` denotes is the host's to say (WI-886).** For a language whose runtime *interprets* the program, it is a key into a closed registry of functions that runtime is willing to expose — the host code already exists and the binding only selects it, so an unknown key is a refusal. The runtime raises it at the call of the operation the entry maps (for a `const_map` entry, where the const is forced), not when an interpreter is built, and the program's other operations run: `anthill query` over a library whose bindings name its embedder's functions answers every goal that reaches none of them. A host function whose arity is not the operation's is refused the same way. The loader does not judge the key. The split is deliberate: whether the operation exists is the loader's question and it answers it, but which functions a runtime exposes is only that runtime's to know, and a mapping for a *different* host language must not be judged by it at all. Closed means *a key must be registered*, not *fixed when the runtime was compiled*: an embedder may add its own entries to that registry (WI-1122), which is what lets a host bind a carrier of its own. The refusal, the arity check against the declaration, and the requirement that the carrier still declare the operation apply identically to an embedder's entry, and a key may name only one function — a collision with the runtime's own entries is itself a refusal. For a language the toolchain *generates*, there is no registry, because the backend writes the host code; what it needs from the binding is the **spelling**. The C++ backend therefore reads `host_fn` as an expression template, with `$1`, `$2`, … standing for the operation's arguments:

```
namespace anthill.prelude
  provides Float language cpp
    operation_map { sqrt: "std::sqrt($1)", neg: "(-$1)", pi: "3.141592653589793" }
  end
end
```

A bare function name would not do: a host language's primitive operations are not all functions (`neg` is an operator, `pi` a literal), and a template also lets the mapping state a conversion its anthill signature requires (`Float.floor` returns `Int64`, `std::floor` a `double`). Neither reading resolves the string by reflection, and neither can check it: whether `std::sqrt` exists is the C++ compiler's question. What *is* checked, in both, is agreement with the declaration — the interpreter compares its registry's arity, the generator requires the template's placeholders to be exactly `$1`..`$n` for the operation's `n` parameters.

The mapping is also what a generating backend must have: an operation with no body and no host realization for the target language cannot be lowered at all, and is a codegen error naming the operation and the carrier rather than a call emitted into the output for a function that does not exist.

**Host-supplied constants use `const_map`, the const-level peer (WI-889).** A carrier may declare a body-less `const` whose value comes from the host — the `Float` IEEE specials `infinity` / `negativeInfinity` / `nan` have no anthill surface literal. A `const` is not an operation, so it cannot ride `operation_map`, whose reader refuses a non-operation by design (the kind check that stops an `operation_map` over an entity from registering a comparison as the constructor). `const_map` is its channel, and it draws the **mirror** kind check — the target must resolve and be a `const` — so together the two clauses keep the guarantee that a host implementation attaches only to an operation or a const, never to an entity constructor or a sort.

```
namespace anthill.prelude
  provides Float language rust
    const_map { infinity: "float_infinity", nan: "float_nan" }        -- runtime value-source keys
  end
  provides Float language cpp
    const_map { infinity: "std::numeric_limits<double>::infinity()" } -- verbatim C++ expression
  end
end
```

Each entry reaches the KB as an `anthill.realization.ConstMapping` fact (`carrier`, `const_name`, `host_fn`, `lang`). `host_fn` is read exactly as it is for an operation, per host: a key into the interpreting runtime's registry (an unknown key is refused when an interpreter is built, as for an operation; the value source must be nullary), and a verbatim expression for a generating backend (a const takes no arguments, so there are no `$1` slots). Like `operation_map`, the clause says what *backs* a const — the carrier must still declare it — and writing one in a `language anthill` block is a refusal, since an anthill implementation is a body, not a host binding.

**Profile compatibility:** When assembling a build, all selected implementations must share a compatible profile. For example, in Rust `no_std` targets, every component must use `no_std`-compatible implementations — mixing `std` and `no_std` profiles is an error. This is a build-time constraint analogous to feature unification in Cargo.

### 10.3 Namespace with Nested Sub-namespaces

```
namespace finance
  import banking.{Account, Money}

  namespace risk {
    sort RiskLevel {                              -- defined sort (not unspecified)
      entity Low
      entity Medium
      entity High
    }
    operation assess(a: Account) -> RiskLevel
    constraint bounded: lte(assess(?a), maxRisk) :- assess(?a, ?_)
  }

  namespace audit {
    entity AuditEntry(
      account : Account,
      action  : String,
      amount  : Money,
      at      : Timestamp
    )
    rule must_audit: ⊥ :- withdraw(?a, ?m), gt(?m, threshold), not(AuditEntry(?a, "withdraw", ?m, ?_))
  }
end
```

## 11. Collected Grammar

```
-- =================================================================
-- Lexical
-- =================================================================

Identifier  ::= Letter (Letter | Digit | '-' | '_')*
              | '"' [^"]+ '"'
Name        ::= Identifier ('.' Identifier)*
AbsName     ::= '::' Name                    -- absolute path; REFERENCE positions only
RefName     ::= Name | AbsName               -- what a term / type / citation may write
StringLit   ::= '"' [^"]* '"'
IntLit      ::= '-'? Digit+
FloatLit    ::= '-'? Digit+ '.' Digit+
BoolLit     ::= 'true' | 'false'

-- Literal sugar for compound types (desugars to Fn terms):
DurationLit      ::= IntLit ('ms' | 's' | 'm' | 'h' | 'd')            -- 5m → Duration(5, "m")
CollectionLit    ::= '[' ']'                                            -- [] → ListLiteral()
                   | '[' Term (',' Term)* ']'                            -- [a,b] → ListLiteral(a,b)
SetLit           ::= '{' Term? (',' Term)* '}'                          -- {a,b} → SetLiteral(a,b)

Body[F]     ::= '{' F '}'  |  F 'end'

-- =================================================================
-- Terms
-- =================================================================

Term        ::= AtomTerm
              | InfixTerm

AtomTerm    ::= Const(type, value)
              | VariableTerm                 -- variable with optional description
              | Fn(RefName, args: [CallArg])
              | Ref(RefName)
              | Instantiation(RefName, SortBinding*)  -- Eq[T = Int64], Foo[] in term position
              | CollectionLit                -- [a, b] → ListLiteral(a, b)
              | SetLit                       -- {a, b} → SetLiteral(a, b)
              | TupleLiteral                 -- (a, b) → TupleLiteral(_1: a, _2: b)
              | PrefixTerm
              | Quoted(language, source)

VariableTerm ::= Var                          -- bare variable: ? or ?name
               | Var DescriptionBlock+ '?'    -- with description(s): ?name {< text >}+ ?

-- Operators: flat parse → Pratt desugaring → nested Fn terms (see §6.6)
OperatorSym ::= [+\-*/%^|&=<>~]+            -- any sequence of operator chars (no !)
InfixOp     ::= OperatorSym | '!='
              | '@'
              | 'or' | 'and' | 'mod' | 'div'
PrefixOp    ::= '!' | 'not'

InfixTerm   ::= AtomTerm (InfixOp AtomTerm)+   -- desugars via Pratt to nested Fn
PrefixTerm  ::= PrefixOp AtomTerm               -- desugars to Fn(functor, [operand])

-- Executable bodies (§4.8). `BodyExpr` admits optional braces only at the
-- operation/const boundary; nested expressions use `Expr`.
BodyExpr    ::= Expr | '{' Expr '}'
Expr        ::= Term | MatchExpr | IfExpr | LetExpr | LambdaExpr | ProofStatement
MatchExpr   ::= 'match' Term MatchBranch+
MatchBranch ::= 'case' Pattern ['|' Term] '->' Expr
IfExpr      ::= 'if' Term 'then' Expr 'else' Expr
LetExpr     ::= 'let' Pattern [':' Type] '=' Expr Expr
LambdaExpr  ::= 'lambda' Pattern '->' Expr
Pattern     ::= Identifier | '_' | Literal
              | Name '(' [PatternArg (',' PatternArg)*] ')'
              | '(' ')' | '(' Pattern ')'
              | '(' PatternElem ',' PatternElem (',' PatternElem)* ')'
              | '(' Identifier ':' Type ')'
PatternArg  ::= Pattern | Identifier ':' Pattern
PatternElem ::= Pattern | Identifier ':' Type
FnArg       ::= Term | Identifier ':' Term | VariableTerm ':' Type | LambdaExpr

-- A CALL's argument list admits one more form than a tuple literal's does: the
-- variadic-capture rest pattern (proposal 056 §2.3 / WI-1129). The grammar allows
-- it in any call, because a rule head and an operation-body call are the same
-- production; WHERE it is legal — the last positional argument of a `@[simp]`
-- equation head's left-hand side, and nowhere else — is a located refusal at
-- conversion (§5.3). Not admitted on the dot form (`x.m(...)`, §6.7).
CallArg     ::= FnArg | RestArg
RestArg     ::= '...' VariableTerm

-- =================================================================
-- Kernel Constructs (4)
-- =================================================================

Namespace   ::= DescriptionBlock*
                'namespace' Name
                Body[NamespaceContent*]

Import      ::= 'import' ImportPath
ImportPath  ::= Name                                           -- import a name
              | Name '.' '{' NameList '}'                      -- selective import
              | Name '.' '*'                                   -- wildcard import
NameList    ::= Name (',' Name)*
SortBinding ::= Name ['=' Type]                 -- without '= Type': punning (Eq[T] = Eq[T = T])
              | Type                            -- positional: next unfilled param in declaration order (§5.2)
              | VariableTerm                    -- variable binding: Modify[?], Modify[?r]

File             ::= (NamespaceContent - ProvidesClause)*
                                                 -- a file's top level: the same content,
                                                 -- scoped to the GLOBAL scope (§5.1); see
                                                 -- the note below for the one exclusion

NamespaceContent ::= Import
                   | Sort | Enum | Rule | Operation | Const
                   | RequiresDecl                 -- sort-level constraint
                   | Entity                       -- sugar (§6.3)
                   | Fact | Constraint            -- sugar (§6.1, §6.2)
                   | OperationBlock | RuleBlock   -- sugar (§6.4)
                   | Describe                     -- description (§4.1)
                   | Proof                        -- §7.3
                   | ProvidesClause               -- §8.7; needs a sort at the address (§5.1)
                   | ProvidesBlock                -- host realization (§10.2)
                   | Namespace

-- A namespace at the address of a sort is a SECONDARY ENTRY to that sort's scope,
-- and §5.1 bounds what it may contain. `File` above reuses this production with ONE
-- exception: a ProvidesClause takes its subject from the scope it is written in, and
-- a file's top level is the global scope, which is no sort — so it is not admitted
-- there at all. Proof and ProvidesBlock are.

Visibility  ::= 'internal' | 'public'

Sort        ::= DescriptionBlock*
                  [Visibility] 'sort' Name '=' VariableTerm        -- unspecified (only in SortContent)
                  [ParamDefault] [MetaBlock]
              | DescriptionBlock*
                  [Visibility] 'sort' Name '=' Type                -- type alias
                  [MetaBlock]
              | DescriptionBlock*
                  [Visibility] 'sort' Name [SortTypeParamList]     -- sort with body
                  Body[SortContent*]
                  [MetaBlock]
              | SortVarBinder | SortBracketBinder

SortTypeParamList ::= '[' SortTypeParam (',' SortTypeParam)* ']'
SortTypeParam ::= Identifier [SortTypeParamList] ['=' Type]
ParamDefault ::= 'default' Type
SortVarBinder ::= DescriptionBlock* [Visibility]
                    'sort' Var [SortBinderBody] [MetaBlock]
SortBracketBinder ::= DescriptionBlock* [Visibility]
                        'sort' '[' Identifier ']' [SortBinderBody] [MetaBlock]
SortBinderBody ::= '{' (SortVarBinder | SortBracketBinder)+ '}'
EffectsSortItem ::= DescriptionBlock* [Visibility]
                      'effects' Name '=' Type [ParamDefault] [MetaBlock]
Enum ::= DescriptionBlock* [Visibility] 'enum' Name
           Body[EnumContent*] [MetaBlock]
SortAlias ::= DescriptionBlock* [Visibility]
                'sort' Name '=' Type [MetaBlock]
EnumContent ::= Import | SortAlias | EffectsSortItem | RequiresDecl
              | Entity | Operation | Rule | Fact | Constraint
              | OperationBlock | RuleBlock | Describe | Proof | ProvidesClause

-- Note: unspecified sorts (first form) may only appear inside a sort body
-- as type parameters. Type aliases (second form) may appear in sort or namespace bodies.
-- Namespaces contain sorts-with-body and type aliases (not unspecified sorts).

SortContent ::= Import
              | Sort | Enum | EffectsSortItem | Entity | Operation | Const | Rule
              | RequiresDecl
              | Fact | Constraint | OperationBlock | RuleBlock
              | Describe | Namespace
              | Proof | ProvidesClause
              -- NOT ProvidesBlock: a host realization block is admitted in a
              -- namespace body and at a file's top level, never in a sort body.

-- Proof / provides (§5.10).
Proof ::= DescriptionBlock* 'proof' Name
           (SingleProof | StructuredProof) 'end' [Name]
SingleProof ::= ['using' NameList] ['by' ProofStrategy] [ProofBody]
ProofBody ::= ':-' RuleBody
            | 'query' StringLit ['mapping' MappingBlock]
ProofStrategy ::= Identifier | Identifier '(' FnArg (',' FnArg)* ')'
StructuredProof ::= ProofStep+ [ProofConclusion]
ProofStep ::= 'rule' [Name ':'] RuleShape [MetaBlock]
               ['using' NameList] 'by' ProofStrategy
ProofConclusion ::= ['using' NameList] 'by' ProofStrategy
ProofStatement ::= 'proof' Name ['using' NameList] ['by' ProofStrategy]
                     ['conclude' Term] 'end' Expr

ProvidesClause ::= 'provides' SpecInstantiation
                    [':-' SpecInstantiation (',' SpecInstantiation)*]
ProvidesBlock  ::= DescriptionBlock* 'provides' Type 'language' Identifier
                     ProvidesItem* 'end' [Name]
ProvidesItem   ::= 'artifact' StringLit
                 | 'carrier' Bindings                         -- anthill type  -> host type
                 | 'operation_map' Bindings                   -- operation     -> host fn
                 | 'const_map' Bindings                       -- const         -> host value
                 | 'namespace_map' Bindings                   -- namespace     -> host module
                 | Rule | RuleBlock | Fact | Proof           -- admitted; see §5.1 in an entry
Bindings       ::= '{' Identifier ':' Term (',' Identifier ':' Term)* '}'
MappingBlock   ::= '{' MappingEntry (',' MappingEntry)* [','] '}'
MappingEntry   ::= Name '->' (Name | StringLit)

DescriptionBlock ::= '{<' Text '>}'               -- free-form text, preserved as KB facts
Describe    ::= 'describe' Name DescriptionBlock+  -- attach description(s) to named symbol; appends to existing

FieldList   ::= Field (',' Field)*
Field       ::= Name ':' Type

Type        ::= RefName                                        -- simple: Account, Int64, ..a.b.T
              | RefName '[' [SortBinding (',' SortBinding)*] ']' -- inline instantiation: List[T=Int64], Foo[]
              | RefName '[' [SortBinding (',' SortBinding)*] ']' '.' Identifier -- type member: Box[V = Int64].V
              | VariableTerm                                    -- logical variable: ?, ?T, ?T {< desc >}+ ?
              | TupleType                                        -- tuple type: (), (a: A), (A, B)
              | TupleType '->' Type                              -- arrow type: (A) -> B
              | TupleType '->' Type '@' EffectSet                -- effectful arrow: (A) -> B @ E
TupleType   ::= '(' ')'                                          -- unit
              | '(' TupleTypeArg ')'                             -- 1 element
              | '(' TupleTypeArg ',' TupleTypeArg (',' TupleTypeArg)* [','] ')'  -- 2+ elements
TupleTypeArg ::= Type | Name ':' Type | Name ':' Literal
SpecInstantiation ::= Name
                    | Name '[' SortBinding (',' SortBinding)* ']'
-- An arrow's parameter list IS a TupleType (WI-766); there is no separate
-- ArrowParams production. A lone positional element `(A)` parses, but is a
-- parameter list only -- as a TYPE it is an error.

Rule        ::= DescriptionBlock*
                  'rule' [Name ':'] RuleShape [MetaBlock]
RuleShape   ::= Heads ':-' RuleBody | RuleBody '-:' Heads | Heads
Heads       ::= Goal (',' Goal)* | '⊥'   -- a @[simp] equation head's LHS may end in a RestArg (§5.3)
RuleBody    ::= Goal (',' Goal)*
Goal        ::= Cut | LetBinding | Term
Cut         ::= '!'
LetBinding  ::= 'let' VariableTerm '=' Term

Operation   ::= DescriptionBlock*
                  [Visibility] 'operation' Name [TypeParamList]
                  '(' [ParamList] ')' '->' Type
                  OperationClause* ['=' BodyExpr] [MetaBlock]
TypeParamList ::= '[' TypeParam (',' TypeParam)* ']'
TypeParam    ::= Identifier [SortTypeParamList] ['=' Type]   -- a default (069 §1.3), a row `{}` too; `= ?`: none; `F[T]` higher-kinded, with no default (074 stage 8)
OperationClause ::= 'requires' RequiresBody
                  | 'ensures' RuleBody
                  | 'effects' EffectSet
RequiresBody ::= RequiresItem (',' RequiresItem)*
RequiresItem ::= RequiresBinder | Goal
RequiresBinder ::= Identifier ':' Type
ParamList   ::= Param (',' Param)*
Param       ::= ['...'] Identifier ':' Type ['=' Expr]   -- a default (069 §1.1)

EffectSet   ::= EffectExpr | '{' [EffectExpr (',' EffectExpr)*] '}'
EffectExpr  ::= SimpleEffect | '+' SimpleEffect | '-' SimpleEffect
              | 'merge' '(' EffectExpr (',' EffectExpr)* ')'
              | SimpleEffect ':-' Term
              | '(' SimpleEffect ':-' RuleBody ')'
SimpleEffect ::= Name
               | Name '[' SortBinding (',' SortBinding)* ']'
               | VariableTerm

Const       ::= DescriptionBlock*                 -- term-level constant; see §5.9
                  [Visibility] 'const' Name ':' Type ['=' BodyExpr]
                  [MetaBlock]
              -- type MANDATORY, body OPTIONAL (body-less = host-supplied via const_map)
              -- no params, no type params, no effects clause

RequiresDecl ::= 'requires' [Identifier ':'] Type
                  -- optional binder = named requirement slot (proposal 058)

-- =================================================================
-- Syntactic Sugar
-- =================================================================

Fact        ::= DescriptionBlock*
                  'fact' Term [MetaBlock]
              -- desugars to: rule Term

Constraint  ::= DescriptionBlock*
                  'constraint' [Name ':'] ConstraintBody
                  [MetaBlock]
ConstraintBody ::= RuleBody [':-' RuleBody]
                 | QuantifiedConstraint | AggregationConstraint
QuantifiedConstraint ::= Quantifier '(' VariableTerm ':' Term ')' '-:' ConstraintBody
                       | Quantifier VariableTerm ':' RuleBody '-:' ConstraintBody
                       | Quantifier VariableTerm '-:' ConstraintBody
Quantifier ::= 'forall' | 'some' | 'one' | 'lone' | 'no'
AggregationConstraint ::= Aggregate '(' VariableTerm ':' RuleBody '-:' RuleBody ')'
                            Comparison Term
Aggregate ::= 'count' | 'sum' | 'min' | 'max'
Comparison ::= '<=' | '>=' | '<' | '>' | '=' | '!='
              -- aggregates parse but are refused as unsupported (§6.2)

Entity      ::= DescriptionBlock*
                  [Visibility] 'entity' Name ['(' FieldList ')']
                  [MetaBlock]
              -- desugars to: sort Name { entity Name [( FieldList )] }

OperationBlock ::= 'operation' Body[OperationEntry*]
              -- desugars to: individual Operation declarations
OperationEntry ::= DescriptionBlock*
                     [Visibility] Name [TypeParamList]
                     '(' [ParamList] ')' '->' Type
                     OperationClause* ['=' BodyExpr] [MetaBlock]

RuleBlock   ::= 'rule' Body[RuleEntry*]
              -- desugars to: individual Rule declarations
RuleEntry   ::= [Name ':'] RuleShape [MetaBlock]

-- =================================================================
-- Metadata
-- =================================================================
--
-- Meta is an entity in anthill.prelude.Meta (see §7).
-- It is a regular Fn term with open named arguments:
--   Meta(trust: axiom, agent: "author", custom-key: "value")
--
-- Well-known keys: trust, agent, timestamp, iteration, source, supersedes.
-- Any other Name : Term pair is also accepted (open-keyed).

-- Trust sort (defined in anthill.prelude.Meta):
Trust       ::= 'proved' | 'verified' | 'tested' '(' IntLit ')'
              | 'empirical' | 'proposed' | 'stale'
              | 'axiom' | 'decision'

-- =================================================================
-- Inline Metadata Shorthand (sugar)
-- =================================================================
--
-- A trailing `@[...]` block is the declaration's or clause's metadata: on a
-- fact or rule it is the clause's meta term, conceptually Meta(...):
--   fact X @[trust: axiom, agent: "author"]
--     ≈ the fact X carrying Meta(trust: axiom, agent: "author")
-- (a conceptual expansion — there is no `meta:` surface form).
--
-- The tested-N surface form desugars to the tested(N) constructor:
--   tested-47  →  tested(47)

MetaBlock   ::= '@[' MetaEntry (',' MetaEntry)* ']'   -- `@[` is ONE token (WI-20260915-G9EA9)
MetaEntry   ::= Name [':' Term]                 -- flag or any key-value pair
```

## 12. Open Questions

Design questions discovered during implementation that need decisions.

### 12.1 Effect semantics

Effect declarations use §5.5's row algebra and guarded elements. Row parsing,
canonicalization, propagation, lacks constraints, and guarded discharge are
implemented; executing every possible effect label is a separate runtime
question. Open questions:

- **Effect checking**: Should declared effects be verified against implementations, or remain advisory?
- **Control flow effects**: `Suspend` and `Branch` are valid row labels, but their
  continuation/nondeterminism runtime behavior remains open in WI-069/WI-070.
- **Effect polymorphism**: Sorts declare row parameters as `effects E = ?`; the
  row typer propagates them, while host/codegen representation remains backend
  specific.
- **Ambient resource effects**: Effects for resources not in the parameter list
  (e.g. `Output[stdout]`, `Log[logger]`) need concrete use cases before design.
