/// Tree-sitter CST → Parse IR conversion.
///
/// One function per grammar node kind. Uses child iteration to walk
/// the CST and build typed IR nodes.
use std::collections::HashMap;

use ordered_float::OrderedFloat;
use smallvec::SmallVec;
use tree_sitter::Node;

use crate::intern::{positional_label, Symbol, SymbolTable, ABSOLUTE_PATH_MARKER};
use crate::kb::term::{Literal, Term, Var, VarId};
use crate::span::Span;

/// Join name segments into a single dot-separated string for interning.
fn join_name_segments(symbols: &crate::intern::SymbolTable, segments: &[Symbol]) -> String {
    let mut out = String::new();
    for (i, &sym) in segments.iter().enumerate() {
        if i > 0 {
            out.push('.');
        }
        out.push_str(symbols.local_name(sym));
    }
    out
}

use super::desugar_target as dt;
use super::error::ParseError;
use super::ir::*;
use super::pratt;

/// WI-20261121-MVQP8 — a piece of a clause's canonical form: a node's tokens, or a token
/// the clause's reading puts between two nodes (the `:-` of `head :- body`, a fact's
/// `true`, the kind a form starts with).
enum ClausePart<'t> {
    Node(Node<'t>),
    Token(&'static str),
}

/// The width of a generated label's content hash, in base-32 characters (40 bits) — a
/// written clause's and a derived one's alike (`kb::ClauseLabel::Content`, WI-20261121-G8E02).
pub(crate) const LABEL_HASH_CHARS: u32 = 8;

/// The goal a constraint's generated label is named after: a denial's first invariant
/// goal, a quantified form's innermost consequent's first goal; `None` for an
/// aggregation, which names its kind.
fn constraint_head_goal(body: &ConstraintBody) -> Option<ParseTermId> {
    match body {
        ConstraintBody::Denial { head, .. } => head.first().copied(),
        ConstraintBody::Patterns(goals) => goals.first().copied(),
        ConstraintBody::Quantified { body, .. } => constraint_head_goal(body),
        ConstraintBody::Aggregation { .. } => None,
    }
}

/// The `why` clause [`Converter::check_label_unique`] reports for a repeated TUPLE
/// component name (WI-805). Kept apart from [`ENTITY_FIELDS_DISTINCT`] because the two
/// rules bite for DIFFERENT reasons, and a reader who hit one should not be handed the
/// other's: a tuple component under a repeated name is unreachable ENTIRELY — by name
/// (every reader takes the first match) AND by position (the relation is name-keyed).
const TUPLE_LABELS_DISTINCT: &str = "a named tuple's component names must be distinct \
    (spec §4.5) — every reader resolves a name to its FIRST match, so the later component \
    is reachable by neither its name nor its position, and its declared type is never \
    checked against anything";

/// The refusal for a ONE-ELEMENT POSITIONAL tuple literal, `(x,)` (WI-1131). The grammar
/// admits that form ONLY so it can be refused HERE, at the literal's own span — the
/// WI-763 parse-permissive / convert-strict style, the same one `convert_tuple_type` uses
/// for a lone positional `(A)` in type position. Left to the grammar it error-recovered
/// into the 2+ production and reported `missing \`name\`` at a zero-width span; when the
/// element was NAMED it reported `tuple literal cannot mix positional and named
/// arguments` about a program that mixed nothing.
///
/// NOT an asymmetry the language could simply drop. `(x)` MUST stay grouping, so a lone
/// positional component has no spelling at all and a trailing comma cannot conjure one —
/// it would be the only place a positional tuple's arity came from punctuation. A lone
/// NAMED component has no rival reading (`a: x` is not a term, so `(a: x)` can never be a
/// parenthesized expression), which is exactly why arity one IS writable when named.
const TUPLE_ARITY_ONE_IS_NAMED_ONLY: &str = "a one-element tuple literal must name its \
    component — write `(a: x)`, not `(x,)`: a single parenthesized term is grouping \
    (`(x)` is `x`), so at arity one only the named form is a tuple (spec §4.5)";

/// The `why` clause for a repeated NAMED ARGUMENT label in one argument list (WI-809).
/// A third distinct harm, stated as its own: the two earlier rules are about a
/// DECLARATION naming one thing twice, this is about a CALL SITE binding one slot twice
/// and thereby leaving another unbound.
///
/// Measured on `entity mk(a: Int64, b: Int64)`: `mk(a: 1, a: 2)` loaded with zero errors
/// and built an entity with TWO `a` fields and NO `b` — `.a` read the first, `.b` raised
/// `Internal("field_access: entity has no field 'b'")` at run time, and a positional
/// pattern saw the second `a` sitting in `b`'s slot. The operation path already refused
/// the same spelling (`bind_call_arguments`); entity construction, facts and
/// rule-body atoms did not, because they never route through it.
///
/// Checked HERE rather than at the typer because it needs no type information — it is
/// the purely syntactic question of whether one argument list repeats a label — so one
/// rule at the syntax layer covers every callee shape at once. `bind_call_arguments`
/// keeps both of its own reasons, which this cannot see: an UNKNOWN label, and a label
/// colliding with a parameter already filled POSITIONALLY (`f(3, acc: 10)`, WI-783).
const NAMED_ARGS_DISTINCT: &str = "a named-argument list may not repeat a label — the \
    second one names a slot the first already bound, so it cannot be read back by name, \
    and the slot it displaces is left unbound";

/// The `why` clause for a repeated ENTITY field name (WI-808). A NARROWER harm than
/// [`TUPLE_LABELS_DISTINCT`], and the message says so rather than overstating it: the
/// field is still built and read POSITIONALLY — measured, `mk(1, 2)` type-checks both
/// slots against their declarations and `case mk(p, q)` reads the second — so what it
/// loses is its ACCESS PATH, not its type check. Refused anyway because a field name is
/// the field's public interface, so a name identifying two fields addresses neither.
const ENTITY_FIELDS_DISTINCT: &str = "an entity's field names must be distinct — a field \
    name is how the field is addressed (`x.f`, a named argument, a rule pattern), and all \
    of those resolve a name to its FIRST match, so the later field can never be read by \
    name (it remains reachable positionally, which is why this is not a silently \
    unchecked value)";

/// Work-stack opcode for the iterative CST → IR walker covering
/// term / expression-body / pattern subtrees. `Visit` dispatches a
/// tree-sitter node (leaf → emit ParseTermId; non-leaf → push a `Build`
/// frame + child Visits). `Build` consumes already-converted
/// children from the result stack and assembles the parent. Mirrors
/// the post-WI-253 NodeOccurrence materializer / kb/load.rs
/// expression loader pattern, keeping host stack O(1) regardless of
/// source nesting depth.
#[derive(Copy, Clone)]
enum WorkKind {
    Term,
    ExprBody,
    Pattern,
}

enum WorkOp<'t> {
    Visit(WorkKind, Node<'t>),
    Build(BuildFrame<'t>),
    /// Push a precomputed ParseTermId to the result stack when this op
    /// pops. Lets `visit_*` stand in a synthetic Bottom for a missing
    /// optional child without violating sibling result-stack ordering
    /// (`results.push(bot)` inline would land bot at the wrong slot
    /// relative to its sibling Visits, which haven't yet popped).
    Yield(ParseTermId),
}

// `ArgSlot` — one slot in a function-application / tuple / pattern-constructor
// argument list — now lives in `super::ir` and arrives through the `use super::ir::*`
// above. WI-20260909-C7ANM moved it there because `SimpleTermStore::arg_order` records
// it for the LOADER to read back, so the vocabulary is shared rather than duplicated.

/// One member of a distributive projection `x.(m1, …, mn)` (WI-639).
/// `label` is the result tuple key (== `member` for a bare member, the
/// rename target for `a: f`); `member` is the dot-member resolved off `x`.
#[derive(Copy, Clone)]
struct ProjEntry {
    label: Symbol,
    member: Symbol,
    member_span: Span,
}

/// One slot in an infix chain. Operands consume the next result;
/// operator slots carry the operator's source text (heap-allocated
/// because tree-sitter Node lifetimes don't outlive the build phase).
enum InfixSlot {
    Operand,
    Operator(String),
}

enum BuildFrame<'t> {
    // ── Term-side frames ────────────────────────────────────────
    FnTerm {
        node: Node<'t>,
        is_ho: bool,
        functor: Symbol,
        slots: SmallVec<[ArgSlot; 4]>,
        /// Bindings collected off an `instantiation_term` callee
        /// (`op[bindings](args)`); empty for the untyped form.
        type_args: Vec<SortBinding>,
        /// WI-20260829-W6JH0 — the COMPANION RECEIVER's instantiation term, kept AS A
        /// TYPE (`Map[K = String, V = Int64]` in `Map[…].empty()`), proposal 035 form
        /// (3). `None` for every other callee shape, including the bare `Map.empty()`.
        ///
        /// A TYPE AND NOT A BINDINGS LIST, which is the whole of the reading this
        /// implements: form (3) says "method dispatch on it produces values typed at
        /// those bindings" (035), and the way a caller already says that is form (1)'s
        /// `let m: Map[…] = Map.empty()` annotation. So the receiver rides the same
        /// shape an annotation does and is consumed the same way, rather than being
        /// merged into `type_args` — where it would bind the sort's params FOR the call
        /// and then evaporate, because a constructor's bare self-sort return is
        /// deliberately left untied (WI-1082, "NO SELF PARAMETER, NO TIE"). MEASURED:
        /// `Map.empty[K = Bool, V = Bool]()`, which does reach `type_args`, still
        /// accepts a `String` key.
        recv_type: Option<TypeExpr>,
        /// WI-1129 (proposal 056 §2.3): the indices in `slots` of this call's
        /// `...?args` REST PATTERNS. The marker is syntax, not structure — each
        /// variable rides `slots` as an ordinary positional arg, so the head term
        /// the loader indexes is exactly `fix(?r, ?args)` — and the mark has to
        /// survive as a per-OCCURRENCE fact until the `ParseTermId` its child converts
        /// to exists, which is `build_parse` time. Carried on the frame rather than
        /// as an `ArgSlot` variant because `ArgSlot` is shared with four other
        /// frames (`DotApply`, tuple, instantiation, spec-rule args), none of which
        /// the grammar admits a `rest_arg` in.
        ///
        /// A LIST, not the one legal capture: "at most one" is
        /// `claim_rule_head_captures`' refusal to make, and it can only make it if
        /// every marker written reaches it. Keeping a single slot here let a second
        /// `...` overwrite the first, which loaded `f(?x, ...?a, ...?b)` clean with
        /// `?a` silently an ordinary argument (MEASURED, before this was a Vec).
        rest_slots: SmallVec<[usize; 1]>,
    },
    Infix {
        node: Node<'t>,
        slots: SmallVec<[InfixSlot; 8]>,
    },
    Prefix {
        node: Node<'t>,
        op_text: String,
    },
    FieldAccess {
        node: Node<'t>,
        field_sym: Symbol,
        field_span: Span,
    },
    /// Value-receiver dot form (WI-278): `?x.field` (no args, `slots`
    /// empty) or `?x.method(args)`. Emitted as `dot_apply(receiver,
    /// Ident(name), ...args)` so the receiver is preserved (the old
    /// `collect_field_access_segments` flatten dropped it) and the
    /// `@[simp]` dot rules can dispatch on the receiver's sort. Only
    /// `variable` receivers route here; `Foo.bar` keeps qualified-name
    /// flattening.
    DotApply {
        node: Node<'t>,
        name_sym: Symbol,
        name_span: Span,
        slots: SmallVec<[ArgSlot; 4]>,
        /// Written without parentheses (`e.m`, not `e.m()`) — see
        /// `SimpleTermStore::paren_less_dots`.
        paren_less: bool,
        /// The call-site bracket written on the member (`?x.m[T = X](…)`), embedded as
        /// `FnTerm`'s is.
        type_args: Vec<SortBinding>,
    },
    SetLiteral {
        node: Node<'t>,
        count: usize,
    },
    CollectionLiteral {
        node: Node<'t>,
        elem_count: usize,
    },
    TupleLiteral {
        node: Node<'t>,
        slots: SmallVec<[ArgSlot; 4]>,
    },
    /// Distributive dot projection `x.(m1, …, mn)` (WI-639). The receiver
    /// `x` is visited ONCE (its ParseTermId shared across every member); each
    /// entry carries the result label + dot-member. `is_value_recv` picks
    /// the same `dot_apply` vs `field_access` desugaring `push_field_access`
    /// uses. The result is the named tuple at EVERY arity, one entry included
    /// (WI-20260818-YQB1Y — it used to 1-collapse to the bare `x.m` access).
    DistributiveProjection {
        node: Node<'t>,
        entries: SmallVec<[ProjEntry; 4]>,
        is_value_recv: bool,
    },
    // ── Expression-body frames ──────────────────────────────────
    MatchExpr {
        node: Node<'t>,
        branch_count: usize,
    },
    MatchBranch {
        node: Node<'t>,
        has_guard: bool,
    },
    IfExpr {
        node: Node<'t>,
    },
    LetExpr {
        node: Node<'t>,
        type_anno: Option<TypeExpr>,
    },
    LambdaExpr {
        node: Node<'t>,
    },
    /// In-body / control-flow proof (WI-538). The visited children are
    /// the continuation `body` and the optional `conclude` goal; the
    /// `target` / `strategy_name` / `using` clauses are leaf metadata
    /// carried here and emitted as a `ParseAux::ProofStmt` child.
    ProofStmt {
        node: Node<'t>,
        target: Name,
        strategy_name: Option<Symbol>,
        using: Vec<Name>,
        has_conclude: bool,
    },
    // ── Pattern frames ──────────────────────────────────────────
    PatternLiteral {
        node: Node<'t>,
    },
    PatternConstructor {
        node: Node<'t>,
        name_tid: ParseTermId,
        slots: SmallVec<[ArgSlot; 4]>,
    },
    PatternTuple {
        node: Node<'t>,
        count: usize,
    },
}

pub(super) struct Converter<'a> {
    source: &'a str,
    pub symbols: SymbolTable,
    pub terms: SimpleTermStore,
    pub items: Vec<Item>,
    /// WI-853: top-level `import` clauses — see [`super::ir::ParsedFile::imports`].
    pub imports: Vec<Import>,
    pub errors: Vec<ParseError>,
    /// Counter for fresh VarId allocation.
    next_var: u32,
    /// Current variable scope: maps variable name Symbol → VarId.
    /// Reset at each rule/constraint/operation boundary so that
    /// `?x` in different rules gets distinct VarIds.
    var_scope: HashMap<Symbol, VarId>,
    /// Snapshot of each labeled rule's final var_scope, keyed by the
    /// rule's label symbol (proposal 031). Lets a subsequent
    /// `convert_proof` for the same target restore the parent rule's
    /// scope so structured-proof step variables that share source
    /// names with the parent (`?d_prev`, `?delta`, …) get the SAME
    /// VarId — the lift's forall quantification then ranges over the
    /// PARENT's vars, so the step's claim chains arithmetically with
    /// the parent's body in the consumer's SMT preamble.
    rule_var_scopes: HashMap<Symbol, HashMap<Symbol, VarId>>,
    /// WI-1129 (proposal 056 §2.3): every `...?args` REST PATTERN converted so far
    /// that no `@[simp]` rule head has claimed — `(the capture variable's ParseTermId, its
    /// span)`. Filled by [`Self::build_parse`]'s `FnTerm` arm (the earliest point the
    /// child's `ParseTermId` exists), drained by [`Self::claim_rule_head_captures`], and
    /// whatever remains when the file finishes converting is refused by
    /// [`Self::refuse_stray_rest_args`].
    ///
    /// A PENDING list rather than a per-position grammar restriction because the
    /// legality of `...` is not a grammar question: a rule head and an
    /// operation-body call are the same `fn_term` production, so the grammar can
    /// only say "somewhere in a call" and this list says which one. Not a
    /// [`SimpleTermStore`] mark either — nothing downstream reads it; the loader
    /// reads the DECIDED capture position off [`super::ir::Rule::head_captures`],
    /// so there is exactly one decider.
    pending_rest_args: Vec<(ParseTermId, Span)>,
    /// WI-20261115-JY1XE — the binder of each quantifier of the item being converted, by
    /// name, and where conversion stands in its scope. With [`Self::free_var_uses`] it is
    /// what refuses a binder written in the clause outside its own quantifier
    /// ([`Self::note_variable_occurrence`]); cleared with the variable scope and at every
    /// item, so no state reaches a clause that did not write it.
    quantifier_binders: HashMap<Symbol, BinderScope>,
    /// Proposal 077 §2 (WI-20261127-V69PS S2b) — while a provision's `where` block's rules are
    /// converted, each name a rule of the block has, with the name the block's rule takes
    /// (`fill` → `fill#SortDomainFill`): an application of the name in those rules names the
    /// block's own rule ([`Self::block_rule_name`]). Empty everywhere else.
    block_rule_names: Vec<(Symbol, Symbol)>,
    /// Each named variable of the item written outside every quantifier that binds it,
    /// with that occurrence's position (`line:col`) for the refusal that names it.
    free_var_uses: HashMap<Symbol, String>,
}

/// Where conversion stands in a quantifier's scope, for its binder (WI-20261115-JY1XE).
/// Each carries the quantifier's position (`line:col`), which a refusal names.
#[derive(Clone)]
enum BinderScope {
    /// Between the binder and the body: a bounded quantifier's COLLECTION, which the binder
    /// ranges over and does not scope.
    Collection(String),
    /// Inside the quantifier's body (a discharge's antecedents and consequent).
    Body(String),
    /// Past the quantifier. Another quantifier may bind the name again, over a body of its
    /// own; any other occurrence is outside the binder's scope.
    Closed(String),
}

impl<'a> Converter<'a> {
    pub fn new(source: &'a str) -> Self {
        Self {
            source,
            symbols: SymbolTable::new(),
            terms: SimpleTermStore::new(),
            items: Vec::new(),
            imports: Vec::new(),
            errors: Vec::new(),
            next_var: 0,
            var_scope: HashMap::new(),
            rule_var_scopes: HashMap::new(),
            pending_rest_args: Vec::new(),
            quantifier_binders: HashMap::new(),
            free_var_uses: HashMap::new(),
            block_rule_names: Vec::new(),
        }
    }

    // ── Helpers ─────────────────────────────────────────────────

    fn text(&self, node: Node) -> &'a str {
        &self.source[node.start_byte()..node.end_byte()]
    }

    fn span(&self, node: Node) -> Span {
        Span::from_ts_node(&node)
    }

    fn intern(&mut self, s: &str) -> Symbol {
        self.symbols.intern(s)
    }

    fn err(&mut self, msg: impl Into<String>, node: Node) {
        self.errors.push(ParseError::new(msg, self.span(node)));
    }

    /// [`Self::err`] for a site reached from an already-converted TERM rather than
    /// from a CST node — the span rides on the term (`SimpleTermStore::span`), so
    /// there is no `Node` left to take it from (WI-1040's rule-body rewrites).
    fn err_at_span(&mut self, msg: impl Into<String>, span: Span) {
        self.errors.push(ParseError::new(msg, span));
    }

    /// The string a `string_literal` node denotes, a malformed escape reported AT the
    /// node ([`decode_string_lit`]). The empty string stands in only so conversion can
    /// go on collecting errors; the recorded error fails the parse, so it is never read.
    fn string_lit(&mut self, node: Node) -> String {
        decode_string_lit(self.text(node)).unwrap_or_else(|msg| {
            self.err(msg, node);
            String::new()
        })
    }

    /// WI-446: dangling-`case` attachment hazard. The grammar attaches a
    /// trailing `case` arm to the innermost open `match` (`match_expr` is
    /// `prec.right(repeat1(match_branch))`, with no indentation awareness),
    /// so an arm the author indented for an ENCLOSING `match` silently lands
    /// on a nested one instead — dropping the outer arm with no syntax error.
    ///
    /// The parse tree alone can't recover intent, but the source indentation
    /// can: a branch indented strictly LESS than this match's first branch
    /// was visually written for an outer match. Flag the mismatch loudly
    /// (CLAUDE.md: "prefer a loud error over a silent skip"). A `match` has no
    /// closing delimiter in the grammar, so the remedy is to make the inner
    /// `match` the enclosing match's LAST arm, or bind it to a `let` (the
    /// trailing reference terminates the inner branch list).
    ///
    /// Indentation is compared by leading-whitespace PREFIX, not by column:
    /// tree-sitter's column is a byte offset, so a tab (1 byte) would look
    /// shallower than spaces and spuriously reject valid tab-indented code.
    /// A branch is "shallower" only when its leading whitespace is a proper
    /// prefix of the first branch's — tab/space-mix safe, and conservative
    /// (incomparable indentation is left alone). Branches that don't start
    /// their own line (arms written inline on one line) carry no indentation
    /// signal and are skipped — so single-line nested matches aren't checked,
    /// but there the parse matches the visual reading anyway.
    fn check_dangling_case(&mut self, branches: &[Node]) {
        let Some(base) = branches.first().and_then(|b| self.line_indent(*b)) else {
            return;
        };
        for branch in &branches[1..] {
            if let Some(indent) = self.line_indent(*branch) {
                if indent.len() < base.len() && base.starts_with(indent) {
                    self.err(
                        "this `case` is less indented than the match's first \
                         arm, so it was likely written for an enclosing \
                         `match` but binds to this nested one (silently \
                         dropping the outer arm); make the inner `match` the \
                         enclosing match's last arm, or bind it to a `let`",
                        *branch,
                    );
                }
            }
        }
    }

    /// The leading whitespace of `node`'s line, IF `node` is the first
    /// non-whitespace token on that line; otherwise `None` (e.g. an arm
    /// written inline after other tokens). Returned as the raw source slice
    /// so indentation can be compared by prefix rather than by byte column.
    fn line_indent(&self, node: Node) -> Option<&'a str> {
        let start = node.start_byte();
        let line_start = self.source[..start].rfind('\n').map_or(0, |i| i + 1);
        let prefix = &self.source[line_start..start];
        prefix
            .bytes()
            .all(|b| b == b' ' || b == b'\t')
            .then_some(prefix)
    }

    /// Allocate a fresh VarId or reuse one from the current scope.
    fn get_or_create_var(&mut self, name: Symbol) -> VarId {
        if let Some(&vid) = self.var_scope.get(&name) {
            return vid;
        }
        let vid = VarId::new(self.next_var, name);
        self.next_var += 1;
        self.var_scope.insert(name, vid);
        vid
    }

    /// Clear the variable scope (call at rule/constraint/operation boundaries).
    fn reset_var_scope(&mut self) {
        self.var_scope.clear();
        self.reset_quantifier_scopes();
    }

    /// Forget the quantifier binders and free variables seen so far (WI-20261115-JY1XE).
    /// Also asked at every item, not only where the variable scope is reset: a `fact`
    /// keeps the scope of what came before it, and a binder of an earlier rule must not
    /// refuse the fact's own `?x`.
    fn reset_quantifier_scopes(&mut self) {
        self.quantifier_binders.clear();
        self.free_var_uses.clear();
    }

    /// `node`'s position as an error renders one (`line:col`, both one-based).
    fn position_of(node: Node) -> String {
        let p = node.start_position();
        format!("{}:{}", p.row + 1, p.column + 1)
    }

    /// A named variable written at `node`, outside any binder slot (WI-20261115-JY1XE): a
    /// free variable of the clause, unless a quantifier binding it is open around it.
    ///
    /// §5.3: a quantifier's binder is a FRESH name, used only inside its quantifier. It
    /// used to CAPTURE a variable the clause wrote elsewhere, and the reading then turned
    /// on the order of the goals: `rule c(?p) :- (forall ?p in [1, 2]: ?p > 0)` answered
    /// `c(?z)` for every `?z` and refused `c(-1)`. Refusing the reuse is what lets the NAF
    /// gate read a binder as bound (`SearchStream::negand_is_ground`): the quantifier is
    /// the only thing that can bind it.
    fn note_variable_occurrence(&mut self, name: Symbol, node: Node) {
        let shown = self.text(node);
        match self.quantifier_binders.get(&name) {
            Some(BinderScope::Body(_)) => {}
            Some(BinderScope::Collection(_)) => self.err(
                format!(
                    "`{shown}` is written in the collection of the quantifier that binds it; \
                     the binder ranges over the collection's elements and is not bound there \
                     — rename the binder"
                ),
                node,
            ),
            Some(BinderScope::Closed(at)) => {
                let at = at.clone();
                self.err(
                    format!(
                        "`{shown}` is the binder of the quantifier at {at} and is written here, \
                         outside it; a quantifier's binder is a fresh name, used only inside \
                         its quantifier — rename the binder or this variable"
                    ),
                    node,
                )
            }
            None => {
                let at = Self::position_of(node);
                self.free_var_uses.entry(name).or_insert(at);
            }
        }
    }

    /// Open a quantifier's binders, written at `binders` (WI-20261115-JY1XE), in `phase`
    /// (a bounded quantifier opens at its collection, a discharge at its body). A binder
    /// the clause wrote outside every quantifier that binds it, or one an enclosing
    /// quantifier binds, is refused. Returns the names opened, to close with
    /// [`Self::close_quantifier_binders`].
    fn open_quantifier_binders(
        &mut self,
        binders: &[Node],
        quantifier: Node,
        phase: fn(String) -> BinderScope,
    ) -> Vec<Symbol> {
        let at = Self::position_of(quantifier);
        let mut opened = Vec::new();
        for &b in binders {
            let text = self.text(b);
            if text.len() <= 1 {
                // An anonymous `?` binds nothing and shares no name: there is no reuse to
                // refuse. (A bounded quantifier refuses one where it reads its binder; a
                // discharge's `forall(?)` loads, binding nothing.)
                continue;
            }
            let name = self.intern(&text[1..]);
            if opened.contains(&name) {
                continue; // `forall(?x, ?x)`: one variable, bound once
            }
            match self.quantifier_binders.get(&name) {
                Some(BinderScope::Collection(outer) | BinderScope::Body(outer)) => {
                    let outer = outer.clone();
                    self.err(
                        format!(
                            "`{text}` is already the binder of the enclosing quantifier at \
                             {outer}; a quantifier's binder is a fresh name — rename one of them"
                        ),
                        b,
                    );
                    continue;
                }
                Some(BinderScope::Closed(_)) | None => {}
            }
            if let Some(first) = self.free_var_uses.get(&name).cloned() {
                self.err(
                    format!(
                        "the binder `{text}` is already a variable of this clause (written at \
                         {first}); a quantifier's binder is a fresh name, used only inside its \
                         quantifier, and reusing one captured the variable — rename the binder"
                    ),
                    b,
                );
                continue;
            }
            self.quantifier_binders.insert(name, phase(at.clone()));
            opened.push(name);
        }
        opened
    }

    /// Move each of `names` to the body of its quantifier (`Collection` → `Body`).
    fn enter_quantifier_body(&mut self, names: &[Symbol]) {
        for name in names {
            if let Some(scope) = self.quantifier_binders.get_mut(name) {
                if let BinderScope::Collection(at) = scope {
                    *scope = BinderScope::Body(std::mem::take(at));
                }
            }
        }
    }

    /// Close each of `names` past its quantifier.
    fn close_quantifier_binders(&mut self, names: &[Symbol]) {
        for name in names {
            if let Some(scope) = self.quantifier_binders.get_mut(name) {
                let at = match scope {
                    BinderScope::Collection(at) | BinderScope::Body(at) | BinderScope::Closed(at) => {
                        std::mem::take(at)
                    }
                };
                *scope = BinderScope::Closed(at);
            }
        }
    }

    /// Intern a Name's segments as a single dot-joined symbol.
    fn intern_name(&mut self, name: &Name) -> Symbol {
        if name.segments.len() == 1 {
            // Already a single segment — just re-use it
            name.segments[0]
        } else {
            let joined = join_name_segments(&self.symbols, &name.segments);
            self.intern(&joined)
        }
    }

    /// Intern a positional tuple label: _1, _2, _3, ... (WI-790:
    /// [`positional_label`] is the convention's one owner).
    fn intern_positional_label(&mut self, index: usize) -> Symbol {
        self.intern(&positional_label(index))
    }

    /// Allocate a Fn term with only positional args (no named args).
    fn alloc_fn_term(
        &mut self,
        functor_name: &str,
        pos_args: SmallVec<[ParseTermId; 4]>,
        span: Span,
    ) -> ParseTermId {
        let functor = self.intern(functor_name);
        self.terms.alloc(
            Term::Fn {
                functor,
                pos_args,
                named_args: SmallVec::new(),
            },
            span,
        )
    }

    /// A SURFACE-FORM MARKER term: [`Self::alloc_fn_term`] plus the
    /// [`SimpleTermStore::mark_minted`] every marker must carry.
    ///
    /// WI-20260822-AKKWF — THE MINT IS FUSED TO THE ALLOCATION so a marker cannot be
    /// built without it. `kb/load.rs`'s `visit_load` reads these nodes back by NAME and
    /// then indexes their arguments by POSITION, and every one of those names
    /// (`if_expr`, `match_expr`, `pattern_var`, …) is an ordinary identifier a user may
    /// write; the name alone is WI-948's "a name, not a verdict" trap, and there the
    /// trap ABORTS THE PROCESS rather than misreporting. `visit_load` has TWELVE
    /// provenance-gated arms and exactly ONE of them — WI-618's arrow — had provenance
    /// to pair with, because the other eleven builds did not mint. A future marker gets
    /// the flag by using this factory; the mint is not a step to remember.
    ///
    /// A marker with NAMED args takes [`Self::alloc_marker_term_with_named`], which is
    /// the same factory with the extra slot — not a hand-written `mark_minted`. The
    /// ACCESSOR mints (`field_access`, `dot_apply`, the distributive projection) are a
    /// different category by this doc's own split — a name the loader is MEANT to
    /// resolve, not a form with no lowering — and stay where they are.
    ///
    /// # THE CENSUS THIS NEW PRODUCER OWES (AK2AJ's, re-run for this producer set)
    ///
    /// `is_minted` has NINE readers, all in `kb/load.rs` — EIGHT of them pre-existing,
    /// the ninth being `visit_load`'s new gate itself — and "was this written as a call"
    /// is not the same question at each, so the census is per READER. Its answer is that
    /// NO EXISTING READER'S VERDICT MOVES:
    ///
    /// COUNTED, NOT DECREMENTED (WI-909, after `/code-review` caught the first cut doing
    /// the latter). The nine READERS are `parse_connective_head`, `is_typed_column`,
    /// `bodyless_declares_nothing_detail`, `head_subject_name`, `fact_head_subject_name`,
    /// `check_bare_arrow_typo`, `first_unresolvable_arrow_leaf`, `convert_term_inner` and
    /// `visit_load`, across TWELVE call sites (three readers ask twice). Two names this
    /// enumeration used to carry are gone: `minted_connective_symbol`, deleted by WI-909
    /// because `<=>` / `===` carry addresses and nothing has to re-rank them against
    /// scope; and `rule_introduced_functor_name`, which still exists but is not an
    /// `is_minted` caller — the head-subject question is asked by `head_subject_name` and
    /// `fact_head_subject_name`. Both are named here because a census that lists a
    /// non-reader reads as wider coverage than it has.
    ///
    /// * SEVEN of the eight pair the mint with a NAME (or a name-derived layout) that no
    ///   marker in this set answers to: `parse_connective_head` requires
    ///   `is_equality_family_functor`;
    ///   `is_typed_column` and `convert_term`'s strip require `typed_var`;
    ///   `check_bare_arrow_typo` (twice) and `first_unresolvable_arrow_leaf` require
    ///   `is_arrow_functor` or `binder_form_layout` (`lambda_expr` | `let_expr` |
    ///   `match_branch` — all three ALREADY minted, so this producer set adds none of
    ///   them); the arrow-leaf name-slot skip requires `field_access` | `dot_apply`
    ///   (both already minted).
    /// * TWO ask the flag of a RULE HEAD with no name pairing at all —
    ///   `rule_introduced_functor_name` (of the head, or an equation's LHS subject) and
    ///   `bodyless_declares_nothing_detail` (of the head) — and those are the two the
    ///   mint could move. It does not: a marker is built only from a PATTERN position
    ///   (`visit_pattern`) or an EXPRESSION build frame, and a rule head is
    ///   `rule_heads: commaSep1($._goal)` → `_term`, which reaches neither grammar
    ///   production.
    ///
    /// THAT LAST POINT IS MEASURED, NOT ARGUED, and measured so the negative means
    /// something. Both head readers were instrumented to record the functor whenever
    /// `is_minted` answered TRUE, and this factory to record every marker it built;
    /// one `cargo test --workspace --no-fail-fast` run, with the change in:
    ///
    /// * **2 586 767 marker mints**, every one of the thirteen build shapes that this
    ///   ticket mints or re-routes among them, including the rare ones —
    ///   `pattern_constructor` 576 445, `match_branch` 556 179, `pattern_var` 538 013,
    ///   `match_expr` 315 562, `pattern_wildcard` 302 753, `let_expr` 154 755,
    ///   `if_expr` 124 039, `lambda_expr` 14 626, `pattern_tuple` 4 213,
    ///   `pattern_constructor`-with-named-args 91, `pattern_var`-typed 63, `proof_stmt`
    ///   16, `pattern_literal` 12. So the corpus really does exercise the producers; a
    ///   clean head reading is not vacuous. (`typed_var`, the fourteenth site, joined
    ///   these factories afterwards for uniformity; its mint is WI-AK2AJ's, unchanged,
    ///   and carries its own census at its call site.)
    /// * **115 574 minted heads** at `rule_introduced_functor_name`, of which `eq`
    ///   86 628, `not` 28 870, `add` 33, `mul` 26, `unify` 8, `struct_eq` 6,
    ///   `dot_apply` 3 — the desugar's operators and accessors, and NO MARKER NAME.
    /// * **0** at `bodyless_declares_nothing_detail`: the corpus never renders that
    ///   diagnostic for a minted head at all. Said rather than counted as agreement —
    ///   its evidence is the shared one (it reads the same `r.heads[0]` node the row
    ///   above sampled 115 574 times), not a measurement of its own.
    ///
    /// `SimpleTermStore::minted`'s own doc carries the standing form of that second
    /// point ("a future marker reachable in head position must move that sentence");
    /// this producer set keeps it true rather than moving it.
    ///
    /// AND ONE NAME IS DELIBERATELY NOT IN THIS SET: `dot_apply` is minted (WI-618)
    /// but is ALSO a spelling the author may write — the surface of a sort-scoped dot
    /// rule, kernel-language.md §"a `@[simp]` **dot rule**". Its two readers are gated
    /// on SHAPE, not provenance, and both say so at their site (`kb/load.rs`:
    /// `visit_load`'s `dot_apply` arm and `convert_term`'s re-encode).
    ///
    /// SCALAND DREW THE SAME LINE FIRST, AND IN A DIFFERENT PLACE — worth knowing
    /// before anyone "unifies" the two. `scaland/…/parse/ExprMarker.scala` (WI-1009)
    /// enumerates ten markers in a set of their OWN, separate from that tree's
    /// `minted`, and excludes `field_access` / `dot_apply` / `ho_apply` / `unify` /
    /// the collection literals for the reason measured here independently: those are
    /// names the loader is MEANT to resolve. It can afford a second set because it
    /// has a second QUESTION — its `Loader.reallocTerm` resolves every functor by
    /// name and needs "is this a form with NO lowering", which is not "did the
    /// desugar write this". Rustland HAS the lowering, so the marker arms ask only
    /// the second question and `minted` answers it; the census above is what says so
    /// rather than assuming it. Scaland's own copy of `convert_expr_term` was deleted
    /// unused (WI-1007), so this ticket has nothing to port there.
    fn alloc_marker_term(
        &mut self,
        functor_name: &str,
        pos_args: SmallVec<[ParseTermId; 4]>,
        span: Span,
    ) -> ParseTermId {
        self.alloc_marker_term_with_named(functor_name, pos_args, SmallVec::new(), span)
    }

    /// [`Self::alloc_marker_term`] for the marker shapes that carry a NAMED arg —
    /// `let_expr`'s `type_name`, `proof_stmt`'s `proof_meta`, a `typed_binder`'s
    /// `pattern_var` `type`, `pattern_constructor` with named sub-patterns, and
    /// WI-AK2AJ's `typed_var`.
    ///
    /// It exists so those five do NOT have to `mark_minted` by hand. They allocated
    /// directly before, and a marker whose mint is a separate line a future edit can
    /// omit is the exact defect WI-20260822-AKKWF closes — three of these five were
    /// un-minted, and the loader panicked on a user call for each. Every marker that
    /// NEEDS provenance goes through one of these two factories, so "did the builder
    /// remember" is not a question anyone has to ask.
    ///
    /// NOT EVERY DESUGAR TARGET IS SUCH A MARKER, and this doc said "every marker in the
    /// tree" until `desugar_target::{CUT, FIND_DICTIONARY}` made the overstatement
    /// visible. Those two mint through `alloc_fn_term` and carry NO mint flag, which is
    /// correct rather than an omission: provenance exists to separate a synthesized node
    /// from a same-spelled WRITTEN one, and `!` / `requires(X)` have no written spelling
    /// to be confused with — their unspellable `..` address already does the separating.
    /// No `is_minted` reader can reach them (each is gated on a connective / arrow /
    /// `typed_var` name). Raised by `/code-review`.
    fn alloc_marker_term_with_named(
        &mut self,
        functor_name: &str,
        pos_args: SmallVec<[ParseTermId; 4]>,
        named_args: SmallVec<[(Symbol, ParseTermId); 2]>,
        span: Span,
    ) -> ParseTermId {
        let functor = self.intern(functor_name);
        let tid = self.terms.alloc(
            Term::Fn {
                functor,
                pos_args,
                named_args,
            },
            span,
        );
        self.terms.mark_minted(tid);
        tid
    }

    /// Bottom-term factory for error/unwrap_or_else paths.
    fn alloc_bottom(&mut self, span: Span) -> ParseTermId {
        self.terms.alloc(Term::Bottom, span)
    }

    /// Find the first named child of a given kind.
    fn child_by_kind<'t>(&self, node: Node<'t>, kind: &str) -> Option<Node<'t>> {
        let mut cursor = node.walk();
        let result = node.named_children(&mut cursor).find(|c| c.kind() == kind);
        result
    }

    /// Find the first child with a given field name.
    fn field<'t>(&self, node: Node<'t>, name: &str) -> Option<Node<'t>> {
        node.child_by_field_name(name)
    }

    /// All named children of a given kind.
    fn children_by_kind<'t>(&self, node: Node<'t>, kind: &str) -> Vec<Node<'t>> {
        let mut cursor = node.walk();
        node.named_children(&mut cursor)
            .filter(|c| c.kind() == kind)
            .collect()
    }

    /// All children with a given field name (for repeated fields).
    fn fields_by_name<'t>(&self, node: Node<'t>, name: &str) -> Vec<Node<'t>> {
        let mut cursor = node.walk();
        node.children_by_field_name(name, &mut cursor).collect()
    }

    /// A declaration's direct `description` fields, stripped but still in source
    /// order. Direct fields are load-bearing: variable descriptions and nested
    /// declaration blocks belong to their own nodes and must not be swept up here.
    fn declaration_descriptions(&self, node: Node) -> Vec<String> {
        self.fields_by_name(node, "description")
            .into_iter()
            .map(|d| strip_description_delimiters(self.text(d)))
            .collect()
    }

    // ── Generated labels (WI-20261121-MVQP8) ────────────────────

    /// The LABEL of a rule, fact or constraint written without one (§4.1): the name of
    /// what its head states, `-`, and a hash of its content — `pos-K3M9Q2XA`. It is an
    /// ordinary name (an identifier may hold `-`), and nothing after the converter tells it
    /// from a written label: it is defined, described, cited and reported as one.
    ///
    /// The hash is of the clause's CANONICAL form ([`Self::clause_canonical`]), so the
    /// label is a function of the clause ALONE: no other clause of its scope moves it,
    /// renaming a variable or reformatting leaves it, and changing what the clause says
    /// changes it. One clause written twice is one label.
    fn generated_label(&mut self, name: String, parts: &[ClausePart], span: Span) -> Name {
        let canonical = self.clause_canonical(parts);
        let hash = crate::eval::builtins::digest_base32(&canonical, LABEL_HASH_CHARS);
        let sym = self.intern(&format!("{name}-{hash}"));
        Name::simple(sym, span)
    }

    /// The name a generated label starts with: the predicate `head` names — an operator's
    /// or an equation's left operand's, for a node the parse minted — or `kind` when it
    /// names none (a variable, a literal, `⊥`). The last segment of a dotted name.
    fn head_label_name(&self, head: Option<ParseTermId>, kind: &str) -> String {
        let mut at = head;
        if let Some(t) = at.filter(|&t| self.terms.is_minted(t)) {
            at = match self.terms.get(t) {
                Term::Fn { pos_args, .. } => pos_args.first().copied(),
                _ => None,
            };
        }
        let named = at.filter(|&t| !self.terms.is_minted(t)).and_then(|t| match self.terms.get(t) {
            Term::Fn { functor, .. } | Term::Ident(functor) | Term::Ref(functor) => Some(*functor),
            _ => None,
        });
        named
            .and_then(|sym| {
                self.symbols
                    .local_name(sym)
                    .rsplit('.')
                    .find(|segment| !segment.is_empty())
                    .map(str::to_owned)
            })
            .unwrap_or_else(|| kind.to_owned())
    }

    /// The canonical form of the clause made of `parts`, in order: every token one space
    /// apart — comments and description blocks left out, a described variable read as
    /// its variable — and each named variable renamed by its first occurrence across all
    /// of them (`?1`, `?2`, …). An anonymous `?` stays `?`, each one distinct already.
    fn clause_canonical(&self, parts: &[ClausePart]) -> String {
        let mut tokens: Vec<(&str, bool)> = Vec::new();
        for part in parts {
            match part {
                ClausePart::Node(n) => self.clause_tokens(*n, &mut tokens),
                ClausePart::Token(t) => tokens.push((t, false)),
            }
        }
        let mut renamed: HashMap<&str, usize> = HashMap::new();
        let mut out = String::new();
        for (i, &(text, var)) in tokens.iter().enumerate() {
            if i > 0 {
                out.push(' ');
            }
            if var && text != "?" {
                let next = renamed.len() + 1;
                let n = *renamed.entry(text).or_insert(next);
                out.push('?');
                out.push_str(&n.to_string());
            } else {
                out.push_str(text);
            }
        }
        out
    }

    /// The tokens `node` is written with, each with whether it is a variable.
    fn clause_tokens(&self, node: Node, out: &mut Vec<(&'a str, bool)>) {
        match node.kind() {
            "line_comment" | "block_comment" | "description_block" => return,
            "variable_term" => {
                if let Some(var) = self.child_by_kind(node, "variable") {
                    out.push((self.text(var), true));
                }
                return;
            }
            _ => {}
        }
        if node.child_count() == 0 {
            // Zero-width: a token tree-sitter's recovery inserted (`MISSING`).
            if node.start_byte() < node.end_byte() {
                out.push((self.text(node), node.kind() == "variable"));
            }
            return;
        }
        let mut cursor = node.walk();
        for child in node.children(&mut cursor) {
            self.clause_tokens(child, out);
        }
    }

    /// A rule's label when it is written with none and stores a clause — a 061
    /// declaration stores none, and a label is refused on one (`kb::load::rule_reading`,
    /// the one decider). `node` is the rule's own node, whose `heads` and `body` it reads
    /// whichever way round they are written.
    fn label_of_rule(&mut self, rule: &Rule, node: Node) -> Option<Name> {
        if rule.label.is_some()
            || crate::kb::load::rule_reading(rule, &self.symbols, &self.terms)
                != crate::kb::load::RuleReading::Clause
        {
            return rule.label.clone();
        }
        let head = rule.heads.iter().find_map(|h| match h {
            RuleHead::Term(t) => Some(*t),
            RuleHead::Bottom => None,
        });
        let name = self.head_label_name(head, "rule");
        let mut parts = vec![ClausePart::Token("rule")];
        parts.extend(self.field(node, "heads").map(ClausePart::Node));
        if let Some(b) = self.field(node, "body") {
            parts.push(ClausePart::Token(":-"));
            parts.push(ClausePart::Node(b));
        }
        Some(self.generated_label(name, &parts, rule.span))
    }

    // ── Root ────────────────────────────────────────────────────

    pub fn convert_file(&mut self, root: Node) {
        // WI-1075: when recovery cannot even build a `source_file`, the ROOT ITSELF is
        // an `ERROR` and its children are the fragments the parser could not place — a
        // stray `name`, a stray `identifier`. Walking them reports each as an
        // "unexpected top-level node", which is not a second finding but the SAME
        // syntax error told again in a vocabulary the author cannot act on. The syntax
        // error is already reported, located, by `parse::parse`'s ERROR walk; this
        // returns rather than inventing derived ones.
        //
        // MEASURED on `fact mk(x:` (wi852's fixture, `--pattern` form): three stderr
        // lines, of which two were `unexpected top-level node: name` / `: identifier`.
        if root.is_error() {
            return;
        }
        // WI-853: a top-level `import` is collected the way a namespace / sort
        // body's is — into the imports of the thing that OWNS the scope it
        // enters, here the file, whose scope is `<global>`. It is NOT an `Item`:
        // `convert_item` would have to invent a variant no loader pass reads,
        // and pass 2 already takes a scope's imports as a separate list.
        self.imports = self.collect_imports(root);

        let mut cursor = root.walk();
        for child in root.named_children(&mut cursor) {
            if child.kind() == "import_clause" {
                continue;
            }
            let items = self.convert_items_at(child, ItemOwner::NotASort);
            self.items.extend(items);
        }
        // WI-1129: after every rule has had its chance to claim one.
        self.refuse_stray_rest_args();
    }

    /// The `import` clauses written directly in `node`'s body — the imports of
    /// the scope `node` owns. Shared by the three things that own one: the file
    /// (`<global>`), a namespace, a sort. Each then walks its body separately,
    /// skipping `import_clause`, because what else it must skip differs.
    fn collect_imports(&mut self, node: Node) -> Vec<Import> {
        self.children_by_kind(node, "import_clause")
            .into_iter()
            .map(|ic| self.convert_import(ic))
            .collect()
    }

    /// One CST node → its IR item(s).
    ///
    /// Most CST nodes map 1:1 onto an `Item` (handled in `convert_item`). Two are
    /// exceptions, and both fan out to the same pair: the `effects_sort_item` sugar
    /// (WI-320 / proposal 045) turns `effects E [= T]` into `AbstractSort(E [= T])` +
    /// `RequiresDecl(EffectsRuntime[Effects = E])`, and a NAMED requirement slot
    /// (WI-840 / proposal 058 §4.7) turns `requires O: Ord[T]` into
    /// `AbstractSort(O = ?)` + `RequiresDecl(Ord[T])`. Returning `Vec<Item>` keeps the
    /// three sort/namespace/root walks uniform.
    fn convert_items_at(&mut self, node: Node, owner: ItemOwner) -> Vec<Item> {
        self.reset_quantifier_scopes();
        match node.kind() {
            "effects_sort_item" => self.convert_effects_sort_item(node),
            "requires_declaration" => self.convert_requires_items(node, owner),
            "provides_clause" => self.convert_provides_clause_items(node, owner),
            _ => self.convert_item(node).into_iter().collect(),
        }
    }

    fn convert_item(&mut self, node: Node) -> Option<Item> {
        self.reset_quantifier_scopes();
        match node.kind() {
            "namespace_declaration" => self.convert_namespace(node).map(Item::Namespace),
            "abstract_sort" => self.convert_abstract_sort(node).map(Item::AbstractSort),
            "sort_with_body" => self
                .convert_sort_like(node, SortDeclKind::Sort)
                .map(Item::SortWithBody),
            "sort_var_binder" | "sort_bracket_binder" => self.convert_sort_binder(node),
            "enum_declaration" => self
                .convert_sort_like(node, SortDeclKind::Enum)
                .map(Item::SortWithBody),
            "rule_declaration" => self.convert_rule(node).map(Item::Rule),
            "operation_declaration" => self.convert_operation(node).map(Item::Operation),
            "const_declaration" => self.convert_const(node).map(Item::Const),
            "entity_declaration" => self.convert_entity(node).map(Item::Entity),
            "fact_declaration" => self.convert_fact(node).map(Item::Fact),
            "constraint_declaration" => self.convert_constraint(node).map(Item::Constraint),
            "operation_block" => self.convert_operation_block(node).map(Item::OperationBlock),
            "rule_block" => self.convert_rule_block(node).map(Item::RuleBlock),
            "describe_declaration" => self.convert_describe(node).map(Item::Describe),
            "proof_declaration" => self.convert_proof(node).map(Item::Proof),
            "provides_clause" => self.convert_provides_clause(node).map(Item::ProvidesClause),
            "provides_block" => self.convert_provides_block(node).map(Item::ProvidesBlock),
            "line_comment" | "block_comment" => None,
            other => {
                self.err(format!("unexpected top-level node: {other}"), node);
                None
            }
        }
    }

    // ── Name ────────────────────────────────────────────────────

    fn convert_name(&mut self, node: Node) -> Name {
        let span = self.span(node);
        let mut segments = SmallVec::new();
        // WI-1075: an `absolute_name` (`..a.b.c`) needs NO arm of its own. Its head
        // segment is a single token that INCLUDES the marker, aliased to `identifier`,
        // so the generic scan below reads it as the segments `["..a", "b", "c"]` — the
        // marker riding on the head's text is exactly the representation every
        // consumer downstream wants (`join_name_segments` for a call functor, the
        // `Ident`-rooted `field_access` chain for a bare reference), and the segment
        // COUNT stays the path's, so callers that read `segments.len()` (namespace
        // nesting, rule-prefix splitting) see the shape a relative path has.
        //
        // `..` cannot occur in an identifier ([`ABSOLUTE_PATH_MARKER`]), so a marked
        // head collides with no user symbol, and a path that fails to resolve is
        // interned under the text the AUTHOR WROTE — which is what the `unknown
        // functor` diagnostic then names.
        debug_assert!(
            node.kind() != "absolute_name" || self.text(node).starts_with(ABSOLUTE_PATH_MARKER),
            "an `absolute_name`'s head token must carry the marker into its text"
        );
        if node.kind() == "field_access" {
            self.collect_field_access_segments(node, &mut segments);
            return Name { segments, span };
        }
        // WI-20260829-BAD3V: `dot_application` (`recv.m[T = X](…)`) is the SAME
        // unwrap as `application` — the name is the `name` field (a `field_access`
        // there, a `name` here) and the bindings are the caller's to read. ONE arm
        // with `application` because the alternative is exactly the bug that arm's
        // comment describes: the identifier-child scan below would walk into the
        // BRACKET and mint segments from the bindings' own identifiers, so
        // `?x.m[Dst = Int64]` would name the functor `x.m.Dst.Int64`.
        if node.kind() == "application" || node.kind() == "dot_application" {
            // WI-311: `Name[bindings]` — the functor/name is the `name` field (a
            // `name` node now, not a bare identifier), read it directly. The
            // bindings are consumed separately by callers (e.g. push_fn_term's
            // type_args). Without this, the identifier-child scan below misses
            // the nested `name` node and falls back to interning the whole
            // `Name[binding…]` text as one bogus segment.
            if let Some(name_node) = self.field(node, "name") {
                return self.convert_name(name_node);
            }
            // A malformed application without a `name` field falls through to
            // the generic scan / text fallback — never recurse on `node`.
        }
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            if child.kind() == "identifier" {
                let sym = self.intern(self.text(child));
                segments.push(sym);
            }
        }
        if segments.is_empty() {
            // fallback: treat entire node text as one segment
            let sym = self.intern(self.text(node));
            segments.push(sym);
        }
        Name { segments, span }
    }

    fn collect_field_access_segments(&mut self, node: Node, segments: &mut SmallVec<[Symbol; 2]>) {
        let object = self.field(node, "object");
        let field = self.field(node, "field");
        if let Some(o) = object {
            if o.kind() == "field_access" {
                self.collect_field_access_segments(o, segments);
            } else if o.kind() == "application" {
                // Form (3) of proposal 035: `Map[K = String, V = Int].empty()`.
                // The application names a (possibly qualified) sort with type
                // bindings; for the runtime call path we need the sort's name
                // segments (bindings erased). The base is a `name` node and may
                // be dotted (`a.b.Map[…].empty()`), so push all its segments
                // rather than interning the joined text as one symbol.
                let inst_name = self.field(o, "name").unwrap_or(o);
                let nm = self.convert_name(inst_name);
                for seg in nm.segments.iter() {
                    segments.push(*seg);
                }
            }
            // WI-312: a bare `name` object is no longer possible — a bare/dotted
            // identifier path is a `name` node (not a `field_access`), so a
            // qualified-companion `field_access` only ever has an `application`
            // receiver or a nested `field_access`. (A paren-wrapped receiver,
            // `(p).y`, is a value and never reaches here — `is_value_receiver`.)
        }
        if let Some(f) = field {
            let sym = self.intern(self.text(f));
            segments.push(sym);
        }
    }

    // ── Type expressions ────────────────────────────────────────

    fn convert_type(&mut self, node: Node) -> TypeExpr {
        match node.kind() {
            "simple_type" => {
                let name_node = self.ref_name_child(node).unwrap_or(node);
                TypeExpr::Simple(self.convert_name(name_node))
            }
            "application" => {
                // WI-311: was `parameterized_type`; the base is now an
                // `identifier` field, not a `name` child node.
                let name_node = self.field(node, "name").unwrap_or(node);
                let name = self.convert_name(name_node);
                let bindings = self
                    .children_by_kind(node, "sort_binding")
                    .into_iter()
                    .map(|b| self.convert_sort_binding(b))
                    .collect();
                TypeExpr::Parameterized { name, bindings }
            }
            "type_member" => {
                let Some(TypeExpr::Parameterized { name, bindings }) =
                    self.field(node, "object").map(|o| self.convert_type(o))
                else {
                    self.err("type_member: its object is not an application", node);
                    let sym = self.intern("?");
                    return TypeExpr::Simple(Name::simple(sym, self.span(node)));
                };
                let member_node = self.field(node, "member").unwrap_or(node);
                let member = Name::simple(self.intern(self.text(member_node)), self.span(member_node));
                TypeExpr::Member {
                    name,
                    bindings,
                    member,
                }
            }
            "variable_term" => {
                let var_node = self.child_by_kind(node, "variable").unwrap_or(node);
                let term_id = self.convert_variable_node(var_node);
                let descriptions = self
                    .fields_by_name(node, "description")
                    .into_iter()
                    .map(|d| strip_description_delimiters(self.text(d)))
                    .collect();
                TypeExpr::Variable {
                    term_id,
                    descriptions,
                    fresh: self.text(var_node) == "?",
                }
            }
            "variable" => {
                let term_id = self.convert_variable_node(node);
                TypeExpr::Variable {
                    term_id,
                    descriptions: Vec::new(),
                    fresh: self.text(node) == "?",
                }
            }
            "tuple_type" => self.convert_tuple_type(node),
            "arrow_type" => self.convert_arrow_type(node),
            // WI-375 (proposal 045 §2): a WRITTEN effect-row in a type-argument
            // value slot (`Stream[E = {}]` / `Stream[E = {Modify[c]}]`). Lower
            // each listed effect through `convert_effect_into` — identical to
            // the arrow-effects walker — so `merge(…)` flattens and `-E` lowers
            // to `EffectAbsent`. The empty `{}` row yields `EffectRow(vec![])`.
            "effect_row" => {
                let mut effect_items: Vec<Effect> = Vec::new();
                let mut cursor = node.walk();
                for child in node.named_children(&mut cursor) {
                    self.convert_effect_into(child, &mut effect_items);
                }
                let effects: Vec<TypeExpr> =
                    effect_items.into_iter().map(|e| e.type_expr).collect();
                TypeExpr::EffectRow(effects)
            }
            "integer_literal" | "bigint_literal" | "float_literal" | "string_literal"
            | "boolean_literal" => {
                // WI-302: a literal standing in a type-argument position
                // (`Vector[Int, 3]`) is value-in-type → denoted(value).
                TypeExpr::Denoted(self.convert_term(node))
            }
            // WI-327: `+E` — explicit presence sugar. Presence is the
            // default for bare labels, so unwrap to the inner.
            "effect_presence" => {
                let inner = self
                    .field(node, "effect")
                    .map(|n| self.convert_type(n))
                    .unwrap_or_else(|| {
                        self.err("effect_presence missing inner effect", node);
                        let sym = self.intern("?");
                        TypeExpr::Simple(Name::simple(sym, self.span(node)))
                    });
                inner
            }
            // WI-327: `-E` — absence / lacks-constraint. Wrap inner in
            // EffectAbsent; the loader lowers to make_effect_expression_
            // absent(...).
            "effect_absence" => {
                let inner = self
                    .field(node, "effect")
                    .map(|n| self.convert_type(n))
                    .unwrap_or_else(|| {
                        self.err("effect_absence missing inner effect", node);
                        let sym = self.intern("?");
                        TypeExpr::Simple(Name::simple(sym, self.span(node)))
                    });
                TypeExpr::EffectAbsent(Box::new(inner))
            }
            // WI-327: `merge(E1, …, En)` should not reach this single-
            // TypeExpr return path — merge flattens into the parent
            // effects vec at the effects_clause / arrow-effects walker.
            // If it does reach here, the caller used merge in a single-
            // type context (not inside an effects collection); fall
            // through to the error arm rather than silently lose the
            // children.
            _ => {
                self.err(format!("unexpected type node: {}", node.kind()), node);
                let sym = self.intern("?");
                TypeExpr::Simple(Name::simple(sym, self.span(node)))
            }
        }
    }

    fn convert_sort_binding(&mut self, node: Node) -> SortBinding {
        let param = self.field(node, "param").map(|n| self.convert_name(n));
        let type_field = self.field(node, "type");

        match (param, type_field) {
            // Named: Eq[T = Int] — param and type both present
            (Some(p), Some(t)) => SortBinding {
                param: Some(p),
                bound: self.convert_type(t),
            },
            // Positional: List[Int] or List[T] — no `=`, value binds to next param
            (Some(p), None) => {
                let bound = TypeExpr::Simple(p);
                SortBinding { param: None, bound }
            }
            // Variable: Modify[?] or Modify[?r] — positional with variable type
            (None, Some(t)) => {
                let bound = self.convert_type(t);
                SortBinding { param: None, bound }
            }
            // Fallback (shouldn't happen)
            (None, None) => {
                let sym = self.intern("?");
                let name = Name::simple(sym, self.span(node));
                SortBinding {
                    param: None,
                    bound: TypeExpr::Simple(name),
                }
            }
        }
    }

    // ── Terms ───────────────────────────────────────────────────

    fn convert_term(&mut self, node: Node) -> ParseTermId {
        self.convert_expr_iter(node, WorkKind::Term)
    }

    /// Iterative CST→IR walker. Single entry point for the recursive
    /// term / expression-body / pattern subtree converters; runs a
    /// work-stack loop so host stack usage stays O(1) regardless of
    /// source nesting depth. Each `Visit(kind, node)` dispatches by
    /// kind+`node.kind()` to either emit a leaf ParseTermId or push a
    /// `Build` frame + child `Visit`s; `Build` frames consume
    /// already-converted children from the result stack and assemble
    /// the parent.
    fn convert_expr_iter<'t>(&mut self, root: Node<'t>, init_kind: WorkKind) -> ParseTermId {
        let mut work: Vec<WorkOp<'t>> = Vec::with_capacity(64);
        let mut results: Vec<ParseTermId> = Vec::with_capacity(64);
        work.push(WorkOp::Visit(init_kind, root));
        while let Some(op) = work.pop() {
            match op {
                WorkOp::Visit(kind, node) => match kind {
                    WorkKind::Term => self.visit_term(node, &mut work, &mut results),
                    WorkKind::ExprBody => self.visit_expr_body(node, &mut work, &mut results),
                    WorkKind::Pattern => self.visit_pattern(node, &mut work, &mut results),
                },
                WorkOp::Build(frame) => self.build_parse(frame, &mut results),
                WorkOp::Yield(tid) => results.push(tid),
            }
        }
        debug_assert_eq!(
            results.len(),
            1,
            "iterative parse: expected exactly one result"
        );
        results.pop().expect("iterative parse: empty result stack")
    }

    /// Dispatch a single parse-time term node: produce a leaf ParseTermId
    /// directly or push a `Build` frame + child `Visit`s.
    fn visit_term<'t>(
        &mut self,
        node: Node<'t>,
        work: &mut Vec<WorkOp<'t>>,
        results: &mut Vec<ParseTermId>,
    ) {
        let span = self.span(node);
        match node.kind() {
            "string_literal" => {
                let term = Term::Const(Literal::String(self.string_lit(node)));
                results.push(self.terms.alloc(term, span));
            }
            // WI-20261109-5VM2G: a literal's type is its spelling. An unsuffixed integer is
            // an `Int64`, and one too large for it is refused: it was read as a `BigInt`,
            // so `0` and `99999999999999999999` were literals of two types and a small
            // `BigInt` had no literal at all. A `BigInt` is written with the suffix `n`.
            "integer_literal" => {
                let text = self.text(node);
                let tid = if let Ok(n) = text.parse::<i64>() {
                    self.terms.alloc(Term::Const(Literal::Int(n)), span)
                } else {
                    self.err(
                        format!("integer literal {text} overflows Int64; write {text}n for a BigInt"),
                        node,
                    );
                    self.terms.alloc(Term::Const(Literal::Int(0)), span)
                };
                results.push(tid);
            }
            "bigint_literal" => {
                let text = self.text(node);
                let digits = text.strip_suffix('n').unwrap_or(text);
                let tid = match digits.parse::<num_bigint::BigInt>() {
                    Ok(big) => self.terms.alloc(Term::Const(Literal::BigInt(big)), span),
                    Err(_) => {
                        self.err(format!("invalid BigInt literal: {text}"), node);
                        self.terms.alloc(Term::Const(Literal::Int(0)), span)
                    }
                };
                results.push(tid);
            }
            "float_literal" => {
                let text = self.text(node);
                let tid = match text.parse::<f64>() {
                    Ok(f) => self
                        .terms
                        .alloc(Term::Const(Literal::Float(OrderedFloat(f))), span),
                    Err(_) => {
                        self.err(format!("invalid float: {text}"), node);
                        self.terms
                            .alloc(Term::Const(Literal::Float(OrderedFloat(0.0))), span)
                    }
                };
                results.push(tid);
            }
            "boolean_literal" => {
                let b = self.text(node) == "true";
                results.push(self.terms.alloc(Term::Const(Literal::Bool(b)), span));
            }
            "variable" => {
                let tid = self.convert_variable_node(node);
                results.push(tid);
            }
            "variable_term" => {
                let var_node = self.child_by_kind(node, "variable").unwrap_or(node);
                let tid = self.convert_variable_node(var_node);
                let descs: Vec<String> = self
                    .fields_by_name(node, "description")
                    .into_iter()
                    .map(|d| strip_description_delimiters(self.text(d)))
                    .collect();
                if !descs.is_empty() {
                    self.terms.descriptions.insert(tid, descs);
                }
                results.push(tid);
            }
            "typed_var_arg" => {
                // WI-582: `?x: T` in a rule LHS. Lower to a `typed_var` marker
                // carrying the variable plus its declared type. The loader
                // (`convert_term` in load.rs) STRIPS the marker, installs the
                // type as a `Type` constraint on the variable, and keeps the
                // head structurally the bare `?x` — so the discrimination tree
                // indexes a typed head identically to the untyped one
                // (carrier-neutral; the bound rides off the structural key).
                // Mirrors the `typed_binder` (`pattern_var`) lowering, but the
                // binder is a `?var`, not a plain identifier.
                let var_node = self.field(node, "var").unwrap_or(node);
                let inner = self.child_by_kind(var_node, "variable").unwrap_or(var_node);
                let var_tid = self.convert_variable_node(inner);
                let type_tid = match self.field(node, "type") {
                    Some(t) => {
                        let te = self.convert_type(t);
                        self.terms.alloc(
                            Term::ParseAux(Box::new(ParseAux::TypeExpr(te))),
                            self.span(t),
                        )
                    }
                    None => {
                        self.err("typed_var_arg: missing type annotation".to_string(), node);
                        self.alloc_bottom(span)
                    }
                };
                let type_key = self.intern("type");
                // WI-AK2AJ: `typed_var` is ALSO an ordinary identifier a user may write,
                // so the marker's two readers in `kb/load.rs` cannot recognise it by
                // NAME alone -- WI-948's "a name, not a verdict" trap. MEASURED before
                // this mint: `rule pa(typed_var(1))` was refused citing a typed column
                // `?x: T` the source does not contain (a FALSE refusal -- under 061 that
                // head declares `pa`), and `rule pc(typed_var(?x, type: Int64)) :- qc(?x)`
                // was hijacked by `convert_term`'s strip into "WI-582: typed rule pattern
                // `?x: T` is missing its type" plus the rewrite-shape refusal. Marking it
                // is what lets both pair the name with `is_minted` (WI-618).
                //
                // ADDING A PRODUCER IS A CENSUSED CHANGE, and the census is per READER --
                // "was this written as a call" is not the same question each `is_minted`
                // site asks. NO EXISTING READER'S VERDICT MOVES, because every one of the
                // eight pairs the mint with a NAME or a POSITION this node fails:
                //  * `parse_connective_head`, `bodyless_declares_nothing_detail`,
                //    `rule_introduced_functor_name` ask it of a rule HEAD (or an
                //    equation's LHS operand). `rule_heads` is `commaSep1($._goal)` and
                //    `typed_var_arg` sits only in `_positional_fn_arg`, so this node is
                //    an ARGUMENT and can never occupy either position.
                //  * `parse_connective_head` additionally requires
                //    `is_equality_family_functor` AND 2 positional args (this marker has
                //    one). `minted_connective_symbol` used to stand beside it with the
                //    same first requirement; WI-909 deleted it. The reader population is
                //    counted at the method doc above — NINE readers over TWELVE sites —
                //    and `rule_introduced_functor_name`, named in the line above, is one
                //    of the two entries that census found are not callers at all.
                //  * `check_bare_arrow_typo` / `first_unresolvable_arrow_leaf` /
                //    `convert_expr`'s arrow arm additionally require
                //    `is_arrow_functor`, `binder_form_layout` (`lambda_expr` /
                //    `match_branch` / `let_expr`), or `field_access` | `dot_apply`.
                // `typed_var` is none of those names, so the mint is inert at all nine.
                //
                // WI-AKKWF re-ran that census for the nine SIBLING markers it minted and
                // reached the same answer by measurement; the mint itself now rides on
                // the shared factory rather than a line of its own.
                let tid = self.alloc_marker_term_with_named(
                    "typed_var",
                    SmallVec::from_elem(var_tid, 1),
                    SmallVec::from_slice(&[(type_key, type_tid)]),
                    span,
                );
                results.push(tid);
            }
            "fn_term" => self.push_fn_term(node, work),
            "require_goal" => {
                let tid = self.convert_require_goal(node);
                results.push(tid);
            }
            "let_binding" => {
                // proposal 049: `let ?v = e` is sugar for `?v <=> e`; lower to the same
                // `unify(?v, e)` IR pratt builds for `<=>` (WI-522). Per-goal depth is
                // bounded, so the recursive `convert_term` on the children is fine.
                let tid = self.convert_let_binding(node);
                results.push(tid);
            }
            "cut" => {
                // proposal 033.1 / WI-568: `!` is the cut control primitive — a
                // nullary `cut` goal. The resolver bakes the enclosing rule's
                // barrier into it (as an arg) when the rule body is opened, keying
                // on `BuiltinTag::Cut` and never on the spelling. Rejected in head
                // position at PARSE time by `convert_rule_heads`, on the node kind —
                // not by the loader, as this comment used to say.
                //
                // The mint names its target outright; why, and what the short spelling
                // cost, is in `desugar_target`.
                results.push(self.alloc_fn_term(dt::CUT, SmallVec::new(), span));
            }
            "nested_implication" => {
                // Rare in expression contexts (rule bodies only) — stays
                // recursive since `convert_rule_body` re-enters
                // `convert_term` per goal and per-goal depth is bounded
                // by rule structure rather than nested expressions.
                let tid = self.convert_nested_implication(node);
                results.push(tid);
            }
            "bounded_quantification" => {
                // WI-027: `(forall ?x in xs: P(?x))` / `(some ?x in xs: P(?x))`.
                // Rule bodies only; recursive like `nested_implication` (per-goal
                // depth bounded by rule structure).
                let tid = self.convert_bounded_quantification(node);
                results.push(tid);
            }
            "application" => {
                // Type values are shallow in practice (`Function[A=T, B=U,
                // E=Es]`); the recursive `convert_instantiation_term`
                // stays.
                let tid = self.convert_instantiation_term(node);
                results.push(tid);
            }
            "ref_term" => {
                // WI-1075: either spelling — `Ref(a.b)` or `Ref(..a.b)`. A bare
                // `child_by_kind(_, "name")` sees only the first, and the marked form
                // then fell to the `?` placeholder below and loaded as `unresolved name
                // '?'` — a position that admits the marker in the GRAMMAR but drops it
                // in the converter is worse than one that refuses it outright.
                let name_node = self.ref_name_child(node);
                let sym = if let Some(n) = name_node {
                    let name = self.convert_name(n);
                    self.intern_name(&name)
                } else {
                    self.intern("?")
                };
                results.push(self.terms.alloc(Term::Ref(sym), span));
            }
            "infix_term" => self.push_infix(node, work),
            "prefix_term" => self.push_prefix(node, work, results),
            "field_access"
                if self.field(node, "object").is_some_and(|o| o.kind() == "application") =>
            {
                results.push(self.convert_paren_less_citation(node));
            }
            "field_access" => self.push_field_access(node, work),
            "distributive_projection" => self.push_distributive_projection(node, work),
            "set_literal" => self.push_set_literal(node, work),
            "collection_literal" => self.push_collection_literal(node, work),
            "tuple_literal" => self.push_tuple_literal(node, work),
            "paren_expr" => {
                // WI-20260829-YBBC3: the parenthesized form is `('(' _expr_body ')')`,
                // so the inner node may be any compound expression — `(if c then a
                // else b)`, `(match r case … -> …)`. Dispatching it as `ExprBody` is
                // what makes parentheses the universal escape into the compound forms
                // from a position that only takes an atom (an infix operand, a dot
                // receiver, a `match` scrutinee). `visit_expr_body` falls through to
                // `visit_term`, so an ordinary parenthesized term is unaffected.
                let inner = node.named_child(0).unwrap_or(node);
                work.push(WorkOp::Visit(WorkKind::ExprBody, inner));
            }
            "identifier" => {
                let sym = self.intern(self.text(node));
                results.push(self.terms.alloc(Term::Ident(sym), span));
            }
            // WI-1075: `..a.b.c` is the same path with its head segment marked, so it
            // folds through the identical chain — `segs[0]` is `..a`, and the loader's
            // `field_access_dotted_name` reads the marker back off the chain's root.
            "name" | "absolute_name" => {
                // The bare-reference atom is `$.name` (WI-311; was
                // `$.identifier`). A single segment is a plain ref, identical
                // to the former `identifier` atom. WI-312: a dotted term path
                // (`p.x`, `a.b.c`) now parses as a `name` too — `field_access`
                // is reserved for value receivers — so this arm folds a
                // multi-segment name into the same
                // `field_access(object, Ident(field))` builtin an
                // identifier-rooted projection produces. The loader sees a term
                // identical to the former field_access shape and classifies the
                // path (projection vs qualified-ref) via SymbolKind.
                let nm = self.convert_name(node);
                let segs = nm.segments;
                let mut acc = self.terms.alloc(Term::Ident(segs[0]), span);
                if segs.len() > 1 {
                    let field_access_sym = self.intern(dt::FIELD_ACCESS);
                    for seg in &segs[1..] {
                        let field_tid = self.terms.alloc(Term::Ident(*seg), span);
                        acc = self.terms.alloc(
                            Term::Fn {
                                functor: field_access_sym,
                                pos_args: SmallVec::from_slice(&[acc, field_tid]),
                                named_args: SmallVec::new(),
                            },
                            span,
                        );
                        // WI-618: accessor provenance, as for
                        // BuildFrame::FieldAccess — the segments of a dotted
                        // name are not scope-resolvable leaves.
                        self.terms.mark_minted(acc);
                    }
                }
                results.push(acc);
            }
            other => {
                self.err(format!("unexpected term node: {other}"), node);
                results.push(self.alloc_bottom(span));
            }
        }
    }

    /// The call-site bracket a call's callee writes — `[T = X]` of `f[T = X](…)`, of
    /// `recv.m[T = X](…)` — or none.
    fn call_bracket(&mut self, name_node: Node<'_>) -> Vec<SortBinding> {
        if !matches!(name_node.kind(), "application" | "dot_application") {
            return Vec::new();
        }
        self.children_by_kind(name_node, "sort_binding")
            .into_iter()
            .map(|b| self.convert_sort_binding(b))
            .collect()
    }

    fn push_fn_term<'t>(&mut self, node: Node<'t>, work: &mut Vec<WorkOp<'t>>) {
        let name_node = self.field(node, "name").unwrap_or(node);
        // WI-20260829-BAD3V: a `dot_application` callee (`recv.m[T = X](…)`) IS a
        // dot callee wearing a type-arg bracket. Unwrap to the `field_access` it
        // wraps so the receiver test below asks the same question of both
        // spellings — the bracket never decides whether this is a dot call.
        let callee_node = if name_node.kind() == "dot_application" {
            self.field(name_node, "name").unwrap_or(name_node)
        } else {
            name_node
        };
        // WI-278: a method call `?x.method(args)` parses as an fn_term whose
        // callee is a `field_access` over a value receiver. Route it to
        // `dot_apply` (preserving the receiver the old flatten dropped).
        // `Foo.bar(...)` (name receiver) falls through to the normal call.
        if callee_node.kind() == "field_access" {
            if let Some(receiver) = self.field(callee_node, "object") {
                if self.is_value_receiver(receiver) {
                    // A bracket on the member (`?xs.map[Dst = Int64](f)`) rides the dot to
                    // the call the typer replaces it by, which reads it as the applicative
                    // spelling's. Where the dot stands decides whether it is read: the
                    // loader reads it where it reads an application's, and refuses it
                    // elsewhere (`check_unconsumed_call_type_args`).
                    let type_args = self.call_bracket(name_node);
                    self.push_dot_method_call(node, callee_node, receiver, type_args, work);
                    return;
                }
            }
        }
        let is_ho = name_node.kind() == "variable";
        let functor = if is_ho {
            self.intern(dt::HO_APPLY)
        } else {
            let name = self.convert_name(name_node);
            let functor = self.intern_name(&name);
            self.block_rule_name(&name).unwrap_or(functor)
        };

        // Side-channel for the typer at `Name[bindings](args)` callees.
        // WI-20260829-BAD3V: `dot_application` feeds the SAME channel, because the
        // callee it reaches here is by construction NOT a value receiver — the
        // value-receiver arm above returned. What is left is the QUALIFIED companion
        // spelling `Map[K = String].empty[T = Int64]()`, whose functor
        // `convert_name` flattens to `Map.empty` exactly as it does for the
        // bracket-less `Map[K = String].empty()`; the outer bracket is then this
        // call's type arguments, the reading `Map.empty[T = Int64]()` already has.
        let type_args = self.call_bracket(name_node);

        // WI-20260829-W6JH0 — the COMPANION RECEIVER's bracket, form (3). It reaches
        // here having been ERASED from the functor: `collect_field_access_segments`
        // flattens `Map[K = String].empty` to the segments `Map.empty` because the
        // runtime call path wants the sort's NAME, and nothing downstream saw `K`/`V`
        // at all — so the bindings were inert text that did not even reject an
        // undeclared parameter name (`Map[Bogus = Int64].empty()` loaded clean, where
        // both the callee bracket and a `let` annotation refuse it).
        //
        // The callee's `field_access` is reached through `dot_application`'s `name`
        // field when the two-bracket spelling `Map[…].empty[T = X]()` is written
        // (WI-20260829-BAD3V), and is `name_node` itself otherwise. Only an
        // `application` OBJECT carries a bracket; a nested `field_access`
        // (`a.b.Map.empty()`) and a bare `name` carry none, and answer `None` here.
        let recv_type: Option<TypeExpr> = {
            let callee = if name_node.kind() == "dot_application" {
                self.field(name_node, "name").unwrap_or(name_node)
            } else {
                name_node
            };
            (callee.kind() == "field_access")
                .then(|| self.field(callee, "object"))
                .flatten()
                .filter(|o| o.kind() == "application")
                .map(|o| self.convert_type(o))
        };

        // Collect child layout (positional vs named with key) and the
        // ordered list of child nodes whose TermIds the Build phase
        // will consume. For HO predicates the variable head slot is
        // a positional leaf; emit it directly to results in pushed
        // order so it doesn't need a Visit op.
        let mut slots: SmallVec<[ArgSlot; 4]> = SmallVec::new();
        let mut child_nodes: SmallVec<[Node<'t>; 4]> = SmallVec::new();
        // WI-1129: the `...?args` slot indices, filled by the `rest_arg` arm below.
        let mut rest_slots: SmallVec<[usize; 1]> = SmallVec::new();
        if is_ho {
            // The HO head is a `variable` leaf; treat it as a positional
            // child that requires a Visit so we don't have to specialize
            // build assembly. Each operand still produces a single ParseTermId.
            slots.push(ArgSlot::Positional);
            child_nodes.push(name_node);
        }
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            if child == name_node {
                continue;
            }
            match child.kind() {
                "named_arg" => {
                    let key_node = self.field(child, "name");
                    let val_node = self.field(child, "value");
                    if let (Some(k), Some(v)) = (key_node, val_node) {
                        let sym = self.intern(self.text(k));
                        // WI-809: no label twice in one argument list. Checked against
                        // the labels already in `slots`, inside the loop that fills it,
                        // so a component cannot be added without being checked.
                        self.check_label_unique(
                            "named argument",
                            NAMED_ARGS_DISTINCT,
                            slots.iter().filter_map(|s| match s {
                                ArgSlot::Named(prev) => Some(*prev),
                                ArgSlot::Positional => None,
                            }),
                            sym,
                            k,
                        );
                        slots.push(ArgSlot::Named(sym));
                        child_nodes.push(v);
                    }
                }
                // WI-1129 (proposal 056 §2.3): `...?args`. The variable rides
                // `slots` as an ORDINARY positional argument — the term the loader
                // indexes and the resolver matches is `fix(?r, ?args)`, unchanged in
                // shape — and only `rest_slots` remembers which slots were written
                // with the marker. EVERY one is recorded, however malformed the call:
                // "at most one, trailing, on a `@[simp]` head" is
                // `claim_rule_head_captures`' verdict to reach, and it can only reach
                // it over the markers that get this far.
                "rest_arg" => {
                    let Some(var) = self.field(child, "var") else {
                        self.err("malformed rest pattern (expected `...?name`)", child);
                        continue;
                    };
                    rest_slots.push(slots.len());
                    slots.push(ArgSlot::Positional);
                    child_nodes.push(var);
                }
                k if is_term_kind(k) => {
                    slots.push(ArgSlot::Positional);
                    child_nodes.push(child);
                }
                _ => {}
            }
        }

        work.push(WorkOp::Build(BuildFrame::FnTerm {
            node,
            is_ho,
            functor,
            slots,
            type_args,
            recv_type,
            rest_slots,
        }));
        for child in child_nodes.iter().rev() {
            work.push(WorkOp::Visit(fn_arg_work_kind(child.kind()), *child));
        }
    }

    /// WI-278: a value-receiver method call `receiver.name(args)` —
    /// `node` is the fn_term, `name_node` its `field_access` callee,
    /// `receiver` the callee's value object. Collect the call's args
    /// (positional + named, excluding the callee) and emit `dot_apply`.
    fn push_dot_method_call<'t>(
        &mut self,
        node: Node<'t>,
        name_node: Node<'t>,
        receiver: Node<'t>,
        type_args: Vec<SortBinding>,
        work: &mut Vec<WorkOp<'t>>,
    ) {
        let field_node = self.field(name_node, "field").unwrap_or(name_node);
        let name_span = self.span(field_node);
        let name_sym = self.intern(self.text(field_node));
        let mut slots: SmallVec<[ArgSlot; 4]> = SmallVec::new();
        let mut child_nodes: SmallVec<[Node<'t>; 4]> = SmallVec::new();
        // WI-20260829-BAD3V: skip the fn_term's OWN callee slot, read off `node`,
        // not `name_node`. Under the `dot_application` spelling (`?x.m[T = X](y)`)
        // the two differ — `name_node` is the INNER `field_access`, a grandchild —
        // and comparing against it would leave the `dot_application` matching no arm
        // but `_ => {}`, which drops it in silence: the call would load as `?x.m(y)`
        // with its own callee counted as nothing. `node`'s `name` field is the slot
        // by definition, so it cannot drift from whatever `push_fn_term` unwrapped.
        let callee_slot = self.field(node, "name");
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            if Some(child) == callee_slot || child == name_node {
                continue;
            }
            match child.kind() {
                "named_arg" => {
                    let key_node = self.field(child, "name");
                    let val_node = self.field(child, "value");
                    if let (Some(k), Some(v)) = (key_node, val_node) {
                        let sym = self.intern(self.text(k));
                        // WI-809: no label twice in one argument list. Checked against
                        // the labels already in `slots`, inside the loop that fills it,
                        // so a component cannot be added without being checked.
                        self.check_label_unique(
                            "named argument",
                            NAMED_ARGS_DISTINCT,
                            slots.iter().filter_map(|s| match s {
                                ArgSlot::Named(prev) => Some(*prev),
                                ArgSlot::Positional => None,
                            }),
                            sym,
                            k,
                        );
                        slots.push(ArgSlot::Named(sym));
                        child_nodes.push(v);
                    }
                }
                // WI-1129 (proposal 056 §2.3): the DOT form is not a capture position.
                // The engine that reads a rule-head capture is
                // `simp_rewrite::try_fire`, which fires on an `Apply` / `Constructor`
                // redex; a `dot_apply`-headed `@[simp]` rule is fired by the SEPARATE
                // `typing::try_fire_dot_rule`, whose `match_dot_rule_lhs` has no fold
                // step — so a `...` here would bind nothing. Refused at the marker
                // rather than dropped: this arm's `_ => {}` neighbour would swallow
                // the whole `rest_arg` node, taking the capture variable out of the
                // head in silence (MEASURED, before this arm existed).
                "rest_arg" => {
                    self.err(
                        "a `...` variadic capture is not supported on a dot-form call \
                         — write the `@[simp]` rule head in applicative form (`rule \
                         rename(?r, ...?cols) <=> …`), the form proposal 056 §2.3 defines",
                        child,
                    );
                }
                k if is_term_kind(k) => {
                    slots.push(ArgSlot::Positional);
                    child_nodes.push(child);
                }
                _ => {}
            }
        }
        work.push(WorkOp::Build(BuildFrame::DotApply {
            node,
            name_sym,
            name_span,
            slots,
            paren_less: false,
            type_args,
        }));
        // Args pushed reversed, then the receiver last so it pops (and lands
        // on the result stack) first — matching the DotApply build's drain.
        // A lambda arg (`xs.fold(0, lambda (a, x) -> a + x)`) visits as an
        // `ExprBody`; see `fn_arg_work_kind`.
        for child in child_nodes.iter().rev() {
            work.push(WorkOp::Visit(fn_arg_work_kind(child.kind()), *child));
        }
        work.push(WorkOp::Visit(WorkKind::Term, receiver));
    }

    fn push_infix<'t>(&mut self, node: Node<'t>, work: &mut Vec<WorkOp<'t>>) {
        let mut slots: SmallVec<[InfixSlot; 8]> = SmallVec::new();
        let mut operand_nodes: SmallVec<[Node<'t>; 4]> = SmallVec::new();
        for i in 0..node.child_count() {
            let Some(child) = node.child(i) else { continue };
            let kind = child.kind();
            if kind == "operator_symbol" {
                slots.push(InfixSlot::Operator(self.text(child).to_string()));
            } else if is_term_kind(kind) || kind == "prefix_term" {
                slots.push(InfixSlot::Operand);
                operand_nodes.push(child);
            } else if !child.is_named() {
                let text = self.text(child);
                if text != "," {
                    slots.push(InfixSlot::Operator(text.to_string()));
                }
            }
        }
        work.push(WorkOp::Build(BuildFrame::Infix { node, slots }));
        // An operand after an operator may be a `lambda_expr` (kernel-language §4.8),
        // which is an expression body.
        for child in operand_nodes.iter().rev() {
            work.push(WorkOp::Visit(fn_arg_work_kind(child.kind()), *child));
        }
    }

    fn push_prefix<'t>(
        &mut self,
        node: Node<'t>,
        work: &mut Vec<WorkOp<'t>>,
        results: &mut Vec<ParseTermId>,
    ) {
        let mut op_text: Option<String> = None;
        let mut operand_node: Option<Node<'t>> = None;
        for i in 0..node.child_count() {
            let Some(child) = node.child(i) else { continue };
            let kind = child.kind();
            if is_term_kind(kind) || kind == "prefix_term" {
                operand_node = Some(child);
            } else if op_text.is_none() {
                op_text = Some(self.text(child).to_string());
            }
        }
        let op_text = op_text.unwrap_or_else(|| "!".to_string());
        work.push(WorkOp::Build(BuildFrame::Prefix { node, op_text }));
        match operand_node {
            Some(operand) => work.push(WorkOp::Visit(WorkKind::Term, operand)),
            None => {
                // Unreachable from valid grammar; emit a Bottom directly
                // so the Prefix Build drains a slot rather than panicking.
                let span = self.span(node);
                results.push(self.terms.alloc(Term::Bottom, span));
            }
        }
    }

    /// Whether a dot receiver denotes a runtime *value* (→ `dot_apply`) vs a
    /// sort/namespace *name* (→ qualified-name flattening / field_access).
    /// Walks the receiver down its `field_access` chain to the root atom: a name
    /// iff that root is an `identifier` or `instantiation_term` (`Foo.bar`,
    /// `Map[K=…].empty`, the deferred `p.x` identifier case); a value otherwise
    /// (`?x`, a call result like `xs.map(f)`, a literal, …).
    ///
    /// A parenthesized receiver is an expression, and so a value: `(Box[V =
    /// Int64]).tag()` is a dot on the type value `Box[V = Int64]`, and `(p).x` a dot
    /// on `p`. The name path has no place for one — its segments are read off a
    /// `name` or an `application` — so walking through the parentheses to a name
    /// root dropped the receiver and left the member standing alone.
    /// WI-278; the chain walk is what lets `?x.y.z` and `?xs.map(?f).filter(?p)`
    /// route every level to `dot_apply` rather than dropping the receiver.
    ///
    /// One shape stops the walk before the root: a `field_access` directly over an
    /// `application` — `Sort[…].m`, the receiver of `Sort[…].m.takeN(5)` — is a
    /// paren-less rule CITATION, and so a value (WI-20260911-5G28A). The application
    /// alone as the receiver (`Map[K=…]` in `Map[K=…].empty()`) is still a name.
    fn is_value_receiver(&self, node: Node) -> bool {
        let mut cur = node;
        loop {
            match cur.kind() {
                // WI-20260911-5G28A: `Sort[…].m` is a paren-less CITATION — a value
                // ([`Self::convert_paren_less_citation`]) — so a member read or dot call
                // on it (`Sort[…].m.takeN(5)`, `Sort[…].m.head`) dispatches on that value
                // instead of flattening the chain to the name `Sort.m.…` and erasing the
                // bracket. The application ITSELF as receiver (`Map[…].empty()`, form
                // (3)) stays a name — it answers `false` at the arm below.
                "field_access" => match self.field(cur, "object") {
                    Some(o) if o.kind() == "application" => return true,
                    Some(o) => cur = o,
                    None => return false,
                },
                "paren_expr" => return true,
                "name" | "application" => return false,
                _ => return true,
            }
        }
    }

    /// WI-20260911-5G28A (L3): a paren-less bracketed citation `Sort[…].m` lowers to the
    /// SAME term as the applied `Sort[…].m()` — `Fn{Sort.m}` with no arguments and the
    /// bracket on the `recv_type` channel — so the loader validates the bracket and
    /// builds one citation for both spellings. It used to be a `field_access` over the
    /// instantiation term, which no citation reader recognised (they want a name-rooted
    /// chain), and as a dot-call receiver `collect_field_access_segments` flattened it to
    /// `Sort.m.…` with the bindings ERASED: `Wrap[W = Colour].dom` (no such parameter)
    /// loaded clean where `Wrap[W = Colour].dom()` is refused.
    ///
    /// The node is marked, because in an operation or const body paren-less is a rule
    /// citation or an operation's call and nothing else, and it is the loader, which knows
    /// what `m` resolves to, that reads any other member as the dot `(Sort[…]).m` the same
    /// text makes. The mark carries that dot, built as that spelling builds it
    /// (`Loader::citation_read_as_dot`).
    fn convert_paren_less_citation(&mut self, node: Node) -> ParseTermId {
        let span = self.span(node);
        let object = self
            .field(node, "object")
            .expect("paren-less citation: guarded on an `application` object");
        let field = self
            .field(node, "field")
            .expect("paren-less citation: a `field_access` names its member");
        let recv_type = self.convert_type(object);
        let name = self.convert_name(node);
        let functor = self.intern_name(&name);
        // The type it writes where the member is one of the sort's types (`Buf[T =
        // Int64].T`), as a type position reads the same text (`TypeExpr::Member`).
        let reading = match &recv_type {
            TypeExpr::Parameterized { name, bindings } => Some(TypeExpr::Member {
                name: name.clone(),
                bindings: bindings.clone(),
                member: Name::simple(self.intern(self.text(field)), self.span(field)),
            }),
            _ => None,
        };
        let recv_type_arg = self.recv_type_arg(recv_type, span);
        let tid = self.terms.alloc(
            Term::Fn {
                functor,
                pos_args: SmallVec::new(),
                named_args: SmallVec::from_slice(&[recv_type_arg]),
            },
            span,
        );
        let receiver = self.convert_instantiation_term(object);
        let member = self.intern(self.text(field));
        let member = self.terms.alloc(Term::Ident(member), self.span(field));
        let dot = self.alloc_dot_apply(
            SmallVec::from_slice(&[receiver, member]),
            SmallVec::new(),
            span,
            true,
        );
        self.terms.mark_paren_less_citation(tid, dot);
        if let Some(ty) = reading {
            self.terms.set_type_reading(tid, ty);
        }
        tid
    }

    /// The `dot_apply(receiver, Ident(m), …)` a dot lowers to, `pos_args` starting with
    /// the receiver and the member.
    fn alloc_dot_apply(
        &mut self,
        pos_args: SmallVec<[ParseTermId; 4]>,
        named_args: SmallVec<[(Symbol, ParseTermId); 2]>,
        span: Span,
        paren_less: bool,
    ) -> ParseTermId {
        let functor = self.intern(dt::DOT_APPLY);
        let tid = self.terms.alloc(
            Term::Fn {
                functor,
                pos_args,
                named_args,
            },
            span,
        );
        // WI-618: accessor provenance, as for FieldAccess.
        self.terms.mark_minted(tid);
        if paren_less {
            self.terms.mark_paren_less_dot(tid);
        }
        tid
    }

    /// WI-20260829-W6JH0: a companion receiver's bracket as the `recv_type` named
    /// argument its call carries. ONE builder for the applied `Sort[…].m(…)` and the
    /// paren-less `Sort[…].m` (WI-20260911-5G28A), so the two spellings build one term by
    /// construction rather than by two copies agreeing.
    fn recv_type_arg(&mut self, recv_type: TypeExpr, span: Span) -> (Symbol, ParseTermId) {
        let aux = Term::ParseAux(Box::new(super::ir::ParseAux::TypeExpr(recv_type)));
        let aux_tid = self.terms.alloc(aux, span);
        (self.intern("recv_type"), aux_tid)
    }

    fn push_field_access<'t>(&mut self, node: Node<'t>, work: &mut Vec<WorkOp<'t>>) {
        let object_node = self.field(node, "object").unwrap_or(node);
        let field_node = self.field(node, "field").unwrap_or(node);
        let field_span = self.span(field_node);
        let field_sym = self.intern(self.text(field_node));
        // WI-278: `?x.field` (value receiver) becomes `dot_apply(?x, field)`
        // with no args; non-value receivers keep the field_access builtin.
        if self.is_value_receiver(object_node) {
            work.push(WorkOp::Build(BuildFrame::DotApply {
                node,
                name_sym: field_sym,
                name_span: field_span,
                slots: SmallVec::new(),
                paren_less: true,
                type_args: Vec::new(),
            }));
        } else {
            work.push(WorkOp::Build(BuildFrame::FieldAccess {
                node,
                field_sym,
                field_span,
            }));
        }
        work.push(WorkOp::Visit(WorkKind::Term, object_node));
    }

    /// WI-639: `x.(m1, …, mn)` — collect the projection members, then push a
    /// `DistributiveProjection` build frame and visit the receiver ONCE. Each
    /// member's `label` defaults to its `member` (bare auto-label); a rename
    /// `a: f` gives `label = a`, `member = f`. The build phase distributes the
    /// single converted receiver over the members (see `build_parse`).
    fn push_distributive_projection<'t>(&mut self, node: Node<'t>, work: &mut Vec<WorkOp<'t>>) {
        let object_node = self.field(node, "object").unwrap_or(node);
        let mut entries: SmallVec<[ProjEntry; 4]> = SmallVec::new();
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            if child.kind() != "projection_member" {
                continue;
            }
            // Both bare and rename forms expose a `member` field (the source
            // dot-member); the rename adds a `label` field.
            let member_node = match self.field(child, "member") {
                Some(m) => m,
                None => {
                    self.err("projection member missing `member` field", child);
                    continue;
                }
            };
            let member_span = self.span(member_node);
            let member = self.intern(self.text(member_node));
            let label = match self.field(child, "label") {
                Some(l) => self.intern(self.text(l)),
                None => member,
            };
            entries.push(ProjEntry {
                label,
                member,
                member_span,
            });
        }
        // A projection builds a NAMED tuple keyed by the labels; validate those keys
        // are well-formed BEFORE building. Each check turns an otherwise-SILENT wrong
        // result into a loud load error (WI-639 review).
        //
        // WI-20260818-YQB1Y — RUN AT EVERY ARITY NOW. A single member used to be exempt
        // because it 1-collapsed to the scalar `t._1`, so there was no tuple to key; it
        // now builds `(_1: t._1)`, whose key collides with the positional-tuple
        // convention exactly as `t.(_1, _2)` does. Positional selection stays written
        // out as `(t._1)`, and the rename `t.(a: _1)` still works.
        self.validate_projection_labels(node, &entries);
        let is_value_recv = self.is_value_receiver(object_node);
        work.push(WorkOp::Build(BuildFrame::DistributiveProjection {
            node,
            entries,
            is_value_recv,
        }));
        work.push(WorkOp::Visit(WorkKind::Term, object_node));
    }

    /// Reject the two ill-formed key shapes a multi-member projection could
    /// otherwise emit into its result tuple, each a silent-corruption footgun
    /// (WI-639 review).
    ///
    /// DELIBERATELY SEPARATE from `check_label_unique` below, which enforces the same
    /// distinctness rule where a tuple or an entity is DECLARED rather than projected.
    /// The remaining obstacle is the SPAN: this reports against a `ProjEntry`'s `Span`,
    /// while `self.err` — and so that helper — takes a `Node`, which `ProjEntry` does not
    /// carry. Merging would mean changing that struct to share a three-line loop.
    /// (The message difference is no longer an argument: WI-808 gave the helper a `why`
    /// knob, and this rule's tail — rename the collision — would fit it. Only the span
    /// keeps them apart.) The `_`-prefix half below is a genuinely different and BROADER
    /// rule (see its note) and could not be shared at all.
    ///  - A DUPLICATE label (`x.(a, a)`, or a rename collision
    ///    `x.(k: f1, k: f2)`) would build a duplicate-key named tuple whose
    ///    later columns are silently dropped — both the tuple typer and the
    ///    eval twin resolve the FIRST match for a key.
    ///  - A `_`-prefixed label (`x.(_1, _2)`; bare positional-component
    ///    members) collides with the positional-tuple convention. Projection is
    ///    named-only (proposal 052 OQ3) — positional selection is written out
    ///    explicitly as `(x.f1, x.f2)`; renaming a positional member
    ///    (`x.(a: _1)`) is fine (label `a` is not `_`-prefixed).
    ///
    ///    This guard used to be load-bearing for a second reason —
    ///    `classify_ctor_arg` re-slotted ANY `_`-keyed tuple field positionally,
    ///    discarding the label, so a reordered projection silently returned the
    ///    wrong column. WI-786 narrowed that unwrap to the exact synthetic name
    ///    for a component's own source index, so the corruption is gone at the
    ///    source and only the named-only design rule keeps this check.
    ///
    ///    DELIBERATELY NOT routed through `positional_label_index` (WI-790's owner
    ///    of the `_N` convention): this is a DIFFERENT and BROADER rule. It refuses
    ///    every `_`-prefixed key — `_b` and `_01` as much as `_1` — because
    ///    projection is named-only, not because those keys name slots. Narrowing it
    ///    to the convention would make `x.(_b)` legal and silently reopen 052 OQ3.
    fn validate_projection_labels(&mut self, node: Node, entries: &[ProjEntry]) {
        for (i, e) in entries.iter().enumerate() {
            if self.symbols.local_name(e.label).starts_with('_') {
                let nm = self.symbols.local_name(e.label).to_string();
                self.err(
                    format!(
                        "distributive projection key `{nm}` is `_`-prefixed, colliding with the \
                         positional-tuple convention; projection is named-only — write a positional \
                         tuple `(x.f1, x.f2)` explicitly, or rename (`x.(name: {nm})`)"
                    ),
                    node,
                );
            }
            if entries[..i].iter().any(|p| p.label == e.label) {
                let nm = self.symbols.local_name(e.label).to_string();
                self.err(
                    format!(
                        "duplicate distributive projection key `{nm}`; each projected member must \
                         yield a distinct result key (rename a collision, e.g. `x.(a: {nm}, b: …)`)"
                    ),
                    node,
                );
            }
        }
    }

    /// Spec §4.5 — a named tuple's component names must be DISTINCT. Called once
    /// per written component, from each place a named tuple is MINTED from source:
    /// `push_tuple_literal` and `convert_tuple_type`.
    ///
    /// SAME RULE, SAME RATIONALE as `validate_projection_labels` 50 lines up, which
    /// states it: a duplicate-key tuple silently drops the later column, because
    /// every reader takes a name's FIRST match. The construct that can actually MINT
    /// such a tuple was the one place it was missing (WI-805). Measured before this
    /// guard: `(a: 1, b: 2, a: 3)` conformed to `(b: Int64, a: Int64)` on a clean
    /// load with the `a: 3` column unreadable — reachable by neither its name nor its
    /// position, its declared type never checked — and
    /// `-> (a: Int64, a: Int64) = (a: 1, a: 2)` loaded with zero errors. Making the
    /// readers AGREE (WI-803) was necessary and not sufficient: agreeing which
    /// component to read leaves the unread one unread.
    ///
    /// TAKES `seen` RATHER THAN THE WHOLE LIST so the check sits inside the caller's
    /// own component loop, testing against the collection the caller is already
    /// building. A parallel `written_labels` vector — the first cut — had to be
    /// pushed in lockstep with that collection, so a later branch adding a component
    /// and forgetting the second push would silently skip it: a check that reads as
    /// covering everything while covering less, which is the failure mode this
    /// codebase treats as worse than none. The KEY (`Symbol` identity) stays here,
    /// spelled once, rather than at each call site.
    ///
    /// Only labels WRITTEN IN SOURCE reach here. Synthetic `_N` labels are minted
    /// from the component's own index (`intern_positional_label`), so they cannot
    /// collide with one another; a user `_`-prefixed label (`_b`, `_0`, a `_2` off
    /// its slot) is an ordinary name and compares as one (WI-790).
    ///
    /// THIS IS NOT THE WHOLE RULE. A named tuple can also be built from labels no author
    /// wrote as a tuple, and those are guarded where they are built:
    ///  * a `...rest: R` VARIADIC CAPTURE folds a call's leftover NAMED ARGUMENTS into a
    ///    tuple (`normalize_variadic_capture`, kb/typing.rs) — found by a `/code-review`
    ///    altitude pass that enumerated `named_tuple_value`'s callers rather than
    ///    trusting "literal + type" to be exhaustive. WI-809's named-argument rule below
    ///    now catches every source-written spelling of it first;
    ///  * a DERIVED schema — `Concat` / `Project` — where no author wrote the labels at
    ///    all (`concat_named_tuple_types`, `keep_spec_projections`).
    /// Enforcing centrally in `named_tuple_value` was considered and rejected: it
    /// returns a bare `Value` with no error channel or span, and half its callers pass
    /// synthetic `_N` labels that provably cannot collide.
    ///
    /// NOT applied to an arrow's PARAMETER LIST. It shares this production (WI-766) but
    /// `convert_arrow_type` walks its params itself — the same seam that lets
    /// `(A) -> B` be a parameter list while `(A)` is not a type. A repeated binder name
    /// there DOES shadow: measured, `operation two(a: Int64, a: Int64) -> Int64 = a`
    /// loads and `two(1, 2)` returns `Int(2)`, so the body reads the SECOND parameter
    /// and the first is unreadable — note that is the opposite occurrence from the one
    /// a tuple reader takes. What makes it not this defect is that the unreachable
    /// parameter is still APPLIED POSITIONALLY, so its declared type is checked against
    /// an argument at every call; nothing is silently unchecked, which is what this rule
    /// is for. (The one channel that does resolve those names, a named argument, cannot
    /// repeat a label at all — [`NAMED_ARGS_DISTINCT`].) Rejecting duplicate
    /// binder names is a separate decision about SHADOWING, to be taken on its own
    /// terms.
    ///
    /// ENTITY FIELDS are a different case and ARE covered, via `convert_entity` (WI-808)
    /// — see [`ENTITY_FIELDS_DISTINCT`] for why the harm there is narrower than the
    /// tuple one and still decisive.
    fn check_label_unique(
        &mut self,
        what: &'static str,
        why: &'static str,
        seen: impl Iterator<Item = Symbol>,
        sym: Symbol,
        at: Node,
    ) {
        if !seen.into_iter().any(|prev| prev == sym) {
            return;
        }
        let nm = self.symbols.local_name(sym).to_string();
        self.err(format!("duplicate {what} `{nm}`; {why}"), at);
    }

    fn push_set_literal<'t>(&mut self, node: Node<'t>, work: &mut Vec<WorkOp<'t>>) {
        let mut elements: SmallVec<[Node<'t>; 4]> = SmallVec::new();
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            if is_term_kind(child.kind()) {
                elements.push(child);
            }
        }
        let count = elements.len();
        work.push(WorkOp::Build(BuildFrame::SetLiteral { node, count }));
        for child in elements.iter().rev() {
            work.push(WorkOp::Visit(WorkKind::Term, *child));
        }
    }

    fn push_collection_literal<'t>(&mut self, node: Node<'t>, work: &mut Vec<WorkOp<'t>>) {
        let mut elements: SmallVec<[Node<'t>; 4]> = SmallVec::new();
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            if is_term_kind(child.kind()) {
                elements.push(child);
            }
        }
        let elem_count = elements.len();
        work.push(WorkOp::Build(BuildFrame::CollectionLiteral {
            node,
            elem_count,
        }));
        // WI-20260829-YBBC3: a list element is an `_expr_body`, so an element may be
        // a lambda or any other compound form; route it the way a call argument is.
        for child in elements.iter().rev() {
            work.push(WorkOp::Visit(fn_arg_work_kind(child.kind()), *child));
        }
    }

    fn push_tuple_literal<'t>(&mut self, node: Node<'t>, work: &mut Vec<WorkOp<'t>>) {
        let mut slots: SmallVec<[ArgSlot; 4]> = SmallVec::new();
        let mut child_nodes: SmallVec<[Node<'t>; 4]> = SmallVec::new();
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            match child.kind() {
                "named_arg" => {
                    let key_node = self.field(child, "name");
                    let val_node = self.field(child, "value");
                    if let (Some(k), Some(v)) = (key_node, val_node) {
                        let sym = self.intern(self.text(k));
                        // Spec §4.5 distinctness, against the labels already in
                        // `slots` — reported at the key node `k`, so the error
                        // points at the offending component and not at the `(`.
                        self.check_label_unique(
                            "tuple literal component label",
                            TUPLE_LABELS_DISTINCT,
                            slots.iter().filter_map(|s| match s {
                                ArgSlot::Named(prev) => Some(*prev),
                                ArgSlot::Positional => None,
                            }),
                            sym,
                            k,
                        );
                        slots.push(ArgSlot::Named(sym));
                        child_nodes.push(v);
                    }
                }
                k if is_term_kind(k) => {
                    slots.push(ArgSlot::Positional);
                    child_nodes.push(child);
                }
                _ => {}
            }
        }
        // WI-1131: arity one is NAMED-only. The grammar's `('(', _term, ',', ')')` arm
        // exists to reach this message and nothing else yields a single positional
        // component — the unit `()` has none, and every other arm has two or more.
        if slots.len() == 1 && matches!(slots[0], ArgSlot::Positional) {
            self.err(TUPLE_ARITY_ONE_IS_NAMED_ONLY, node);
        }
        work.push(WorkOp::Build(BuildFrame::TupleLiteral { node, slots }));
        // `tuple_literal` shares the `_fn_arg` rule, which admits a lambda
        // element (`(lambda x -> x, 5)`); dispatch it as `ExprBody` like
        // the other `_fn_arg` sites. See `fn_arg_work_kind`.
        for child in child_nodes.iter().rev() {
            work.push(WorkOp::Visit(fn_arg_work_kind(child.kind()), *child));
        }
    }

    /// Dispatch a single parse-time expression-body node. Falls
    /// through to `visit_term` for anything that isn't one of the
    /// recognized expression-body kinds.
    fn visit_expr_body<'t>(
        &mut self,
        node: Node<'t>,
        work: &mut Vec<WorkOp<'t>>,
        results: &mut Vec<ParseTermId>,
    ) {
        match node.kind() {
            "match_expr" => {
                let scrutinee = self.field(node, "scrutinee");
                let branches: SmallVec<[Node<'t>; 4]> = self
                    .children_by_kind(node, "match_branch")
                    .into_iter()
                    .collect();
                self.check_dangling_case(&branches);
                let branch_count = branches.len();
                work.push(WorkOp::Build(BuildFrame::MatchExpr { node, branch_count }));
                for branch in branches.iter().rev() {
                    let pattern = self.field(*branch, "pattern");
                    let body = self.field(*branch, "body");
                    // WI-537: the optional arm guard `case p | g -> …` is a `_term`.
                    let guard = self.field(*branch, "guard");
                    let branch_span = self.span(*branch);
                    work.push(WorkOp::Build(BuildFrame::MatchBranch {
                        node: *branch,
                        has_guard: guard.is_some(),
                    }));
                    // Push the guard first so it drains AFTER pattern/body
                    // (results order [pattern, body, guard]).
                    if let Some(g) = guard {
                        work.push(WorkOp::Visit(WorkKind::Term, g));
                    }
                    self.push_child_or_yield(work, body, WorkKind::ExprBody, branch_span);
                    self.push_child_or_yield(work, pattern, WorkKind::Pattern, branch_span);
                }
                let node_span = self.span(node);
                self.push_child_or_yield(work, scrutinee, WorkKind::Term, node_span);
            }
            "if_expr" => {
                let cond = self.field(node, "condition");
                let then_b = self.field(node, "then");
                let else_b = self.field(node, "else");
                let span = self.span(node);
                work.push(WorkOp::Build(BuildFrame::IfExpr { node }));
                self.push_child_or_yield(work, else_b, WorkKind::ExprBody, span);
                self.push_child_or_yield(work, then_b, WorkKind::ExprBody, span);
                self.push_child_or_yield(work, cond, WorkKind::Term, span);
            }
            "let_chain" => {
                let pattern = self.field(node, "pattern");
                let value = self.field(node, "value");
                let body = self.field(node, "body");
                let type_anno = self.field(node, "type").map(|t| self.convert_type(t));
                let span = self.span(node);
                work.push(WorkOp::Build(BuildFrame::LetExpr { node, type_anno }));
                self.push_child_or_yield(work, body, WorkKind::ExprBody, span);
                self.push_child_or_yield(work, value, WorkKind::ExprBody, span);
                self.push_child_or_yield(work, pattern, WorkKind::Pattern, span);
            }
            "lambda_expr" => {
                let param = self.field(node, "param");
                let body = self.field(node, "body");
                let span = self.span(node);
                work.push(WorkOp::Build(BuildFrame::LambdaExpr { node }));
                self.push_child_or_yield(work, body, WorkKind::ExprBody, span);
                self.push_child_or_yield(work, param, WorkKind::Pattern, span);
            }
            "proof_statement" => {
                // WI-538: an in-body / control-flow proof.  The `target`
                // name, `by <strategy>` name, and `using` cites are leaf
                // metadata (carried on the build frame → a
                // `ParseAux::ProofStmt`).  The visited children are the
                // continuation `body` (an `_expr_body`) and the optional
                // `conclude <goal>` (`_term`) — lowered as ordinary
                // occurrences so the goal's names (the local `b` in
                // `neq(b, 0)`, the `neq` rule) resolve in scope.
                let target =
                    self.convert_name(self.field(node, "target").expect("proof_statement: target"));
                let strategy_name = self
                    .field(node, "strategy")
                    .map(|s| self.convert_proof_strategy(s).name);
                let using = self
                    .field(node, "using")
                    .map(|u| self.convert_proof_using_list(u))
                    .unwrap_or_default();
                let conclude = self.field(node, "conclude");
                let body = self.field(node, "body");
                let span = self.span(node);
                work.push(WorkOp::Build(BuildFrame::ProofStmt {
                    node,
                    target,
                    strategy_name,
                    using,
                    has_conclude: conclude.is_some(),
                }));
                // Results order [body, conclude?]: push conclude first
                // (drains last), body last (drains first).
                if let Some(c) = conclude {
                    self.push_child_or_yield(work, Some(c), WorkKind::Term, span);
                }
                self.push_child_or_yield(work, body, WorkKind::ExprBody, span);
            }
            _ => self.visit_term(node, work, results),
        }
    }

    /// Dispatch a single parse-time pattern node.
    fn visit_pattern<'t>(
        &mut self,
        node: Node<'t>,
        work: &mut Vec<WorkOp<'t>>,
        results: &mut Vec<ParseTermId>,
    ) {
        let span = self.span(node);
        match node.kind() {
            "pattern_wildcard" => {
                let tid = self.alloc_marker_term("pattern_wildcard", SmallVec::new(), span);
                results.push(tid);
            }
            "pattern_var" | "identifier" => {
                let id_node = self.child_by_kind(node, "identifier").unwrap_or(node);
                let sym = self.intern(self.text(id_node));
                let name_tid = self.terms.alloc(Term::Ident(sym), self.span(id_node));
                let tid =
                    self.alloc_marker_term("pattern_var", SmallVec::from_elem(name_tid, 1), span);
                results.push(tid);
            }
            // WI-517: the parenthesized single typed binder `(x: T)` wraps a
            // `typed_binder` in a named node (so the lambda's `param` field
            // resolves cleanly). Unwrap to the inner binder — it lowers to a
            // single typed `pattern_var`, NOT a 1-tuple.
            "pattern_typed" => match self.child_by_kind(node, "typed_binder") {
                Some(binder) => self.visit_pattern(binder, work, results),
                None => {
                    self.err("pattern_typed: missing typed_binder".to_string(), node);
                    results.push(self.alloc_bottom(span));
                }
            },
            // WI-620: `(p)` is pure grouping — `lambda (x) -> body` binds the
            // same single pattern as the bare spelling. Unwrap to the inner
            // pattern; a single parenthesized element is NOT a 1-tuple. Pushed
            // as a work op (not direct recursion) so nesting depth can't grow
            // the host stack.
            "pattern_paren" => match self.field(node, "pattern") {
                Some(p) => work.push(WorkOp::Visit(WorkKind::Pattern, p)),
                None => {
                    self.err("pattern_paren: missing inner pattern".to_string(), node);
                    results.push(self.alloc_bottom(span));
                }
            },
            // WI-517: a type-annotated lambda binder (`(x: T)` or a tuple
            // element `(a: A, b: B)`). Lowers to the SAME `pattern_var`
            // functor as a bare binder — so name-collection and the pattern
            // recognizers stay unchanged — but carries the declared type as
            // a `ParseAux::TypeExpr` under the `type` named arg. The loader
            // (`load_pattern_var`) lowers it into the var_pattern's `type_ann`
            // slot, which the typer reads to constrain inference.
            "typed_binder" => {
                let name_node = self.field(node, "name").unwrap_or(node);
                let sym = self.intern(self.text(name_node));
                let name_tid = self.terms.alloc(Term::Ident(sym), self.span(name_node));
                let type_tid = match self.field(node, "type") {
                    Some(t) => {
                        let te = self.convert_type(t);
                        self.terms.alloc(
                            Term::ParseAux(Box::new(ParseAux::TypeExpr(te))),
                            self.span(t),
                        )
                    }
                    None => {
                        self.err("typed_binder: missing type annotation".to_string(), node);
                        self.alloc_bottom(span)
                    }
                };
                let type_key = self.intern("type");
                let tid = self.alloc_marker_term_with_named(
                    "pattern_var",
                    SmallVec::from_elem(name_tid, 1),
                    SmallVec::from_slice(&[(type_key, type_tid)]),
                    span,
                );
                results.push(tid);
            }
            "pattern_literal" => {
                let child = node.named_child(0).unwrap_or(node);
                work.push(WorkOp::Build(BuildFrame::PatternLiteral { node }));
                work.push(WorkOp::Visit(WorkKind::Term, child));
            }
            "pattern_constructor" => {
                let name_node = self.field(node, "name").unwrap_or(node);
                let name_span = self.span(name_node);
                let name = self.convert_name(name_node);
                let name_sym = self.intern_name(&name);
                let name_tid = self.terms.alloc(Term::Ident(name_sym), name_span);

                let mut slots: SmallVec<[ArgSlot; 4]> = SmallVec::new();
                let mut child_ops: SmallVec<[WorkOp<'t>; 4]> = SmallVec::new();
                let mut cursor = node.walk();
                for child in node.named_children(&mut cursor) {
                    if child.kind() == "named_pattern_field" {
                        let name_node = self.field(child, "field_name");
                        let field_name = name_node
                            .map(|n| self.intern(self.text(n)))
                            .unwrap_or_else(|| self.intern("_"));
                        // WI-809: same rule, third production. A duplicate here is
                        // NOT merely loud at run time: `match_constructor_pattern`'s
                        // WI-445 double-cover check makes the arm fail to match, so
                        // with another `case` following it the arm is SILENTLY DEAD —
                        // measured, `case mk(a: p, a: q) -> 111` under a `case _ -> 999`
                        // loaded clean and returned 999. Only a fallback-less match
                        // raises. A silently-skipped arm is exactly what this codebase
                        // treats as worse than a loud error.
                        self.check_label_unique(
                            "named pattern field",
                            NAMED_ARGS_DISTINCT,
                            slots.iter().filter_map(|s| match s {
                                ArgSlot::Named(prev) => Some(*prev),
                                ArgSlot::Positional => None,
                            }),
                            field_name,
                            name_node.unwrap_or(child),
                        );
                        slots.push(ArgSlot::Named(field_name));
                        match self.field(child, "field_pattern") {
                            Some(p) => child_ops.push(WorkOp::Visit(WorkKind::Pattern, p)),
                            None => {
                                let bot = self.alloc_bottom(self.span(child));
                                child_ops.push(WorkOp::Yield(bot));
                            }
                        }
                    } else if is_pattern_kind(child.kind()) {
                        slots.push(ArgSlot::Positional);
                        child_ops.push(WorkOp::Visit(WorkKind::Pattern, child));
                    }
                }
                work.push(WorkOp::Build(BuildFrame::PatternConstructor {
                    node,
                    name_tid,
                    slots,
                }));
                for op in child_ops.into_iter().rev() {
                    work.push(op);
                }
            }
            "pattern_tuple" => {
                let mut child_nodes: SmallVec<[Node<'t>; 4]> = SmallVec::new();
                let mut cursor = node.walk();
                for child in node.named_children(&mut cursor) {
                    if is_pattern_kind(child.kind()) {
                        child_nodes.push(child);
                    }
                }
                let count = child_nodes.len();
                work.push(WorkOp::Build(BuildFrame::PatternTuple { node, count }));
                for child in child_nodes.iter().rev() {
                    work.push(WorkOp::Visit(WorkKind::Pattern, *child));
                }
            }
            other => {
                self.err(format!("unexpected pattern node: {other}"), node);
                results.push(self.alloc_bottom(span));
            }
        }
    }

    /// Push a child `Visit(kind, node)` if the child node exists, or
    /// a `Yield(Bottom)` placeholder so the Build frame still drains a
    /// slot in the right order. Direct `results.push` would land the
    /// Bottom at the current end-of-stack, which breaks ordering once
    /// sibling Visits later push their own results.
    fn push_child_or_yield<'t>(
        &mut self,
        work: &mut Vec<WorkOp<'t>>,
        child: Option<Node<'t>>,
        kind: WorkKind,
        fallback_span: Span,
    ) {
        match child {
            Some(n) => work.push(WorkOp::Visit(kind, n)),
            None => {
                let bot = self.alloc_bottom(fallback_span);
                work.push(WorkOp::Yield(bot));
            }
        }
    }

    /// Assemble a parent ParseTermId from its already-converted children.
    fn build_parse<'t>(&mut self, frame: BuildFrame<'t>, results: &mut Vec<ParseTermId>) {
        match frame {
            BuildFrame::FnTerm {
                node,
                is_ho,
                functor,
                slots,
                type_args,
                recv_type,
                rest_slots,
            } => {
                let span = self.span(node);
                let drain_start = results.len() - slots.len();
                let mut pos_args: SmallVec<[ParseTermId; 4]> = SmallVec::new();
                let mut named_args: SmallVec<[(Symbol, ParseTermId); 2]> = SmallVec::new();
                for (i, slot) in slots.iter().enumerate() {
                    let value = results[drain_start + i];
                    match slot {
                        ArgSlot::Positional => pos_args.push(value),
                        ArgSlot::Named(sym) => named_args.push((*sym, value)),
                    }
                }
                // WI-1129 (proposal 056 §2.3): record this call's `...?args` capture
                // variable, now that its `ParseTermId` exists. UNCLAIMED by default —
                // `claim_rule_head_captures` takes it off this list when the call is a
                // `@[simp]` rule head's LHS, and whatever is left when the file finishes
                // converting is a `...` written where nothing could ever read it
                // (`refuse_stray_rest_args`). Loud over silent: the alternative is a
                // marker that parses everywhere and means something in one place.
                for ri in rest_slots {
                    let tid = results[drain_start + ri];
                    self.pending_rest_args.push((tid, self.terms.span(tid)));
                }
                results.truncate(drain_start);
                let _ = is_ho;
                // WI-271: embed `op[A = Int, B = String]` call-site
                // bindings inline as a `type_args` named-arg child
                // pointing at a `Term::ParseAux(SortBindings(...))`
                // node — replaces the prior
                // `SimpleTermStore::call_type_args` HashMap. The loader
                // unwraps and lowers it via the existing build path.
                if !type_args.is_empty() {
                    let aux =
                        Term::ParseAux(Box::new(super::ir::ParseAux::SortBindings(type_args)));
                    let aux_tid = self.terms.alloc(aux, span);
                    let type_args_key = self.intern("type_args");
                    named_args.push((type_args_key, aux_tid));
                }
                // WI-20260829-W6JH0: the companion receiver's instantiation term, on the
                // same inline channel and as a `TypeExpr` — the SAME `ParseAux` variant a
                // `let m: T = …` annotation rides, because under form (3) it means the
                // same thing about the same expression.
                if let Some(recv_type) = recv_type {
                    named_args.push(self.recv_type_arg(recv_type, span));
                }
                let tid = self.terms.alloc(
                    Term::Fn {
                        functor,
                        pos_args,
                        named_args,
                    },
                    span,
                );
                // WI-20260909-C7ANM: carry the WRITTEN order across the split above.
                // `Term::Fn` files the same list into `pos_args` and `named_args`, and
                // a caller that must put a named argument back into a POSITIONAL column
                // — the rule-head parameter form, 060 §2.1 — cannot recover where it was
                // written from either list. Recorded only for a MIXED list; the callee
                // owns that predicate.
                //
                // THIS FRAME IS THE ONLY PRODUCER THAT NEEDS IT, and the reason is a
                // property of the READER, not of this site: the reader
                // (`convert_rule_head_with_params`) fires only on a head whose functor
                // resolves to the predicate a rule defines. The other three slot-walking
                // frames build a `dot_apply` marker, a `pattern_constructor` marker and a
                // tuple — none of which can be such a head. Adding a fourth frame that
                // can be one means recording here too.
                self.terms.record_arg_order(tid, &slots);
                results.push(tid);
            }
            BuildFrame::Infix { node, slots } => {
                use super::pratt::{desugar_infix_chain, InfixElement};
                let span = self.span(node);
                let operand_count = slots
                    .iter()
                    .filter(|s| matches!(s, InfixSlot::Operand))
                    .count();
                let drain_start = results.len() - operand_count;
                let mut elements: Vec<InfixElement<'_>> = Vec::with_capacity(slots.len());
                let mut op_idx = 0;
                for slot in slots.iter() {
                    match slot {
                        InfixSlot::Operand => {
                            elements.push(InfixElement::Operand(results[drain_start + op_idx]));
                            op_idx += 1;
                        }
                        InfixSlot::Operator(text) => {
                            elements.push(InfixElement::Operator(text.as_str()));
                        }
                    }
                }
                let before = self.terms.len();
                let tid = match desugar_infix_chain(&elements, &mut self.terms, &mut self.symbols) {
                    // The chain IS the node: its outermost operator spans the text as written.
                    // Merged from its operands' spans, it lost a parenthesis at either end, which
                    // the parenthesized operand is unwrapped from — `(Int64) -> Int64` began at
                    // `Int64`, and a message quoting it printed `Int64) -> Int64`.
                    Ok(tid) if self.terms.allocated_since(tid, before) => {
                        self.terms.set_span(tid, span);
                        tid
                    }
                    Ok(tid) => tid,
                    Err(msg) => {
                        self.err(format!("infix desugaring: {msg}"), node);
                        self.alloc_bottom(span)
                    }
                };
                results.truncate(drain_start);
                results.push(tid);
            }
            BuildFrame::Prefix { node, op_text } => {
                use super::pratt::{mint_op_node, prefix_entry};
                let span = self.span(node);
                let operand = results
                    .pop()
                    .expect("prefix: missing operand on result stack");
                let functor_name = match prefix_entry(&op_text) {
                    Some(entry) => entry.functor,
                    None => {
                        self.err(format!("unknown prefix operator: {op_text}"), node);
                        // WI-20260825-P9Y67: the recovery node must carry the same
                        // ADDRESS a real `!` mints, not the short spelling — an error
                        // path that mints a bare `not` hands the recovery term to the
                        // name ladder, where a local declaration captures it.
                        super::pratt::NOT_FUNCTOR
                    }
                };
                let functor = self.intern(functor_name);
                results.push(mint_op_node(
                    &mut self.terms,
                    functor,
                    SmallVec::from_elem(operand, 1),
                    span,
                ));
            }
            BuildFrame::FieldAccess {
                node,
                field_sym,
                field_span,
            } => {
                let span = self.span(node);
                let object = results.pop().expect("field_access: missing object");
                let field_tid = self.terms.alloc(Term::Ident(field_sym), field_span);
                let functor = self.intern(dt::FIELD_ACCESS);
                let tid = self.terms.alloc(
                    Term::Fn {
                        functor,
                        pos_args: SmallVec::from_slice(&[object, field_tid]),
                        named_args: SmallVec::new(),
                    },
                    span,
                );
                // WI-618: accessor provenance — consumers (the bare-arrow leaf
                // walk) must tell this converter-minted node from a user call
                // to a functor that happens to be named `field_access`.
                self.terms.mark_minted(tid);
                results.push(tid);
            }
            BuildFrame::DotApply {
                node,
                name_sym,
                name_span,
                slots,
                paren_less,
                type_args,
            } => {
                // Result layout (drain_start..): receiver, then one entry per
                // slot in source order. Parse shape:
                // `dot_apply(receiver, Ident(name), ...positional, named...)`.
                let span = self.span(node);
                let drain_start = results.len() - (1 + slots.len());
                let receiver = results[drain_start];
                let name_tid = self.terms.alloc(Term::Ident(name_sym), name_span);
                let mut pos_args: SmallVec<[ParseTermId; 4]> = SmallVec::new();
                pos_args.push(receiver);
                pos_args.push(name_tid);
                let mut named_args: SmallVec<[(Symbol, ParseTermId); 2]> = SmallVec::new();
                for (i, slot) in slots.iter().enumerate() {
                    let value = results[drain_start + 1 + i];
                    match slot {
                        ArgSlot::Positional => pos_args.push(value),
                        ArgSlot::Named(sym) => named_args.push((*sym, value)),
                    }
                }
                results.truncate(drain_start);
                // The bracket rides as `FnTerm`'s does (WI-271).
                if !type_args.is_empty() {
                    let aux =
                        Term::ParseAux(Box::new(super::ir::ParseAux::SortBindings(type_args)));
                    let aux_tid = self.terms.alloc(aux, span);
                    let type_args_key = self.intern("type_args");
                    named_args.push((type_args_key, aux_tid));
                }
                let tid = self.alloc_dot_apply(pos_args, named_args, span, paren_less);
                results.push(tid);
            }
            BuildFrame::SetLiteral { node, count } => {
                let span = self.span(node);
                let drain_start = results.len() - count;
                let elements: SmallVec<[ParseTermId; 4]> =
                    results[drain_start..].iter().copied().collect();
                results.truncate(drain_start);
                results.push(self.alloc_fn_term(dt::SET_LITERAL, elements, span));
            }
            BuildFrame::CollectionLiteral { node, elem_count } => {
                let span = self.span(node);
                let drain_start = results.len() - elem_count;
                let elements: SmallVec<[ParseTermId; 4]> =
                    results[drain_start..].iter().copied().collect();
                results.truncate(drain_start);
                let id = self.alloc_fn_term(dt::LIST_LITERAL, elements, span);
                // WI-1099: the bracket SURFACE, which is what the loader lowers to the
                // `cons`/`nil` spine. A written `ListLiteral(a, b)` builds the identical
                // term and is the reflect ENTITY, so the mark is the only thing that
                // tells them apart — see `SimpleTermStore::collection_literals`.
                self.terms.mark_collection_literal(id);
                results.push(id);
            }
            BuildFrame::TupleLiteral { node, slots } => {
                let span = self.span(node);
                let drain_start = results.len() - slots.len();
                let mut positional: SmallVec<[ParseTermId; 4]> = SmallVec::new();
                let mut named: SmallVec<[(Symbol, ParseTermId); 2]> = SmallVec::new();
                for (i, slot) in slots.iter().enumerate() {
                    let value = results[drain_start + i];
                    match slot {
                        ArgSlot::Positional => positional.push(value),
                        ArgSlot::Named(sym) => named.push((*sym, value)),
                    }
                }
                results.truncate(drain_start);

                // All-or-nothing: error if mixing positional and named.
                if !positional.is_empty() && !named.is_empty() {
                    self.err(
                        "tuple literal cannot mix positional and named arguments",
                        node,
                    );
                }
                if !positional.is_empty() {
                    for (i, tid) in positional.into_iter().enumerate() {
                        let label = self.intern_positional_label(i);
                        named.push((label, tid));
                    }
                }
                let functor = self.intern(dt::TUPLE_LITERAL);
                results.push(self.terms.alloc(
                    Term::Fn {
                        functor,
                        pos_args: SmallVec::new(),
                        named_args: named,
                    },
                    span,
                ));
            }
            BuildFrame::DistributiveProjection {
                node,
                entries,
                is_value_recv,
            } => {
                // WI-639: `x.(m1, …, mn)` ⇒ the ordered/named tuple
                // `(m1: x.m1, …, mn: x.mn)`. Distribute the SINGLE converted
                // receiver (a shared ParseTermId) over each member, building the
                // same `dot_apply` / `field_access` node `push_field_access`
                // would for `x.m` (chosen by `is_value_recv`), then key each
                // by its result label. Desugaring here means the existing
                // WI-638 field-access typing + named-tuple-literal typing +
                // eval handle everything downstream — no new typer/eval arm.
                use super::pratt::mint_op_node;
                let span = self.span(node);
                let object = results
                    .pop()
                    .expect("distributive_projection: missing object");
                let functor = self.intern(if is_value_recv {
                    dt::DOT_APPLY
                } else {
                    dt::FIELD_ACCESS
                });
                let mut named: SmallVec<[(Symbol, ParseTermId); 2]> = SmallVec::new();
                for entry in &entries {
                    let member_tid = self
                        .terms
                        .alloc(Term::Ident(entry.member), entry.member_span);
                    // Same accessor shape `push_field_access` builds for `x.m`,
                    // via the sanctioned minted-alloc path (WI-618 provenance):
                    // `mint_op_node` allocs `functor(object, Ident(member))` and
                    // marks it, keeping the accessor-mint invariant in one place.
                    let access = mint_op_node(
                        &mut self.terms,
                        functor,
                        SmallVec::from_slice(&[object, member_tid]),
                        span,
                    );
                    if is_value_recv {
                        self.terms.mark_paren_less_dot(access);
                    }
                    named.push((entry.label, access));
                }
                // NO 1-COLLAPSE — the tuple is built at EVERY arity, one member
                // included (WI-20260818-YQB1Y, 052 OQ5 option A). `x.(f)` is
                // `(f: x.f)`, and a single RENAME `x.(a: f)` is `(a: x.f)`, so the
                // key the author wrote survives instead of being dropped for
                // having no siblings.
                //
                // This is the TERM half of the paired type-and-value convention
                // kernel-language.md §6.8 used to fix here, and it moves together
                // with the other two: the relation SCHEMA (`relation_schema_type`,
                // kb/typing.rs) and the materialized ROW (`materialize_solution`,
                // eval/mod.rs). The collapse's cost was that a one-column relation
                // had no column NAME anywhere in its type, which made `join` / `fix`
                // / `project` refuse it and — worse — made an n-column schema
                // indistinguishable from a one-column schema over an n-field tuple.
                // Keeping the collapse for a PLAIN tuple while dropping it for a
                // relation was the alternative, and it was declined: it makes
                // `r.(f)` and `t.(f)` mean different things at the same surface,
                // and §6.8 requires both halves to move together.
                let tuple_functor = self.intern(dt::TUPLE_LITERAL);
                let tid = self.terms.alloc(
                    Term::Fn {
                        functor: tuple_functor,
                        pos_args: SmallVec::new(),
                        named_args: named,
                    },
                    span,
                );
                // WI-762: PROVENANCE — this tuple IS a projection. The desugaring
                // above distributes ONE receiver over the members, and the term it
                // builds is indistinguishable from the same tuple written by hand
                // (`x.(a, b)` and `(a: x.a, b: x.b)` are the same `Term::Fn`). The
                // typer's relation-projection recognizer needs that distinction, and
                // before this mark it RE-DERIVED it by comparing the fields'
                // receiver SOURCE SPANS — an inference about a fact known right here.
                self.terms.mark_projection(tid);
                results.push(tid);
            }
            BuildFrame::MatchExpr { node, branch_count } => {
                let span = self.span(node);
                let drain_start = results.len() - (branch_count + 1);
                let scrutinee = results[drain_start];
                let mut pos_args: SmallVec<[ParseTermId; 4]> =
                    SmallVec::with_capacity(branch_count + 1);
                pos_args.push(scrutinee);
                pos_args.extend(results[drain_start + 1..].iter().copied());
                results.truncate(drain_start);
                results.push(self.alloc_marker_term(dt::MATCH_EXPR, pos_args, span));
            }
            BuildFrame::MatchBranch { node, has_guard } => {
                let span = self.span(node);
                let n = if has_guard { 3 } else { 2 };
                let drain_start = results.len() - n;
                // WI-537: carry the optional guard as a 3rd positional arg
                // (load.rs reshapes it to the named `guard: some(g)` slot).
                let mut args: SmallVec<[ParseTermId; 4]> =
                    SmallVec::from_slice(&results[drain_start..drain_start + 2]);
                if has_guard {
                    args.push(results[drain_start + 2]);
                }
                results.truncate(drain_start);
                // WI-618: binder-form provenance — consumers scoping this
                // form's pattern binders must tell it from a user call that
                // happens to be named `match_branch`. WI-AKKWF folded the mark into
                // [`Self::alloc_marker_term`]; it is the same flag, not a second one.
                let tid = self.alloc_marker_term("match_branch", args, span);
                results.push(tid);
            }
            BuildFrame::IfExpr { node } => {
                let span = self.span(node);
                let drain_start = results.len() - 3;
                let condition = results[drain_start];
                let then_branch = results[drain_start + 1];
                let else_branch = results[drain_start + 2];
                results.truncate(drain_start);
                results.push(self.alloc_marker_term(
                    dt::IF_EXPR,
                    SmallVec::from_slice(&[condition, then_branch, else_branch]),
                    span,
                ));
            }
            BuildFrame::LetExpr { node, type_anno } => {
                let span = self.span(node);
                let drain_start = results.len() - 3;
                let pattern = results[drain_start];
                let value = results[drain_start + 1];
                let body = results[drain_start + 2];
                results.truncate(drain_start);
                // WI-271: embed `let pat : T = …` annotation inline as
                // a `type_name` named-arg child pointing at a
                // `Term::ParseAux(TypeExpr(T))` node — replaces the
                // prior `SimpleTermStore::let_type_annotations` HashMap.
                // The loader unwraps it and lowers via `type_expr_to_value`.
                let mut named: SmallVec<[(Symbol, ParseTermId); 2]> = SmallVec::new();
                if let Some(ty) = type_anno {
                    let aux = Term::ParseAux(Box::new(super::ir::ParseAux::TypeExpr(ty)));
                    let aux_tid = self.terms.alloc(aux, span);
                    let type_name_key = self.intern("type_name");
                    named.push((type_name_key, aux_tid));
                }
                // WI-618: binder-form provenance, as for MatchBranch — carried by the
                // factory (WI-AKKWF), not by a separate line.
                let let_id = self.alloc_marker_term_with_named(
                    dt::LET_EXPR,
                    SmallVec::from_slice(&[pattern, value, body]),
                    named,
                    span,
                );
                results.push(let_id);
            }
            BuildFrame::LambdaExpr { node } => {
                let span = self.span(node);
                let drain_start = results.len() - 2;
                let param = results[drain_start];
                let body = results[drain_start + 1];
                results.truncate(drain_start);
                // WI-618: binder-form provenance, as for MatchBranch.
                let tid = self.alloc_marker_term(
                    dt::LAMBDA_EXPR,
                    SmallVec::from_slice(&[param, body]),
                    span,
                );
                results.push(tid);
            }
            BuildFrame::ProofStmt {
                node,
                target,
                strategy_name,
                using,
                has_conclude,
            } => {
                // WI-538: `proof_stmt(body [, conclude]) { proof_meta }`.
                // Results order is [body, conclude?]; the target/strategy/
                // using clauses ride as a `ParseAux::ProofStmt` named
                // child the loader reads back off this parse term.
                let span = self.span(node);
                let n = if has_conclude { 2 } else { 1 };
                let drain_start = results.len() - n;
                let body = results[drain_start];
                let conclude = if has_conclude {
                    Some(results[drain_start + 1])
                } else {
                    None
                };
                results.truncate(drain_start);
                let meta = Term::ParseAux(Box::new(ParseAux::ProofStmt(super::ir::ProofStmtIr {
                    target,
                    strategy_name,
                    using,
                    span,
                })));
                let meta_tid = self.terms.alloc(meta, span);
                let mut pos_args: SmallVec<[ParseTermId; 4]> = SmallVec::new();
                pos_args.push(body);
                if let Some(c) = conclude {
                    pos_args.push(c);
                }
                let meta_key = self.intern("proof_meta");
                let tid = self.alloc_marker_term_with_named(
                    "proof_stmt",
                    pos_args,
                    SmallVec::from_slice(&[(meta_key, meta_tid)]),
                    span,
                );
                results.push(tid);
            }
            BuildFrame::PatternLiteral { node } => {
                let span = self.span(node);
                let value = results.pop().expect("pattern_literal: missing value");
                results.push(self.alloc_marker_term(
                    "pattern_literal",
                    SmallVec::from_elem(value, 1),
                    span,
                ));
            }
            BuildFrame::PatternConstructor {
                node,
                name_tid,
                slots,
            } => {
                let span = self.span(node);
                let drain_start = results.len() - slots.len();
                let mut pos_args: SmallVec<[ParseTermId; 4]> = SmallVec::new();
                let mut named_args: SmallVec<[(Symbol, ParseTermId); 2]> = SmallVec::new();
                pos_args.push(name_tid);
                for (i, slot) in slots.iter().enumerate() {
                    let value = results[drain_start + i];
                    match slot {
                        ArgSlot::Positional => pos_args.push(value),
                        ArgSlot::Named(sym) => named_args.push((*sym, value)),
                    }
                }
                results.truncate(drain_start);
                if named_args.is_empty() {
                    results.push(self.alloc_marker_term("pattern_constructor", pos_args, span));
                } else {
                    let tid = self.alloc_marker_term_with_named(
                        "pattern_constructor",
                        pos_args,
                        named_args,
                        span,
                    );
                    results.push(tid);
                }
            }
            BuildFrame::PatternTuple { node, count } => {
                let span = self.span(node);
                let drain_start = results.len() - count;
                let pos_args: SmallVec<[ParseTermId; 4]> =
                    results[drain_start..].iter().copied().collect();
                results.truncate(drain_start);
                results.push(self.alloc_marker_term("pattern_tuple", pos_args, span));
            }
        }
    }

    fn convert_variable_node(&mut self, node: Node) -> ParseTermId {
        self.convert_variable_node_at(node, false)
    }

    /// A quantifier's binder slot: the variable, not an occurrence of it in the clause
    /// ([`Self::note_variable_occurrence`]) — the quantifier opened it first
    /// ([`Self::open_quantifier_binders`]).
    fn convert_binder_variable_node(&mut self, node: Node) -> ParseTermId {
        self.convert_variable_node_at(node, true)
    }

    fn convert_variable_node_at(&mut self, node: Node, binder_slot: bool) -> ParseTermId {
        let span = self.span(node);
        let text = self.text(node);
        if text.len() > 1 {
            // Named variable: ?x (shared within scope)
            let name = &text[1..]; // strip leading '?'
            let sym = self.intern(name);
            if !binder_slot {
                self.note_variable_occurrence(sym, node);
            }
            let vid = self.get_or_create_var(sym);
            self.terms.alloc(Term::Var(Var::Global(vid)), span)
        } else {
            // Bare ? — anonymous variable (always fresh, like _ in Prolog)
            let sym = self.intern("_");
            let vid = VarId::new(self.next_var, sym);
            self.next_var += 1;
            self.terms.alloc(Term::Var(Var::Global(vid)), span)
        }
    }

    fn convert_nested_implication(&mut self, node: Node) -> ParseTermId {
        let span = self.span(node);
        let binder_nodes = self.fields_by_name(node, "binder");
        // WI-20261115-JY1XE: the binders scope the antecedents and the consequent.
        let opened = self.open_quantifier_binders(&binder_nodes, node, BinderScope::Body);
        let mut binders: SmallVec<[ParseTermId; 4]> = SmallVec::new();
        for n in binder_nodes {
            binders.push(self.convert_binder_variable_node(n));
        }
        let antecedents: SmallVec<[ParseTermId; 4]> = self
            .field(node, "antecedents")
            .map(|n| self.convert_rule_body(n).into_iter().collect())
            .unwrap_or_default();
        let consequent: SmallVec<[ParseTermId; 4]> = self
            .field(node, "consequent")
            .map(|n| self.convert_rule_body(n).into_iter().collect())
            .unwrap_or_default();
        self.close_quantifier_binders(&opened);

        let binders_tuple = self.alloc_fn_term("tuple", binders, span);
        let antecedents_tuple = self.alloc_fn_term("tuple", antecedents, span);
        let consequent_tuple = self.alloc_fn_term("tuple", consequent, span);
        self.alloc_fn_term(
            dt::FORALL_IMPL,
            SmallVec::from_slice(&[binders_tuple, antecedents_tuple, consequent_tuple]),
            span,
        )
    }

    /// WI-027: lower `(forall ?x in xs: body)` → `forall_in(?x, xs, tuple(body))`
    /// and `(some ?x in xs: body)` → `some_in(?x, xs, tuple(body))`. The binder
    /// `?x` shares its `VarId` with its uses inside `body` (both go through
    /// `get_or_create_var`), so the resolver can structurally substitute each
    /// concrete list element for the binder. The collection is any term (a list
    /// literal, a variable bound earlier in the rule, a call returning a list).
    fn convert_bounded_quantification(&mut self, node: Node) -> ParseTermId {
        let span = self.span(node);
        // The `quantifier` field is an anonymous `forall` / `some` token; read its
        // source text. Own it as a `String` first so the error arm may borrow
        // `self` mutably.
        let q = self
            .field(node, "quantifier")
            .map(|n| self.text(n).to_string());
        let functor = match q.as_deref() {
            Some("forall") => dt::FORALL_IN,
            Some("some") => dt::SOME_IN,
            other => {
                self.err(
                    &format!("unsupported bounded quantifier `{}`", other.unwrap_or("?")),
                    node,
                );
                dt::FORALL_IN
            }
        };
        // WI-20261115-JY1XE: the binder is not in scope in the collection, only in the body.
        let binder_node = self.field(node, "binder");
        let opened = self.open_quantifier_binders(
            binder_node.as_slice(),
            node,
            BinderScope::Collection,
        );
        let binder = match binder_node {
            Some(n) => {
                // A bare `?` binder mints a fresh anonymous var that does NOT
                // flow into the body, so the quantifier would bind nothing —
                // reject it loudly rather than silently iterate with an
                // unsubstituted body (loud-over-silent).
                if self.text(n) == "?" {
                    self.err("bounded quantifier binder must be a named variable (`?name`), not anonymous `?`", n);
                }
                self.convert_binder_variable_node(n)
            }
            None => {
                self.err("bounded quantifier is missing its binder variable", node);
                self.alloc_bottom(span)
            }
        };
        let collection = match self.field(node, "collection") {
            Some(n) => self.convert_term(n),
            None => {
                self.err("bounded quantifier is missing its collection", node);
                self.alloc_bottom(span)
            }
        };
        self.enter_quantifier_body(&opened);
        let body: SmallVec<[ParseTermId; 4]> = self
            .field(node, "body")
            .map(|n| self.convert_rule_body(n).into_iter().collect())
            .unwrap_or_default();
        self.close_quantifier_binders(&opened);
        let body_tuple = self.alloc_fn_term("tuple", body, span);
        self.alloc_fn_term(
            functor,
            SmallVec::from_slice(&[binder, collection, body_tuple]),
            span,
        )
    }

    fn convert_instantiation_term(&mut self, node: Node) -> ParseTermId {
        // Eq[Int] or Eq[T = Int] — parameterized type in term position
        let span = self.span(node);
        let name_node = self.field(node, "name").unwrap_or(node);
        let name = self.convert_name(name_node);
        let functor = self.intern_name(&name);

        let mut pos_args: SmallVec<[ParseTermId; 4]> = SmallVec::new();
        let mut named_args: SmallVec<[(crate::intern::Symbol, ParseTermId); 2]> = SmallVec::new();
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            if child.kind() == "sort_binding" {
                let param_node = self.field(child, "param");
                let type_node = self.field(child, "type");
                match (param_node, type_node) {
                    (Some(p), Some(t)) => {
                        // Explicit: Eq[T = Int] — convert the type to a term.
                        // When t is `parameterized_type`, preserve its inner
                        // bindings as a Term::Fn (so conditional resolution
                        // can read them); only `simple_type` / bare names
                        // collapse to `Term::Ref(Name)`.
                        let param_name = self.convert_name(p);
                        let param_sym = self.intern_name(&param_name);
                        let value_tid = self.convert_type_value(t);
                        named_args.push((param_sym, value_tid));
                    }
                    (Some(p), None) => {
                        // Positional: List[Int] — value binds to next param in order.
                        let p_span = self.span(p);
                        let name = self.convert_name(p);
                        let sym = self.intern_name(&name);
                        pos_args.push(self.terms.alloc(Term::Ref(sym), p_span));
                    }
                    (None, Some(t)) => {
                        // Positional binding. WI-449: a parameterized positional
                        // value (`fact IndexedSeq[List[T], T]` → the `List[T]`
                        // slot) must PRESERVE its inner args rather than flatten to
                        // a bare `Ref(List)` (the old lossy "preserve compatibility"
                        // path, which diverged from the structure-keeping `provides`
                        // lowering and dropped `T`). Route through `convert_type_value`
                        // — the SAME structure-preserving converter the named arm
                        // above uses — so a `simple_type` still lowers to `Ref(Name)`
                        // but an `application` keeps its `Fn{base, …}` shape. (The
                        // loader's `canonicalize_fact_binding_value`, which then mapped it
                        // positional→named, went with the `fact` spelling of a provision,
                        // WI-20260917-S8JYF.) A tuple type, an arrow type and an
                        // effect row go through it too: no term shape holds one, and
                        // `convert_term` has no reading for the node. A variable and a
                        // constant keep `convert_term`.
                        let tid = match t.kind() {
                            "simple_type" | "application" | "tuple_type" | "arrow_type"
                            | "effect_row" | "type_member" => self.convert_type_value(t),
                            _ => self.convert_term(t),
                        };
                        pos_args.push(tid);
                    }
                    (None, None) => {}
                }
            }
        }

        // WI-710: a BRACKETED type application — mark the provenance, so the loader can
        // tell it from a `(…)` data-constructor call whose functor happens to name a sort
        // (`sort Leaf { entity Leaf(name: String) }`, where the bare `Leaf` resolves to
        // the sort and `Leaf(name: x)` is a CONSTRUCTOR, not a type). Both lower to
        // `Term::Fn` with the same functor symbol; only the surface tells them apart.
        let tid = self.terms.alloc(
            Term::Fn {
                functor,
                pos_args,
                named_args,
            },
            span,
        );
        self.terms.mark_type_application(tid);
        // The same node read as the type it writes. What the conversion above reported of it
        // is not reported again; what only this reading finds is.
        let reported = self.errors.len();
        let ty = self.convert_type(node);
        let found: Vec<ParseError> = self.errors.drain(reported..).collect();
        for e in found {
            if !self.errors.iter().any(|p| p.message == e.message && p.span == e.span) {
                self.errors.push(e);
            }
        }
        self.terms.set_type_reading(tid, ty);
        tid
    }

    /// Convert a `_type` CST node into a Term value suitable for use
    /// as a fact-binding value. Preserves parametric inner shapes
    /// (`List[T = Int]` → `Fn(List, [(T, Int)])`) instead of
    /// flattening to bare `Ref(List)`. Bare names and variables
    /// still collapse to `Term::Ref` / `Term::Var`. A tuple type, an
    /// arrow type and an effect row have no term shape and ride as
    /// `ParseAux::EntryType`.
    fn convert_type_value(&mut self, node: Node) -> ParseTermId {
        let span = self.span(node);
        match node.kind() {
            "simple_type" => {
                let name = self.convert_type_to_name(node);
                let sym = self.intern_name(&name);
                self.terms.alloc(Term::Ref(sym), span)
            }
            "application" => {
                let name_node = self.field(node, "name").unwrap_or(node);
                let name = self.convert_name(name_node);
                let functor = self.intern_name(&name);
                let mut pos_args: SmallVec<[ParseTermId; 4]> = SmallVec::new();
                let mut named_args: SmallVec<[(crate::intern::Symbol, ParseTermId); 2]> =
                    SmallVec::new();
                let mut cursor = node.walk();
                for child in node.named_children(&mut cursor) {
                    if child.kind() == "sort_binding" {
                        let param_node = self.field(child, "param");
                        let type_node = self.field(child, "type");
                        match (param_node, type_node) {
                            (Some(p), Some(t)) => {
                                let param_name = self.convert_name(p);
                                let param_sym = self.intern_name(&param_name);
                                let value_tid = self.convert_type_value(t);
                                named_args.push((param_sym, value_tid));
                            }
                            (Some(p), None) => {
                                let p_span = self.span(p);
                                let name = self.convert_name(p);
                                let sym = self.intern_name(&name);
                                pos_args.push(self.terms.alloc(Term::Ref(sym), p_span));
                            }
                            (None, Some(t)) => {
                                pos_args.push(self.convert_type_value(t));
                            }
                            (None, None) => {}
                        }
                    }
                }
                // WI-710: a bracketed type application as a binding VALUE
                // (`fact Modifiable[T = Cell[V = Int64]]`) — same provenance mark as
                // `convert_instantiation_term`'s.
                let tid = self.terms.alloc(
                    Term::Fn {
                        functor,
                        pos_args,
                        named_args,
                    },
                    span,
                );
                self.terms.mark_type_application(tid);
                tid
            }
            // Variables (`?` / `?x`) — preserve as Var terms; resolution
            // treats these as wildcards, not as named refs.
            "variable_term" | "variable" => self.convert_term(node),
            // WI-366 B1: a WRITTEN effect-row in a term-position type-argument
            // slot (`fact Spec[E = {}]`). A parse `Term` has no structural
            // effect-row form, so the default arm below used to stringify `{}`
            // to `Ref("{}")` → an `unresolved name '{}'` load error (a written
            // row could not ride on a fact head). Carry the real `TypeExpr`
            // through `ParseAux` instead; the loader lowers it via the SAME
            // `lower_effect_row` the type-aware `provides` path uses, so the
            // fact-head and `provides` emissions produce a byte-identical
            // `effects_rows(EffectExpression)` Type (the empty `{}` closed-pure
            // row, and any ground row).
            //
            // A tuple type and an arrow type go the same way and for the same
            // reason: `Box[V = (Int64) -> Int64]`, `Box[V = (a: Int64, b: String)]`.
            // A parse `Term` holds neither, an entry of a bracket is a type
            // argument, and the loader lowers the `TypeExpr` where each of its
            // walks meets the entry.
            "effect_row" | "tuple_type" | "arrow_type" | "type_member" => {
                let te = self.convert_type(node);
                self.terms
                    .alloc(Term::ParseAux(Box::new(ParseAux::EntryType(te))), span)
            }
            // What is left keeps its text as a name: a constant written by its
            // parameter's name or one bracket down (`Vec[T = Int64, N = 3]`), which
            // the loader then reports as a name nothing declares, and a node the
            // parser recovered from an error it has reported.
            _ => {
                let name = self.convert_type_to_name(node);
                let sym = self.intern_name(&name);
                self.terms.alloc(Term::Ref(sym), span)
            }
        }
    }

    /// Extract a Name from a type CST node (simple_type or application).
    fn convert_type_to_name(&mut self, node: Node) -> Name {
        // WI-311: `application` carries its base as an `identifier` field;
        // `simple_type` carries a `name` child. Prefer the field.
        let name_node = self
            .field(node, "name")
            .or_else(|| self.ref_name_child(node))
            .unwrap_or(node);
        self.convert_name(name_node)
    }

    /// The `name`-or-`absolute_name` child of a reference position (WI-1075).
    ///
    /// The grammar routes those positions through `_ref_name`, so a bare
    /// `child_by_kind(_, "name")` sees only half of what they admit — and the half it
    /// misses is the new one. Measured both ways it goes wrong: under `simple_type` an
    /// `..a.b.T` annotation fell to [`Self::convert_name`]'s whole-node text fallback
    /// (right string, wrong segment count, silent); under `ref_term` it fell to the `?`
    /// placeholder and loaded as `unresolved name '?'`.
    fn ref_name_child<'t>(&self, node: Node<'t>) -> Option<Node<'t>> {
        self.child_by_kind(node, "name")
            .or_else(|| self.child_by_kind(node, "absolute_name"))
    }

    fn convert_tuple_type(&mut self, node: Node) -> TypeExpr {
        let mut positional: Vec<TypeExpr> = Vec::new();
        let mut named: Vec<(Symbol, TypeExpr)> = Vec::new();
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            match child.kind() {
                // WI-763: `denoted_field_decl` (`person: "name"`) is the same
                // named component with a CONSTANT for its type — it differs
                // from `field_decl` only in the grammar, to keep a literal out
                // of entity field declarations. `convert_type`'s literal arm
                // turns the RHS into `TypeExpr::Denoted`, so both arrive here
                // as an ordinary named component.
                "field_decl" | "denoted_field_decl" => {
                    match (self.field(child, "name"), self.field(child, "type")) {
                        (Some(n), Some(t)) => {
                            let sym = self.intern(self.text(n));
                            let ty = self.convert_type(t);
                            // Spec §4.5 distinctness, against the components
                            // already collected — reported at this component's
                            // name node.
                            self.check_label_unique(
                                "tuple type component label",
                                TUPLE_LABELS_DISTINCT,
                                named.iter().map(|(prev, _)| *prev),
                                sym,
                                n,
                            );
                            named.push((sym, ty));
                        }
                        // Both fields are mandatory in the grammar, so this is
                        // reachable only under error recovery — where dropping
                        // the component silently would shrink the tuple's ARITY
                        // and report the mismatch somewhere else entirely.
                        _ => self.err("tuple type component is missing its name or type", child),
                    }
                }
                // Every remaining `_type` form is a POSITIONAL component.
                // Listed rather than defaulted: a component this doesn't name
                // would otherwise be dropped from the tuple with no error, so
                // an unlisted node falls to the loud arm below. `arrow_type`
                // was missing from this list and WAS being dropped — a
                // positional `((A) -> B, C)` silently lost its first component.
                "simple_type" | "application" | "variable_term" | "variable" | "tuple_type"
                | "arrow_type" => {
                    positional.push(self.convert_type(child));
                }
                // Comments are `extras`, so they appear among the named
                // children of any node — including here, between components.
                "line_comment" | "block_comment" => {}
                other => {
                    self.err(format!("unexpected tuple type component: {other}"), child);
                }
            }
        }

        // All-or-nothing: error if mixing positional and named
        if !positional.is_empty() && !named.is_empty() {
            self.err("tuple type cannot mix positional and named fields", node);
        }

        // WI-766: a lone POSITIONAL component is `(A)`, which is not a type — a
        // single parenthesised type is neither grouping nor a 1-tuple (spec §4.5).
        // The grammar admits it because one production now serves both tuple types
        // and arrow parameter lists, where `(A) -> B` is legitimate; that list is
        // walked by `convert_arrow_type` and never reaches here, so rejecting it in
        // this function scopes the rule to TYPE position exactly.
        //
        // Named is the writable one-component form: `(a: A)` says something `A`
        // does not, because the name is the field label.
        if positional.len() == 1 && named.is_empty() {
            self.err(
                "a single parenthesized type is not a type: `(A)` is neither grouping nor a \
                 one-component tuple — write the type itself as `A`, or name the component \
                 as `(a: A)` if a one-component tuple is intended",
                node,
            );
        }

        if !positional.is_empty() {
            // Desugar positional to _1, _2, _3, ...
            for (i, ty) in positional.into_iter().enumerate() {
                let label = self.intern_positional_label(i);
                named.push((label, ty));
            }
        }

        TypeExpr::Tuple(named)
    }

    fn convert_arrow_type(&mut self, node: Node) -> TypeExpr {
        // WI-766: the "params" field is a `tuple_type` node — an arrow's parameter
        // list and a tuple type are one production. Walking it here rather than
        // calling `convert_tuple_type` is what keeps the two readings apart after
        // the grammar stopped distinguishing them: a lone positional component is
        // a legitimate parameter list (`(A) -> B`) but not a type (`(A)`), and only
        // the type reading is rejected, in `convert_tuple_type`.
        let params_node = self.field(node, "params");
        let params: Vec<(Option<Symbol>, TypeExpr)> = if let Some(pn) = params_node {
            let mut cursor = pn.walk();
            pn.named_children(&mut cursor)
                // Comments are `extras` and so appear among the named children
                // here too. The fallback below converts anything unlisted as a
                // positional parameter TYPE, which turned a comment between
                // parameters into `unexpected type node: line_comment` — a
                // whole file failing to parse over a comment.
                .filter(|child| !matches!(child.kind(), "line_comment" | "block_comment"))
                .map(|child| match child.kind() {
                    "field_decl" => {
                        // Named param: (a: A) -> B — keep the name (spec §5.4)
                        // and the type.
                        let name = self.field(child, "name").map(|n| self.intern(self.text(n)));
                        let type_node = self.field(child, "type").unwrap_or(child);
                        (name, self.convert_type(type_node))
                    }
                    // WI-763: a parameter's `: T` is a TYPE, and a literal is
                    // not one (there are no singleton types) — so the denoted
                    // component that tuple TYPES admit is refused here.
                    //
                    // WI-766: this arm now carries the WHOLE rejection. It used to
                    // see only multi-parameter lists, because a `prec`'d one-
                    // component denoted arm made `(a: "x") -> B` a parse error; that
                    // arm is gone with the ambiguity it resolved, so single-parameter
                    // denoted lists arrive here too and get the located message
                    // instead of a bare syntax error — which is what WI-763 wanted
                    // for this case in the first place.
                    "denoted_field_decl" => {
                        let name = self
                            .field(child, "name")
                            .map(|n| self.text(n).to_string())
                            .unwrap_or_default();
                        self.err(
                            format!(
                                "parameter `{name}` is declared with a constant for its type; a \
                                 constant stands in type position only as a type ARGUMENT \
                                 (`Vec[N = 3]`) or a named-tuple type component (`Keep = (who: \
                                 \"name\")`)"
                            ),
                            child,
                        );
                        let sym = self.intern("?");
                        (None, TypeExpr::Simple(Name::simple(sym, self.span(child))))
                    }
                    _ => (None, self.convert_type(child)),
                })
                .collect()
        } else {
            Vec::new()
        };
        // An arrow's parameter list is its tuple `A` (kernel-language §4.4), so its labels are a
        // tuple's and must be distinct (§4.5): `(a: Int64, a: Int64) -> Int64` is refused where
        // it is written, at the repeated label.
        if let Some(pn) = params_node {
            let mut seen: SmallVec<[Symbol; 4]> = SmallVec::new();
            let mut cursor = pn.walk();
            for child in pn.named_children(&mut cursor) {
                if !matches!(child.kind(), "field_decl" | "denoted_field_decl") {
                    continue;
                }
                if let Some(n) = self.field(child, "name") {
                    let sym = self.intern(self.text(n));
                    self.check_label_unique(
                        "arrow parameter label",
                        TUPLE_LABELS_DISTINCT,
                        seen.iter().copied(),
                        sym,
                        n,
                    );
                    seen.push(sym);
                }
            }
        }

        let return_type = self
            .field(node, "return_type")
            .map(|n| Box::new(self.convert_type(n)))
            .unwrap_or_else(|| {
                self.err("arrow type missing return type", node);
                let sym = self.intern("?");
                Box::new(TypeExpr::Simple(Name::simple(sym, self.span(node))))
            });
        // The `effect` field is repeated under `_effect_set`: a single
        // `_type` (e.g. `@ E`) yields one entry; a braced set
        // (`@ {E1, E2}`) yields one entry per element. No annotation →
        // empty Vec. `_effect_set` is a hidden production, so its
        // delimiters (`{`, `,`, `}`) inherit the `effect` field name —
        // skip the anonymous tokens and only keep the type-kind nodes.
        //
        // WI-327: route through [`convert_effect_into`] so `merge(…)`
        // flattens into multiple TypeExpr entries and `-E` lowers to
        // `EffectAbsent`.
        let mut effect_items: Vec<Effect> = Vec::new();
        for n in self.fields_by_name(node, "effect") {
            if !n.is_named() {
                continue;
            }
            self.convert_effect_into(n, &mut effect_items);
        }
        let effects: Vec<TypeExpr> = effect_items.into_iter().map(|e| e.type_expr).collect();

        TypeExpr::Arrow {
            params,
            return_type,
            effects,
        }
    }

    /// WI-327: lower one effect-position CST node into one or more
    /// [`Effect`] entries. Bare label / variable / application / presence /
    /// absence forms append a single entry; `effect_merge` recurses into
    /// each child so a nested `merge(merge(A, B), C)` flattens to three
    /// entries.
    fn convert_effect_into(&mut self, node: Node, out: &mut Vec<Effect>) {
        match node.kind() {
            "effect_merge" => {
                let mut cursor = node.walk();
                for child in node.named_children(&mut cursor) {
                    self.convert_effect_into(child, out);
                }
            }
            // Single-entry forms — direct convert_type covers each.
            "simple_type" | "application" | "variable_term" | "effect_presence"
            | "effect_absence" => {
                out.push(Effect {
                    type_expr: self.convert_type(node),
                });
            }
            // WI-478 (proposal 048): a guarded effect `E :- guard` (bare or
            // parenthesized) → one `EffectGuarded` entry.
            "guarded_effect" | "paren_guarded_effect" => {
                out.push(Effect {
                    type_expr: self.convert_guarded_effect(node),
                });
            }
            _ => {
                // Unknown node — skip silently (mirrors prior behavior
                // for unexpected children).
            }
        }
    }

    /// WI-478: lower a `guarded_effect` (`E :- p`) or `paren_guarded_effect`
    /// (`( E :- p, q )`) CST node into a [`TypeExpr::EffectGuarded`]. The `effect`
    /// field is the guarded label (`_simple_effect`); the `guard` field is a single
    /// `_term` (bare) or a `rule_body` (paren) — both collected to a `Vec<ParseTermId>`
    /// of goal terms.
    fn convert_guarded_effect(&mut self, node: Node) -> TypeExpr {
        let label = self
            .field(node, "effect")
            .map(|n| self.convert_type(n))
            .unwrap_or_else(|| {
                self.err("guarded effect missing label", node);
                let sym = self.intern("?");
                TypeExpr::Simple(Name::simple(sym, self.span(node)))
            });
        let guard: Vec<ParseTermId> = match self.field(node, "guard") {
            Some(g) if g.kind() == "rule_body" => self.convert_rule_body(g),
            Some(g) => vec![self.convert_term(g)],
            None => {
                self.err("guarded effect missing guard", node);
                Vec::new()
            }
        };
        TypeExpr::EffectGuarded {
            label: Box::new(label),
            guard,
        }
    }

    // ── Visibility ──────────────────────────────────────────────

    fn convert_visibility(&mut self, node: Node) -> Option<Visibility> {
        self.child_by_kind(node, "visibility")
            .map(|v| match self.text(v) {
                "internal" => Visibility::Internal,
                "public" => Visibility::Public,
                other => {
                    self.err(format!("unknown visibility: {other}"), v);
                    Visibility::Internal
                }
            })
    }

    /// WI-20260914-Z73FX — a declaration's VISIBILITY and its block, decided together,
    /// because `internal entity text(…)` and `entity text(…) @[internal]` are ONE
    /// statement in two spellings. The only converter for a node that admits the
    /// `visibility` modifier; a clause's block goes through [`Self::convert_clause_meta_block`].
    ///
    /// The two spellings leave the same IR: `visibility` says it for resolution (the
    /// loader's `record_internal`, codegen's `pub`), and the block carries `internal`
    /// iff the declaration is internal, so the DeclarationMeta row and `OperationInfo.meta`
    /// say it too. `public` is the explicit default and records no flag, so a written
    /// `@[public]` is dropped from the block rather than stored. A contradiction — the
    /// modifier against a flag, or
    /// two flags — is refused rather than ranked, and a flag with a value is refused
    /// because `meta_has_flag` reads any value as present (`@[internal: false]` would hide).
    fn convert_declaration_attributes(
        &mut self,
        node: Node,
        host_claim: HostClaimSite,
    ) -> (Option<Visibility>, Option<MetaBlock>) {
        // Each child resolved ONCE and passed down: this runs per declaration, and the
        // first draft asked the tree for `visibility` twice and for `meta_block` three
        // times (/code-review).
        let modifier = self.child_by_kind(node, "visibility");
        let block = self.child_by_kind(node, "meta_block");
        self.check_host_implemented(block, host_claim);
        let mut visibility = self.convert_visibility(node);
        let mut meta = self.convert_meta_block(node);
        // The spelling that decided `visibility`, for a contradiction's message. A
        // closure, not a `String`: the modifier's text is formatted only where a
        // contradiction is actually reported.
        let mut decided_by: Option<String> = None;
        let mut contradicted = false;
        for (flag, entry, has_value) in self.visibility_flags(block) {
            let word = visibility_word(flag);
            if has_value {
                self.err(
                    format!(
                        "`@[{word}]` takes no value: `{word}` is a visibility flag — write \
                         `@[{word}]`"
                    ),
                    entry,
                );
            }
            let spelling = format!("`@[{word}]`");
            match visibility {
                // ONE SENTENCE PER DECLARATION, not one per entry: `public entity x
                // @[internal, internal]` is a single contradiction said twice, and two
                // copies read as two problems (/code-review).
                Some(v) if v != flag => {
                    if !contradicted {
                        let by = decided_by.clone().unwrap_or_else(|| {
                            let m = modifier.expect("a decided visibility has a spelling");
                            format!("`{}`", self.text(m))
                        });
                        self.err(
                            format!(
                                "{by} and {spelling} contradict: a declaration is `internal` \
                                 or `public`, not both — keep one"
                            ),
                            entry,
                        );
                        contradicted = true;
                    }
                }
                _ => {
                    visibility = Some(flag);
                    decided_by = Some(spelling);
                }
            }
        }
        // Normalize the block: the visibility flags leave it, and `internal` comes back
        // as its one entry — first, where the modifier is written. `retain` rather than
        // removal by index, so this cannot drift out of step with `convert_meta_block`'s
        // own traversal of the same entries (/code-review).
        if let Some(b) = meta.as_mut() {
            b.entries
                .retain(|e| self.visibility_word_of(e.key.last()).is_none());
        }
        if visibility == Some(Visibility::Internal) {
            let span = modifier
                .or(block)
                .map(|n| self.span(n))
                .expect("an internal declaration has a modifier or a block");
            let entry = MetaEntry {
                key: Name::simple(self.intern("internal"), span),
                value: self.terms.alloc(Term::Bottom, span),
            };
            meta.get_or_insert_with(|| MetaBlock { entries: Vec::new() })
                .entries
                .insert(0, entry);
        }
        if meta.as_ref().is_some_and(|b| b.entries.is_empty()) {
            meta = None;
        }
        (visibility, meta)
    }

    /// WI-20260914-Z73FX — a CLAUSE's block (a rule, fact, constraint, rule entry or
    /// proof step). `@[internal]` is the modifier's other spelling, so it is admitted
    /// exactly where the modifier is, and no clause admits the modifier: predicate
    /// visibility is not designed (per-clause metadata could disagree between two
    /// clauses of one predicate), and a refusal can be lifted later where a permission
    /// could not be withdrawn. `@[public]` is refused beside it — it would do nothing.
    fn convert_clause_meta_block(&mut self, node: Node, what: &str) -> Option<MetaBlock> {
        let block = self.child_by_kind(node, "meta_block");
        self.check_host_implemented(block, HostClaimSite::Refused(what));
        for (flag, entry, _) in self.visibility_flags(block) {
            let word = visibility_word(flag);
            self.err(
                format!(
                    "`@[{word}]` on {what}: the flag is the `{word}` modifier's other \
                     spelling, admitted exactly where the modifier is — on a sort, enum, \
                     effects sort, type parameter, entity, operation or const"
                ),
                entry,
            );
        }
        self.convert_meta_block(node)
    }

    /// WI-20260922-BRT4Y — `@[host_implemented]` is CHECKED where it may be written and
    /// REFUSED everywhere else, like `internal`. It declares an OPERATION body-less by
    /// design, and the load holds exactly that claim against the binding layer
    /// (`load::check_host_implemented_claims`, which reads operations only) — so on any
    /// other declaration it would be accepted and read by nothing, the silent skip this
    /// codebase refuses. And it is a FLAG: the check reads presence (`meta_has_flag`), so
    /// `@[host_implemented: false]` would be a claim that reads as a retraction.
    ///
    /// Keyed by the LAST segment, as the loader stores a key (`visibility_flags`' rule).
    fn check_host_implemented(&mut self, block: Option<Node>, site: HostClaimSite) {
        let Some(block) = block else {
            return;
        };
        for entry in self.children_by_kind(block, "meta_entry") {
            let is_claim = self.field(entry, "key").is_some_and(|key| {
                self.text(key).rsplit('.').next() == Some(crate::kb::load::HOST_IMPLEMENTED_ATTR)
            });
            if !is_claim {
                continue;
            }
            match site {
                HostClaimSite::Operation => {
                    if self.field(entry, "value").is_some() {
                        self.err(
                            "`@[host_implemented]` takes no value: it is a flag, and its \
                             presence IS the claim — write `@[host_implemented]`, or drop \
                             it"
                                .to_string(),
                            entry,
                        );
                    }
                }
                HostClaimSite::Refused(what) => self.err(
                    format!(
                        "`@[host_implemented]` on {what}: the attribute declares an \
                         OPERATION body-less by design, and only an operation's claim is \
                         checked against the loaded binding layer — here it would be read \
                         by nothing{}",
                        if what == "a const" {
                            ". A const's host value is supplied by a `const_map` clause"
                        } else {
                            ""
                        }
                    ),
                    entry,
                ),
            }
        }
    }

    /// The `internal` / `public` entries of `block`: each entry's flag, its node, and
    /// whether a value was written.
    fn visibility_flags<'t>(&self, block: Option<Node<'t>>) -> Vec<(Visibility, Node<'t>, bool)> {
        let Some(block) = block else {
            return Vec::new();
        };
        self.children_by_kind(block, "meta_entry")
            .into_iter()
            .filter_map(|entry| {
                let key = self.field(entry, "key")?;
                let flag = match self.text(key).rsplit('.').next()? {
                    "internal" => Visibility::Internal,
                    "public" => Visibility::Public,
                    _ => return None,
                };
                Some((flag, entry, self.field(entry, "value").is_some()))
            })
            .collect()
    }

    /// The visibility a meta key spells, keyed as the loader keys an entry
    /// (`load_meta_block` keeps a key's LAST segment, which is what `meta_has_flag`
    /// compares — so `@[a.internal]` is the flag under every qualification, §5.8).
    fn visibility_word_of(&self, key: Symbol) -> Option<Visibility> {
        match self.symbols.local_name(key) {
            "internal" => Some(Visibility::Internal),
            "public" => Some(Visibility::Public),
            _ => None,
        }
    }

    // ── Meta ────────────────────────────────────────────────────

    /// The block as written. Callers go through [`Self::convert_declaration_attributes`]
    /// or [`Self::convert_clause_meta_block`], which decide its visibility flags.
    fn convert_meta_block(&mut self, node: Node) -> Option<MetaBlock> {
        self.child_by_kind(node, "meta_block").map(|mb| {
            let entries = self
                .children_by_kind(mb, "meta_entry")
                .into_iter()
                .map(|e| self.convert_meta_entry(e))
                .collect();
            MetaBlock { entries }
        })
    }

    fn convert_meta_entry(&mut self, node: Node) -> MetaEntry {
        let span = self.span(node);
        // WI-906: `@[unfold]` is no rewrite tag. Refused HERE because every written entry
        // is converted here — a proof step's block too, which the loader never lowers —
        // and keyed by the LAST segment, as the loader stores a key (`@[a.unfold]` would
        // otherwise be stored as `unfold` and read by nothing).
        if let Some(k) = self.field(node, "key") {
            if self.text(k).rsplit('.').next() == Some("unfold") {
                self.err(super::error::UNFOLD_TAG, k);
            }
        }
        let key = self
            .field(node, "key")
            .map(|n| self.convert_name(n))
            .unwrap_or_else(|| Name::simple(self.intern("?"), span));
        let value = self
            .field(node, "value")
            .map(|n| self.convert_term(n))
            .unwrap_or_else(|| self.terms.alloc(Term::Bottom, span));
        MetaEntry { key, value }
    }

    // ── Rule body ───────────────────────────────────────────────

    /// A `rule_body`'s goals. Delegates to [`Self::convert_requires_body`], whose
    /// binder arm the grammar makes unreachable here (a `requires_binder` is a child
    /// of `requires_body` only) — so the two lists convert by ONE walk rather than by
    /// two that must be kept in step. That is the grammar comment's claim
    /// (`requires_body` is otherwise `rule_body` verbatim) made structural: a goal
    /// rewrite added for one is added for both.
    fn convert_rule_body(&mut self, node: Node) -> Vec<ParseTermId> {
        self.convert_requires_body(node, &mut Vec::new(), 0)
            .into_iter()
            .map(|goal| goal.term)
            .collect()
    }

    /// The requirement spellings proposal 060.1 §5 removed, refused wherever a goal of a
    /// rule body or of a `requires` list holds one, at any depth: `require[X]`, its named
    /// form `?d = require[X]`, and the check-only guard `requires(X)`. A rule declares a
    /// requirement as an operation does, with a type parameter on the head's introducer
    /// and a guard naming the spec at it, and calls through it by a name the `require`
    /// keyword gives (`require s: Spec[T = A]`, `s.op(…)`); a dictionary is not a value a
    /// rule body reads. Each is refused where it is written, the named form whole, naming
    /// what to write instead.
    ///
    /// Matched BY NAME, by shape: `require` with a bracketed (type-application) shape, as
    /// [`Self::require_spec_arg`] says, and `requires` — a soft keyword (grammar), so the
    /// goal reaches here as an ordinary `Term::Fn` on the bare name — with one argument.
    /// Iterative, so a deeply nested goal cannot overflow the host stack.
    fn refuse_removed_requirement_forms(&mut self, tid: ParseTermId) {
        let mut stack = vec![tid];
        let mut offenders: Vec<Span> = Vec::new();
        while let Some(t) = stack.pop() {
            if let Term::Fn {
                functor,
                pos_args,
                named_args,
            } = self.terms.get(t)
            {
                let name = self.symbols.local_name(*functor);
                let named_form = name == super::pratt::EQ_FUNCTOR
                    && pos_args.len() == 2
                    && named_args.is_empty()
                    && self.require_spec_arg(pos_args[1]).is_some();
                let check_form = name == "requires" && pos_args.len() == 1 && named_args.is_empty();
                if named_form || check_form {
                    offenders.push(self.terms.span(t));
                    continue;
                }
            }
            if self.require_spec_arg(t).is_some() {
                offenders.push(self.terms.span(t));
                continue;
            }
            if let Term::Fn {
                pos_args,
                named_args,
                ..
            } = self.terms.get(t)
            {
                stack.extend(pos_args.iter().copied());
                stack.extend(named_args.iter().map(|(_, a)| *a));
            }
        }
        for span in offenders {
            self.refuse_removed_requirement_form(span);
        }
    }

    /// The refusal of a removed requirement form — `require[X]`, `?d = require[X]`,
    /// `requires(X)` — at `span`, quoting what was written.
    fn refuse_removed_requirement_form(&mut self, span: Span) {
        let written = &self.source[span.start as usize..span.end as usize];
        self.err_at_span(
            format!(
                "`{written}` is no longer written: {}",
                super::desugar_target::DECLARE_A_REQUIREMENT
            ),
            span,
        );
    }

    /// The spec-instance argument of a `require[X]` denotation, or `None` when `tid`
    /// is not one. The shape is a BRACKETED application on the bare name `require`
    /// with exactly one type argument.
    fn require_spec_arg(&self, tid: ParseTermId) -> Option<ParseTermId> {
        match self.terms.get(tid) {
            Term::Fn {
                functor,
                pos_args,
                named_args,
            } if self.symbols.local_name(*functor) == "require"
                && pos_args.len() == 1
                && named_args.is_empty()
                && self.terms.is_type_application(tid) =>
            {
                Some(pos_args[0])
            }
            _ => None,
        }
    }

    /// WI-840: the node to convert as a NAMED slot's requirement GOAL, given the
    /// binder's `type` field. `None` — with a diagnostic — when the written type is
    /// not a spec at all.
    ///
    /// The grammar's binder takes a full `_type`, but a requirement is a SPEC
    /// application (`Ord[T]`) or a bare spec name (`Desc`) and nothing else — an
    /// arrow, a tuple, an effect row, a type variable name none of these. The
    /// anonymous spelling never had to say so: its goal is a `rule_body` term, so a
    /// non-term shape cannot be written there in the first place.
    ///
    /// `application` is already a term kind, and converting THAT node is what makes a
    /// named slot's goal byte-identical to the anonymous spelling's. A bare name
    /// arrives wrapped in `simple_type` (where a rule-body goal would have spelled it
    /// as a plain `name`), so unwrap to the `name` child rather than teaching
    /// `visit_term` a type node — the wrapper is the only difference between the two
    /// spellings of the same thing.
    fn requires_binder_goal_node<'t>(&mut self, type_node: Node<'t>) -> Option<Node<'t>> {
        if is_term_kind(type_node.kind()) {
            return Some(type_node);
        }
        if type_node.kind() == "simple_type" {
            if let Some(name) = self.ref_name_child(type_node) {
                return Some(name);
            }
        }
        let written = self.text(type_node).to_owned();
        self.err(
            format!(
                "a named requirement slot must name a SPEC — `requires <name>: Spec[…]` \
                 or `requires <name>: Spec` — but `{written}` is not one. Naming a slot \
                 makes it a type parameter whose value is the spec's WITNESS (proposal \
                 058 §4.7); there is no witness to name here"
            ),
            type_node,
        );
        None
    }

    /// WI-840 (proposal 058 §4.7): one op-scoped `requires` clause list.
    ///
    /// Identical to [`Self::convert_rule_body`] for every ANONYMOUS goal — a spec
    /// requirement (`requires Eq[T]`, WI-448) and a value precondition
    /// (`requires neq(b, 0)`, WI-539) both convert exactly as before, which is what
    /// keeps a binder-free clause byte-identical to today's load.
    ///
    /// A NAMED slot (`plus: Monoid[T]`) contributes BOTH: its spec becomes an
    /// ordinary goal in this same list — converted from the `type` node through
    /// `convert_term`, the very path the anonymous spelling takes, so the two produce
    /// the SAME term and dispatch cannot tell them apart — and its binder becomes an
    /// operation type parameter carrying that goal's position. One source, two
    /// references: the goal is the requirement, the position is the name's referent.
    ///
    /// `slot_base` is the number of goals already written by EARLIER `requires`
    /// clauses of this operation, so the recorded position is over the operation's
    /// whole requirement list rather than per-clause (an operation may carry several
    /// `requires` clauses; `convert_operation` accumulates rather than last-wins).
    ///
    /// WI-20261122-517Y5: each goal with the span it is WRITTEN over ([`ContractGoal`]) —
    /// its own node in the list, which keeps the parentheses a `paren_expr` goal converts
    /// out of and the binder a slot's goal is converted without. A rule body takes the
    /// terms alone ([`Self::convert_rule_body`]).
    fn convert_requires_body(
        &mut self,
        node: Node,
        type_params: &mut Vec<TypeParam>,
        slot_base: usize,
    ) -> Vec<ContractGoal> {
        let mut terms: Vec<ContractGoal> = Vec::new();
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            if child.kind() == "requires_binder" {
                let Some(type_node) = self.field(child, "type") else {
                    // The grammar makes `type` mandatory; a missing one means
                    // tree-sitter error recovery already reported a parse error.
                    // Record the shape rather than dropping the slot in silence.
                    self.err("requires binder missing its required `type` field", child);
                    continue;
                };
                let Some(goal_node) = self.requires_binder_goal_node(type_node) else {
                    continue;
                };
                let goal = self.convert_term(goal_node);
                self.refuse_removed_requirement_forms(goal);
                let slot = slot_base + terms.len();
                terms.push(ContractGoal {
                    term: goal,
                    written: self.span(child),
                });
                // `binder` is mandatory in the grammar exactly as `type` is, so a
                // missing one is the same tree-sitter-recovery case — and the same
                // treatment. Anything softer leaves the slot silently UNNAMED while
                // its goal still loads, which is the WI-839 class of drop this
                // production exists to avoid.
                let Some(binder) = self.field(child, "binder") else {
                    self.err("requires binder missing its required `binder` field", child);
                    continue;
                };
                type_params.push(TypeParam {
                    name: self.intern(self.text(binder)),
                    span: self.span(binder),
                    members: Vec::new(),
                    default: None,
                    requirement_slot: Some(slot),
                });
                continue;
            }
            if is_term_kind(child.kind()) {
                let tid = self.convert_term(child);
                self.refuse_removed_requirement_forms(tid);
                terms.push(ContractGoal {
                    term: tid,
                    written: self.span(child),
                });
            }
        }
        terms
    }

    // ── Namespace ───────────────────────────────────────────────

    fn convert_namespace(&mut self, node: Node) -> Option<Namespace> {
        let name = self.field(node, "name").map(|n| self.convert_name(n))?;
        let span = self.span(node);
        let descriptions = self.declaration_descriptions(node);

        let imports = self.collect_imports(node);

        // Namespace body items
        let mut items = Vec::new();
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            match child.kind() {
                "name" | "description_block" | "import_clause" => {}
                _ => {
                    let converted = self.convert_items_at(child, ItemOwner::NotASort);
                    items.extend(converted);
                }
            }
        }

        Some(Namespace {
            name,
            descriptions,
            imports,
            items,
            span,
        })
    }

    fn convert_import(&mut self, node: Node) -> Import {
        // import_clause → import_path → identifier+ [selective_import | wildcard_import]
        let import_path = self.child_by_kind(node, "import_path").unwrap_or(node);

        let mut cursor = import_path.walk();
        let children: Vec<_> = import_path.named_children(&mut cursor).collect();

        // Check for wildcard or selective import (last segment)
        let has_wildcard = children.iter().any(|c| c.kind() == "wildcard_import");
        let selective = children.iter().find(|c| c.kind() == "selective_import");

        if has_wildcard {
            // import a.b.* → path = a.b, kind = Wildcard
            let path_segments: SmallVec<_> = children
                .iter()
                .filter(|c| c.kind() == "identifier")
                .map(|c| self.intern(self.text(*c)))
                .collect();
            let path = Name {
                segments: path_segments,
                span: self.span(import_path),
            };
            Import {
                path,
                kind: ImportKind::Wildcard,
            }
        } else if let Some(sel_node) = selective {
            // import a.b.{X, Y} → path = a.b, kind = Selective([X, Y])
            let path_segments: SmallVec<_> = children
                .iter()
                .filter(|c| c.kind() == "identifier")
                .map(|c| self.intern(self.text(*c)))
                .collect();
            let path = Name {
                segments: path_segments,
                span: self.span(import_path),
            };

            let sel = *sel_node;
            let mut sel_cursor = sel.walk();
            let selected: Vec<_> = sel
                .named_children(&mut sel_cursor)
                .filter(|c| c.kind() == "identifier")
                .map(|c| {
                    let sym = self.intern(self.text(c));
                    Name::simple(sym, self.span(c))
                })
                .collect();
            Import {
                path,
                kind: ImportKind::Selective(selected),
            }
        } else {
            // import a.b.c → path = a.b.c, kind = Plain
            let path_segments: SmallVec<_> = children
                .iter()
                .filter(|c| c.kind() == "identifier")
                .map(|c| self.intern(self.text(*c)))
                .collect();
            let path = Name {
                segments: path_segments,
                span: self.span(import_path),
            };
            Import {
                path,
                kind: ImportKind::Plain,
            }
        }
    }

    // ── Sort ────────────────────────────────────────────────────

    fn convert_abstract_sort(&mut self, node: Node) -> Option<AbstractSort> {
        let name = self.field(node, "name").map(|n| self.convert_name(n))?;
        let (visibility, meta) = self.convert_declaration_attributes(node, HostClaimSite::Refused("a sort"));
        let span = self.span(node);

        let definition = self
            .field(node, "definition")
            .map(|def| self.convert_type(def))
            .unwrap_or_else(|| self.fresh_anon_type_var(span));
        let default = self.convert_parameter_default(node, &definition, "sort");

        // Descriptions: collect abstract_sort's own description fields first,
        // then hoist from variable_term's descriptions if empty.
        let mut descriptions: Vec<String> = self
            .fields_by_name(node, "description")
            .into_iter()
            .map(|d| strip_description_delimiters(self.text(d)))
            .collect();
        if descriptions.is_empty() {
            if let TypeExpr::Variable {
                descriptions: ref var_descs,
                ..
            } = definition
            {
                descriptions = var_descs.clone();
            }
        }

        Some(AbstractSort {
            visibility,
            name,
            definition,
            default,
            descriptions,
            meta,
            span,
        })
    }

    /// Proposal 069 §1.4 — the `default` tail of `sort T = ? default X` / `effects E = ?
    /// default X`, converted. Admitted only where the definition DECLARES a parameter (`?`
    /// or a named variable): on `sort T = Int64` the tail would turn an alias into a
    /// parameter, or be dropped, so it is refused at the default instead.
    fn convert_parameter_default(
        &mut self,
        node: Node,
        definition: &TypeExpr,
        keyword: &str,
    ) -> Option<TypeExpr> {
        let default_node = self.field(node, "default")?;
        if !matches!(definition, TypeExpr::Variable { .. }) {
            let name = self
                .field(node, "name")
                .map(|n| self.text(n).to_owned())
                .unwrap_or_default();
            self.err(
                format!(
                    "`{keyword} {name} = …` is not a parameter declaration, so it takes no \
                     `default`: only a parameter (`{keyword} {name} = ? default …`) has a \
                     default, and `{keyword} {name} = T` names the type `T` itself"
                ),
                default_node,
            );
            return None;
        }
        Some(self.convert_type(default_node))
    }

    /// WI-320 / proposal 045: desugar an `effects E = T` sort-item into the
    /// canonical pair
    ///   `sort E = T`  +  `requires EffectsRuntime[Effects = E]`
    /// at convert time. The rest of the loader treats the two pieces as
    /// ordinary `AbstractSort` + `RequiresDecl` items — no new loader hook,
    /// no new IR variant. Returning `Vec<Item>` lets one CST node fan out to
    /// two IR items; callers splice the result into their item list via
    /// `convert_items_at`.
    ///
    /// The grammar requires an explicit `= …` form (typical `effects E = ?`
    /// for an anonymous row variable, or `effects E = X` for one bound to a
    /// concrete carrier) — the bare `effects E` form would collide with
    /// `effects_clause` at the sort-content/operation-clause boundary. The
    /// `Vec::new()` arm below remains defensive against parses with no
    /// `definition` field; in practice the grammar guarantees one is present.
    fn convert_effects_sort_item(&mut self, node: Node) -> Vec<Item> {
        let Some(name) = self.field(node, "name").map(|n| self.convert_name(n)) else {
            // Grammar guarantees `name`; this arm fires only on tree-sitter
            // error recovery. Per CLAUDE.md 'avoid fallbacks, better know
            // about errors early' — record the diagnostic instead of
            // silently dropping the whole desugar, so the user sees
            // *something* attributing later `unresolved E` errors to a
            // malformed declaration here.
            self.err("effects_sort_item missing required `name` field", node);
            return Vec::new();
        };
        let (visibility, meta) = self.convert_declaration_attributes(node, HostClaimSite::Refused("an effects sort"));
        let span = self.span(node);

        let definition = self
            .field(node, "definition")
            .map(|def| self.convert_type(def))
            .unwrap_or_else(|| self.fresh_anon_type_var(span));
        let default = self.convert_parameter_default(node, &definition, "effects");

        let mut descriptions: Vec<String> = self
            .fields_by_name(node, "description")
            .into_iter()
            .map(|d| strip_description_delimiters(self.text(d)))
            .collect();
        if descriptions.is_empty() {
            if let TypeExpr::Variable {
                descriptions: ref var_descs,
                ..
            } = definition
            {
                descriptions = var_descs.clone();
            }
        }

        let abstract_sort = AbstractSort {
            visibility,
            name: name.clone(),
            definition,
            default,
            descriptions,
            meta,
            span,
        };

        // Build `anthill.prelude.EffectsRuntime[Effects = <row-var-name>]` by its
        // CANONICAL qualified name — NOT a bare `EffectsRuntime` that leans on the
        // user having written `import anthill.prelude.EffectsRuntime`. The anchor is
        // an internal desugar artifact; a user writing `effects E = ?` should not
        // have to import the machinery it lowers to (WI-703). A qualified reference
        // resolves directly to the pre-registered prelude symbol, import-independent,
        // so the provider-requires exemption (keyed on the canonical symbol) fires
        // instead of the bare name landing unresolved and misreported as a missing
        // provision. `Effects` is EffectsRuntime's row-parameter slot (`sort Effects
        // = ?` in `prelude/effects-runtime.anthill` / `register_stdlib_scopes`).
        let mut er_segments: SmallVec<[Symbol; 2]> = SmallVec::new();
        er_segments.push(self.intern("anthill"));
        er_segments.push(self.intern("prelude"));
        er_segments.push(self.intern("EffectsRuntime"));
        let effects_runtime_name = Name::qualified(er_segments, span);
        let effects_param_sym = self.intern("Effects");
        let requires_type = TypeExpr::Parameterized {
            name: effects_runtime_name,
            bindings: vec![SortBinding {
                param: Some(Name::simple(effects_param_sym, span)),
                bound: TypeExpr::Simple(name),
            }],
        };
        let requires_decl = RequiresDecl {
            // WI-840: the desugar's anchor is an internal artifact, never a slot
            // the author can select — anonymous.
            binder: None,
            type_expr: requires_type,
            span,
        };

        vec![
            Item::AbstractSort(abstract_sort),
            Item::RequiresDecl(requires_decl),
        ]
    }

    fn convert_sort_like(&mut self, node: Node, kind: SortDeclKind) -> Option<SortWithBody> {
        let name = self.field(node, "name").map(|n| self.convert_name(n))?;
        let (visibility, meta) = self.convert_declaration_attributes(
            node,
            HostClaimSite::Refused(match kind {
                SortDeclKind::Sort => "a sort",
                SortDeclKind::Enum => "an enum",
            }),
        );
        let span = self.span(node);

        let descriptions: Vec<String> = self
            .fields_by_name(node, "description")
            .into_iter()
            .map(|d| strip_description_delimiters(self.text(d)))
            .collect();

        let imports = self.collect_imports(node);

        let mut items = Vec::new();
        // WI-451 (§5.4): an enclosing type-param list `sort Spec[F[T], A, B]`
        // desugars into marked body items, PREPENDED so the params precede the
        // members that reference them. A simple param `A` → `sort A = ?`; a
        // higher-kinded `F[T]` → a `sort F { sort T = ? }` marked `is_type_param`.
        if let Some(list) = self.child_by_kind(node, "sort_type_param_list") {
            items.extend(self.desugar_sort_type_param_list(list));
        }
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            match child.kind() {
                "name"
                | "visibility"
                | "import_clause"
                | "meta_block"
                | "description_block"
                | "sort_type_param_list" => {}
                _ => {
                    let converted = self.convert_items_at(child, ItemOwner::Sort);
                    items.extend(converted);
                }
            }
        }
        self.declare_alias_binding_variables(&mut items);

        Some(SortWithBody {
            kind,
            is_type_param: false,
            default: None,
            visibility,
            name,
            descriptions,
            imports,
            items,
            meta,
            span,
        })
    }

    /// A named variable written in the definition of a type alias member — `?A` in `sort P
    /// = Pair[?A, ?B]` — is a parameter of the sort the alias is a member of: the variable
    /// becomes the parameter's name, and the parameter is declared (`sort A = ?`, placed
    /// before the alias) where the sort declares none by that name. So the sort above is
    /// `sort A = ?`, `sort B = ?`, `sort P = Pair[A, B]`, and every member writing `?A`
    /// writes the one parameter.
    ///
    /// A variable a parameter is declared with (`sort T = ?X`) is that parameter, as two
    /// members `sort T = ?X` and `sort U = ?X` are one: `?X` in a member's definition writes
    /// `T`. `?_` names nothing a bracket can bind, and stays the variable it is. A name the
    /// sort declares as something other than a parameter is refused: the variable would
    /// name two declarations.
    fn declare_alias_binding_variables(&mut self, items: &mut Vec<Item>) {
        let mut params: Vec<Symbol> = Vec::new();
        let mut declared_with: HashMap<Symbol, Symbol> = HashMap::new();
        let mut others: HashMap<Symbol, &'static str> = HashMap::new();
        for item in items.iter() {
            match item {
                Item::AbstractSort(a) => match &a.definition {
                    TypeExpr::Variable { term_id, fresh, .. } => {
                        params.push(a.name.last());
                        if let (false, Term::Var(Var::Global(v))) = (*fresh, self.terms.get(*term_id)) {
                            declared_with.entry(v.name()).or_insert(a.name.last());
                        }
                    }
                    _ => {
                        others.insert(a.name.last(), "a type alias");
                    }
                },
                Item::SortWithBody(s) if s.is_type_param => params.push(s.name.last()),
                Item::SortWithBody(s) => {
                    others.insert(s.name.last(), "a sort");
                }
                Item::Entity(e) => {
                    others.insert(e.name.last(), "an entity");
                }
                Item::Operation(o) => {
                    others.insert(o.name.last(), "an operation");
                }
                Item::Const(c) => {
                    others.insert(c.name.last(), "a const");
                }
                _ => {}
            }
        }
        let anonymous = self.intern("_");
        let mut at = 0;
        while at < items.len() {
            let Item::AbstractSort(alias) = &mut items[at] else {
                at += 1;
                continue;
            };
            if matches!(alias.definition, TypeExpr::Variable { .. }) {
                at += 1;
                continue;
            }
            let alias_name = alias.name.last();
            let mut definition = std::mem::replace(&mut alias.definition, TypeExpr::EffectRow(Vec::new()));
            let mut written: Vec<(Symbol, Span)> = Vec::new();
            let mut refused: Vec<(Symbol, &'static str, Span)> = Vec::new();
            self.rewrite_type_variables(&mut definition, &mut |var, span| {
                if var == anonymous {
                    return None;
                }
                let param = declared_with.get(&var).copied().unwrap_or(var);
                if let Some(kind) = others.get(&param) {
                    refused.push((param, kind, span));
                    return None;
                }
                if !params.contains(&param) && !written.iter().any(|(p, _)| *p == param) {
                    written.push((param, span));
                }
                Some(param)
            });
            let Item::AbstractSort(alias) = &mut items[at] else {
                unreachable!("the item was an alias above")
            };
            alias.definition = definition;
            for (param, kind, span) in refused {
                let msg = format!(
                    "`?{}` in the definition of `{}` writes the sort's parameter `{}`, but the \
                     sort declares `{}` as {kind}; rename the variable",
                    self.symbols.local_name(param),
                    self.symbols.local_name(alias_name),
                    self.symbols.local_name(param),
                    self.symbols.local_name(param),
                );
                self.err_at_span(msg, span);
            }
            for (param, span) in written {
                params.push(param);
                let declaration = self.make_type_param_item(Name::simple(param, span), None, None, None, None, span);
                items.insert(at, declaration);
                at += 1;
            }
            at += 1;
        }
    }

    /// Each named variable written in `ty` — at any depth of an application, a tuple, an
    /// arrow or an effect row, not inside a value written in a type — replaced by the name
    /// `rename` gives for its name, or left where it gives none.
    fn rewrite_type_variables(
        &mut self,
        ty: &mut TypeExpr,
        rename: &mut impl FnMut(Symbol, Span) -> Option<Symbol>,
    ) {
        match ty {
            TypeExpr::Variable { term_id, fresh: false, .. } => {
                let Term::Var(Var::Global(v)) = self.terms.get(*term_id) else {
                    return;
                };
                let (var, span) = (v.name(), self.terms.span(*term_id));
                if let Some(param) = rename(var, span) {
                    *ty = TypeExpr::Simple(Name::simple(param, span));
                }
            }
            TypeExpr::Parameterized { bindings, .. } | TypeExpr::Member { bindings, .. } => {
                for b in bindings {
                    self.rewrite_type_variables(&mut b.bound, rename);
                }
            }
            TypeExpr::Tuple(fields) => {
                for (_, t) in fields {
                    self.rewrite_type_variables(t, rename);
                }
            }
            TypeExpr::Arrow {
                params,
                return_type,
                effects,
            } => {
                for (_, t) in params {
                    self.rewrite_type_variables(t, rename);
                }
                self.rewrite_type_variables(return_type, rename);
                for e in effects {
                    self.rewrite_type_variables(e, rename);
                }
            }
            TypeExpr::EffectAbsent(inner) => self.rewrite_type_variables(inner, rename),
            TypeExpr::EffectRow(elements) => {
                for e in elements {
                    self.rewrite_type_variables(e, rename);
                }
            }
            TypeExpr::EffectGuarded { label, .. } => self.rewrite_type_variables(label, rename),
            TypeExpr::Simple(_) | TypeExpr::Variable { .. } | TypeExpr::Denoted(_) => {}
        }
    }

    /// WI-451 (§5.4 non-rigid type-variable marker): desugar an enclosing sort
    /// type-param list `[F[T], A, B]` into marked body items.
    fn desugar_sort_type_param_list(&mut self, list: Node) -> Vec<Item> {
        self.children_by_kind(list, "sort_type_param")
            .into_iter()
            .map(|p| self.desugar_sort_type_param(p))
            .collect()
    }

    /// One enclosing type-param binder. A SIMPLE param `A` becomes `sort A = ?`
    /// (an `AbstractSort` whose definition is a fresh anonymous variable —
    /// byte-identical to the existing type-param form). A HIGHER-KINDED param
    /// `F[T]` becomes a `SortWithBody` marked `is_type_param: true` whose body
    /// holds its members (recursively desugared); the loader (WI-452) reads the
    /// marker to mint the carrier's backing var. A `= Default` keeps the default
    /// (proposal 069 §1.4), as the statement form's `default` tail does.
    fn desugar_sort_type_param(&mut self, node: Node) -> Item {
        let span = self.span(node);
        let name_sym = self
            .field(node, "name")
            .map(|n| self.intern(self.text(n)))
            .unwrap_or_else(|| self.intern("?"));
        let name = Name::simple(name_sym, span);

        // Higher-kinded `F[T]` carries its own member list → marked carrier; a simple
        // `A` → `sort A = ?`. Shares the IR construction with the WI-454 per-statement
        // binder via `make_type_param_item`.
        let members = self
            .child_by_kind(node, "sort_type_param_list")
            .map(|list| self.desugar_sort_type_param_list(list));
        let default = self.field(node, "default").map(|d| self.convert_type(d));
        self.make_type_param_item(name, members, default, None, None, span)
    }

    /// WI-454 (§5.4 surface sugar): a per-statement non-rigid type-variable binder
    /// — `sort ?X` (the `?x` logical-var marker as the binder name) or `sort [X]`
    /// (standalone bracket binder). Desugars to EXACTLY the IR the WI-451
    /// enclosing-list param produces (`desugar_sort_type_param`): a BARE binder →
    /// `sort X = ?` (an `AbstractSort` with a fresh anonymous var); a STRUCTURED
    /// binder `sort ?F { sort ?T }` / `sort [F] { sort [T] }` → a `SortWithBody`
    /// marked `is_type_param` whose body holds the (recursively converted) members.
    /// So `sort CpsMonad\n  sort [F] { sort [T] }\n  sort [A]\nend` is
    /// parse-IR-equivalent to `sort CpsMonad[F[T], A]`.
    fn convert_sort_binder(&mut self, node: Node) -> Option<Item> {
        let span = self.span(node);
        // Name: a `?X` marker (strip the leading `?`) or a bracket `[X]` identifier.
        let name = if let Some(m) = self.field(node, "marker") {
            let text = self.text(m).to_string();
            let stripped = text.strip_prefix('?').unwrap_or(&text);
            // A bare `sort ?` (anonymous marker, no name) binds nothing referenceable
            // — a loud error, not a silent `_` (the `?`-each-occurrence-distinct
            // semantics elsewhere has no meaning for a NAMED type-param declaration).
            if stripped.is_empty() {
                self.err(
                    "anonymous `sort ?` binder binds no referenceable type variable — \
                     give it a name (`sort ?X`)"
                        .to_string(),
                    node,
                );
                return None;
            }
            Name::simple(self.intern(stripped), span)
        } else if let Some(n) = self.field(node, "name") {
            Name::simple(self.intern(self.text(n)), self.span(n))
        } else {
            self.err("sort binder is missing a name".to_string(), node);
            return None;
        };

        // A structured binder carries its (binder-only, grammar-enforced) members in
        // a brace body — `Some(members)` mints the `is_type_param`-marked carrier; a
        // bare binder (`None`) is the simple `sort X = ?` form.
        let members = self.child_by_kind(node, "sort_binder_body").map(|body| {
            let mut items = Vec::new();
            let mut cursor = body.walk();
            for child in body.named_children(&mut cursor) {
                items.extend(self.convert_items_at(child, ItemOwner::Sort));
            }
            items
        });
        let (visibility, meta) = self.convert_declaration_attributes(node, HostClaimSite::Refused("a type parameter"));
        Some(self.make_type_param_item(name, members, None, visibility, meta, span))
    }

    /// Construct a non-rigid type-parameter `Item` — the SHARED desugar target of
    /// the WI-451 enclosing-list param (`desugar_sort_type_param`) and the WI-454
    /// per-statement binder (`convert_sort_binder`), so the two surface spellings
    /// cannot drift in the IR they produce. `Some(members)` → a higher-kinded
    /// carrier `F[…]`: a `SortWithBody` MARKED `is_type_param` whose body holds the
    /// (already-desugared) members. `None` → a simple param: `sort X = ?` (an
    /// `AbstractSort` with a fresh `?`). The loader (WI-452) reads the marker to mint
    /// the carrier's backing var.
    fn make_type_param_item(
        &mut self,
        name: Name,
        members: Option<Vec<Item>>,
        default: Option<TypeExpr>,
        visibility: Option<Visibility>,
        meta: Option<MetaBlock>,
        span: Span,
    ) -> Item {
        match members {
            Some(items) => Item::SortWithBody(SortWithBody {
                kind: SortDeclKind::Sort,
                is_type_param: true,
                default,
                visibility,
                name,
                descriptions: Vec::new(),
                imports: Vec::new(),
                items,
                meta,
                span,
            }),
            None => Item::AbstractSort(AbstractSort {
                visibility,
                name,
                definition: self.fresh_anon_type_var(span),
                default,
                descriptions: Vec::new(),
                meta,
                span,
            }),
        }
    }

    /// A fresh anonymous type variable — the `?` an unspecified `sort X = ?`
    /// carries (a `Term::Var(Global)` wrapped in `TypeExpr::Variable`). Shared by
    /// `convert_abstract_sort`'s and `convert_effects_sort_item`'s missing-`=`
    /// fallbacks and the WI-451 type-param desugar, which all produce this IR.
    fn fresh_anon_type_var(&mut self, span: Span) -> TypeExpr {
        let sym = self.intern("_");
        let vid = crate::kb::term::VarId::new(self.next_var, sym);
        self.next_var += 1;
        let tid = self.terms.alloc(Term::Var(Var::Global(vid)), span);
        TypeExpr::Variable {
            term_id: tid,
            descriptions: Vec::new(),
            fresh: true,
        }
    }

    fn convert_field_decl(&mut self, node: Node) -> FieldDecl {
        let name_node = self.field(node, "name");
        let name = name_node
            .map(|n| self.intern(self.text(n)))
            .unwrap_or_else(|| self.intern("?"));

        let ty = self
            .field(node, "type")
            .map(|t| self.convert_type(t))
            .unwrap_or_else(|| {
                let sym = self.intern("?");
                TypeExpr::Simple(Name::simple(sym, self.span(node)))
            });

        FieldDecl { name, ty }
    }

    // ── Rule ────────────────────────────────────────────────────

    fn convert_rule(&mut self, node: Node) -> Option<Rule> {
        self.reset_var_scope();
        let span = self.span(node);

        let label = self.field(node, "label").map(|n| self.convert_name(n));

        let heads = self
            .field(node, "heads")
            .map(|h| self.convert_rule_heads(h))
            .unwrap_or_else(|| vec![RuleHead::Bottom]);

        let body = self.field(node, "body").map(|b| self.convert_rule_body(b));

        // EVERY RULE HAS A DESCRIPTION TARGET: its label — written, or generated below
        // for a rule that stores a clause (WI-20261121-MVQP8) — or, for a body-less 061
        // declaration, the predicate it declares (WI-20260830-VFAKK).
        let descriptions = self.declaration_descriptions(node);

        let meta = self.convert_clause_meta_block(node, "a rule");

        // WI-1129: decided HERE — at the last point where the heads AND the `@[simp]`
        // tag are both in hand. All three `Rule` producers call it (this one,
        // `convert_rule_entry`, `convert_proof_step`), so no rule shape gets a
        // hardcoded "no capture" that would let a marker through unread.
        let head_captures = self.claim_rule_head_captures(&heads, &meta);

        let mut rule = Rule {
            label,
            descriptions,
            heads,
            head_captures,
            body,
            meta,
            provision: None,
            span,
        };
        rule.label = self.label_of_rule(&rule, node);
        self.snapshot_rule_var_scope(&rule.label);
        Some(rule)
    }

    /// WI-1129 (proposal 056 §2.3) — decide, per head, where this rule's VARIADIC
    /// CAPTURE sits, and CLAIM the `...?args` markers it accounts for off
    /// [`Self::pending_rest_args`].
    ///
    /// The sanctioned position is exactly one: the LAST POSITIONAL argument of a
    /// `@[simp]` equation head's LEFT-HAND SIDE. That is 056 §2.3's whole surface —
    /// the capture exists so a compile-time macro can read the leftover named
    /// arguments AS SYNTAX, and the `@[simp]` engine is the only thing that ever
    /// hands a rule head its argument occurrences. Everywhere else the marker has no
    /// reader, so it is refused: at a specific site here when the head is otherwise
    /// a lowering (a second `...`, a non-trailing one, a rule with no `@[simp]` tag),
    /// and by [`Self::refuse_stray_rest_args`] for the positions this never inspects
    /// (an operation body, a rule body goal, the equation's RHS, a nested argument).
    ///
    /// A malformed head is claimed but records NO capture — the operation face's
    /// `capture_ok` discipline (kb/load.rs), for its reason: a capture entry on a
    /// rule whose shape was already refused would fold arguments at every redex that
    /// matches its functor and bury the real diagnostic under the consequences.
    /// COUPLED TO §2.1's HEAD REBUILD, and the coupling is a POSITIONAL INDEX
    /// (WI-20260910-7NBZX, raised by /code-review). What this records is an index into
    /// the head's PARSE `pos_args`, while `Loader::rule_head_written_columns` splices
    /// each sigil-free parameter into that list as a column — so on a head that has
    /// both, `rule f(?x, k: Int64, ...?args) <=> … @[simp]`, the capture sits at parse
    /// index 1 and at KB index 2.
    ///
    /// NOT REACHABLE TODAY, and the reason is a NEIGHBOUR'S guard rather than anything
    /// here: `fold_capture_redex` declines any rule with a non-empty `rule_type_bounds`
    /// (`simp_rewrite.rs`), and a parameter always installs one — MEASURED, `?k: Int64`
    /// and `k: Int64` both answer 5 where the untyped `k: ?k` answers 517, i.e. both
    /// spellings REFUSE alike. WIDENING THAT EXCLUSION IS WHAT MAKES THIS LIVE: the fold
    /// would then read the wrong slot rather than decline, so re-derive the index from
    /// the built head before relaxing it.
    fn claim_rule_head_captures(
        &mut self,
        heads: &[RuleHead],
        meta: &Option<MetaBlock>,
    ) -> Vec<Option<usize>> {
        // No `...` anywhere in the file so far ⇒ nothing to decide. Keeps the scan
        // off every one of the thousands of ordinary rules.
        if self.pending_rest_args.is_empty() {
            return vec![None; heads.len()];
        }
        let simp_sym = self.intern("simp");
        let is_simp = meta.as_ref().is_some_and(|m| {
            m.entries
                .iter()
                .any(|e| e.key.segments.as_slice() == [simp_sym])
        });
        let mut captures = Vec::with_capacity(heads.len());
        for head in heads {
            captures.push(self.claim_one_head_capture(head, is_simp));
        }
        captures
    }

    /// One head's verdict for [`Self::claim_rule_head_captures`].
    fn claim_one_head_capture(&mut self, head: &RuleHead, is_simp: bool) -> Option<usize> {
        let RuleHead::Term(tid) = head else {
            return None;
        };
        // The equation's LHS. A head that is not an equation at all (`rule fix(?r,
        // ...?args)`) leaves its marker pending, so the stray sweep reports it with
        // the one message that names the whole rule.
        let lhs = self.equation_lhs(*tid)?;
        let Term::Fn { pos_args, .. } = self.terms.get(lhs) else {
            return None;
        };
        let pos_args = pos_args.clone();
        let rest_at: Vec<usize> = pos_args
            .iter()
            .enumerate()
            .filter(|(_, a)| self.is_pending_rest(**a))
            .map(|(i, _)| i)
            .collect();
        let &at = rest_at.first()?;
        // Claimed from here on: every path below has said its own piece about these
        // markers, so leaving one pending would report it twice in two vocabularies.
        for &i in &rest_at {
            self.claim_rest(pos_args[i]);
        }
        let span = self.terms.span(pos_args[at]);
        if !is_simp {
            self.err_at_span(
                "a `...` variadic capture in a rule head needs the `@[simp]` tag: the capture \
                 binds the leftover named arguments as an occurrence for a COMPILE-TIME macro \
                 to read (proposal 056 §2.3), and only a `@[simp]` equation is expanded at \
                 compile time",
                span,
            );
            return None;
        }
        if rest_at.len() > 1 {
            self.err_at_span(
                "at most one variadic capture (`...`) is allowed in a rule head — a second one \
                 has no residue left to collect",
                span,
            );
            return None;
        }
        if at + 1 != pos_args.len() {
            self.err_at_span(
                "a variadic capture (`...`) must be the LAST positional argument of a rule head \
                 — the capture IS the residue, so nothing can be matched after it",
                span,
            );
            return None;
        }
        Some(at)
    }

    /// The left operand of an equality-connective head (`f(…) <=> g(…)`, `f(…) = g(…)`,
    /// `f(…) === g(…)`), or `None` for any other head shape — a bare atom has no LHS.
    ///
    /// IT ASKS THE **SHAPE** QUESTION, so it matches through
    /// [`super::pratt::is_equality_family_functor`] and NOT through
    /// `is_equation_functor`: "where do this head's operands sit" answers the same for
    /// every family member, including the ones that define nothing. Whether the head
    /// DEFINES is a different question, decided at load, and this reader must not
    /// borrow its answer.
    ///
    /// IT WAS THE NARROW PREDICATE UNTIL WI-888, and that is exactly the WI-1090 defect
    /// one reader over — the ticket that split `collect_rule_tvar_names` off
    /// `parse_equation_lhs` for this reason recorded it, and narrowing the list again
    /// walked a second reader into it. `claim_rule_head_captures` is passed only
    /// `heads` and `meta`, never the body, so with `eq` gone from the defining list
    /// BOTH bodyless and GUARDED `=` heads stopped claiming their `...?args`:
    ///
    /// * `rule f(?x, ...?args) = rhs @[simp]` — refused by WI-888 anyway, but it died at
    ///   PARSE with `refuse_stray_rest_args` saying the capture "may appear only as the
    ///   LAST positional argument of a `@[simp]` rule head's left-hand side", which is
    ///   where the author had put it. `parse` failing means the load never runs, so the
    ///   substitute-naming refusal WI-888 owes the author was never reached.
    /// * `rule f(?x, ...?args) = rhs :- guard @[simp]` — a GUARDED equation, which
    ///   WI-888 deliberately leaves spelled `=`, became a hard parse error.
    ///
    /// Reading the family closes the `===` case too, which had the same defect before
    /// WI-888 and no ticket. Claiming a capture on a head the loader then refuses costs
    /// nothing: both refusals return before any rule is asserted, so no capture is ever
    /// installed on one.
    fn equation_lhs(&self, tid: ParseTermId) -> Option<ParseTermId> {
        let Term::Fn {
            functor, pos_args, ..
        } = self.terms.get(tid)
        else {
            return None;
        };
        if pos_args.len() == 2
            && super::pratt::is_equality_family_functor(self.symbols.local_name(*functor))
        {
            Some(pos_args[0])
        } else {
            None
        }
    }

    fn is_pending_rest(&self, tid: ParseTermId) -> bool {
        self.pending_rest_args.iter().any(|(t, _)| *t == tid)
    }

    fn claim_rest(&mut self, tid: ParseTermId) {
        self.pending_rest_args.retain(|(t, _)| *t != tid);
    }

    /// WI-1129 (proposal 056 §2.3): every `...?args` the file wrote where no reader
    /// exists. Run once, after the whole file has converted, so it sees exactly what
    /// [`Self::claim_rule_head_captures`] did not take.
    ///
    /// The marker parses in any call (`fn_term` is one production for a rule head and
    /// an operation-body call alike), and it MEANS something in exactly one of them.
    /// Silently ignoring the rest — which is what dropping the mark would do — turns
    /// `f(...?x)` into an ordinary call on `?x`: it would load, run, and quietly bind
    /// nothing, which is the reading a `...` was written to avoid.
    fn refuse_stray_rest_args(&mut self) {
        for (_, span) in std::mem::take(&mut self.pending_rest_args) {
            self.err_at_span(
                "a `...` variadic capture may appear only as the LAST positional argument of a \
                 `@[simp]` rule head's left-hand side (proposal 056 §2.3) — an operation's own \
                 capture parameter is written `...name: R` in its declaration (§2.1)",
                span,
            );
        }
    }

    /// Save the current `var_scope` keyed by the rule's label so a
    /// subsequent `convert_proof` for the same target can restore
    /// the parent rule's variable identities. Single-segment labels
    /// only — multi-segment names aren't proof targets.
    fn snapshot_rule_var_scope(&mut self, label: &Option<Name>) {
        if let Some(label_name) = label {
            if label_name.segments.len() == 1 {
                self.rule_var_scopes
                    .insert(label_name.segments[0], self.var_scope.clone());
            }
        }
    }

    /// A CONCLUSION may not be a bare data literal: it denotes a VALUE, and a value
    /// is not a proposition (spec §"A head is an atom"). Returns whether `node` was
    /// refused, so a caller can drop it. Only the conclusion AS WRITTEN is judged —
    /// a literal inside it (`p(42)`, `f(?x) <=> 42`) is ordinary data.
    ///
    /// ONE OWNER for the TWO producers of a conclusion, because a fact IS a rule with
    /// an empty body: `convert_rule_heads` and `convert_fact`. `fact 42` reached
    /// `assert_fact` unguarded until WI-893, which is the same junk-entry outcome on
    /// the surface a user is likelier to hand-write.
    ///
    /// It is also what makes the grammar's `prec.dynamic` bias EXACT rather than
    /// arbitrary tie-breaking (WI-893, `grammar.js` `rule_entry`): the reading that
    /// bias discards — a next entry headed by a `collection_literal` — is one this
    /// refuses outright, so nothing expressible is lost by preferring the other.
    fn reject_literal_conclusion(&mut self, node: Node, position: &str) -> bool {
        if !is_data_literal_kind(node.kind()) {
            return false;
        }
        self.err(
            &format!(
                "a {position} must be an atom, not a bare literal \
                      (a value is not a proposition)"
            ),
            node,
        );
        true
    }

    /// Convert a `rule_heads` CST node into a list of head terms.
    /// `rule_heads ::= '⊥' | term (',' term)*` per proposal 032 — the
    /// `⊥` arm has no named children (the symbol is an anonymous
    /// token), so a zero-named-child count uniquely identifies denial.
    fn convert_rule_heads(&mut self, node: Node) -> Vec<RuleHead> {
        if node.named_child_count() == 0 {
            return vec![RuleHead::Bottom];
        }
        let mut cursor = node.walk();
        node.named_children(&mut cursor)
            .filter(|c| is_term_kind(c.kind()))
            .filter_map(|c| {
                // `let_binding` (proposal 049) and `cut` (proposal 033.1 / WI-568)
                // are body control that the shared `_goal` grammar admits here and
                // a CONCLUSION cannot be.
                let kind = c.kind();
                if kind == "let_binding" {
                    self.err("`let` binding is not allowed in a rule head", c);
                    None
                } else if kind == "cut" {
                    self.err("cut `!` is not allowed in a rule head", c);
                    None
                } else if self.reject_literal_conclusion(c, "rule head") {
                    None
                } else {
                    Some(RuleHead::Term(self.convert_term(c)))
                }
            })
            .collect()
    }

    /// Proposal 060.1 §8.6 — a requirement written with the `require` keyword. `require
    /// WeakOrd[A]` is the guard `WeakOrd[A]`, the same term; `require up: WeakOrd[A]` is that
    /// guard under the name `up` ([`SimpleTermStore::require_goal`]). `require[X]` written
    /// as a goal reads as the keyword before a one-element list; it is the removed form
    /// (§5) and refused as [`Self::refuse_removed_requirement_forms`] refuses it.
    fn convert_require_goal(&mut self, node: Node) -> ParseTermId {
        let span = self.span(node);
        let Some(requirement) = self.field(node, "requirement") else {
            self.err("`require` with no requirement after it", node);
            return self.alloc_bottom(span);
        };
        let binder = self.field(node, "binder");
        if requirement.kind() == "collection_literal" {
            let mut cursor = requirement.walk();
            let elements: Vec<Node> = requirement.named_children(&mut cursor).collect();
            if let ([_], None) = (elements.as_slice(), binder) {
                self.refuse_removed_requirement_form(span);
                return self.alloc_bottom(span);
            }
        }
        let tid = self.convert_term(requirement);
        let name = binder.map(|b| self.intern(self.text(b)));
        self.terms.set_require_goal(tid, name);
        tid
    }

    /// proposal 049: lower a goal-position `let ?v = expr` to `unify(?v, expr)` — the same
    /// IR pratt builds for `?v <=> expr`. The bound var is a `variable_term`; the value is
    /// a `_term`. A malformed binding (a missing field) is a loud error.
    ///
    /// IT NAMES [`pratt::UNIFY_FUNCTOR`] RATHER THAN SPELLING `"unify"`, and "the same IR
    /// pratt builds" is why: the doc above has said that since proposal 049, and while
    /// this site held its own string literal the claim was maintained by coincidence.
    /// WI-909 broke the coincidence by giving the constant an address: the tier row that
    /// had been answering the short name went with it, so a goal-position `let` minted a
    /// name that resolves through no rung.
    ///
    /// THE BREAK IS LOUD AT THE USE SITE and silent everywhere else, which is the
    /// distinction worth keeping. WI-1034's rule-body-goal check catches it — MEASURED,
    /// backing this site out gives "rule-body goal `unify` names nothing: … this goal can
    /// NEVER match" — because a `let` lowers to a GOAL, which is the one position that
    /// backstop covers. What had no instrument was the CHANGE:
    /// `parse_let_binding_desugars_to_unify` compared this site's spelling against a
    /// literal of its own, so both sides were the same stale string and it stayed green;
    /// and no `.anthill` file in the corpus writes a goal-position `let`, so the suite
    /// never reached the loud error either.
    fn convert_let_binding(&mut self, node: Node) -> ParseTermId {
        let span = self.span(node);
        let var = self.field(node, "var").map(|n| self.convert_term(n));
        let value = self.field(node, "value").map(|n| self.convert_term(n));
        match (var, value) {
            (Some(v), Some(e)) => {
                self.alloc_fn_term(pratt::UNIFY_FUNCTOR, SmallVec::from_slice(&[v, e]), span)
            }
            _ => {
                self.err("malformed `let` binding (expected `let ?v = expr`)", node);
                self.alloc_fn_term(pratt::UNIFY_FUNCTOR, SmallVec::new(), span)
            }
        }
    }

    // ── Operation ───────────────────────────────────────────────

    fn convert_operation(&mut self, node: Node) -> Option<Operation> {
        self.reset_var_scope();
        let span = self.span(node);
        let name_node = self.field(node, "name")?;
        let name = self.convert_name(name_node);

        // WI-1070: the operation's OWN `{< … >}` blocks. `fields_by_name` takes DIRECT
        // children only, so this is exactly the leading repeat — a description on a
        // parameter's variable, or on a nested declaration, is that node's own field
        // and is not swept up here. Read in `convert_operation` rather than in the two
        // callers because `operation_entry` shares this converter (see
        // `convert_operation_block`), so both spellings are covered once.
        let descriptions = self.declaration_descriptions(node);

        // `mut`: a NAMED requirement slot in a `requires` clause is a type parameter
        // too (WI-840 / 058 §4.7), appended by `convert_requires_body` below.
        let mut type_params = self.convert_operation_type_params(node);

        let params = self
            .children_by_kind(node, "param")
            .into_iter()
            .map(|p| self.convert_param(p))
            .collect();

        let return_type = self
            .field(node, "return_type")
            .map(|t| self.convert_type(t))
            .unwrap_or_else(|| {
                let sym = self.intern("Void");
                TypeExpr::Simple(Name::simple(sym, span))
            });

        let mut requires: Vec<Vec<ContractGoal>> = Vec::new();
        let mut ensures: Vec<Vec<ContractGoal>> = Vec::new();
        let mut effects = Vec::new();

        for clause in self.children_by_kind(node, "operation_clause") {
            let mut cursor = clause.walk();
            for child in clause.named_children(&mut cursor) {
                match child.kind() {
                    "requires_clause" => {
                        if let Some(body) = self.child_by_kind(child, "requires_body") {
                            let base: usize = requires.iter().map(Vec::len).sum();
                            let goals = self.convert_requires_body(body, &mut type_params, base);
                            requires.push(goals);
                        }
                    }
                    "ensures_clause" => {
                        if let Some(body) = self.child_by_kind(child, "rule_body") {
                            // The rule-body walk, with each goal's written span kept: no
                            // binder is reachable in a `rule_body`, so no slot is minted.
                            ensures.push(self.convert_requires_body(body, &mut Vec::new(), 0));
                        }
                    }
                    "effects_clause" => {
                        let mut cursor2 = child.walk();
                        for type_child in child.named_children(&mut cursor2) {
                            self.convert_effect_into(type_child, &mut effects);
                        }
                    }
                    _ => {}
                }
            }
        }

        let body = self.field(node, "body").map(|b| self.convert_expr_body(b));
        // WI-087 / WI-20260915-G9EA9: the operation's ONE block, trailing the
        // declaration like every other declaration's. The `meta [...]` clause is gone,
        // and with it the two-spelling merge that let a clause silently shadow a
        // trailing block.
        let (visibility, meta) = self.convert_declaration_attributes(node, HostClaimSite::Operation);

        Some(Operation {
            visibility,
            name,
            type_params,
            params,
            return_type,
            requires,
            ensures,
            effects,
            body,
            descriptions,
            meta,
            provision: None,
            span,
        })
    }

    /// Convert a `const_declaration` CST node (proposal 039 / WI-084). Mirrors
    /// `convert_operation`'s description / visibility / optional-body handling,
    /// minus the operation-only machinery (params, type-params, clauses). The
    /// `type` field is mandatory in the grammar; a missing one means a parse
    /// error already occurred, so `?` bails (no silent default).
    fn convert_const(&mut self, node: Node) -> Option<Const> {
        self.reset_var_scope();
        let span = self.span(node);
        let name = self.field(node, "name").map(|n| self.convert_name(n))?;
        let ty = self.field(node, "type").map(|t| self.convert_type(t))?;
        let value = self.field(node, "value").map(|v| self.convert_expr_body(v));
        // WI-1070 — the same read as `convert_operation`'s, for the same reason.
        let descriptions = self.declaration_descriptions(node);
        let (visibility, meta) = self.convert_declaration_attributes(node, HostClaimSite::Refused("a const"));
        Some(Const {
            visibility,
            name,
            ty,
            value,
            descriptions,
            meta,
            span,
        })
    }

    fn convert_operation_type_params(&mut self, node: Node) -> Vec<TypeParam> {
        let Some(list) = self.child_by_kind(node, "operation_type_param_list") else {
            return Vec::new();
        };
        self.children_by_kind(list, "operation_type_param")
            .into_iter()
            .map(|p| self.convert_operation_type_param(p))
            .collect()
    }

    /// One parameter of an operation's `[…]` bracket, with the DEFAULT its declaration
    /// may give it (`operation foo[T = Int64](…)`, proposal 069 §1.3): the converted type,
    /// so every reader — the loader, a generator working from the parsed file, a
    /// diagnostic quoting the default — reads the type and never the CST text, whose
    /// interior comments and line breaks are trivia (WI-951, carried to WI-20261023-GBH5F).
    /// WI-850 refused the form here until stage 2 gave it a meaning.
    fn convert_operation_type_param(&mut self, node: Node) -> TypeParam {
        let span = self.span(node);
        let written_name = self
            .field(node, "name")
            .map(|n| self.text(n))
            .unwrap_or("?");
        let name = self.intern(written_name);
        // `[T = ?]` is the bare `T` (proposal 042's explicit form; user, 2026-10-24): a
        // parameter with no default, not one whose default is a variable. Read off the
        // `variable` token, so a described hole (`? {< … >}?`) is one too.
        let default = self
            .field(node, "default")
            .filter(|d| {
                !(d.kind() == "variable_term"
                    && self.child_by_kind(*d, "variable").is_some_and(|v| self.text(v) == "?"))
            })
            .map(|d| self.convert_type(d));
        // Proposal 074 stage 8 (H2): `F[T]` — the member names, one level deep. A member of
        // its own kind (`F[G[T]]`) and a member's default are refused here, LOUD: nothing
        // reads either for an operation's parameter, and dropped they would load as
        // something the author did not write.
        let mut members: Vec<(Symbol, Span)> = Vec::new();
        let member_list = self.child_by_kind(node, "sort_type_param_list");
        if let Some(list) = member_list {
            for m in self.children_by_kind(list, "sort_type_param") {
                if self.child_by_kind(m, "sort_type_param_list").is_some() {
                    self.err(
                        format!(
                            "operation type parameter `{written_name}`: a parameter of a \
                             higher-kinded parameter is a type, not a constructor of its own"
                        ),
                        m,
                    );
                    continue;
                }
                if self.field(m, "default").is_some() {
                    self.err(
                        format!(
                            "operation type parameter `{written_name}`: a parameter of a \
                             higher-kinded parameter declares no default"
                        ),
                        m,
                    );
                    continue;
                }
                if let Some(n) = self.field(m, "name") {
                    let member = self.intern(self.text(n));
                    members.push((member, self.span(n)));
                }
            }
            // …and so is a default of the parameter itself (found by /code-review): read as
            // a type, `F[T] = Option` was refused for leaving a slot open, which is what a
            // constructor does; no reader takes a constructor as a default yet.
            if let Some(d) = self.field(node, "default").filter(|_| default.is_some()) {
                self.err(
                    format!(
                        "operation type parameter `{written_name}`: a higher-kinded parameter \
                         declares no default"
                    ),
                    d,
                );
            }
        }
        let default = default.filter(|_| member_list.is_none());
        // WI-840: a bracket-declared parameter names no requirement slot; only the
        // `requires <name>: Spec[…]` binder does (`convert_requires_body`).
        TypeParam {
            name,
            span,
            members,
            default,
            requirement_slot: None,
        }
    }

    fn convert_param(&mut self, node: Node) -> Param {
        let name = self
            .field(node, "name")
            .map(|n| self.intern(self.text(n)))
            .unwrap_or_else(|| self.intern("?"));

        let ty = self
            .field(node, "type")
            .map(|t| self.convert_type(t))
            .unwrap_or_else(|| {
                let sym = self.intern("?");
                TypeExpr::Simple(Name::simple(sym, self.span(node)))
            });

        // WI-727: the `...` variadic-capture marker (grammar `rest` field).
        let rest = self.field(node, "rest").is_some();

        // Proposal 069 §1.1: the value a call takes for this parameter when it leaves
        // the parameter out.
        let default = self.field(node, "default").map(|d| self.convert_expr_body(d));

        Param {
            name,
            ty,
            rest,
            default,
            span: self.span(node),
        }
    }

    // ── Requires declaration ──────────────────────────────────────

    fn convert_requires_decl(&mut self, node: Node) -> Option<RequiresDecl> {
        let span = self.span(node);
        let type_expr = self.field(node, "type").map(|t| self.convert_type(t))?;
        let binder = self.field(node, "binder").map(|b| self.convert_name(b));
        Some(RequiresDecl {
            binder,
            type_expr,
            span,
        })
    }

    /// WI-840 (proposal 058 §4.7): a sort/namespace-level `requires` item, desugared.
    ///
    /// The ANONYMOUS form is one item, as before. The NAMED form `requires O: Ord[T]`
    /// is TWO — `sort O = ?` in front of the requirement — because a named slot IS a
    /// type parameter, and going through `AbstractSort` is what makes it one
    /// everywhere at once: `scan_items_pass1` defines `O` in the sort's scope and
    /// registers it via `add_type_param` (so `Box[E = …, O = …]` is addressable and
    /// `check_sort_type_args` accepts it), `load_abstract_sort` mints its backing
    /// `SortAlias` var, and `SortInfo.params` lists it. Nothing downstream needs to
    /// know the parameter came from a `requires`.
    ///
    /// The same shape as WI-320's `effects E = T` desugar (`convert_effects_sort_item`,
    /// which fans out to `AbstractSort` + `RequiresDecl` for the same reason), and
    /// spliced at the item's own position so declaration ORDER is the source's —
    /// positional sort bindings (`SortedSet[String, ByLength]`) read it.
    ///
    /// A DOTTED binder cannot arrive (the grammar's binder is a single `identifier`),
    /// so the parameter's name is always the one segment written.
    fn convert_requires_items(&mut self, node: Node, owner: ItemOwner) -> Vec<Item> {
        if let Some(goal) = self.field(node, "goal") {
            return self.convert_sort_goal(node, goal, owner).into_iter().collect();
        }
        let Some(mut decl) = self.convert_requires_decl(node) else {
            return Vec::new();
        };
        let Some(binder) = decl.binder.clone() else {
            return vec![Item::RequiresDecl(decl)];
        };
        // A binder outside a SORT has nothing to parameterize, and the verdict is
        // decidable from the surface alone — so it is taken HERE, the WI-850 rule.
        // At load it would be a refusal only; `generate_rust` takes a `&ParsedFile`
        // and never loads a KB, so the spliced `AbstractSort` reached codegen and
        // MATERIALIZED a host artifact (`struct O;`) from a declaration the language
        // rejects. Strip the binder rather than the requirement: the requirement
        // itself is well-formed, and the recorded error already fails the load.
        if owner == ItemOwner::NotASort {
            let name = self.text(node).to_owned();
            self.err(
                format!(
                    "named requirement slot `{name}`: a name is only meaningful on a \
                     SORT — naming a slot makes it a type PARAMETER of the sort that \
                     declares it (proposal 058 §4.7), which is how the chosen witness \
                     enters the type (`SortedSet[T = String, O = ByLength]`), and a \
                     namespace has no parameters to add it to. Drop the name \
                     (`requires …`), or move the declaration into a sort"
                ),
                node,
            );
            decl.binder = None;
            return vec![Item::RequiresDecl(decl)];
        }
        let param = AbstractSort {
            visibility: None,
            name: binder,
            definition: self.fresh_anon_type_var(decl.span),
            default: None,
            descriptions: Vec::new(),
            meta: None,
            span: decl.span,
        };
        vec![Item::AbstractSort(param), Item::RequiresDecl(decl)]
    }

    /// Proposal 062: `requires <goal>` — a goal over the enclosing sort's type
    /// parameters. Refused outside a sort, where there are no parameters for it to be
    /// over and so no instance it could be checked at.
    fn convert_sort_goal(&mut self, node: Node, goal: Node, owner: ItemOwner) -> Option<Item> {
        if owner == ItemOwner::NotASort {
            let text = self.text(node).to_owned();
            self.err(
                format!(
                    "`{text}`: a goal after `requires` is a sort's — it constrains the \
                     sort's type parameters, and every instance of the sort must satisfy \
                     it — so it is declared in the sort's own body, and a namespace's body, \
                     a secondary entry of the sort included, declares none. Move it into \
                     the sort whose parameters it names"
                ),
                node,
            );
            return None;
        }
        Some(Item::SortGoal(SortGoalDecl {
            goal: self.convert_term(goal),
            span: self.span(node),
        }))
    }

    // ── Sugar: entity, fact, constraint ─────────────────────────

    fn convert_entity(&mut self, node: Node) -> Option<Entity> {
        let name = self.field(node, "name").map(|n| self.convert_name(n))?;
        let span = self.span(node);
        let descriptions = self.declaration_descriptions(node);

        // WI-808: an entity's field names must be DISTINCT, checked here because this is
        // where they are declared and the only place with a node to point at. Built in a
        // loop rather than `.map().collect()` so the check runs against the fields already
        // collected — one place a field is added, so a later branch cannot add one that
        // skips the check (the lockstep failure a parallel vector invited in WI-805).
        let mut fields: Vec<FieldDecl> = Vec::new();
        for f in self.children_by_kind(node, "field_decl") {
            let decl = self.convert_field_decl(f);
            // Point at the field's NAME when the grammar gave us one, so the error marks
            // the offending field rather than the whole declaration.
            let at = self.field(f, "name").unwrap_or(f);
            self.check_label_unique(
                "entity field",
                ENTITY_FIELDS_DISTINCT,
                fields.iter().map(|d: &FieldDecl| d.name),
                decl.name,
                at,
            );
            fields.push(decl);
        }

        let (visibility, meta) = self.convert_declaration_attributes(node, HostClaimSite::Refused("an entity"));

        Some(Entity {
            visibility,
            name,
            fields,
            descriptions,
            meta,
            span,
        })
    }

    fn convert_fact(&mut self, node: Node) -> Option<Fact> {
        let span = self.span(node);
        let descriptions = self.declaration_descriptions(node);
        let term_node = self.field(node, "term")?;
        // A fact IS a rule with an empty body, so its term is a conclusion.
        if self.reject_literal_conclusion(term_node, "fact") {
            return None;
        }
        let term = self.convert_term(term_node);
        let meta = self.convert_clause_meta_block(node, "a fact");
        // WI-20261121-MVQP8 — a fact is written with no label, so it takes the generated
        // one. Its canonical form is `rule term :- true`'s (§6.1): the two spellings are
        // one clause, with one label.
        let name = self.head_label_name(Some(term), "fact");
        let label = self.generated_label(
            name,
            &[
                ClausePart::Token("rule"),
                ClausePart::Node(term_node),
                ClausePart::Token(":-"),
                ClausePart::Token("true"),
            ],
            span,
        );
        Some(Fact {
            label,
            descriptions,
            term,
            meta,
            span,
        })
    }

    fn convert_constraint(&mut self, node: Node) -> Option<Constraint> {
        self.reset_var_scope();
        let span = self.span(node);
        let written_label = self.field(node, "label").map(|n| self.convert_name(n));
        let descriptions = self.declaration_descriptions(node);
        // `head` resolves the `_constraint_body` choice: a `quantified_constraint`
        // / `aggregation_constraint` node, or a `rule_body` for the plain denial
        // form (whose `:- guard` is hoisted to this `constraint_declaration` node).
        let head_node = self.field(node, "head")?;
        let body = match head_node.kind() {
            "quantified_constraint" => self.convert_quantified(head_node)?,
            "aggregation_constraint" => self.convert_aggregation(head_node)?,
            _ => {
                let head = self.convert_rule_body(head_node);
                let guard = self.field(node, "guard").map(|b| self.convert_rule_body(b));
                // WI-023: the `head -: conclusion` implication form is parsed but
                // not yet lowered/enforced — reject loudly rather than silently
                // dropping the conclusion.
                if self.field(node, "conclusion").is_some() {
                    self.err(
                        "constraint implication form `head -: conclusion` is not yet \
                         supported (use `:- guard`)",
                        node,
                    );
                }
                ConstraintBody::Denial { head, guard }
            }
        };
        let meta = self.convert_clause_meta_block(node, "a constraint");
        // WI-20261121-MVQP8 — a constraint written without a label takes the generated
        // one, as a rule does: the predicate its invariant states (for a quantified form,
        // its innermost consequent's), and a hash of its content. Its `@[…]` block is then
        // keyed by that name, as a written label's is (§7).
        let label = match written_label {
            Some(label) => label,
            None => {
                let name = self.head_label_name(constraint_head_goal(&body), "constraint");
                let mut parts = vec![ClausePart::Token("constraint"), ClausePart::Node(head_node)];
                if let Some(g) = self.field(node, "guard") {
                    parts.push(ClausePart::Token(":-"));
                    parts.push(ClausePart::Node(g));
                }
                self.generated_label(name, &parts, span)
            }
        };
        Some(Constraint {
            label,
            descriptions,
            body,
            meta,
            span,
        })
    }

    fn convert_quantified(&mut self, node: Node) -> Option<ConstraintBody> {
        let quantifier = match self.field(node, "quantifier").map(|n| self.text(n)) {
            Some("forall") => Quantifier::Forall,
            Some("some") => Quantifier::Some,
            Some("one") => Quantifier::One,
            Some("lone") => Quantifier::Lone,
            Some("no") => Quantifier::No,
            _ => return None,
        };
        // Two binder shapes (grammar): `?x: cond` and `?x`. The binder is opened over the
        // condition and the body as a quantifier's is (WI-20261115-JY1XE), so a quantifier
        // inside them cannot bind its name again — sharing its variable, an inner binding of
        // `?x` would read as the condition writing it (WI-20261202-Q6WV3).
        let var_node = self.field(node, "var");
        let var = var_node.map(|n| self.variable_name(n)).unwrap_or_default();
        let opened = match var_node {
            Some(v) => self.open_quantifier_binders(&[v], node, BinderScope::Body),
            None => Vec::new(),
        };
        let condition = self.field(node, "condition").map(|b| QuantifierCondition {
            text: self.one_line_text(b),
            goals: self.convert_rule_body(b),
            span: self.span(b),
        });
        let body_node = self.field(node, "body")?;
        // WI-023: a `:- guard` / `-: conclusion` on the quantifier's `-:` body
        // hoists (via the inlined `_constraint_body`) onto this node; the loader
        // does not lower it, so reject loudly rather than silently dropping it.
        if self.field(node, "guard").is_some() || self.field(node, "conclusion").is_some() {
            self.err(
                "a `:- guard` / `-: conclusion` on a quantifier body is not yet supported",
                node,
            );
        }
        let body = Box::new(self.convert_constraint_inner_body(body_node));
        self.close_quantifier_binders(&opened);
        // The clause variable the binder names, once the condition and the body have written
        // theirs — looked up, not created: a name written nowhere else names none.
        let binder = if var.is_empty() {
            QuantifierBinder::Anonymous
        } else {
            let sym = self.intern(&var);
            let var_id = self.var_scope.get(&sym).copied();
            QuantifierBinder::Named { name: var, var: var_id }
        };
        Some(ConstraintBody::Quantified {
            quantifier,
            binder,
            condition,
            body,
        })
    }

    /// Recursive `_constraint_body` in a quantifier's `-: body` slot: a nested
    /// quantifier/aggregation, or a leaf conjunction of patterns.
    fn convert_constraint_inner_body(&mut self, node: Node) -> ConstraintBody {
        match node.kind() {
            "quantified_constraint" => match self.convert_quantified(node) {
                Some(b) => b,
                None => {
                    self.err("malformed nested quantified constraint", node);
                    ConstraintBody::Patterns(Vec::new())
                }
            },
            "aggregation_constraint" => match self.convert_aggregation(node) {
                Some(b) => b,
                None => {
                    self.err("malformed nested aggregation constraint", node);
                    ConstraintBody::Patterns(Vec::new())
                }
            },
            _ => ConstraintBody::Patterns(self.convert_rule_body(node)),
        }
    }

    fn convert_aggregation(&mut self, node: Node) -> Option<ConstraintBody> {
        let aggregate = match self.field(node, "aggregate").map(|n| self.text(n)) {
            Some("count") => Aggregate::Count,
            Some("sum") => Aggregate::Sum,
            Some("min") => Aggregate::Min,
            Some("max") => Aggregate::Max,
            _ => return None,
        };
        let var = self
            .field(node, "var")
            .map(|n| self.variable_name(n))
            .unwrap_or_default();
        let condition = self
            .field(node, "condition")
            .map(|b| self.convert_rule_body(b))
            .unwrap_or_default();
        let body = self
            .field(node, "body")
            .map(|b| self.convert_rule_body(b))
            .unwrap_or_default();
        let op = match self.field(node, "op").map(|n| self.text(n)) {
            Some("<=") => CompareOp::Le,
            Some(">=") => CompareOp::Ge,
            Some("<") => CompareOp::Lt,
            Some(">") => CompareOp::Gt,
            Some("=") => CompareOp::Eq,
            Some("!=") => CompareOp::Ne,
            _ => return None,
        };
        let bound = self.field(node, "bound").map(|n| self.convert_term(n))?;
        Some(ConstraintBody::Aggregation {
            aggregate,
            var,
            condition,
            body,
            op,
            bound,
        })
    }

    /// Binder name: the variable's source text without its leading `?`.
    fn variable_name(&self, node: Node) -> String {
        self.text(node).strip_prefix('?').unwrap_or("").to_string()
    }

    /// `node`'s text on one line, for a message to quote: its comments dropped (extras, at any
    /// depth) and each line break with the indentation around it read as one space. Leaves
    /// are kept as written, so a string literal's text is.
    fn one_line_text(&self, node: Node) -> String {
        let mut out = String::new();
        let mut prev_end: Option<usize> = None;
        let mut cursor = node.walk();
        let mut stack = vec![node];
        while let Some(n) = stack.pop() {
            if matches!(n.kind(), "line_comment" | "block_comment") {
                continue;
            }
            if n.child_count() > 0 {
                let children: Vec<Node> = n.children(&mut cursor).collect();
                stack.extend(children.into_iter().rev());
                continue;
            }
            if let Some(end) = prev_end {
                let gap = &self.source[end..n.start_byte()];
                if gap.chars().all(|c| c.is_whitespace() && c != '\n') {
                    out.push_str(gap);
                } else {
                    // A line break, or a comment skipped between the two leaves.
                    out.push(' ');
                }
            }
            out.push_str(self.text(n));
            prev_end = Some(n.end_byte());
        }
        out
    }

    // ── Sugar: blocks ───────────────────────────────────────────

    fn convert_operation_block(&mut self, node: Node) -> Option<OperationBlock> {
        let span = self.span(node);
        // operation_entry shares operation_declaration's field/child
        // names (minus the literal `operation` keyword), so the same
        // converter handles both node kinds.
        let entries = self
            .children_by_kind(node, "operation_entry")
            .into_iter()
            .filter_map(|e| self.convert_operation(e))
            .collect();
        Some(OperationBlock { entries, span })
    }

    fn convert_rule_block(&mut self, node: Node) -> Option<RuleBlock> {
        let span = self.span(node);
        let entries = self
            .children_by_kind(node, "rule_entry")
            .into_iter()
            .filter_map(|e| self.convert_rule_entry(e))
            .collect();
        Some(RuleBlock { entries, span })
    }

    fn convert_rule_entry(&mut self, node: Node) -> Option<Rule> {
        self.reset_var_scope();
        let span = self.span(node);
        let label = self.field(node, "label").map(|n| self.convert_name(n));
        let heads = self
            .field(node, "heads")
            .map(|h| self.convert_rule_heads(h))
            .unwrap_or_else(|| vec![RuleHead::Bottom]);
        let body = self.field(node, "body").map(|b| self.convert_rule_body(b));
        let meta = self.convert_clause_meta_block(node, "a rule entry");
        let head_captures = self.claim_rule_head_captures(&heads, &meta);
        let mut rule = Rule {
            label,
            descriptions: Vec::new(),
            heads,
            head_captures,
            body,
            meta,
            provision: None,
            span,
        };
        rule.label = self.label_of_rule(&rule, node);
        self.snapshot_rule_var_scope(&rule.label);
        Some(rule)
    }

    // ── Describe ────────────────────────────────────────────────

    // ── Proof / provides (proposal 025) ─────────────────────────

    fn convert_proof(&mut self, node: Node) -> Option<ProofDecl> {
        let target = self.field(node, "target").map(|n| self.convert_name(n))?;
        // Restore the parent rule's var_scope before
        // converting the proof body so structured-proof step
        // variables that share source names with the parent (e.g.
        // `?d_prev`, `?delta`) get the SAME parse-IR VarId. Without
        // this, each step's scope is independent and the cited-rule
        // lift forall-quantifies the step's vars over arbitrary
        // reals, producing vacuous axioms in the SMT preamble.
        self.reset_var_scope();
        if target.segments.len() == 1 {
            if let Some(parent_scope) = self.rule_var_scopes.get(&target.segments[0]).cloned() {
                self.var_scope = parent_scope;
            }
        }
        let strategy = self
            .field(node, "strategy")
            .map(|n| self.convert_proof_strategy(n));
        let body = self.convert_proof_body(node);
        let using = self
            .field(node, "using")
            .map(|n| self.convert_proof_using_list(n))
            .unwrap_or_default();
        let span = self.span(node);
        Some(ProofDecl {
            target,
            strategy,
            body,
            using,
            span,
        })
    }

    /// Pull each `name` child of a `proof_using_list` node into a
    /// `Vec<Name>`. Empty input yields an empty vector — the loader
    /// treats that as "no cited lemmas".
    fn convert_proof_using_list(&mut self, node: Node) -> Vec<Name> {
        let mut out = Vec::new();
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            if child.kind() == "name" {
                out.push(self.convert_name(child));
            }
        }
        out
    }

    /// Convert a single `named_arg` node into a synthetic
    /// `named_arg(name: "...", value: <term>)` term so it can be carried
    /// alongside positional args in proof strategies.
    fn convert_named_arg(&mut self, node: Node) -> ParseTermId {
        let span = self.span(node);
        let key_node = self.field(node, "name");
        let val_node = self.field(node, "value");
        if let (Some(k), Some(v)) = (key_node, val_node) {
            let key_str = self.terms.alloc(
                Term::Const(Literal::String(self.text(k).to_string())),
                self.span(k),
            );
            let val_tid = self.convert_term(v);
            let functor = self.intern("named_arg");
            let mut named_args: SmallVec<[(Symbol, ParseTermId); 2]> = SmallVec::new();
            named_args.push((self.intern("name"), key_str));
            named_args.push((self.intern("value"), val_tid));
            self.terms.alloc(
                Term::Fn {
                    functor,
                    pos_args: SmallVec::new(),
                    named_args,
                },
                span,
            )
        } else {
            self.alloc_bottom(span)
        }
    }

    fn convert_proof_strategy(&mut self, node: Node) -> ProofStrategy {
        let span = self.span(node);
        let name = self
            .field(node, "name")
            .map(|n| self.intern(self.text(n)))
            .unwrap_or_else(|| self.intern("derivation"));
        // Args are positional/named children of the proof_strategy node.
        // _fn_arg can be either a term (positional) or a named_arg.
        let mut args: Vec<ParseTermId> = Vec::new();
        let mut tactic_args: Vec<TacticArg> = Vec::new();
        let mut explicit_tactic: Option<Tactic> = None;
        let mut seen_strategy_labels: SmallVec<[Symbol; 4]> = SmallVec::new();
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            match child.kind() {
                "named_arg" => {
                    // WI-809: same rule, and the same production (`named_arg`). Without
                    // it a top-level strategy argument could repeat a label while the
                    // NESTED spelling was refused — the nested one routes its value
                    // through `convert_term` → `push_fn_term`. `prove.rs` reads these
                    // last-wins AND pushes both into the proof-cache canon, so the
                    // duplicate silently changed what was proved and what was cached.
                    if let Some(k) = self.field(child, "name") {
                        let sym = self.intern(self.text(k));
                        self.check_label_unique(
                            "proof strategy argument",
                            NAMED_ARGS_DISTINCT,
                            seen_strategy_labels.iter().copied(),
                            sym,
                            k,
                        );
                        seen_strategy_labels.push(sym);
                    }
                    args.push(self.convert_named_arg(child));
                    let arg = self.convert_tactic_named_arg(child);
                    if let Some(arg) = arg {
                        if self.parse_symbol_name(arg.name) == Some("tactic") {
                            if let TacticArgValue::Tactic(t) = arg.value {
                                explicit_tactic = Some(*t);
                                continue;
                            }
                        }
                        tactic_args.push(arg);
                    }
                }
                "identifier" | "name" => {
                    // The strategy name itself — skip.
                }
                _ => {
                    args.push(self.convert_term(child));
                    if let Some(value) = self.convert_tactic_term_node(child) {
                        tactic_args.push(TacticArg { name: None, value });
                    }
                }
            }
        }

        // Build the typed Tactic IR for z3 strategies. Backwards compat:
        // `by z3(logic: "LRA")` desugars to `by z3(tactic: smt(logic: "LRA"))`.
        let tactic = if self.symbol_text(name) == "z3" {
            Some(explicit_tactic.unwrap_or_else(|| Tactic::App(self.intern("smt"), tactic_args)))
        } else {
            None
        };

        ProofStrategy {
            name,
            args,
            tactic,
            span,
        }
    }

    /// Lift one parse-side `named_arg` into a `TacticArg`. Returns
    /// `None` if the value can't be classified (which keeps malformed
    /// inputs from corrupting the typed IR; the legacy `args` field
    /// still carries them).
    fn convert_tactic_named_arg(&mut self, node: Node) -> Option<TacticArg> {
        let key_node = self.field(node, "name")?;
        let val_node = self.field(node, "value")?;
        let name = Some(self.intern(self.text(key_node)));
        let value = self.convert_tactic_term_node(val_node)?;
        Some(TacticArg { name, value })
    }

    /// Convert a parse-tree node into a `TacticArgValue`. Recognises
    /// literals, name references, and nested tactic applications.
    fn convert_tactic_term_node(&mut self, node: Node) -> Option<TacticArgValue> {
        match node.kind() {
            "string_literal" => Some(TacticArgValue::String(self.string_lit(node))),
            "integer_literal" => self.text(node).parse::<i64>().ok().map(TacticArgValue::Int),
            "boolean_literal" => Some(TacticArgValue::Bool(self.text(node) == "true")),
            "identifier" => {
                // A bare identifier in tactic position — interpret as
                // `Tactic::Bare`. (e.g. `then(smt, simplify)` — args are
                // bare identifier tactics.)
                let sym = self.intern(self.text(node));
                Some(TacticArgValue::Tactic(Box::new(Tactic::Bare(sym))))
            }
            "fn_term" => {
                let tactic = self.convert_tactic_fn_term(node)?;
                Some(TacticArgValue::Tactic(Box::new(tactic)))
            }
            "name" => {
                // WI-311: bare references are now `name` (was `identifier`). A
                // single-segment name in tactic position is a bare tactic, like
                // the former `identifier` case (`then(smt, simplify)`); a dotted
                // name stays a qualified `Name`.
                let n = self.convert_name(node);
                if n.segments.len() == 1 {
                    Some(TacticArgValue::Tactic(Box::new(Tactic::Bare(
                        n.segments[0],
                    ))))
                } else {
                    Some(TacticArgValue::Name(n))
                }
            }
            _ => None,
        }
    }

    /// Recognise a `fn_term` as a tactic application. `smt(...)`,
    /// `then(t1, t2)`, `induction(over: …, base: …)`, `raw("...")`
    /// all flow through here. Returns `None` if the fn_term doesn't
    /// have a tactic shape (then the caller falls back to the legacy
    /// args path).
    fn convert_tactic_fn_term(&mut self, node: Node) -> Option<Tactic> {
        let name_node = self.field(node, "name")?;
        let fn_name = self.text(name_node).to_string();

        // raw("…") — single positional string literal.
        if fn_name == "raw" {
            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                if child == name_node {
                    continue;
                }
                if child.kind() == "string_literal" {
                    return Some(Tactic::Raw(self.string_lit(child)));
                }
            }
            return None;
        }

        let functor = self.intern(&fn_name);
        let mut args: Vec<TacticArg> = Vec::new();
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            if child == name_node {
                continue;
            }
            match child.kind() {
                "named_arg" => {
                    if let Some(a) = self.convert_tactic_named_arg(child) {
                        args.push(a);
                    }
                }
                _ => {
                    if let Some(v) = self.convert_tactic_term_node(child) {
                        args.push(TacticArg {
                            name: None,
                            value: v,
                        });
                    }
                }
            }
        }
        Some(Tactic::App(functor, args))
    }

    fn parse_symbol_name(&self, sym: Option<Symbol>) -> Option<&str> {
        sym.map(|s| self.symbols.local_name(s))
    }

    fn symbol_text(&self, sym: Symbol) -> &str {
        self.symbols.local_name(sym)
    }

    /// _proof_body is either `:- hints` or `query "..." [mapping {...}]`,
    /// or (proposal 031) the structured form: a sequence of `proof_step`
    /// children plus an optional `proof_concluding_clause`.
    fn convert_proof_body(&mut self, proof_node: Node) -> Option<ProofBody> {
        // Hints case: child `rule_body` field named "hints"
        if let Some(hints_node) = self.field(proof_node, "hints") {
            let mut hints = Vec::new();
            let mut cursor = hints_node.walk();
            for child in hints_node.named_children(&mut cursor) {
                hints.push(self.convert_term(child));
            }
            return Some(ProofBody::Hints(hints));
        }
        // Query case: string_literal field named "query"
        if let Some(q_node) = self.field(proof_node, "query") {
            let text = self.string_lit(q_node);
            let mapping = self
                .field(proof_node, "mapping")
                .map(|n| self.convert_mapping_block(n));
            return Some(ProofBody::Query { text, mapping });
        }
        // Structured case (proposal 031): `proof_step` children plus an
        // optional `proof_concluding_clause`. Detect by presence of any
        // proof_step child; the concluding clause is optional.
        let steps: Vec<ProofStep> = self
            .children_by_kind(proof_node, "proof_step")
            .into_iter()
            .filter_map(|n| self.convert_proof_step(n))
            .collect();
        if !steps.is_empty() {
            let conclude = self
                .child_by_kind(proof_node, "proof_concluding_clause")
                .and_then(|n| self.convert_proof_concluding_clause(n));
            return Some(ProofBody::Structured { steps, conclude });
        }
        None
    }

    fn convert_proof_step(&mut self, node: Node) -> Option<ProofStep> {
        // Do NOT reset_var_scope here. Steps inherit the
        // parent rule's scope (set by convert_proof) so source names
        // like `?d_prev` map to the SAME VarId across the parent and
        // every step; they also share with previously-converted steps
        // in the same proof body, so a later step's `?v_diff_scaled`
        // matches the earlier step that introduced it.
        //
        // The QUANTIFIER binders are the step's own, though (WI-20261115-JY1XE): each step
        // is stored as a clause of its own, so a binder is fresh in it whatever an earlier
        // step or the parent rule bound under that name — and `convert_proof` has already
        // forgotten the parent's, resetting before it restores the variable scope.
        self.reset_quantifier_scopes();
        let span = self.span(node);

        let label = self.field(node, "label").map(|n| self.convert_name(n));
        let heads = self
            .field(node, "heads")
            .map(|h| self.convert_rule_heads(h))
            .unwrap_or_else(|| vec![RuleHead::Bottom]);
        let body = self.field(node, "body").map(|b| self.convert_rule_body(b));
        let meta = self.convert_clause_meta_block(node, "a proof step");
        let using = self
            .field(node, "using")
            .map(|n| self.convert_proof_using_list(n))
            .unwrap_or_default();
        let strategy = self
            .field(node, "tactic")
            .map(|n| self.convert_proof_strategy(n))?;

        // WI-1129: a proof step DELIBERATELY does not claim. Its `Rule` never reaches
        // `load_rule` — `encode_proof_step` (kb/load.rs) reads `heads` and encodes a
        // `ProofStep` term — so nothing would ever read a capture recorded here. Not
        // claiming is what makes `refuse_stray_rest_args` report the marker; calling
        // `claim_rule_head_captures` would CONSUME it, and a `@[simp]`-tagged step
        // written `step: f(?x, ...?args) <=> g(?x, ?args) @[simp]` would load clean with
        // the rest pattern silently degraded to an ordinary positional argument
        // (MEASURED, found by `/code-review`).
        let head_captures = vec![None; heads.len()];
        let rule = Rule {
            label,
            descriptions: Vec::new(),
            heads,
            head_captures,
            body,
            meta,
            provision: None,
            span,
        };
        Some(ProofStep {
            rule,
            using,
            strategy,
            span,
        })
    }

    fn convert_proof_concluding_clause(&mut self, node: Node) -> Option<ConcludeClause> {
        let span = self.span(node);
        let using = self
            .field(node, "using")
            .map(|n| self.convert_proof_using_list(n))
            .unwrap_or_default();
        let strategy = self
            .field(node, "tactic")
            .map(|n| self.convert_proof_strategy(n))?;
        Some(ConcludeClause {
            using,
            strategy,
            span,
        })
    }

    fn convert_mapping_block(&mut self, node: Node) -> MappingBlock {
        let entries: Vec<MappingEntry> = self
            .children_by_kind(node, "mapping_entry")
            .into_iter()
            .map(|e| self.convert_mapping_entry(e))
            .collect();
        MappingBlock { entries }
    }

    fn convert_mapping_entry(&mut self, node: Node) -> MappingEntry {
        let source = self
            .field(node, "source")
            .map(|n| self.convert_name(n))
            .unwrap_or_else(|| Name::simple(self.intern("?"), self.span(node)));
        let target = match self.field(node, "target") {
            Some(n) if n.kind() == "string_literal" => self.string_lit(n),
            Some(n) => self.text(n).to_string(),
            None => String::new(),
        };
        MappingEntry { source, target }
    }

    /// Proposal 066 — a `provides … where … end` clause fans out to the clause itself
    /// followed by its member operations, each marked with the provision it belongs to
    /// ([`Operation::provision`]). Admitted in a sort or enum body only: a member is an
    /// operation OF THE CARRIER, and a namespace body has none to own it.
    fn convert_provides_clause_items(&mut self, node: Node, owner: ItemOwner) -> Vec<Item> {
        let Some(mut pc) = self.convert_provides_clause(node) else {
            return Vec::new();
        };
        let Some(members) = self.field(node, "members") else {
            return vec![Item::ProvidesClause(pc)];
        };
        pc.block_rules = Some(Vec::new());
        if matches!(owner, ItemOwner::NotASort) {
            self.err(
                "a provision's `where` member block is admitted only in a sort or enum \
                 body — its operations are the carrier's (proposal 066), its rules the provision's own (077)"
                    .to_string(),
                members,
            );
            return vec![Item::ProvidesClause(pc)];
        }
        let mut items = Vec::new();
        let names = self.block_rule_names_of(members, &pc.spec);
        pc.block_rules = Some(names.iter().map(|(original, _)| *original).collect());
        let saved_names = std::mem::replace(&mut self.block_rule_names, names);
        let mut cursor = members.walk();
        for child in members.named_children(&mut cursor) {
            match child.kind() {
                "operation_declaration" => {
                    if let Some(mut op) = self.convert_operation(child) {
                        op.provision = Some(pc.spec.clone());
                        items.push(Item::Operation(op));
                    }
                }
                // Proposal 077 §2: a rule of the block's own sort — named the block's own, and
                // marked with its provision for the loader.
                "rule_declaration" => {
                    // Its name is the block's alone (077 §2): a written label would be a name
                    // outside the block reaching it, and a head the block does not rename — no
                    // application (`rule flag :- …`), or a dotted one — would land outside it.
                    if self.field(child, "label").is_some() {
                        self.err(
                            "a rule in a provision's `where` block takes no label: a label is a \
                             name outside the block, and a block's rule is reached through the \
                             provision alone (proposal 077 §2)"
                                .to_string(),
                            child,
                        );
                        continue;
                    }
                    if !self.block_rule_heads_renamed(child) {
                        self.err(
                            "a rule in a provision's `where` block is written with an application \
                             as each head, `name(…)` — its name is then the block's own (proposal \
                             077 §2)"
                                .to_string(),
                            child,
                        );
                        continue;
                    }
                    if let Some(mut rule) = self.convert_rule(child) {
                        rule.provision = Some(RuleProvision {
                            spec: pc.spec.clone(),
                            names: self.block_rule_names.iter().map(|(original, _)| *original).collect(),
                        });
                        items.push(Item::Rule(rule));
                    }
                }
                "line_comment" | "block_comment" => {}
                other => self.err(
                    format!("unexpected node in a provision's `where` block: {other}"),
                    child,
                ),
            }
        }
        self.block_rule_names = saved_names;
        items.insert(0, Item::ProvidesClause(pc));
        items
    }

    /// Proposal 077 §2 — the names the rules of a provision's `where` block (`members`) have,
    /// each with the name its rule takes there: `fill#SortDomainFill` for `fill` in a block of
    /// `SortDomain`. Read off each rule's written heads, before any is converted, so a body can
    /// name a rule written after it. A dotted head names no rule of the block.
    fn block_rule_names_of(&mut self, members: Node, spec: &TypeExpr) -> Vec<(Symbol, Symbol)> {
        let spec_name = match spec {
            TypeExpr::Simple(name) | TypeExpr::Parameterized { name, .. } => name.segments.last().copied(),
            _ => None,
        };
        let Some(spec_name) = spec_name else {
            return Vec::new();
        };
        let spec_short = self.symbols.local_name(spec_name).to_owned();
        let mut out: Vec<(Symbol, Symbol)> = Vec::new();
        let mut cursor = members.walk();
        let rules: Vec<Node> = members
            .named_children(&mut cursor)
            .filter(|c| c.kind() == "rule_declaration")
            .collect();
        for rule in rules {
            let Some(heads) = self.field(rule, "heads") else { continue };
            let mut hc = heads.walk();
            let head_nodes: Vec<Node> = heads.named_children(&mut hc).collect();
            for head in head_nodes {
                if head.kind() != "fn_term" {
                    continue;
                }
                let Some(name_node) = self.field(head, "name") else { continue };
                if name_node.kind() != "name" {
                    continue;
                }
                let written = self.text(name_node).trim().to_owned();
                if written.contains('.') {
                    continue;
                }
                let original = self.intern(&written);
                if out.iter().any(|(o, _)| *o == original) {
                    continue;
                }
                let renamed = self.intern(&format!("{written}#{spec_short}"));
                out.push((original, renamed));
            }
        }
        out
    }

    /// Is every head of the block rule `rule` an application whose name the block renames
    /// ([`Self::block_rule_names_of`])?
    fn block_rule_heads_renamed(&self, rule: Node) -> bool {
        let Some(heads) = self.field(rule, "heads") else {
            return false;
        };
        let mut hc = heads.walk();
        let head_nodes: Vec<Node> = heads.named_children(&mut hc).collect();
        !head_nodes.is_empty()
            && head_nodes.iter().all(|head| {
                head.kind() == "fn_term"
                    && self.field(*head, "name").is_some_and(|n| {
                        n.kind() == "name" && {
                            let written = self.text(n).trim();
                            !written.contains('.')
                                && self
                                    .block_rule_names
                                    .iter()
                                    .any(|(original, _)| self.symbols.local_name(*original) == written)
                        }
                    })
            })
    }

    /// The block's own name for `name`, where a provision's block's rules are converted and
    /// `name` is the name of one of its rules ([`Self::block_rule_names`]).
    fn block_rule_name(&self, name: &Name) -> Option<Symbol> {
        let [segment] = name.segments.as_slice() else {
            return None;
        };
        self.block_rule_names
            .iter()
            .find(|(original, _)| self.symbols.local_name(*original) == self.symbols.local_name(*segment))
            .map(|(_, renamed)| *renamed)
    }

    fn convert_provides_clause(&mut self, node: Node) -> Option<ProvidesClause> {
        let spec = self.field(node, "spec").map(|n| self.convert_type(n))?;
        // WI-869 (058 §3.8): the `:- goals` tail. Its children are all NAMED (every
        // `_spec_instantiation` alternative is, and so is a `slot_condition`), so
        // `named_children` is the whole list and no separator survives.
        let conditions = self
            .field(node, "conditions")
            .map(|n| {
                let mut cursor = n.walk();
                n.named_children(&mut cursor)
                    .filter_map(|c| self.convert_provision_condition(c))
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        // WI-862 (058 §4): the `default` leading modifier. Read from the FIELD, not by
        // scanning the node's text for the word — `default` is not a reserved word (the
        // corpus has an operation parameter called `default`, and a grammar test pins
        // that it stays an identifier), so only the field says the token was parsed in
        // modifier position.
        let is_default = self.field(node, "default").is_some();
        let span = self.span(node);
        Some(ProvidesClause {
            spec,
            conditions,
            is_default,
            // A `where` block is read by `convert_provides_clause_items`, which says so.
            block_rules: None,
            span,
        })
    }

    /// One condition of a provision's `:- …` tail: a plain spec, or (WI-20261130-C77F3) a
    /// `slot_condition` — `O: Ord[T]`, a question about the provider a type binds at the
    /// named requirement slot `O`. Whether `O` is one is the loader's to say: it reads the
    /// providing sort's slots.
    fn convert_provision_condition(&mut self, node: Node) -> Option<ProvisionConditionDecl> {
        if node.kind() != "slot_condition" {
            return Some(ProvisionConditionDecl {
                slot: None,
                spec: self.convert_type(node),
            });
        }
        let (Some(slot), Some(spec)) = (self.field(node, "slot"), self.field(node, "spec")) else {
            self.err(
                "a slot condition is written `O: Spec[…]`, the named slot and the spec its \
                 provider must provide"
                    .to_string(),
                node,
            );
            return None;
        };
        Some(ProvisionConditionDecl {
            slot: Some(self.convert_name(slot)),
            spec: self.convert_type(spec),
        })
    }

    fn convert_provides_block(&mut self, node: Node) -> Option<ProvidesBlock> {
        let spec = self.field(node, "spec").map(|n| self.convert_type(n))?;
        let language = self
            .field(node, "language")
            .map(|n| self.intern(self.text(n)))?;
        let mut items: Vec<ProvidesItem> = Vec::new();
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            match child.kind() {
                "rule_declaration" => {
                    if let Some(r) = self.convert_rule(child) {
                        items.push(ProvidesItem::Rule(r));
                    }
                }
                "rule_block" => {
                    if let Some(rb) = self.convert_rule_block(child) {
                        items.push(ProvidesItem::RuleBlock(rb));
                    }
                }
                "fact_declaration" => {
                    if let Some(f) = self.convert_fact(child) {
                        items.push(ProvidesItem::Fact(f));
                    }
                }
                // WI-862 (058 §4) — the non-deprecated spelling of a nested spec claim.
                "provides_clause" => {
                    // Proposal 066: a binding block opens the carrier's scope but holds
                    // no operations, so a member block has nowhere to put its members.
                    if let Some(members) = self.field(child, "members") {
                        self.err(
                            "a provision's `where` member block is not admitted inside a \
                             `provides … language …` binding block (proposal 066)"
                                .to_string(),
                            members,
                        );
                    }
                    if let Some(pc) = self.convert_provides_clause(child) {
                        items.push(ProvidesItem::ProvidesClause(pc));
                    }
                }
                "proof_declaration" => {
                    if let Some(p) = self.convert_proof(child) {
                        items.push(ProvidesItem::Proof(p));
                    }
                }
                "artifact_clause" => {
                    if let Some(p) = self.field(child, "path") {
                        items.push(ProvidesItem::Artifact(self.string_lit(p)));
                    }
                }
                "carrier_clause" => {
                    items.push(ProvidesItem::Carrier(
                        self.convert_provides_bindings(
                            child,
                            "`carrier` binding",
                            "each abstract sort maps to ONE host type",
                        )
                        .into_iter()
                        .map(|(s, t)| CarrierBinding {
                            anthill_param: s,
                            host_type: t,
                        })
                        .collect(),
                    ));
                }
                "namespace_map_clause" => {
                    items.push(ProvidesItem::NamespaceMap(
                        self.convert_provides_bindings(
                            child,
                            "`namespace_map` binding",
                            "each anthill namespace maps to ONE host module",
                        )
                        .into_iter()
                        .map(|(s, t)| NamespaceMapEntry {
                            anthill_namespace: s,
                            host_module: t,
                        })
                        .collect(),
                    ));
                }
                "operation_map_clause" => {
                    items.push(ProvidesItem::OperationMap(
                        self.convert_provides_bindings(
                            child,
                            "`operation_map` entry",
                            "each operation is realized by ONE host function",
                        )
                        .into_iter()
                        .map(|(s, t)| OperationMapEntry {
                            operation: s,
                            host_fn: t,
                        })
                        .collect(),
                    ));
                }
                "const_map_clause" => {
                    items.push(ProvidesItem::ConstMap(
                        self.convert_provides_bindings(
                            child,
                            "`const_map` entry",
                            "each const is realized by ONE host expression",
                        )
                        .into_iter()
                        .map(|(s, t)| ConstMapEntry {
                            const_name: s,
                            host_fn: t,
                        })
                        .collect(),
                    ));
                }
                _ => {}
            }
        }
        let span = self.span(node);
        Some(ProvidesBlock {
            spec,
            language,
            items,
            span,
        })
    }

    /// The `{ key: value, … }` payload of a binding block's `carrier` /
    /// `namespace_map` / `operation_map` clause.
    ///
    /// WI-876: a REPEATED KEY is refused here, as SYNTAX — repetition within one list
    /// needs no type information to detect, which is the same reason the named-argument
    /// rule (WI-809) and the tuple/entity label rules (WI-805/WI-808) are checked at
    /// this layer. Without it every reader takes ONE of the two and the other is
    /// silently unreachable: MEASURED, `operation_map { gt: "ordered_gt", gt:
    /// "float_gt" }` emitted BOTH facts and the runtime's `HashMap` insert let the
    /// second overwrite the first, so `gt` quietly acquired IEEE semantics with no
    /// diagnostic from any layer. `carrier` and `namespace_map` had the same hole and
    /// are covered by the same check — `what`/`why` name the clause so the message
    /// says which list the duplicate is in.
    fn convert_provides_bindings(
        &mut self,
        node: Node,
        what: &'static str,
        why: &'static str,
    ) -> Vec<(Symbol, ParseTermId)> {
        // bindings: '{' commaSep1(seq(identifier, ':', term)) '}'
        let mut out: Vec<(Symbol, ParseTermId)> = Vec::new();
        if let Some(bindings) = self.field(node, "bindings") {
            let mut cursor = bindings.walk();
            let children: Vec<Node> = bindings.named_children(&mut cursor).collect();
            // Walk pairs (identifier, term)
            let mut i = 0;
            while i + 1 < children.len() {
                if children[i].kind() == "identifier" {
                    let key = self.intern(self.text(children[i]));
                    let seen: Vec<Symbol> = out.iter().map(|(k, _)| *k).collect();
                    self.check_label_unique(what, why, seen.into_iter(), key, children[i]);
                    let val = self.convert_term(children[i + 1]);
                    out.push((key, val));
                    i += 2;
                } else {
                    i += 1;
                }
            }
        }
        out
    }

    fn convert_describe(&mut self, node: Node) -> Option<Describe> {
        let target = self.field(node, "target").map(|n| self.convert_name(n))?;
        let contents: Vec<String> = self
            .fields_by_name(node, "content")
            .into_iter()
            .map(|d| strip_description_delimiters(self.text(d)))
            .collect();
        let span = self.span(node);
        Some(Describe {
            target,
            contents,
            span,
        })
    }

    // ── Expressions ──────────────────────────────────────────────

    /// Convert an expression body node (match_expr / if_expr /
    /// let_chain / lambda_expr / plain term). Delegates to the
    /// iterative walker.
    fn convert_expr_body(&mut self, node: Node) -> ParseTermId {
        self.convert_expr_iter(node, WorkKind::ExprBody)
    }
}

/// WI-840: what owns the item list [`Converter::convert_items_at`] is walking — a SORT
/// body (a sort, an enum, or a structured binder's brace body) or a namespace / the
/// file root. Only a sort has type parameters, so it is the only owner on which a NAMED
/// requirement slot (`requires O: Ord[T]`) means anything.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ItemOwner {
    /// A sort / enum body — the binder becomes one of its type parameters.
    Sort,
    /// A namespace body or the file root — nothing to parameterize.
    NotASort,
}

/// Check if a node kind is a term.
fn is_term_kind(kind: &str) -> bool {
    // The literal kinds are factored into `is_data_literal_kind` so the two lists
    // cannot drift — a new literal in `grammar.js` is added in one place.
    is_data_literal_kind(kind)
        || matches!(
            kind,
            "variable"
            | "variable_term"
            // WI-582: `?x: T` typed rule-pattern arg — a positional call arg
            // whose `visit_term` arm builds the `typed_var` marker the loader
            // strips into a per-variable `Type` constraint.
            | "typed_var_arg"
            | "fn_term"
            | "require_goal"
            | "nested_implication"
            | "bounded_quantification"
            | "application"
            | "ref_term"
            | "infix_term"
            | "prefix_term"
            | "field_access"
            | "distributive_projection"
            | "paren_expr"
            | "identifier"
            | "name"
            // WI-1075: the absolute spelling of a `name` atom.
            | "absolute_name"
            // A COMPOUND EXPRESSION is a value expression collectible as a
            // positional argument, a named-argument value, a list element or a
            // tuple component: `map(xs, lambda x -> f(x))`, `f(if c then a else b)`.
            // The grammar admits these five only in `_expr_body` and in the
            // DELIMITED value positions (WI-20260829-YBBC3), and a `lambda_expr` as
            // an operand after an infix operator (WI-20261023-2F9HY) — never as a dot
            // receiver or inside a pattern, so the `is_term_kind` call sites that
            // serve those never receive one. The list is
            // [`is_expr_body_kind`] so the routing in `fn_arg_work_kind` and the
            // admission here cannot drift apart.
            | "lambda_expr"
            | "match_expr"
            | "if_expr"
            | "let_chain"
            | "proof_statement"
            // Goal-position `let ?v = expr` (proposal 049); lowered to `unify(?v, expr)`
            // by `visit_term`. Rejected in head position by `convert_rule_heads`.
            | "let_binding"
            // Goal-position cut `!` (proposal 033.1 / WI-568); lowered to a nullary
            // `cut` goal by `visit_term`. The grammar only admits it in `_goal`
            // position, so this entry is reached only for rule heads/bodies (the
            // other `is_term_kind` call sites never receive one). Rejected in head
            // position by `convert_rule_heads`.
            | "cut"
        )
}

/// The term kinds that denote a VALUE and nothing else — the scalars and the three
/// bracketed aggregates. Folded into [`is_term_kind`]; read on its own by
/// [`Converter::reject_literal_conclusion`] (WI-893). The whole family, not
/// just the `collection_literal` a dropped `meta_block` re-parsed as: the argument
/// that refuses it does not distinguish `@[simp]` from `42`.
fn is_data_literal_kind(kind: &str) -> bool {
    matches!(
        kind,
        "string_literal"
            | "integer_literal"
            | "bigint_literal"
            | "float_literal"
            | "boolean_literal"
            | "collection_literal"
            | "set_literal"
            | "tuple_literal"
    )
}

/// `WorkKind` for visiting a collected call-argument / list-element child. A
/// compound expression must be visited as an `ExprBody` — only that dispatch
/// builds it — and every other kind is a plain `Term`. `visit_expr_body` falls
/// back to `visit_term`, so routing a plain term here would also be correct;
/// the split is kept so the two dispatches stay legible.
fn fn_arg_work_kind(kind: &str) -> WorkKind {
    if is_expr_body_kind(kind) {
        WorkKind::ExprBody
    } else {
        WorkKind::Term
    }
}

/// The COMPOUND EXPRESSION kinds — `_expr_body`'s own alternatives, everything it
/// admits beyond `_term`. WI-20260829-YBBC3 made these admissible in every
/// delimited value position (call argument, named-argument value, list element,
/// tuple component, and inside `paren_expr`), not just as an operation body, so
/// the set is read in two places and must not drift: [`fn_arg_work_kind`] routes
/// them to `visit_expr_body`, and [`is_term_kind`] admits them so the collecting
/// loops do not silently drop one.
fn is_expr_body_kind(kind: &str) -> bool {
    matches!(
        kind,
        "match_expr" | "if_expr" | "let_chain" | "lambda_expr" | "proof_statement"
    )
}

/// Check if a node kind is a pattern.
fn is_pattern_kind(kind: &str) -> bool {
    matches!(
        kind,
        "pattern_wildcard"
            | "pattern_var"
            | "typed_binder"
            | "pattern_typed"
            | "pattern_paren"
            | "pattern_literal"
            | "pattern_constructor"
            | "pattern_tuple"
            | "named_pattern_field"
    )
}

/// The keyword a [`Visibility`] is written as — as a modifier and as a block flag.
/// WI-20260922-BRT4Y — where a declaration's block may carry `@[host_implemented]`
/// (see `Converter::check_host_implemented`).
#[derive(Clone, Copy)]
enum HostClaimSite<'a> {
    /// An operation — the attribute's one legal site, as a bare flag.
    Operation,
    /// Any other declaration or clause, named for the refusal.
    Refused(&'a str),
}

fn visibility_word(v: Visibility) -> &'static str {
    match v {
        Visibility::Internal => "internal",
        Visibility::Public => "public",
    }
}

/// Strip `{<` and `>}` delimiters from a description block token.
fn strip_description_delimiters(raw: &str) -> String {
    let trimmed = raw.trim();
    let inner = trimmed
        .strip_prefix("{<")
        .and_then(|s| s.strip_suffix(">}"))
        .unwrap_or(trimmed);
    inner.trim().to_string()
}

/// Strip surrounding quotes from a `string_literal` token and decode escapes.
/// `Err` names the first malformed escape (see [`decode_string_escapes`]).
fn decode_string_lit(raw: &str) -> Result<String, String> {
    let trimmed = raw.trim();
    let inner = if trimmed.starts_with('"') && trimmed.ends_with('"') && trimmed.len() >= 2 {
        &trimmed[1..trimmed.len() - 1]
    } else {
        trimmed
    };
    if inner.contains('\\') {
        decode_string_escapes(inner)
    } else {
        Ok(inner.to_string())
    }
}

/// Decode the escape sequences of a string literal (spec §2.4): `\"` `\\` `\n` `\r`
/// `\t`, and `\u{HEX}` — one to six hex digits naming a Unicode scalar value. The
/// matching encoder is `persistence::print::write_anthill_string`, which spells every
/// control character other than the three named ones as `\u{…}`, so printed text reads
/// back as the string it printed.
///
/// ANY OTHER ESCAPE IS AN ERROR (WI-20260907-VM9Q7). It used to pass the trailing char
/// through — `"\u{1b}"` read as `"u{1b}"`, silently a different string — and a lone
/// trailing backslash was kept literal. Both were a malformed literal read as a
/// well-formed one.
fn decode_string_escapes(inner: &str) -> Result<String, String> {
    const KNOWN: &str = "the escapes are \\\" \\\\ \\n \\r \\t \\u{HEX}";
    let mut decoded = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            decoded.push(c);
            continue;
        }
        match chars.next() {
            Some('"') => decoded.push('"'),
            Some('\\') => decoded.push('\\'),
            Some('n') => decoded.push('\n'),
            Some('r') => decoded.push('\r'),
            Some('t') => decoded.push('\t'),
            Some('u') => {
                let rest = chars.as_str();
                let hex = rest
                    .strip_prefix('{')
                    .and_then(|r| r.split_once('}'))
                    .map(|(hex, _)| hex)
                    // Digits checked here, not left to `from_str_radix`: it takes a
                    // leading `+`, so `\u{+1b}` would read as ESC.
                    .filter(|hex| {
                        (1..=6).contains(&hex.len()) && hex.bytes().all(|b| b.is_ascii_hexdigit())
                    })
                    .ok_or_else(|| {
                        format!("malformed `\\u` escape in string literal: expected `\\u{{HEX}}` with 1 to 6 hex digits; {KNOWN}")
                    })?;
                let ch = u32::from_str_radix(hex, 16)
                    .ok()
                    .and_then(char::from_u32)
                    .ok_or_else(|| {
                        format!("`\\u{{{hex}}}` in string literal is not a Unicode scalar value")
                    })?;
                decoded.push(ch);
                // Past `{`, the digits and `}`.
                chars = rest[hex.len() + 2..].chars();
            }
            Some(other) => {
                return Err(format!(
                    "unknown escape `\\{other}` in string literal; {KNOWN}"
                ))
            }
            None => return Err(format!("string literal ends in a lone `\\`; {KNOWN}")),
        }
    }
    Ok(decoded)
}
