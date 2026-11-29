#!/bin/bash
# usage: runs.sh <anthill binary>  — every row of docs/design/term-positions-and-quotes.md.
# Each line: <fixture> | <query> | <answers, joined by " ; ">.
B=$(realpath "$1")
cd "$(dirname "$0")"  # the fixtures sit beside this script
row() {  # <fixture> <query>
  out=$("$B" query --path "$1.anthill" "$2" 2>&1 | sed 's/^ *//' | tr '\n' ';' | sed 's/;$//; s/;/ ; /g')
  echo "$1 | $2 | $out"
}
F=u-head-goal-query
for r in e1 e3 e2 c_pred c_lit item_goal item_q bind_not bind_id bind_add via_var via_var_id; do row $F "u.$r(?x)"; done
row $F "u.held(w: u.Witness(goal: not(true)))"
row $F "u.held(w: u.Witness(goal: u.id(true)))"
row $F "u.Item(code: anthill.prelude.Int64.add(1, 2))"
row $F "?x <=> u.Witness(goal: u.id(true))"
F=v-call-in-a-term-field
for r in e3 e3q nonterm; do row $F "v.$r(?x)"; done
row $F "v.held(w: v.Witness(goal: v.id(true)))"
row $F "v.held(w: ?w)"
F=w-term-parameter
for r in k k1 k2 r1 r2; do row $F "w.$r(?x)"; done
F=t-literal-const-call
for r in stored lit konst call call_value bind_lit bind_call int_stored int_call; do row $F "t.$r(?x)"; done
row $F "t.TermWrapper(x: 5)"
row $F "t.TermWrapper(x: t.id(7))"
F=k-const-name
for r in by_name by_value; do row $F "k.$r(?x)"; done
row sym-name-in-a-symbol-field "sym.t(?f)"
row sym2-names-a-symbol-field-takes "sym2.held(?n, ?s)"
F=q-stored-goal-uses
row $F "q.stored(?g)"; row $F "q.as_goal(?g)"; row $F "q.executed(?g, ?n)"; row $F "q.printed(?s)"
row $F "q.functor(?s)"; row $F "q.pat_bare(?x)"; row $F "q.pat_quoted(?x)"
F=h-quote-holes
row $F "h.head_holes(1, 2, ?w)"; row $F "h.head_built(?s)"; row $F "h.body_quote(5, ?t)"
row $F "h.body_quote_val(?s)"; row $F "h.mf(?s)"
row $F "h.goal_hole(1, ?r)"; row $F "h.goal_hole(2, ?r)"; row $F "h.goal_hole_lt(1, ?r)"; row $F "h.goal_hole_lt(3, ?r)"
row hr-code-in-a-hole "hr.body_quote_code(?s)"
F=l-let-and-const
for r in r_let_var r_let_call r_op_const body_var body_const head_const; do row $F "l.$r(?w)"; done
row c1-named-quote "c1.stored(?n, ?x)"; row c1-named-quote "c1.op_let(?w)"
row c2-term-const-of-a-quote "anthill.prelude.Bool.true"
row c3-typed-let-of-a-quote "anthill.prelude.Bool.true"
F=e-quote-levels
row $F "e.stored(?n, ?c)"; row $F "e.printed(?n, ?s)"; row $F "e.same12(?n)"
row $F "e.body_explicit(?n)"; row $F "e.body_bind(?w)"; row $F "e.body_bind2(?w)"
F=s-simp-over-code
for r in tagged plain_on_stored quoted_on_stored d_runtime d_written q_written p_written q_runtime; do row $F "s.$r(?r)"; done
F=n-name-in-a-quote  # added 2026-11-29: a name and a const inside a written quote
row $F "n.stored(?n, ?c)"; row $F "n.body_name(?w)"; row $F "n.body_const(?w)"; row $F "n.r_op_const(?w)"
row $F "n.goal_name(?x)"; row $F "n.goal_const(?x)"
F=r-value-run-again  # added 2026-11-29: a call stored in a fact, read through a variable
for r in stored bound wrapped cmp q_bound; do row $F "r.$r(?x)"; done
F=rh-rule-head-call  # added 2026-11-29: a call in a RULE head, ground and over a variable
for r in q_held q_iw q_iw_value; do row $F "rh.$r(?x)"; done
row r2-bound-call-in-an-expression "r2.plus(?x)"  # added 2026-11-29
F=now-goal-argument  # added 2026-11-29: what a goal's argument and a query's do today
for r in goal_value goal_term goal_nested goal_wait; do row $F "now.$r(?x)"; done
row $F "now.q(n: anthill.prelude.Int64.add(1, 1))"; row $F "now.qs(n: anthill.prelude.Int64.add(1, 1))"; row $F "now.b(x: now.Box(v: now.id(2)))"
row back-call-run-backwards "back.backwards(?x)"  # added 2026-11-29
F=sv-call-over-a-variable-in-a-head  # added 2026-11-29: a goal against a head holding a bodied call over a variable
for r in unbound ground bound_later; do row $F "sv.$r(?x)"; done
row law-distrib-over-bodied-operations "law.holds(?x)"  # added 2026-11-29
row fam-law-in-a-spec "fam.uses(?r)"  # added 2026-11-29
F=gv-variable-as-a-goal  # added 2026-11-29: a variable written as a goal, over bare and quoted stored terms
row $F "gv.run(?g)"; row $F "gv.run_q(?g)"
F=xq-execute-a-quoted-goal  # added 2026-11-29: execute over quoted goals, true and false
row $F "xq.stored(?k, ?g)"; row $F "xq.executed(?k, ?n)"
F=pc-a-piece-taken-out-of-a-quote  # added 2026-11-29
for r in piece piece_printed piece_used; do row $F "pc.$r(?x)"; done
