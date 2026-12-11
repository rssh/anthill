//! WI-20260911-5G28A (L3 review) — a type BRACKET in a query pattern is read or refused by
//! name, never crashed on. `convert_query_term` read neither parse-only bracket channel and its
//! `Term::ParseAux` arm is `unreachable!`, so the applied `Wrap[T = C].holds()` and the call-site
//! `Wrap.holds[T = C]()` PANICKED the CLI on every tree, and L3 — which lowers the paren-less
//! `Wrap[T = C].holds` to the applied term — made it the third spelling to (it used to answer a
//! silent `no solutions`). The query scan then refused all three (`load::query_bracket_errors`).
//!
//! 077 S3b step 2 (WI-20261127-V69PS; user, 2026-12-10, "Read brackets in queries"): the query
//! converter reads the bracket before a relation's goal as a rule body's converter does, so the
//! receiver bracket is READ now, not refused. `Wrap[T = Colour].holds`, applied or paren-less,
//! answers as `rule r :- Wrap[T = Colour].holds` does, and the bracket types the goal's column:
//! `Wrap[T = Colour].el(5)` is refused at the column, where the unbracketed `Wrap.el(5)` answers.
//! The call-site bracket on a relation stays refused, as on a rule-body goal: its routing finds
//! nothing the relation declares for it to bind (a query is typed where it is read, proposal 073
//! §6.2).
//!
//! BACK-OUT (measured with `docs/measurements/077-s3b/s3b2-backouts.py`'s switches over this file):
//! with the converter reading no bracket (QC) the bracket reaches the converter unread and the CLI
//! panics; with the loader refusing it before conversion, as before the step (QB), it is refused,
//! "type bracket is not read in a query pattern". Each fails the four rows that read a bracket.
//! The call-site row and the control pass either way, by design.
//!
//! WI-20260824-PAPX0 pairs the paren-less spelling with the dot `(Wrap[…]).holds`, which holds a
//! second copy of the bracket. The query reads the bracket once: a tuple type in it answers once in
//! either spelling, with no diagnostic.

use crate::common::{anthill, fixtures_dir};

fn query(goal: &str) -> crate::common::Output {
    let kb = fixtures_dir("wi_5g28a").join("wrap.anthill");
    anthill(&["query", "-p", kb.to_str().unwrap(), goal])
}

#[track_caller]
fn assert_refused(goal: &str, needle: &str) {
    let out = query(goal);
    assert!(
        out.code == 1 && out.has_diagnostic("error:", needle) && !out.stderr.contains("panicked"),
        "`{goal}` must be refused naming `{needle}`, not crash or answer; code {}\n\
         stdout:\n{}\nstderr:\n{}",
        out.code,
        out.stdout,
        out.stderr
    );
}

/// `goal` answers `true`, once, with no diagnostic.
#[track_caller]
fn assert_answers_once(goal: &str) {
    let out = query(goal);
    assert!(
        out.code == 0
            && out.has_stdout_line("true")
            && out.has_stdout_line("1 solution(s)")
            && !out.stderr.lines().any(|l| l.starts_with("error:") || l.starts_with("warning:"))
            && !out.stderr.contains("panicked"),
        "`{goal}` must answer `true` once, with no diagnostic; code {}\nstdout:\n{}\nstderr:\n{}",
        out.code,
        out.stdout,
        out.stderr
    );
}

/// The paren-less receiver bracket is read, as in a rule body. FAILS under QC and QB (module doc).
#[test]
fn a_paren_less_receiver_bracket_is_read() {
    assert_answers_once("q5g28a.Wrap[T = q5g28a.Colour].holds");
}

/// The applied receiver bracket is read, as in a rule body. FAILS under QC and QB (module doc).
#[test]
fn an_applied_receiver_bracket_is_read() {
    assert_answers_once("q5g28a.Wrap[T = q5g28a.Colour].holds()");
}

/// The bracket types the goal's column: `Wrap[T = Colour].el(5)` is refused at the column, where
/// `el(red)` answers. THE CONTROL: unbracketed, `Wrap.el(5)` answers, its `T` open — so the refusal
/// is the bracket's. FAILS under QC and QB (module doc).
#[test]
fn the_receiver_bracket_types_the_goals_column() {
    assert_answers_once("q5g28a.Wrap[T = q5g28a.Colour].el(q5g28a.Colour.red)");
    assert_refused(
        "q5g28a.Wrap[T = q5g28a.Colour].el(5)",
        "type mismatch in el._1 (rule-column): expected Colour, got Int64",
    );
    assert_answers_once("q5g28a.Wrap.el(5)");
}

#[test]
fn a_call_site_bracket_is_refused() {
    assert_refused(
        "q5g28a.Wrap.holds[T = q5g28a.Colour]()",
        "a callee with no type-parameter list",
    );
}

/// A tuple type in the bracket is read once in either spelling (PAPX0, module doc).
#[test]
fn a_structural_entry_is_read_once_in_either_spelling() {
    for goal in [
        "q5g28a.Wrap[T = (q5g28a.Colour, q5g28a.Colour)].holds",
        "q5g28a.Wrap[T = (q5g28a.Colour, q5g28a.Colour)].holds()",
    ] {
        assert_answers_once(goal);
    }
}

#[test]
fn the_unbracketed_goal_answers() {
    // CONTROL — passes with the change backed out, by design: the fixture and the goal
    // are sound, so each refusal above is about its bracket alone.
    let out = query("q5g28a.Wrap.holds");
    assert!(
        out.code == 0 && out.has_stdout_line("true"),
        "stdout:\n{}\nstderr:\n{}",
        out.stdout,
        out.stderr
    );
}
