//! `--simp-limit N` — the most `@[simp]` rewrites a chain may take at one call, an option of
//! the load (`LoadOptions::simp_limit`, default 100). Every command that loads a program
//! takes it: `load`, `query`, `check`, `prove` and `run`. A call an equation still applies
//! to after the limit is a load error, and the error names the flag.
//!
//! [`program`]'s `peel` chain takes 151 rewrites, in a rule body and in `main`. Each row runs
//! one command twice: at the default the load is refused, naming the limit 100, and at
//! `--simp-limit 151` the command does its work.
//!
//! BACK-OUTS, MEASURED: `LoadSettings::options` answering the default options fails every
//! row, at its run with the flag; each command's own call given the default options fails
//! that command's row alone. So do the typer's fuel at the default and a load that does not
//! keep its option, every row (`anthill-core`'s `simp_defined_call_test`, (7) and (9)).

use crate::common::{anthill, write_temp, Output};

/// The program, its file written once per row under the row's own name.
fn program(name: &str) -> String {
    let chain = format!("peel({}z(k: 0){})", "s(n: ".repeat(150), ")".repeat(150));
    let src = format!(
        "namespace test.simplimitcli
  import anthill.cli.Main
  import anthill.prelude.{{Int64, String, List}}

  sort Nat
    entity z(k: Int64)
    entity s(n: Nat)
  end

  operation peel(n: Nat) -> Int64
  rule peelS: peel(s(n: ?x)) <=> peel(?x) @[simp]
  rule peelZ: peel(z(k: ?k)) <=> ?k @[simp]

  rule viaPeel(?v) :- ?v <=> {chain}

  sort App
    requires anthill.cli.Main
    operation main(args: List[T = String]) -> Int64 = {chain} + 7
  end
end
"
    );
    write_temp(&format!("{name}.anthill"), &src).to_str().unwrap().to_string()
}

/// Runs `command` without the flag, and asserts the load is refused at the default limit;
/// then with `--simp-limit 151`, and returns what it did. `args` holds `{file}` where the
/// program's path goes.
fn at_default_then_raised(name: &str, command: &str, args: &[&str]) -> Output {
    let file = program(name);
    let run = |flag: &[&str]| {
        let mut full = vec![command];
        full.extend_from_slice(flag);
        full.extend(args.iter().map(|a| if *a == "{file}" { file.as_str() } else { a }));
        anthill(&full)
    };
    let refused = run(&[]);
    assert_ne!(refused.code, 0, "`{command}` refuses the load at the default: {}", refused.stdout);
    assert!(
        refused.has_diagnostic(
            "error:",
            "which equations had already rewritten 100 times, the limit. An equation that \
             applies is applied at load. Make the equations end sooner, take `@[simp]` off one \
             that undoes another, or raise the limit (`--simp-limit`)"
        ),
        "`{command}` names the default limit and the flag:\n{}",
        refused.stderr,
    );
    run(&["--simp-limit", "151"])
}

#[test]
fn load_takes_the_limit() {
    let out = at_default_then_raised("simplimit-load", "load", &["{file}"]);
    assert_eq!(out.code, 0, "loads at 151:\n{}", out.stderr);
    assert!(out.stdout.contains("loaded:"), "{}", out.stdout);
}

#[test]
fn query_takes_the_limit() {
    let out = at_default_then_raised(
        "simplimit-query",
        "query",
        &["--path", "{file}", "test.simplimitcli.viaPeel(?v)"],
    );
    assert_eq!(out.code, 0, "answers at 151:\n{}", out.stderr);
    assert!(
        out.has_stdout_line("?v = 0") && out.has_stdout_line("1 solution(s)"),
        "`viaPeel` answers 0:\n{}",
        out.stdout,
    );
}

#[test]
fn check_takes_the_limit() {
    let out = at_default_then_raised("simplimit-check", "check", &["--shallow", "{file}"]);
    assert_eq!(out.code, 0, "checks at 151:\n{}", out.stderr);
    assert!(out.stdout.contains("loaded:"), "{}", out.stdout);
}

#[test]
fn prove_takes_the_limit() {
    let out = at_default_then_raised(
        "simplimit-prove",
        "prove",
        &["{file}", "--dry-run", "--no-cache"],
    );
    assert_eq!(out.code, 0, "loads at 151:\n{}", out.stderr);
    assert!(
        out.stderr.contains("no proof obligations found in loaded KB"),
        "the program states nothing to prove:\n{}",
        out.stderr,
    );
}

/// `main` is `peel(…) + 7`: the chain rewritten at load to `0`, the run exits 7.
#[test]
fn run_takes_the_limit() {
    let out = at_default_then_raised("simplimit-run", "run", &["{file}"]);
    assert_eq!(out.code, 7, "`main` runs to 7 at 151:\n{}", out.stderr);
}
