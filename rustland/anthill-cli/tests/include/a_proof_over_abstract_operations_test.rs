//! A PROOF OVER OPERATIONS THAT HAVE NO BODY takes what is known of them from the LAWS a program
//! writes, which are stored clauses. The user, 2026-12-28, of removing the equation that the loader
//! stored for each operation WITH a body (`operation_equation_test` of `anthill-core`): "except
//! situation, when we have abstract bodyless operations and proof over it".
//!
//! PASSES EITHER WAY, by design: the loader stored no equation of a body-less operation, and these
//! rows hold that the removal takes none of a program's own. What fails them is the law's own
//! back-out, which each row makes: the same proof with no law.

use crate::common::{anthill, prove_dry_run, write_temp, z3_available, Output};

const LAW: &str = "rule size_grow: Shape.size(Shape.grow(?x)) <=> add(Shape.size(?x), 1)";

/// The claim that growing makes smaller, a violation to refute, over any `T` that has a `Shape`.
fn program(name: &str, law: &str) -> String {
    format!(
        r#"
namespace test.absop.{name}
  import anthill.prelude.PartialOrd.{{lt}}
  import anthill.prelude.Numeric.{{add}}
  import anthill.prelude.{{Int64}}
  sort Shape
    sort T = ?
    operation size(x: T) -> Int64
    operation grow(x: T) -> T
    {law}
  end
  sort Scope
    sort T = ?
    requires test.absop.{name}.Shape[T = T]
    rule r(?a: T) :- lt(Shape.size(Shape.grow(?a)), Shape.size(?a))
    proof r by z3 end
  end
end
"#
    )
}

/// The assertions of `size` and `grow` that quantify: the laws the document holds.
fn laws(out: &Output) -> Vec<&str> {
    out.stdout
        .lines()
        .filter(|line| line.starts_with("(assert (forall ") && line.contains(".Shape.size@"))
        .collect()
}

/// The document handed to the solver states the law, and states none where none is written.
#[test]
fn the_document_holds_the_law_of_a_body_less_operation() {
    let with = prove_dry_run("with", &program("with", LAW));
    assert_eq!(with.diagnostics("error:").count(), 0, "{}", with.stderr);
    assert_eq!(laws(&with).len(), 1, "{}", with.stdout);
    let without = prove_dry_run("without", &program("without", ""));
    assert_eq!(
        without.diagnostics("error:").count(),
        0,
        "{}",
        without.stderr
    );
    assert_eq!(laws(&without), Vec::<&str>::new(), "{}", without.stdout);
}

/// …and the proof rests on it: proved with the law, a counterexample without.
#[test]
fn the_proof_rests_on_the_law() {
    if !z3_available() {
        return;
    }
    for (name, law, verdict) in [
        (
            "proved",
            LAW,
            "✓ test.absop.proved.Scope.r: proved (z3: unsat)",
        ),
        (
            "open",
            "",
            "✗ test.absop.open.Scope.r: COUNTEREXAMPLE (z3: sat)",
        ),
    ] {
        let path = write_temp(&format!("{name}.anthill"), &program(name, law));
        let out = anthill(&["prove", path.to_str().unwrap(), "--no-cache"]);
        assert!(
            out.has_stdout_line(verdict),
            "{name}; stdout:\n{}\nstderr:\n{}",
            out.stdout,
            out.stderr
        );
    }
}
