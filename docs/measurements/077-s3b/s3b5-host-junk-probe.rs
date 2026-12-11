//! 077 S3b step 5 PROBE (temporary, not for commit) — row 1's junk list, handed in by a host.

use anthill_core::eval::value::Value;
use anthill_core::eval::{EvalError, Interpreter};
use anthill_core::kb::resolve::ResolveConfig;

const SRC: &str = "
namespace s3b5j
  import anthill.prelude.{Int64, List}
  import anthill.prelude.List.{cons, nil}
  sort Src
    operation junk() -> List[T = Int64] @[host_implemented]
  end
  provides Src language rust
    artifact \"nowhere.rs\"
    operation_map { junk: \"s3b5_junk\" }
  end
  rule memX(?x: Int64, ?l) :- (?l <=> cons(head: ?x, tail: ?)) | (?l <=> cons(head: ?, tail: ?t), memX(?x, ?t))
  rule memU(?x, ?l) :- (?l <=> cons(head: ?x, tail: ?)) | (?l <=> cons(head: ?, tail: ?t), memU(?x, ?t))
  rule viaRule(?n) :- memX(5, Src.junk()), ?n <=> 1
  rule viaVar(?n) :- ?l <=> Src.junk(), memX(5, ?l), ?n <=> 1
end
";

fn junk(interp: &mut Interpreter, _args: &[Value]) -> Result<Value, EvalError> {
    let kb = interp.kb_mut();
    let cons = kb.resolve_symbol("anthill.prelude.List.cons");
    let (head, tail) = (kb.intern("head"), kb.intern("tail"));
    Ok(kb.fn_value(cons, vec![], vec![(head, Value::Int(5)), (tail, Value::Str("junk".into()))]))
}

#[test]
fn s3b5_probe_junk_from_a_host() {
    let mut kb = crate::common::try_load_kb_prepared(SRC, |kb| {
        kb.register_host_fn("s3b5_junk", 0, junk).expect("registered");
    })
    .unwrap_or_else(|e| panic!("{e:?}"));
    let config = ResolveConfig { max_depth: 100_000, max_steps: 10_000_000, ..ResolveConfig::default() };
    let mode = std::env::var("ANTHILL_S3B5").unwrap_or_default();
    for q in [
        "s3b5j.memX(5, s3b5j.Src.junk())",
        "s3b5j.memU(5, s3b5j.Src.junk())",
        "s3b5j.viaRule(?n)",
        "s3b5j.viaVar(?n)",
        "s3b5j.memX(5, [5, 6])",
    ] {
        let refusals = crate::common::query_pattern_refusals(&mut kb, q);
        if !refusals.is_empty() {
            eprintln!("PROBE [{mode}] {q}: refused {refusals:?}");
            continue;
        }
        let goal = crate::common::query_pattern_term(&mut kb, q);
        let (solutions, stats) = kb.resolve_typed_with_stats(&goal, &config);
        let definite = solutions.iter().filter(|s| s.is_definite()).count();
        eprintln!("PROBE [{mode}] {q}: {} solutions, {definite} definite, truncated {}", solutions.len(), stats.truncated);
    }
}
