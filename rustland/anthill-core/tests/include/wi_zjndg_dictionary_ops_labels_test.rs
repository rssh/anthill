//! WI-20261205-ZJNDG — a dictionary's `ops` is a positional tuple, one component per operation of
//! its spec, and a tuple is read by its `_N` labels; nothing interned them where the tuple was
//! built (`DictionaryOps::from_pairs`), so a dictionary wider than every tuple the knowledge base
//! had interned labels for panicked where it was read: "tuple view: positional label `_N` not
//! interned". The place that reads one is a guard's proof: `Error[EmptyStream] :- isEmpty(s)` at
//! a call that hands `s` a value of a sort with abstract values asks `isEmpty(Instance(<its
//! dictionary>, value))` (proposal 073 §2), and the proof walks the dictionary.
//!
//! The standard library's own load leaves `_1` … `_33` interned, so a library dictionary was read
//! safely in every LATER load, and a program's spec of more operations was not. One call over the
//! library and a program (`ANTHILL_TEST_FRESH_LOAD=1`) types the program before anything interns
//! `_4`, so `List`'s `Stream` dictionary, 17 wide, panicked there: wi818's
//! `sld_head_law_still_proves_once` and wi_wf14z's `a_projection_in_a_result_is_read_off_the_argument`
//! failed under that recipe alone.
//!
//! BACK-OUT, MEASURED (2026-12-20, `from_pairs` interning nothing): on the shared base both rows
//! below fail with the panic, the first at `_34`, the second at `_4`; under
//! `ANTHILL_TEST_FRESH_LOAD=1` both fail at `_4`, and so do wi818's and wi_wf14z's rows.

/// How many positional labels the knowledge base holds, `_1` up.
fn widest_interned(kb: &anthill_core::kb::KnowledgeBase) -> usize {
    (0..)
        .take_while(|&i| kb.positional_label_symbol(i).is_some())
        .count()
}

/// The spec's operations past `isEmpty`, `elem` and `first`: enough that its dictionary is wider
/// than any tuple the standard library's load interns labels for (the control in the row).
const MORE_OPS: usize = 40;

/// A user sort with abstract values (`Coll`: no constructor of its own, receives on itself), of
/// `MORE_OPS + 3` operations, whose `first` is guarded by `isEmpty`; `Bag` provides it, and the
/// rule's call and `pickOp`'s hand `first` a `Bag`, which the guard's proof reads as an instance
/// of `Coll`.
fn wide_spec_program() -> String {
    let mut more = String::new();
    for i in 1..=MORE_OPS {
        more.push_str(&format!("    operation op{i}(c: Self) -> Int64 = {i}\n"));
    }
    format!(
        "namespace wizjndg.wide
  import anthill.prelude.{{Int64, Bool, EmptyStream}}
  import anthill.prelude.EmptyStream.{{empty_stream}}
  import wizjndg.wide.Coll.{{first}}

  sort Coll
    sort T = ?
    operation isEmpty(c: Self) -> Bool = false
    operation elem(c: Self) -> c.T
    operation first(c: Self) -> c.T effects {{ Error[EmptyStream] :- isEmpty(c) }} =
      if isEmpty(c) then Error.raise(empty_stream) else elem(c)
{more}  end

  sort Bag
    entity bag(n: Int64)
    provides Coll[T = Int64]
    operation elem(c: Bag) -> Int64 = 1
  end

  rule pick(?r: Int64) :- first(bag(n: 1)) = ?r
  operation pickOp() -> Int64 = first(bag(n: 1))
end
"
    )
}

/// A DICTIONARY WIDER THAN ANY TUPLE THE LOAD INTERNED LABELS FOR LOADS AND ANSWERS — in the
/// product's order, the library first and the program a later load. The guard's proofs — the
/// rule's and `pickOp`'s, each typed at load — read `Coll`'s dictionary at `Bag`, `MORE_OPS + 3`
/// wide, and `pickOp` runs through it to `Bag.elem`. CONTROL: the library's load interns fewer
/// labels than that, or this row would pass with nothing fixed; if the library grows past it, the
/// control fails and `MORE_OPS` must grow.
#[test]
fn a_dictionary_wider_than_every_interned_tuple_label_loads_and_answers() {
    let width = MORE_OPS + 3;
    let library = widest_interned(&crate::common::load_stdlib_kb());
    assert!(
        library < width,
        "the standard library's load interns `_1` … `_{library}`, as wide as the dictionary \
         this row reads ({width}): raise MORE_OPS so the row still measures the fix"
    );
    assert_eq!(
        crate::common::run_int64(&wide_spec_program(), "wizjndg.wide.pickOp"),
        Ok(1)
    );
}

/// THE LIBRARY'S OWN `Stream` DICTIONARY IN ONE CALL OVER THE LIBRARY AND THE PROGRAM. NOT THE
/// RECIPE, BY NAME: `LoadRecipe::OneShot` is the case — that load types the program before
/// anything interns a label past `_3`, where a later load reads the dictionary after the library
/// interned `_33` — so the gate, which runs the shared base, drives it here.
#[test]
fn the_librarys_stream_dictionary_is_read_in_one_call_over_library_and_program() {
    let src = "namespace wizjndg.oneshot
  import anthill.prelude.{Int64}
  import anthill.prelude.List.{cons, nil}
  import anthill.prelude.Stream.{head}

  rule pick7(?r: Int64) :- head(cons(7, nil)) = ?r
  operation pick7Op() -> Int64 = head(cons(7, nil))
end
";
    let (kb, _) = crate::common::expect_loaded(crate::common::recipe_load(
        &[src],
        None,
        anthill_core::kb::load::LoadOptions::default(),
        crate::common::LoadRecipe::OneShot,
        |_| {},
    ));
    let mut interp = anthill_core::eval::Interpreter::new(kb);
    anthill_core::eval::builtins::register_standard_builtins(&mut interp);
    let ran = interp
        .call(
            "wizjndg.oneshot.pick7Op",
            &anthill_core::eval::HostValue::all(&[]),
        )
        .map(|h| h.value);
    assert!(
        matches!(ran, Ok(anthill_core::eval::Value::Int(7))),
        "{ran:?}"
    );
}
