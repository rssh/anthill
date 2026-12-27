## Attributes

- id: WI-20261227-SWHZ7-a-list-in-a-list-lets-an
- created: 2026-12-27T00:25:11Z

- status: Open
- status_agent: claude
- status_at: 2026-12-27T00:25:11Z

- acceptance: cargo-test

- tags: typing

## Description

A LIST IN A LIST LETS AN OPERATION WRITE WHAT IT DOES NOT DECLARE. Found beside WI-20261020-JV9J6, and there without it.

MEASURED on 49795dfeb:

  import anthill.prelude.{Int64, Cell, Modify, List, cons, nil}
  operation put(c: Cell[V = Int64], n: Int64) -> Int64 effects Modify[c] =
    let _ = Cell.set(c, n)
    n
  sort S
    effects E = ?
    entity mk(g: List[T = List[T = (z: Cell[V = Int64]) -> Int64 @ {E}]])
  end
  operation run1(l: List[T = (z: Cell[V = Int64]) -> Int64 @ {}], q: Cell[V = Int64]) -> Int64 =
    match l
      case cons(w, _) -> w(q)
      case nil() -> 0
  operation use(q: Cell[V = Int64]) -> Int64 =
    let b: S[E = {}] = mk(g: [[lambda (z: Cell[V = Int64]) -> put(q, 5)]])
    match b.g
      case cons(l, _) -> run1(l, q)
      case nil() -> 0
  operation go() -> Int64 =
    let c: Cell[V = Int64] = Cell.new(1)
    use(c) * 10 + Cell.get(c)

`go()` answers 55: `use` declares no effect and the cell went from 1 to 5. `g: cons([lambda …], nil())` is the same. With one list, `entity mk(g: List[T = (z: …) -> Int64 @ {E}])` and `[lambda …]`, the annotation is refused, "expected S[E = {}], got S[E = Modify[T = q]]", which is the right answer here too. Fields `List[T = Option[T = (z: …) -> Int64 @ {E}]]` given `[some(lambda …)]`, and `List[T = Option[T = List[T = (z: …) -> Int64 @ {E}]]]` given `[some([lambda …])]`, answer 55 at `E = {}` too (these two measured with WI-20261020-JV9J6 in).

WHY. `hint_declares_the_element` (kb/typing/constructor.rs) says a hint that is callable and holds a variable does not declare a literal's element type, so that the elements say what the variable is (WI-20261014-N2YEK). It asks whether the hint's HEAD is callable. The outer literal's element hint is `List[T = (z: …) -> Int64 @ {E}]`: its head is `List`, so it declares, `E` reaches no element, and the annotation closes it.

TRIED AND TAKEN BACK: asking whether the hint holds a callable at any depth (`type_contains_callable`), still with `type_is_ground`. It refuses the program above, and also refuses element types that ARE declared:

  operation mk[A](f: (x: A) -> Int64) -> List[T = (f: (x: A) -> Int64, v: Sp)] = [(f: f, v: car(n: 1)), (f: f, v: van(n: 2))]

over `Car` and `Van` providing `Sp`: the enclosing operation's own `A` is a rigid and not ground, so the literal joined its elements, which have no join. The same under an annotated `let`, at `use[A = A]([…])`, and at a parameter that leaves a row unwritten (`@ {?}`). `type_is_determined` would admit the rigid and not the unwritten row.

WHAT IT NEEDS. The question is whether the hint holds a variable that THIS call or construction instantiates; an enclosing operation's parameter and an unwritten slot are not such variables. `holds_no_parameter_the_call_instantiates` (value_type.rs) asks it where the slot's owner is known; the literal's check has the hint alone.

ACCEPTANCE. The program above is refused at the annotation, with its `cons` spelling and the `Option` one; with a function that writes nothing it loads at `E = {}`, and at `E = {Modify[q]}` it is refused as the single list is. The four declared shapes above load and answer. Each is a row that drives the program. Families green, full gate green.

