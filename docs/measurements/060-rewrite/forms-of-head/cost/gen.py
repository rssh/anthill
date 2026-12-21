#!/usr/bin/env python3
"""060 rewritten, §2.9 (docs/design/060-rewrite.md): what a lookup costs in each form of a typed head.

Writes one program per form and per shape of the data. Every program holds the same facts: K types,
N facts at each. A type is a number here (it stands for the type, or for its hash). Each fact has
two columns, an Int64 and a String, and both columns have the type of the fact.

  base(?k, ?r)       the loop alone: `pick` gives the types looked up, `rep` repeats
  probe(?k, ?r, ?a)  the loop, and one lookup at the type ?k with both values unbound

    gen.py <output directory>
"""
import sys, os

SHAPES = {
    # name: (K types, N facts at each, types looked up, repeats)
    "many-types": (2000, 1, 20, 500),     # 2000 facts; 10 000 lookups, 1 answer each
    "some-types": (50, 40, 5, 50),        # 2000 facts;    250 lookups, 40 answers each
    "two-types": (2, 1000, 2, 5),         # 2000 facts;     10 lookups, 1000 answers each
}

FORMS = {
    # name: (declarations, fact, lookup)
    "key-first": (
        "",
        "fact h(key({k}, {k}), {i}, \"s{i}\")",
        "h(key(?k, ?k), ?a, ?b)"),
    "typed-head": (            # TypedHead(origin, key)
        "  sort H\n    entity hrow(a: Int64, b: String)\n  end\n",
        "fact th(hrow({i}, \"s{i}\"), key({k}, {k}))",
        "th(hrow(?a, ?b), key(?k, ?k))"),
    "typed-head-rel-first": (  # TypedHead(relation, key, origin)
        "  sort H\n    entity hrow(a: Int64, b: String)\n  end\n  sort Rel\n    entity relH\n  end\n",
        "fact th(relH, key({k}, {k}), hrow({i}, \"s{i}\"))",
        "th(relH, key(?k, ?k), hrow(?a, ?b))"),
    "typed-arg": (             # Typed(pattern, type)
        "  sort Typed[T]\n    entity typed(v: T, ty: Int64)\n  end\n",
        "fact h(typed({i}, {k}), typed(\"s{i}\", {k}))",
        "h(typed(?a, ?k), typed(?b, ?k))"),
    "typed-arg-type-first": (  # Typed(type, pattern)
        "  sort Typed[T]\n    entity typed(ty: Int64, v: T)\n  end\n",
        "fact h(typed({k}, {i}), typed({k}, \"s{i}\"))",
        "h(typed(?k, ?a), typed(?k, ?b))"),
    "named-arg": (
        "",
        "fact h(a: {i}, b: \"s{i}\", ta: {k}, tb: {k})",
        "h(a: ?a, b: ?b, ta: ?k, tb: ?k)"),
    # A wrapper with positional places: a tuple. An entity's fields are named, and the tree walks
    # named arguments by the number the symbol table gave each name when it first met it
    # (`sort_named_keys_for_matching`), which is neither the declared order nor alphabetical order:
    # `typed(v, ty)` and `typed(ty, v)` above are walked alike. See the two `fresh` forms below.
    "pair-type-first": (
        "",
        "fact h(({k}, {i}), ({k}, \"s{i}\"))",
        "h((?k, ?a), (?k, ?b))"),
    "pair-value-first": (
        "",
        "fact h(({i}, {k}), (\"s{i}\", {k}))",
        "h((?a, ?k), (?b, ?k))"),
    # The key-first form with the type as a term three levels deep, where the others have a number.
    # The type in the relation's name, as Java and C++ mangle a name: one relation per type. A
    # hand-written goal cannot compute a name, so every lookup is at the first type.
    "mangled": (
        "",
        "fact h{k}({i}, \"s{i}\")",
        "h1(?a, ?b)"),
    # No type at all: a plain relation of two columns, looked up by one column with the other
    # unbound. The column the goal gives is the first, or the second.
    "plain-given-first": (
        "",
        "fact h({k}, {i})",
        "h(?k, ?a)"),
    "plain-given-second": (
        "",
        "fact h({i}, {k})",
        "h(?a, ?k)"),
    # The entity wrapper again, with field names nothing else in the program or the library uses.
    # The tree walks named arguments by the number the symbol table gave each name
    # (`sort_named_keys_for_matching`: `keys.sort_unstable_by_key(|s| s.to_bits())`), so these two
    # show whether the order an entity declares its fields in decides that number.
    "typed-arg-fresh-type-first": (
        "  sort Typed[T]\n    entity typed(zqty: Int64, zqval: T)\n  end\n",
        "fact h(typed({k}, {i}), typed({k}, \"s{i}\"))",
        "h(typed(?k, ?a), typed(?k, ?b))"),
    "typed-arg-fresh-value-first": (
        "  sort Typed[T]\n    entity typed(zqval: T, zqty: Int64)\n  end\n",
        "fact h(typed({i}, {k}), typed(\"s{i}\", {k}))",
        "h(typed(?a, ?k), typed(?b, ?k))"),
    "key-first-term": (
        "  sort TyT\n    entity tb(n: Int64)\n    entity tl(of: TyT)\n  end\n  sort KeyT\n    entity keyT(a: TyT, b: TyT)\n  end\n",
        "fact h(keyT(tl(tl(tb({k}))), tl(tl(tb({k})))), {i}, \"s{i}\")",
        "h(keyT(tl(tl(tb(?k))), tl(tl(tb(?k)))), ?a, ?b)"),
}

def nest(depth, leaf):
    """A type as a term `depth` levels deep: nest(3, "5") is tl(tl(tb(5)))."""
    return "tl(" * (depth - 1) + f"tb({leaf})" + ")" * (depth - 1)

# The key-first form again, with the type a deeper term: what the walk of a larger type costs,
# against a number, which is what one id or one hash would be.
for _depth in (30, 100):
    FORMS[f"key-first-term-{_depth}"] = (
        FORMS["key-first-term"][0],
        "fact h(keyT(" + nest(_depth, "{k}") + ", " + nest(_depth, "{k}") + "), {i}, \"s{i}\")",
        "h(keyT(" + nest(_depth, "?k") + ", " + nest(_depth, "?k") + "), ?a, ?b)")

# The same, with the type a constant of the rule's text (always the first type), where the forms
# above bind `?k` inside the type when the call runs. The difference is the cost of building the
# goal's type term at each call; what is left is the tree's walk of it.
FORMS["key-first-const"] = ("", FORMS["key-first"][1], "h(key(1, 1), ?a, ?b)")
for _depth in (30, 100):
    FORMS[f"key-first-term-{_depth}-const"] = (
        FORMS["key-first-term"][0],
        FORMS[f"key-first-term-{_depth}"][1],
        "h(keyT(" + nest(_depth, "1") + ", " + nest(_depth, "1") + "), ?a, ?b)")

def program(form, shape):
    decls, fact, lookup = FORMS[form]
    K, N, picked, reps = SHAPES[shape]
    out = ["namespace m", "  import anthill.prelude.{Int64, String}",
           "  sort Key\n    entity key(a: Int64, b: Int64)\n  end", decls.rstrip("\n")]
    step = K // picked
    for p in range(picked):
        out.append(f"  fact pick({1 + p * step})")
    for r in range(1, reps + 1):
        out.append(f"  fact rep({r})")
    for k in range(1, K + 1):
        for j in range(N):
            out.append("  " + fact.format(k=k, i=k * 10000 + j))
    out.append("  rule base(?k, ?r) :- pick(?k), rep(?r)")
    out.append(f"  rule probe(?k, ?r, ?a) :- pick(?k), rep(?r), {lookup}")
    out.append("end")
    return "\n".join(l for l in out if l) + "\n"

if __name__ == "__main__":
    d = sys.argv[1]
    os.makedirs(d, exist_ok=True)
    for shape in SHAPES:
        for form in FORMS:
            with open(os.path.join(d, f"{shape}.{form}.anthill"), "w") as f:
                f.write(program(form, shape))
