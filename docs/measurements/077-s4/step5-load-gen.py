#!/usr/bin/env python3
"""Proposal 077 stage S4, step 5 (docs/design/077-s4-plan.md, section 10): THE TIME OF A LOAD
WHERE A SORT'S `fill` IS WRITTEN IN A BLOCK, beside the same sort whose `fill` the load makes.

Writes three programs into the directory given as its argument:
  empty.anthill    a namespace with nothing in it: the cost of loading the library and a program
  made.anthill     78 sorts with constructors and no domain block: the load makes 139 `fill`
                   clauses with 190 field goals, about what it makes for the standard library
                   (139 clauses, 194 field goals: step4-made-clauses.txt)
  written.anthill  the same 78 sorts, each with its `fill` written in a `SortDomain` block, as
                   step 5 would make it
  written-enums.anthill    a block in the 23 sorts whose constructors have no field (23 blocks,
                           69 clauses, no field goal), and none in the other 55
  written-records.anthill  a block in the other 55 sorts (55 blocks, 70 clauses, 190 field
                           goals), and none in the 23

The field types follow the library's mix (step4-made-clauses.txt): of ten fields, six are a
`String`, one an `Option[String]`, one an `Int64` or a `Float`, and two another sort of the file.
"""
import sys

MIX = ["String", "String", "E{e}", "String", "Option[T = String]", "String", "Int64", "String",
       "E{e}", "String", "String", "List[T = String]", "String", "Float", "E{e}", "String",
       "Option[T = String]", "String", "Bool", "String"]


def program(with_blocks, with_sorts: bool) -> str:
    enum_blocks = with_blocks in (True, "enums")
    record_blocks = with_blocks in (True, "records")
    out = ["namespace s5",
           "  import anthill.prelude.{Int64, Float, Bool, String, List, Option}",
           "  import anthill.reflect.{SortDomain}", ""]
    if not with_sorts:
        return "\n".join(out + ["end", ""])
    k = 0  # runs through MIX

    def field_type() -> str:
        nonlocal k
        t = MIX[k % len(MIX)].format(e=k % 23)
        k += 1
        return t

    # 23 sorts of three constructors with no field: 69 clauses
    for i in range(23):
        out.append(f"  sort E{i}")
        names = [f"e{i}a", f"e{i}b", f"e{i}c"]
        out += [f"    entity {n}" for n in names]
        if enum_blocks:
            out.append(f"    provides SortDomain[T = E{i}] where")
            out += [f"      rule fill({n}) :- true" for n in names]
            out.append("    end")
        out.append("  end")
    # 40 sorts of one constructor with four fields: 40 clauses, 160 field goals
    for i in range(40):
        types = [field_type() for _ in range(4)]
        fields = ", ".join(f"f{j}: {t}" for j, t in enumerate(types))
        out.append(f"  sort R{i}")
        out.append(f"    entity r{i}({fields})")
        if record_blocks:
            head = ", ".join(f"f{j}: ?v{j}" for j in range(4))
            goals = ", ".join(f"SortDomain[T = {t}].fill(?v{j})" for j, t in enumerate(types))
            out.append(f"    provides SortDomain[T = R{i}] where")
            out.append(f"      rule fill(r{i}({head})) :- {goals}")
            out.append("    end")
        out.append("  end")
    # 15 sorts of one constructor with no field and one with two: 30 clauses, 30 field goals
    for i in range(15):
        types = [field_type() for _ in range(2)]
        fields = ", ".join(f"f{j}: {t}" for j, t in enumerate(types))
        out.append(f"  sort M{i}")
        out.append(f"    entity m{i}none")
        out.append(f"    entity m{i}({fields})")
        if record_blocks:
            head = ", ".join(f"f{j}: ?v{j}" for j in range(2))
            goals = ", ".join(f"SortDomain[T = {t}].fill(?v{j})" for j, t in enumerate(types))
            out.append(f"    provides SortDomain[T = M{i}] where")
            out.append(f"      rule fill(m{i}none) :- true")
            out.append(f"      rule fill(m{i}({head})) :- {goals}")
            out.append("    end")
        out.append("  end")
    # THE CONTROL that the two programs have the same domains: three typed columns to ask.
    out += ["", "  rule anyE(?x: E0) :- true", "  rule anyM(?x: M0) :- true",
            "  rule chkR(?x) :- SortDomain[T = R0].check(?x)", "end", ""]
    return "\n".join(out)


if __name__ == "__main__":
    d = sys.argv[1]
    for name, blocks, sorts in [("empty", False, False), ("made", False, True), ("written", True, True),
                                ("written-enums", "enums", True), ("written-records", "records", True)]:
        with open(f"{d}/{name}.anthill", "w") as f:
            f.write(program(blocks, sorts))
