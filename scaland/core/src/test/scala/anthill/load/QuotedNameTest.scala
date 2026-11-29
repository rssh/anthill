package anthill.load

import anthill.codegen.scala.StdlibFixture
import anthill.kb.{KnowledgeBase, LoadFixture}
import anthill.term.{Literal, Term, TermId, Var}
import anthill.resolve.SearchStream

/** WI-20261128-XFD17 — A QUOTE OF A NAME IS THE NAME, one level (proposal 068 §1.3, decided with
  * the user 2026-11-29). `quoted(term: tagged)` is `tagged`, and `quoted(term: Colour.red)` the
  * constructor's name, so a goal writing the bare name meets a fact writing the quoted one. The
  * rule strips the name's own level, asked of what is WRITTEN inside the quote:
  * `quoted(term: quoted(term: tagged))` is `quoted(term: tagged)`, and a pattern that takes the
  * quote apart reads the name. A call keeps the wrapper. Rustland's twin is
  * `wi_xfd17_a_head_is_data_test` (`a_quote_of_a_name_is_the_name`,
  * `a_quote_of_a_quote_keeps_one_level`). The stdlib is loaded for `anthill.reflect.quoted`.
  *
  * BACKED OUT, measured: `Loader.quotedName` answering `None` fails `bare`, `dotted` and
  * `dottedConst` (the fact holds the quote, the goal the name), and `part` and `stored`, the
  * two levels held; the written-quote test in it answering `false` fails `part` and `stored`,
  * the two levels held as `tagged`. `twoLevels` passes either way BY DESIGN, its goal built as
  * its fact is, and `callKept` is the control that a call keeps the wrapper. */
class QuotedNameTest extends munit.FunSuite:

  private val src =
    """namespace zzqn
      |  import anthill.prelude.Int64
      |  import anthill.reflect.{Term, quoted}
      |  import zzqn.inner.K
      |  sort Colour
      |    entity red
      |  end
      |  entity tagged
      |  namespace inner
      |    const K: Int64 = 5
      |  end
      |  entity f(n: Int64)
      |  fact held(quoted(term: tagged))
      |  fact heldDotted(quoted(term: Colour.red))
      |  fact heldConst(quoted(term: inner.K))
      |  fact heldTwo(quoted(term: quoted(term: tagged)))
      |  fact heldCall(quoted(term: f(n: 1)))
      |  rule bare(1) :- held(tagged)
      |  rule dotted(1) :- heldDotted(red)
      |  rule dottedConst(1) :- heldConst(quoted(term: K))
      |  rule twoLevels(1) :- heldTwo(quoted(term: quoted(term: tagged)))
      |  rule part(?c) :- heldTwo(quoted(term: ?c))
      |  rule stored(?w) :- heldTwo(?w)
      |  rule callKept(?c) :- heldCall(quoted(term: ?c))
      |end
      |""".stripMargin

  /** A reified answer, rendered by local names: scaland has no term printer. */
  private def show(kb: KnowledgeBase, id: TermId): String = kb.getTerm(id) match
    case Term.Ref(s) => kb.resolveSym(s)
    case Term.Ident(s) => kb.resolveSym(s)
    case Term.Const(Literal.IntLit(n)) => n.toString
    case Term.Fn(f, pos, named) =>
      val args = pos.toSeq.map(show(kb, _)) ++ named.toSeq.map((k, v) => s"${kb.resolveSym(k)}: ${show(kb, v)}")
      s"${kb.resolveSym(f)}(${args.mkString(", ")})"
    case other => other.toString

  private def bound(kb: KnowledgeBase, qn: String)(using munit.Location): IndexedSeq[String] =
    val sym = kb.tryResolveSymbol(qn).getOrElse(fail(s"`$qn` must resolve — fixture drift"))
    val vt = kb.alloc(Term.Var(Var.Global(kb.freshVar(kb.intern("x")))))
    val goal = kb.alloc(Term.Fn(sym, IArray(vt), IArray.empty))
    SearchStream.resolve(kb, goal).allSolutions(kb).map(s => show(kb, kb.reify(vt, s.subst))).toIndexedSeq

  test("a quote of a name is the name, and a quote of a quote keeps one level") {
    val kb = StdlibFixture.kbWith(LoadFixture.parsed(src, "quoted_name.anthill"))
    assertEquals(bound(kb, "zzqn.bare"), IndexedSeq("1"), "the bare goal meets the quoted name")
    assertEquals(bound(kb, "zzqn.dotted"), IndexedSeq("1"), "a dotted constructor's name too")
    assertEquals(bound(kb, "zzqn.dottedConst"), IndexedSeq("1"), "a dotted const's name is its bare one's")
    assertEquals(bound(kb, "zzqn.twoLevels"), IndexedSeq("1"), "the two levels written as the fact")
    assertEquals(bound(kb, "zzqn.part"), IndexedSeq("tagged"), "a pattern takes the outer quote apart")
    assertEquals(bound(kb, "zzqn.stored"), IndexedSeq("quoted(term: tagged)"), "one level is the name's own")
    assertEquals(bound(kb, "zzqn.callKept"), IndexedSeq("f(n: 1)"), "a call keeps the wrapper")
  }
