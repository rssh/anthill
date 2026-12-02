## Attributes

- id: WI-20261202-KXRJ9-an-extent-read-drops-a
- created: 2026-12-02T11:23:14Z

- status: Open
- status_agent: user
- status_at: 2026-12-02T11:23:14Z

- acceptance: cargo-test, scaland-sbt-test

## Description

AN EXTENT READ DROPS A FLOUNDERED ROW SILENTLY. KnowledgeBase::read_facts_resolved (kb/extent.rs) refuses loudly on a truncated search and on a fault — 'a missing answer is undecided, not refuted' — but filters solutions with a residual (.filter(|s| s.residual.is_empty())) and returns the short list with no signal. Its doc says so deliberately ('a FLOUNDERED solution proves nothing and is dropped'), and WI-20261202-KDHQQ fixed the same reading for the integrity guards: a branch no answer settled is neither a row nor its absence. The readers behind it — cpp-gen's realization-row readers, anthill run's entry discovery, the work-item store — get fewer rows than the relation may hold.

Found by /code-review (WI-20261202-KDHQQ round 2), by reading; NOT measured — the ticket's first step is a fixture: a bodied rule of a resolved extent with a clause that waits on a variable nothing binds (gt(?x, ?y)).

WHAT IS ASKED. Decide with the user: a residual solution is an ExtentReadError (a new Undecided variant naming the goal left, as the guards' report does), or the read resolves Residuals::DropAndRecord and refuses when ResolveStats::dropped_residual is set. Either way the doc's 'proves nothing and is dropped' goes.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh): the fixture's read is refused naming the goal left; a read with no floundering row is as before; every other suite as before.

