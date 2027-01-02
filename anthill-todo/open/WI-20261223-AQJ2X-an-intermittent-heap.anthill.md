## Attributes

- id: WI-20261223-AQJ2X-an-intermittent-heap
- created: 2026-12-23T20:56:08Z

- status: Open
- status_agent: user
- status_at: 2026-12-23T20:56:08Z

- acceptance: cargo-test

## Description

AN INTERMITTENT HEAP CORRUPTION ABORTS A TEST BINARY IN ABOUT ONE FULL GATE IN TEN, macOS ("malloc: *** error for object …: pointer being freed was not allocated", SIGABRT; once SIGSEGV). Found 2026-12-23 when a gate of a67f9fb20 aborted `wi_tests` 140 s into it; investigated that day with the user ("investigate now", then the sanitizers) and not found; filed with the user as a bug.

MEASURED (the logs under rustland/target reach back to 2026-12-13; 51 runs there have 30 or more binaries): five aborts, none in a run before 2026-12-16 — six such runs, too few to date a start by.

  2026-12-16 13:34  wi_tests        pointer being freed was not allocated
  2026-12-17 17:54  guardians_test  pointer being freed was not allocated
  2026-12-19 13:57  wi_tests        pointer being freed was not allocated
  2026-12-20 21:41  wi_tests        SIGSEGV
  2026-12-23 11:47  wi_tests        pointer being freed was not allocated

No test fails: the process dies, and the tests that had just finished differ every time (`wi_2yhz3`, `wi_50zmn`, `wi_zy11j`, `wi456`, guardians), so the corruption is in something every test does or shares, not in one row. The same build reran clean twice the same day (wi_tests 11 013 / 0 / 7).

THE ONE BACKTRACE (macOS crash report, 2026-12-23 12:11): the faulting thread is `wi456_sorted_set_collection_test::a_generic_consumer_keeps_a_nested_slot_binding`, in its `eval_fresh`, dropping its `Interpreter` → its `KnowledgeBase` → `KnowledgeBase::decl_sites` (`Vec<load::DeclSite>`) → a `DeclSite`'s `local: String` → `free` aborts. A `String` shares nothing in safe Rust and `decl_sites` is copied by `plain`, so that buffer is most likely the VICTIM: its memory was freed once before by whatever really owned it, reused, and freed again.

RULED OUT, 2026-12-23:

* A data race in Rust code — the first suspect, `common::SendableKb`'s `unsafe impl Send` over a `deep_clone` copy of the shared base. ThreadSanitizer (nightly 1.103.0-nightly 2026-12-22, `-Zsanitizer=thread -Zbuild-std`, anthill-core at opt-level 2) over all of `wi_tests` on six threads: 11 012 passed, 1 failed (`families::the_runner_names_a_program_that_kills_its_process`, which a sanitizer's own signal handling fails), NO race reported — and the positive control, a deliberate unsynchronized write from two threads in the same binary, was reported. Over a stress binary of 8 threads × 20 rounds of copy-the-base, load, evaluate, drop: no race.
* The shared base freeing its blocks: that stress binary at 16 threads × 150 rounds, under an allocator that recorded every block the base's build made and failed a free of one on any other thread: none, no crash.
* A free across test threads: an allocator writing the owning thread before every block, over a whole `wi_tests` run (passed): 23 cross-thread frees, every one the runtime's own (a spawned thread's closure and start-up block, the stack-overflow handler's thread map, a mutex's box, a thread-local destructor); no double free.
* By reading: every field of `KnowledgeBase::deep_clone` goes through `plain` (a `Clone + Send` bound, so no `Rc`) or an exhaustive copier, the three interners' `duplicate` too; no `thread_local!` holds an `Rc` into a base; nothing sets an environment variable; the grammar has no hand-written scanner; no dependency changed version since 2026-11-23.

NOT FOUND: AddressSanitizer (`-Zsanitizer=address`, opt-level 2, `RUST_MIN_STACK` 16 MiB) over all of `wi_tests`: 11 011 passed, 2 failed (the same family row; and an unregistered temporary file of the hunt's), no error — the corruption did not happen in that run. What is left: a single-thread memory bug in `unsafe` code of a dependency or in tree-sitter's C parser (which neither sanitizer instruments), reached only on the code path a run's random hash seeding picks; a fault of the machine is not excluded. One candidate seen and not matched: `imbl` 7.0.0 locks `imbl-sized-chunks` 0.1.3, whose `Chunk` / `InlineArray` removal methods double-free when an element's `Drop` panics, fixed in 0.2.0 (a third-party database entry citing RUSTSEC-2026-0292 and jneem/imbl-sized-chunks#14, neither read); the backtrace shows no panic.

TO REPRODUCE, the run that would name the cause (both stacks of the bad free), looped until it reports (each about 1½ h here):

  cd rustland && RUSTUP_TOOLCHAIN=nightly RUSTFLAGS="-Zsanitizer=address" \
    CARGO_TARGET_DIR=$PWD/target/asan RUST_MIN_STACK=16777216 \
    ASAN_OPTIONS="detect_leaks=0:halt_on_error=1:log_path=/tmp/asan/asan:malloc_context_size=40" \
    ANTHILL_TEST_OPT=2 scripts/test.sh -p anthill-core --test wi_tests --target x86_64-apple-darwin

(An `asan.<pid>` naming a stack overflow is a CHILD the suite aborts on purpose; the cause is a heap-use-after-free or a double-free.)

ACCEPTANCE: the cause found, named at its site, and fixed; a row that reaches it and fails with the fix backed out (under the sanitizer that shows it, when only that one does); and ten consecutive full gates (scripts/test.sh) with no abort.

## Changes

### 2026-12-28T20:08:15Z — feedback — user

Occurrence 2026-12-28 21:17 (macOS, 12 CPUs, anthill-core at opt-level 2): `wi_tests` aborted inside a full scripts/test.sh run, "malloc: *** error for object 0x60004286ffe0: pointer being freed was not allocated", SIGABRT, 673 s into the binary. No test had failed; the other 35 binaries of the run passed (2 795 passed, 0 failed, 19 ignored). THE BACKTRACE (the crash report wi_tests-6117db79d79eec00-2026-12-28-211713.ips): the faulting thread is `wi_n31xx_type_value_read_rule_test::a_type_position_read_needs_no_clause`, in its `load_errors`, dropping its `Result<KnowledgeBase, Vec<String>>` -> the `KnowledgeBase` -> its `SourceRegistry` (`Vec<SourceEntry>`) -> a `String` of a `SourceEntry` -> `free` aborts. As in the backtrace of 2026-12-23 (`decl_sites`, a `DeclSite`'s `local`), a `String` that safe Rust shares with nothing, in a vector of plain data of the `KnowledgeBase` being dropped, so most likely the victim again and not the cause. THE RERUN, the same evening: `wi_tests` alone, 11 241 passed, 0 failed, 7 ignored. It is another build of the same source (`-p anthill-core`, wi_tests-3eedb29655721a83, where the full run's is wi_tests-6117db79d79eec00), so it does not say how often the binary that crashed does. Earlier the same day, the tree before the merge: two full runs, and three runs of anthill-core under the other recipes and the oracle, with no abort. THE TREE: 1e67bee3c, the merge of WI-20261227-0H77H (f94b04a58) and origin/main (4b0f1a032). Whether either has a part in it is not shown either way; the signature is this ticket's. Added with the user's yes, 2026-12-28.

### 2026-12-30T08:14:45Z — feedback — user

TWO OCCURRENCES IN A ROW, AND A SETTING UNDER WHICH THE BINARY CRASHES IN MINUTES, 2026-12-30 (macOS 26.6.2, anthill-core at opt-level 2, the machine loaded). THE OCCURRENCES, one binary of 272f2047b with the change that has this note: `wi_tests` aborted with "pointer being freed was not allocated" 464 s into a run (in `load::build_equality_index`, thread `wi_dk83q_identical_substitution_test::an_open_payload_is_one_…`), and, run again alone, after 48 s (freeing a buffer, thread `wi1059_unwritten_param_rigid_test::a_body_that_holds_for_every_…`). Its next plain run passed, 11 299 / 0 / 7; the full gate and one control of the finished change ran with no abort.

THE SETTING. `MallocScribble=1 MallocPreScribble=1 <the wi_tests binary>`, run from rustland/anthill-core with RUST_MIN_STACK as scripts/test.sh has it: SIGSEGV in 4 runs of 4, after 133 s, 245 s, 189 s and 335 s — two of the binary above and two of one built from 272f2047b alone, so the change is not its cause. All four die in one place of macOS's allocator, `medium_free_scan_madvise_free` under `free_medium`, at an address that is no address (`UNKNOWN_0xD`), called from four different places of a load or of the typer (`provides_index`, `tail_nodes`, `check_written_row_bindings`, `build_default_provider…`), in four different tests.

NOT KNOWN: whether this is the ticket's bug. The aborts without the setting stop at other places, and a fault of the allocator's own under the setting is not excluded; a C program that allocates and frees blocks of such sizes on many threads passed 3 runs of 3 with the setting, which speaks against that and does not settle it. NEXT: a run under the setting is short enough to bisect by the tests given to the binary, and by its thread count.

### 2027-01-01T08:28:43Z — feedback — user

CORRECTION OF THE NOTE OF 2026-12-30, AND WHERE THE ABORTS POINT, 2027-01-01 (macOS 26.6.2, x86_64). Nothing in the project is changed.

THE SETTING IS A FALSE LEAD; do not bisect under it. The SIGSEGV under `MallocScribble=1` is a fault of macOS's allocator: `medium_free_scan_madvise_free` keeps a list inside freed memory and drops its lock while it walks it, and with the setting another thread's `free` fills that memory with 0x55. A C program of some 20 lines (for one, 12 threads, each growing to 1 200 blocks of 33 to 192 KB of its own and freeing them) stops at the same place within a second, 3 runs of 3 with the setting, at three sizes, and the register holds 0x5555555555555555; without the setting, and with `MallocPreScribble=1` alone, it passes. The aborts of this ticket happen without the setting, so this is not their cause.

WHAT THE ABORTS HAVE IN COMMON. The addresses in the kept logs: 0x600023233ff0, 0x600007d03fe0, 0x600048657ff0, 0x60002e6e7ff0, 0x60004286ffe0, 0x600001665380, and one 0xba that is no address. The six are in the allocator's zone for blocks of up to 256 bytes ("nano", 0x6000…), which hands out slots of 16 KB blocks, and FIVE OF THE SIX ARE THE LAST SLOT OF THEIR BLOCK (of 16 or of 32 bytes). A stray free of ours would fall on any slot. AddressSanitizer, which found nothing, puts its own allocator in the place of this one.

A FAULT OF THAT ZONE, SHOWN. Its block state has a counter of 10 bits. A thread stopped between its read of a free slot's link and its compare-and-swap goes on with the old link if the state has come round meanwhile, and `malloc` then returns a slot in use. Shown on the installed allocator by a C program that stops one thread there with a hardware breakpoint while another makes ordinary malloc and free calls: a slot in use was returned in 26 tries of 48; with at most 1 000 calls in a pause, never in 2 000 pauses. NOT SHOWN: that this is what happens in `wi_tests`. In those 26 the slot was never the last one; with a heap that grows and is dropped, as a test's is, 48 tries gave no fault; and some 2.4 thousand million allocations of C programs without the breakpoint gave none. A simulation of the published source (github.com/apple-oss-distributions/libmalloc, nanov2_malloc.c) fails only when the counter comes round, half of the time at the last slot, but as often with "free list is damaged", which no run of ours has printed.

`wi_tests` of 272f2047b under a watcher (a library under the binary that marks each slot of the zone in use or free, and leaves the allocator as it is; both of its reports checked by a control): 3 whole runs, no slot handed out twice, none freed twice. At one abort in some ten runs that says little. NEXT: the same over a night. "Handed out twice" makes the fault the allocator's, "freed twice" makes it ours, with the place of both.

A WAY ROUND, not taken: `MallocNanoZone=0` turns the zone off. It would hide the cause, and 655 tests took 59 s and 68 s with it against 33 s and 49 s without, on a busy machine.

### 2027-01-02T11:29:58Z — feedback — user

A NIGHT UNDER THE WATCHER CAUGHT NOTHING, AND THE WATCHER IS NOW AN OPTION OF scripts/test.sh, 2027-01-02 (macOS 26.6.2, x86_64). The ticket stays open: the cause is not known.

THE NIGHT. `wi_tests` of 272f2047b, 16 whole runs one after another, 23:00 to 09:44, some seven hours of it paused on battery or asleep: 11 258 passed, 0 failed in each, no abort, no block handed out twice, none freed twice. With the 3 runs of 2027-01-01 that is 19. At one abort in ten runs, 19 without one come by chance one time in seven, so the night does not say that the watched program does not abort. Each run left a crash report of macOS's, `wi_old-….ips`: they are the stack overflow in a worker that tests/families/mod.rs starts and expects, and not this abort.

THE OPTION. `ANTHILL_TEST_WATCH_ALLOC=1 scripts/test.sh …`, off by default, macOS only: scripts/alloc-watch.c is put under every test binary by cargo's `runner`. It costs about a third of the time (366 tests of `wi_tests`: 37.5 s and 35.9 s with it, 27.7 s and 27.1 s without) and some 0.4 GB. A report fails the run, and so does a run in which no binary was watched; its control runs before each. To be set for the full run before a commit, so that the next abort comes with its cause.

HOW TO READ A REPORT, which corrects the note of 2027-01-01. "FREED TWICE" is ours or a library's, as said there. "HANDED OUT TWICE" is not the allocator's for certain: a write of ours into a block after its `free` can do it too, for a free block holds the allocator's list; and so can a second `free` in the moment in which another thread is given the block, of which the report warns. "ABORTED IN A FREE", new, is the abort itself with the last call on the block: a block that the record has in use there is one the allocator lost.

