// alloc-watch.c: a library put under a test binary that keeps its own record of which
// blocks of macOS's zone for small blocks are in use. scripts/test.sh builds and attaches
// it for ANTHILL_TEST_WATCH_ALLOC=1 (WI-20261223-AQJ2X).
//
// WHY. `wi_tests` aborts now and then with "pointer being freed was not allocated", in a
// `free` that is most likely the victim. The record says what happened before:
//
//   FREED TWICE         a block that is free was freed: the fault of the program or a library
//   HANDED OUT TWICE    an allocation returned a block that is in use. The allocator's fault,
//                       with two exceptions. A program that writes into a block after its
//                       `free` can do it, for a free block holds the allocator's list. And so
//                       can a second `free` that comes as another thread is given the block,
//                       before that is recorded: the report then says that the block's last
//                       `free` found it free in the record and in use for the allocator.
//   ABORTED IN A FREE   the allocator refused a `free`; with the record's own word on the
//                       block: one the record has in use, the allocator lost
//
// each with the thread and the callers of this call and of the one before it. The calls go
// to Apple's allocator unchanged, which AddressSanitizer would replace with its own.
//
// The zone ("nano", blocks of up to 256 bytes) is at 0x600000000000 and gives multiples of
// 16 bytes; other addresses are not recorded. A block allocated by a route not wrapped here
// is only counted when it is freed; one freed by such a route would be a false HANDED OUT
// TWICE, so every route by which the allocator takes blocks back has to be wrapped.
//
// A child process is not watched: the library takes itself out of the environment, or its
// lines would be in the output of the programs whose output the tests compare.

#ifndef ALLOC_WATCH_CONTROL

#include <crt_externs.h>
#include <execinfo.h>
#include <mach/mach_time.h>
#include <malloc/malloc.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#define ZONE 0x600000000000ull
#define SPAN (1ull << 37)
#define UNIT 16
#define SHOWN 40 // reports written in full; an abort is always written

// The last call on a block: bit 63 whether it is in use, bit 62 set once there was a call,
// bit 61 whether its last `free` found it free here and in use for the allocator, bits 35..60
// the thread as macOS numbers it (a crash report does too), bits 0..34 the microsecond.
#define IN_USE (1ull << 63)
#define SEEN (1ull << 62)
#define NOT_SEEN (1ull << 61)
#define THREAD(word) ((unsigned)((word) >> 35 & 0x3ffffff))
#define TIME ((1ull << 35) - 1)
static _Atomic uint64_t *last_call;

// Its four innermost callers, as offsets in the program; 1 for a caller outside it.
#define CALLERS 4
typedef struct { _Atomic uint32_t at[CALLERS]; } callers;
static callers *last_callers;
static uintptr_t program;

// What is a thread's own. Not `_Thread_local`: macOS allocates that storage at the thread's
// first use of it, by a route wrapped here, which would use it. A slot of a key is there
// from the thread's start to its end, and points into a table.
#define THREADS (1u << 22)
typedef struct {
  uint64_t id;
  int reporting;
  int inside; // the allocator: one route calls another there, and the outermost call is the record's
  uintptr_t stack_low, stack_high;
  void *freeing; // inside the allocator's `free` of this block, and what the record said of it
  uint64_t was;
  uint32_t by[CALLERS];
} state;
static state *states;
static atomic_uint used_states;
static pthread_key_t key;

static atomic_ulong handed_out_twice, freed_twice, not_seen, reports;
static pthread_mutex_t one_report = PTHREAD_MUTEX_INITIALIZER;
static mach_timebase_info_data_t timebase;

#define INLINE static inline __attribute__((always_inline))

static uint64_t now(void) { return mach_absolute_time() * timebase.numer / timebase.denom / 1000 & TIME; }

INLINE int64_t unit(void *p) {
  uint64_t at = (uint64_t)p - ZONE;
  return at < SPAN ? (int64_t)(at / UNIT) : -1;
}

static void say(const char *text) { write(2, text, strlen(text)); }

static __attribute__((noinline)) state *first_use(void) {
  unsigned i = atomic_fetch_add(&used_states, 1);
  if (i >= THREADS) {
    say("@@WATCH has no place for another thread\n");
    _exit(97);
  }
  state *me = &states[i];
  pthread_threadid_np(NULL, &me->id);
  me->stack_high = (uintptr_t)pthread_get_stackaddr_np(pthread_self());
  me->stack_low = me->stack_high - pthread_get_stacksize_np(pthread_self());
  pthread_setspecific(key, me);
  return me;
}

// NULL until `begin` has made the tables.
INLINE state *mine(void) {
  if (!last_call) return NULL;
  state *me = pthread_getspecific(key);
  return me ? me : first_use();
}

// Around each call of the allocator that is an allocation; `gives` and `gave` are around a `free`.
INLINE void enter(void) {
  state *me = mine();
  if (me) me->inside++;
}
INLINE void leave(void) {
  state *me = mine();
  if (me) me->inside--;
}

// Inlined into the wrapper, so that the first frame is the wrapper's and the first caller is
// its caller. It follows the frame pointers, inside this thread's own stack only.
INLINE uint64_t record(const state *me, int64_t u, uint64_t use, uint32_t by[CALLERS]) {
  uint64_t was = atomic_exchange(&last_call[u], use | SEEN | (me->id & 0x3ffffff) << 35 | now());
  uintptr_t frame = (uintptr_t)__builtin_frame_address(0);
  for (int i = 0; i < CALLERS; i++) {
    uint32_t at = 0;
    if (frame >= me->stack_low && frame + 16 <= me->stack_high && !(frame & 7)) {
      uintptr_t next = ((uintptr_t *)frame)[0], back = ((uintptr_t *)frame)[1];
      at = back > program && back - program < UINT32_MAX ? (uint32_t)(back - program) : 1;
      frame = next > frame ? next : 0;
    }
    by[i] = atomic_exchange_explicit(&last_callers[u].at[i], at, memory_order_relaxed);
  }
  return was;
}

static int shown(void) { return atomic_fetch_add(&reports, 1) < SHOWN; }
static void report(state *me, const char *what, void *p, uint64_t was, const uint32_t by[CALLERS]) {
  if (me->reporting) return;
  me->reporting = 1;
  pthread_mutex_lock(&one_report);
  char name[64] = "", place[80] = "no block of the allocator's", line[500];
  pthread_getname_np(pthread_self(), name, sizeof name);
  size_t size = malloc_size(p);
  if (size) snprintf(place, sizeof place, "slot %zu of %zu, each of %zu bytes", ((uintptr_t)p & 0x3fff) / size, 0x4000 / size, size);
  snprintf(line, sizeof line, "\n@@WATCH %s: %p (%s), by thread %u (%s)\n", what, p, place, THREAD(me->id << 35), name);
  say(line);
  if (was & SEEN) {
    snprintf(line, sizeof line, "@@ the call before it: %s, by thread %u, %llu us earlier%s; its callers, innermost first:\n",
             was & IN_USE ? "allocated" : "freed", THREAD(was), (now() - was) & TIME,
             was & NOT_SEEN ? "; THE LAST FREE OF THE BLOCK FOUND IT FREE IN THE RECORD AND IN USE FOR THE ALLOCATOR" : "");
    say(line);
    void *frames[CALLERS];
    int n = 0;
    for (int i = 0; i < CALLERS; i++)
      if (by[i] > 1) frames[n++] = (void *)(program + by[i]);
    backtrace_symbols_fd(frames, n, 2);
  } else {
    say("@@ the call before it: none seen\n");
  }
  say("@@ now:\n");
  void *frames[32];
  backtrace_symbols_fd(frames, backtrace(frames, 32), 2);
  pthread_mutex_unlock(&one_report);
  me->reporting = 0;
}

// After the allocator returned `p`.
INLINE void *took(void *p) {
  state *me = mine();
  int64_t u = me && !me->inside ? unit(p) : -1;
  if (u >= 0) {
    uint32_t by[CALLERS];
    uint64_t was = record(me, u, IN_USE, by);
    if (was & NOT_SEEN) atomic_fetch_or(&last_call[u], NOT_SEEN);
    if (was & IN_USE) {
      atomic_fetch_add(&handed_out_twice, 1);
      if (shown()) report(me, "HANDED OUT TWICE", p, was, by);
    }
  }
  return p;
}

// Before the allocator is given `p` back: after it, another thread may have the block.
INLINE void gives(void *p) {
  state *me = mine();
  if (!me || me->inside++) return;
  int64_t u = unit(p);
  uint64_t was = 0;
  uint32_t by[CALLERS] = {0};
  if (u >= 0) {
    was = record(me, u, 0, by);
    if (!(was & IN_USE)) {
      if (malloc_size(p)) {
        atomic_fetch_or(&last_call[u], NOT_SEEN);
        atomic_fetch_add(&not_seen, 1);
      } else if (was & SEEN) {
        atomic_fetch_add(&freed_twice, 1);
        if (shown()) report(me, "FREED TWICE", p, was, by);
      }
    }
  }
  me->freeing = p;
  me->was = was;
  memcpy(me->by, by, sizeof by);
}
INLINE void gave(void) {
  state *me = mine();
  if (me && !--me->inside) me->freeing = NULL;
}

static void aborted(int signal) {
  (void)signal; // `abort` ends the process once this returns
  state *me = mine();
  if (me && me->freeing) report(me, "ABORTED IN A FREE", me->freeing, me->was, me->by);
}

#define ASKED(call) (enter(), got = (call), leave(), got)

// Each route in and out, wrapped. The `typed` ones are what the system's libraries call.
typedef malloc_zone_t *zone;
typedef malloc_type_id_t type;
extern void vfree(void *); // exported, and in no header
static void w_free(void *p) { gives(p); free(p); gave(); }
static void w_vfree(void *p) { gives(p); vfree(p); gave(); }
static void w_zone_free(zone z, void *p) { gives(p); malloc_zone_free(z, p); gave(); }
static void w_typed_free(void *p, type t) { gives(p); malloc_type_free(p, t); gave(); }
static void w_typed_zone_free(zone z, void *p, type t) { gives(p); malloc_type_zone_free(z, p, t); gave(); }
static void w_batch_free(zone z, void **p, unsigned n) {
  for (unsigned i = 0; i < n; i++) gives(p[i]), gave();
  enter();
  malloc_zone_batch_free(z, p, n);
  leave();
}

static void *w_malloc(size_t n) { void *got; return took(ASKED(malloc(n))); }
static void *w_calloc(size_t n, size_t each) { void *got; return took(ASKED(calloc(n, each))); }
static void *w_zone_malloc(zone z, size_t n) { void *got; return took(ASKED(malloc_zone_malloc(z, n))); }
static void *w_zone_calloc(zone z, size_t n, size_t each) { void *got; return took(ASKED(malloc_zone_calloc(z, n, each))); }
static void *w_typed_malloc(size_t n, type t) { void *got; return took(ASKED(malloc_type_malloc(n, t))); }
static void *w_typed_calloc(size_t n, size_t each, type t) { void *got; return took(ASKED(malloc_type_calloc(n, each, t))); }
static void *w_typed_zone_malloc(zone z, size_t n, type t) { void *got; return took(ASKED(malloc_type_zone_malloc(z, n, t))); }
static void *w_typed_zone_calloc(zone z, size_t n, size_t each, type t) { void *got; return took(ASKED(malloc_type_zone_calloc(z, n, each, t))); }
static int w_posix_memalign(void **p, size_t align, size_t n) {
  int got, error = ASKED(posix_memalign(p, align, n));
  if (!error) took(*p);
  return error;
}
static unsigned w_batch_malloc(zone z, size_t size, void **p, unsigned n) {
  unsigned got;
  ASKED(malloc_zone_batch_malloc(z, size, p, n));
  for (unsigned i = 0; i < got; i++) took(p[i]);
  return got;
}

// A `realloc` that fails leaves the block in use.
INLINE void *moved(void *from, void *to, size_t n) {
  gave();
  int64_t u = !to && from && n ? unit(from) : -1;
  uint32_t by[CALLERS];
  state *me = mine();
  if (me && !me->inside && u >= 0) record(me, u, IN_USE, by);
  return took(to);
}
static void *w_realloc(void *p, size_t n) { gives(p); return moved(p, realloc(p, n), n); }
static void *w_zone_realloc(zone z, void *p, size_t n) { gives(p); return moved(p, malloc_zone_realloc(z, p, n), n); }
static void *w_typed_realloc(void *p, size_t n, type t) { gives(p); return moved(p, malloc_type_realloc(p, n, t), n); }
static void *w_typed_zone_realloc(zone z, void *p, size_t n, type t) { gives(p); return moved(p, malloc_type_zone_realloc(z, p, n, t), n); }

#define INSTEAD_OF(name, with)                                           \
  __attribute__((used, section("__DATA,__interpose"))) static struct {   \
    const void *with_, *name_;                                           \
  } instead_of_##name = {(const void *)with, (const void *)name};
INSTEAD_OF(free, w_free)
INSTEAD_OF(malloc, w_malloc)
INSTEAD_OF(calloc, w_calloc)
INSTEAD_OF(realloc, w_realloc)
INSTEAD_OF(posix_memalign, w_posix_memalign)
INSTEAD_OF(malloc_zone_free, w_zone_free)
INSTEAD_OF(malloc_zone_malloc, w_zone_malloc)
INSTEAD_OF(malloc_zone_calloc, w_zone_calloc)
INSTEAD_OF(malloc_zone_realloc, w_zone_realloc)
INSTEAD_OF(malloc_zone_batch_free, w_batch_free)
INSTEAD_OF(malloc_zone_batch_malloc, w_batch_malloc)
INSTEAD_OF(vfree, w_vfree)
INSTEAD_OF(malloc_type_free, w_typed_free)
INSTEAD_OF(malloc_type_malloc, w_typed_malloc)
INSTEAD_OF(malloc_type_calloc, w_typed_calloc)
INSTEAD_OF(malloc_type_realloc, w_typed_realloc)
INSTEAD_OF(malloc_type_zone_free, w_typed_zone_free)
INSTEAD_OF(malloc_type_zone_malloc, w_typed_zone_malloc)
INSTEAD_OF(malloc_type_zone_calloc, w_typed_zone_calloc)
INSTEAD_OF(malloc_type_zone_realloc, w_typed_zone_realloc)

// For the control: the record is told of a call that the allocator did not get.
void alloc_watch_took(void *p) { took(p); }
void alloc_watch_gives(void *p) { gives(p); gave(); }

static void *table(size_t bytes) {
  void *t = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_ANON | MAP_PRIVATE | MAP_NORESERVE, -1, 0);
  if (t == MAP_FAILED) {
    say("@@WATCH cannot reserve its tables\n");
    _exit(97);
  }
  return t;
}

__attribute__((constructor)) static void begin(void) {
  unsetenv("DYLD_INSERT_LIBRARIES");
  void *frames[2];
  backtrace(frames, 2); // its first call allocates
  mach_timebase_info(&timebase);
  program = (uintptr_t)_NSGetMachExecuteHeader();
  struct sigaction on_abort = {.sa_handler = aborted, .sa_flags = SA_ONSTACK};
  sigaction(SIGABRT, &on_abort, NULL);
  pthread_key_create(&key, NULL);
  states = table(THREADS * sizeof *states);
  last_callers = table(SPAN / UNIT * sizeof *last_callers);
  last_call = table(SPAN / UNIT * sizeof *last_call);
  say("@@WATCH on\n");
}

__attribute__((destructor)) static void end(void) {
  char line[200];
  snprintf(line, sizeof line, "\n@@WATCH end: handed out twice %lu, freed twice %lu (freed after an allocation not seen: %lu)\n",
           handed_out_twice, freed_twice, not_seen);
  say(line);
}

#else

// The control, a program of its own (-DALLOC_WATCH_CONTROL): with the library under it,
// `quiet` must give no report and `handed-out` and `freed` the report each names. `lost` is
// for a hand: the allocator aborts, and macOS keeps a crash report.
#include <dlfcn.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

// On a thread of its own, as a test is.
static void *work(void *arg) {
  const char *what = arg;
  void (*took)(void *) = (void (*)(void *))dlsym(RTLD_DEFAULT, "alloc_watch_took");
  void (*gives)(void *) = (void (*)(void *))dlsym(RTLD_DEFAULT, "alloc_watch_gives");
  if (!took || !gives) fprintf(stderr, "the library is not under this program\n"), exit(2);
  char *volatile block = malloc(16);
  if (!strcmp(what, "handed-out")) took(block);
  free(block);
  if (!strcmp(what, "freed")) gives(block);
  if (!strcmp(what, "lost")) took(block), free(block);
  return NULL;
}

int main(int argc, char **argv) {
  pthread_t thread;
  return pthread_create(&thread, NULL, work, argc > 1 ? argv[1] : "") || pthread_join(thread, NULL);
}

#endif
