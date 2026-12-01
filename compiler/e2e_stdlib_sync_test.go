package compiler

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

// The sync package (stdlib/sync.oak; stdlib/README.md, "sync"): mutex,
// semaphore, reader-writer mutex, once, wait group, event, spin lock,
// sequence lock and striped counter over caller-owned storage. The
// sequential program walks every state machine through its transitions on
// one thread — the fast paths, the spin, the ticket, the mark, the commit,
// the wake a release answers — so the interpreter and the compiled program
// agree on each step's answer; the threaded programs below put the same
// machines on pthreads through syncnative.
const syncSequentialProgram = `package main

import("sync")

// code maps a step to a number: 0 Done, 1 Again, 2 Prepare, 3 Commit, 4 Wake.
code: (step: sync.Step): u32 {
  step ? | .Done => u32(0) | .Again => u32(1) | .Prepare => u32(2) | .Commit => u32(3) | .Wake => u32(4)
}

// until runs a mutex lock machine until it answers something other than
// Again, and returns that answer's code.
mutex_until: (m: [*]sync.Mutex, w: [*]sync.Waiter): u32 {
  c: u32 = u32(1)
  n: u32 = u32(0)
  while c == u32(1) {
    c = code(sync.mutex_lock_step(m, w))
    n = n + u32(1)
    assert(n < u32(1000))
  }
  c
}

check_mutex: (): u32 {
  ms: [1]sync.Mutex
  m: [*]sync.Mutex = span(&ms)
  assert(!sync.mutex_is_locked(m))
  assert(sync.mutex_try_lock(m))
  assert(sync.mutex_is_locked(m))
  assert(!sync.mutex_try_lock(m))
  // uncontended: unlock asks for no wake
  assert(!sync.mutex_unlock(m))
  // the key installs once
  assert(sync.mutex_key(m) == u64(0))
  assert(sync.mutex_key_install(m, u64(6)) == u64(6))
  assert(sync.mutex_key_install(m, u64(8)) == u64(6))
  assert(sync.mutex_key(m) == u64(6))
  // an uncontended machine is Done in one step
  w0: [1]sync.Waiter
  a: [*]sync.Waiter = span(&w0)
  assert(code(sync.mutex_lock_step(m, a)) == u32(0))
  // a second locker spins, asks for a ticket, marks the state contended
  // and commits
  w1: [1]sync.Waiter
  b: [*]sync.Waiter = span(&w1)
  assert(mutex_until(m, b) == u32(2))
  assert(b[0].spins == sync.MUTEX_SPINS)
  assert(mutex_until(m, b) == u32(3))
  // the holder's unlock now asks for a wake
  assert(sync.mutex_unlock(m))
  // the woken waiter takes a new ticket and acquires as contended
  assert(mutex_until(m, b) == u32(2))
  assert(mutex_until(m, b) == u32(0))
  assert(sync.mutex_is_locked(m))
  // its unlock wakes once more than needed: the documented conservatism
  assert(sync.mutex_unlock(m))
  assert(!sync.mutex_is_locked(m))
  u32(1)
}

sem_until: (s: [*]sync.Semaphore, w: [*]sync.Waiter): u32 {
  c: u32 = u32(1)
  n: u32 = u32(0)
  while c == u32(1) {
    c = code(sync.sem_acquire_step(s, w))
    n = n + u32(1)
    assert(n < u32(1000))
  }
  c
}

check_semaphore: (): u32 {
  ss: [1]sync.Semaphore
  s: [*]sync.Semaphore = span(&ss)
  assert(!sync.sem_try_acquire(s, u32(1)))
  sync.sem_init(s, u32(3))
  assert(sync.sem_available(s) == u32(3))
  assert(sync.sem_try_acquire(s, u32(2)))
  assert(!sync.sem_try_acquire(s, u32(2)))
  assert(sync.sem_try_acquire(s, u32(1)))
  assert(sync.sem_available(s) == u32(0))
  // nobody waits: a release wakes nobody
  assert(!sync.sem_release(s, u32(1)))
  assert(sync.sem_try_acquire(s, u32(1)))
  // a unit waiter registers and commits; a release then wakes the waiters
  w1: [1]sync.Waiter
  a: [*]sync.Waiter = span(&w1)
  a[0] = sync.waiter(u32(1))
  assert(sem_until(s, a) == u32(2))
  assert(sem_until(s, a) == u32(3))
  assert(a[0].registered)
  assert(sync.sem_available(s) == u32(0))
  assert(sync.sem_release(s, u32(2)))
  assert(sem_until(s, a) == u32(2))
  assert(sem_until(s, a) == u32(0))
  assert(!a[0].registered)
  assert(sync.sem_available(s) == u32(1))
  // a waiter for three: one permit back wakes it, and is not enough
  w3: [1]sync.Waiter
  b: [*]sync.Waiter = span(&w3)
  b[0] = sync.waiter(u32(3))
  assert(sem_until(s, b) == u32(2))
  assert(sem_until(s, b) == u32(3))
  assert(sync.sem_release(s, u32(1)))
  // two permits are not three: it takes a ticket and commits again
  assert(sem_until(s, b) == u32(2))
  assert(sem_until(s, b) == u32(3))
  assert(sync.sem_release(s, u32(1)))
  assert(sem_until(s, b) == u32(2))
  assert(sem_until(s, b) == u32(0))
  assert(sync.sem_available(s) == u32(0))
  // deregistered: the next release wakes nobody
  assert(!sync.sem_release(s, u32(1)))
  u32(1)
}

read_until: (m: [*]sync.RwMutex, w: [*]sync.Waiter): u32 {
  c: u32 = u32(1)
  n: u32 = u32(0)
  while c == u32(1) {
    c = code(sync.rw_read_lock_step(m, w))
    n = n + u32(1)
    assert(n < u32(1000))
  }
  c
}

write_until: (m: [*]sync.RwMutex, w: [*]sync.Waiter): u32 {
  c: u32 = u32(1)
  n: u32 = u32(0)
  while c == u32(1) {
    c = code(sync.rw_write_lock_step(m, w))
    n = n + u32(1)
    assert(n < u32(1000))
  }
  c
}

check_rw: (): u32 {
  ms: [1]sync.RwMutex
  m: [*]sync.RwMutex = span(&ms)
  // readers share
  assert(sync.rw_try_read(m))
  assert(sync.rw_read_enter(m))
  assert(sync.rw_readers(m) == u32(2))
  assert(!sync.rw_try_write(m))
  assert(!sync.rw_read_unlock(m))
  // a writer waits for the last reader: it spins, takes a ticket, sets
  // the writer-waiting flag, commits
  ww: [1]sync.Waiter
  wr: [*]sync.Waiter = span(&ww)
  assert(write_until(m, wr) == u32(2))
  assert(wr[0].lane == u32(1))
  assert(write_until(m, wr) == u32(3))
  // a waiting writer turns new readers away
  assert(!sync.rw_try_read(m))
  // a reader arriving now is a phantom: it undoes its count (not the
  // last reader, so no wake), spins, takes a ticket, sets the
  // reader-waiting flag and commits on lane 0
  rw: [1]sync.Waiter
  rd: [*]sync.Waiter = span(&rw)
  assert(read_until(m, rd) == u32(2))
  assert(rd[0].lane == u32(0))
  assert(sync.rw_readers(m) == u32(1))
  assert(read_until(m, rd) == u32(3))
  // the last reader out must wake the writer
  assert(sync.rw_read_unlock(m))
  assert(write_until(m, wr) == u32(2))
  assert(write_until(m, wr) == u32(0))
  assert(sync.rw_is_write_locked(m))
  assert(!sync.rw_try_read(m))
  assert(!sync.rw_try_write(m))
  // the writer's unlock answers both flags and clears them
  assert(sync.rw_write_unlock(m) == (sync.RW_WAKE_WRITER | sync.RW_WAKE_READERS))
  assert(!sync.rw_is_write_locked(m))
  // the woken reader joins
  assert(read_until(m, rd) == u32(2))
  assert(read_until(m, rd) == u32(0))
  assert(sync.rw_readers(m) == u32(1))
  assert(!sync.rw_read_unlock(m))
  // idle again: the write fast path works and its unlock wakes nobody
  assert(sync.rw_try_write(m))
  assert(sync.rw_write_unlock(m) == u32(0))
  // a phantom that is the last reader counted wakes the waiting writer:
  // the writer holds, a second writer waits, a reader counts itself,
  // the holder unlocks, the phantom undoes its count
  assert(sync.rw_try_write(m))
  w2: [1]sync.Waiter
  second: [*]sync.Waiter = span(&w2)
  assert(write_until(m, second) == u32(2))
  assert(write_until(m, second) == u32(3))
  r2: [1]sync.Waiter
  phantom: [*]sync.Waiter = span(&r2)
  // pc 0: counted while a writer holds -> a phantom
  assert(code(sync.rw_read_lock_step(m, phantom)) == u32(1))
  assert(sync.rw_write_unlock(m) == sync.RW_WAKE_WRITER)
  // the woken writer sees the phantom's count and waits again
  assert(write_until(m, second) == u32(2))
  assert(write_until(m, second) == u32(3))
  // the phantom's undo is the last reader out with a writer waiting
  assert(code(sync.rw_read_lock_step(m, phantom)) == u32(4))
  assert(phantom[0].wake_lane == u32(1) && phantom[0].wake_count == u32(1))
  assert(write_until(m, second) == u32(2))
  assert(write_until(m, second) == u32(0))
  assert(sync.rw_write_unlock(m) == sync.RW_WAKE_WRITER)
  u32(1)
}

begin_code: (b: sync.OnceBegin): u32 {
  b ? | .Run => u32(0) | .Ready => u32(1) | .Busy => u32(2)
}

check_once: (): u32 {
  os: [1]sync.Once
  o: [*]sync.Once = span(&os)
  assert(!sync.once_is_done(o))
  assert(begin_code(sync.once_try_begin(o)) == u32(0))
  assert(begin_code(sync.once_try_begin(o)) == u32(2))
  ws: [1]sync.Waiter
  w: [*]sync.Waiter = span(&ws)
  assert(code(sync.once_wait_step(o, w)) == u32(2))
  assert(code(sync.once_wait_step(o, w)) == u32(3))
  // completing with a waiter marked asks for a wake
  assert(sync.once_complete(o))
  assert(code(sync.once_wait_step(o, w)) == u32(2))
  assert(code(sync.once_wait_step(o, w)) == u32(0))
  assert(sync.once_is_done(o))
  assert(begin_code(sync.once_try_begin(o)) == u32(1))
  // without a waiter, completing asks for none
  ps: [1]sync.Once
  p: [*]sync.Once = span(&ps)
  assert(begin_code(sync.once_try_begin(p)) == u32(0))
  assert(!sync.once_complete(p))
  u32(1)
}

check_wait_group: (): u32 {
  gs: [1]sync.WaitGroup
  g: [*]sync.WaitGroup = span(&gs)
  ws: [1]sync.Waiter
  w: [*]sync.Waiter = span(&ws)
  // zero: a wait is Done at once
  assert(code(sync.wg_wait_step(g, w)) == u32(0))
  sync.wg_add(g, u32(3))
  assert(sync.wg_count(g) == u32(3))
  assert(!sync.wg_done(g))
  w[0] = sync.waiter(u32(0))
  assert(code(sync.wg_wait_step(g, w)) == u32(2))
  assert(code(sync.wg_wait_step(g, w)) == u32(3))
  assert(!sync.wg_done(g))
  // the task that reaches zero wakes the marked waiter
  assert(sync.wg_done(g))
  assert(sync.wg_count(g) == u32(0))
  assert(code(sync.wg_wait_step(g, w)) == u32(2))
  assert(code(sync.wg_wait_step(g, w)) == u32(0))
  // the mark is gone: a second round without waiters wakes nobody
  sync.wg_add(g, u32(1))
  assert(!sync.wg_done(g))
  u32(1)
}

check_event: (): u32 {
  es: [1]sync.Event
  e: [*]sync.Event = span(&es)
  assert(!sync.event_is_set(e))
  ws: [1]sync.Waiter
  w: [*]sync.Waiter = span(&ws)
  assert(code(sync.event_wait_step(e, w)) == u32(2))
  assert(code(sync.event_wait_step(e, w)) == u32(3))
  assert(sync.event_set(e))
  assert(code(sync.event_wait_step(e, w)) == u32(2))
  assert(code(sync.event_wait_step(e, w)) == u32(0))
  assert(sync.event_is_set(e))
  // set again with nobody waiting: no wake
  assert(!sync.event_set(e))
  sync.event_reset(e)
  assert(!sync.event_is_set(e))
  // reset of an unset event with a waiter marked keeps the mark
  w[0] = sync.waiter(u32(0))
  assert(code(sync.event_wait_step(e, w)) == u32(2))
  assert(code(sync.event_wait_step(e, w)) == u32(3))
  sync.event_reset(e)
  assert(sync.event_set(e))
  u32(1)
}

check_spin: (): u32 {
  ls: [1]sync.SpinLock
  l: [*]sync.SpinLock = span(&ls)
  assert(sync.spin_lock(l) == u32(0))
  assert(!sync.spin_try_lock(l))
  sync.spin_unlock(l)
  assert(sync.spin_try_lock(l))
  sync.spin_unlock(l)
  u32(1)
}

check_seq: (): u32 {
  ss: [1]sync.SeqLock
  s: [*]sync.SeqLock = span(&ss)
  pair: [2]Atomic[u64]
  begin: u32 = sync.seq_read_begin(s)
  assert(sync.seq_read_valid(s, begin))
  sync.seq_write_begin(s)
  // a read that began before the write, or during it, is invalid
  assert(!sync.seq_read_valid(s, begin))
  during: u32 = sync.seq_read_begin(s)
  atomic_store_release(pair[0], u64(7))
  atomic_store_release(pair[1], u64(7))
  sync.seq_write_end(s)
  assert(!sync.seq_read_valid(s, during))
  assert(!sync.seq_read_valid(s, begin))
  after: u32 = sync.seq_read_begin(s)
  a: u64 = atomic_load_relaxed(pair[0])
  b: u64 = atomic_load_relaxed(pair[1])
  assert(sync.seq_read_valid(s, after) && a == u64(7) && b == u64(7))
  u32(1)
}

check_counter: (): u32 {
  stripes: [4]sync.Counter
  k: [*]sync.Counter = span(&stripes)
  sync.counter_add(k, u32(0), u64(5))
  sync.counter_add(k, u32(3), u64(11))
  sync.counter_add(k, u32(3), u64(1))
  assert(sync.counter_sum(k) == u64(17))
  u32(1)
}

main: (): i32 {
  passed: u32 = check_mutex() + check_semaphore() + check_rw() + check_once() + check_wait_group() + check_event() + check_spin() + check_seq() + check_counter()
  i32_bits_u32(passed * u32(4) + u32(6))
}
`

func syncModule(t *testing.T, program string) string {
	t.Helper()
	return writeModule(t, map[string]string{
		"oak.mod":  "module example.com/sync_check\noak 0.1.0\n",
		"main.oak": program,
	})
}

// The compiled program and the interpreter run every check (nine, exit 42).
// The reader-writer check depends on an atomic cell wrapping at its carrier
// width: dropping a reader is a fetch-add of 2^32 - 8 on the u32 state word.
func TestE2EStdlibSyncSequential(t *testing.T) {
	if got := interpretModule(t, syncModule(t, syncSequentialProgram)); got != 42 {
		t.Fatalf("interpreter %d, want 42", got)
	}
	exit, abnormal := buildPackageAndRun(t, New().WithPackageDir(syncModule(t, syncSequentialProgram)))
	if abnormal || exit != 42 {
		t.Fatalf("compiled exit %d abnormal %v, want 42", exit, abnormal)
	}
}

// syncShim writes the parking shim the compiler declares for a program
// that loads syncnative (stdlib.NativeShims) and returns its path.
func syncShim(t *testing.T, module string) string {
	t.Helper()
	inputs, err := New().WithPackageDir(module).LinkInputs()
	if err != nil {
		t.Fatal(err)
	}
	for _, input := range inputs {
		if input.Kind == "source" && input.Path == "oak_sync_host.c" {
			shim := filepath.Join(t.TempDir(), input.Path)
			if err := os.WriteFile(shim, []byte(input.Source), 0o600); err != nil {
				t.Fatal(err)
			}
			return shim
		}
	}
	t.Fatalf("syncnative declares no shim link input: %+v", inputs)
	return ""
}

// The blocking surface on one thread: every operation that can complete
// without another thread does, through the fast paths, and the program
// links against the shim the compiler declares — no `link` line.
func TestE2EStdlibSyncNativeSingleThread(t *testing.T) {
	program := `package main

import("sync")
import("syncnative")

main: (): i32 {
  ms: [1]sync.Mutex
  m: [*]sync.Mutex = span(&ms)
  syncnative.mutex_lock(m)
  assert(!sync.mutex_try_lock(m))
  syncnative.mutex_unlock(m)
  assert(sync.mutex_try_lock(m))
  syncnative.mutex_unlock(m)
  // nothing ever waited: no key was drawn
  assert(sync.mutex_key(m) == u64(0))

  ss: [1]sync.Semaphore
  s: [*]sync.Semaphore = span(&ss)
  sync.sem_init(s, u32(3))
  syncnative.sem_acquire(s, u32(2))
  assert(!sync.sem_try_acquire(s, u32(2)))
  syncnative.sem_acquire(s, u32(1))
  syncnative.sem_release(s, u32(3))
  assert(sync.sem_available(s) == u32(3))

  rs: [1]sync.RwMutex
  r: [*]sync.RwMutex = span(&rs)
  syncnative.rw_read_lock(r)
  syncnative.rw_read_lock(r)
  assert(!sync.rw_try_write(r))
  syncnative.rw_read_unlock(r)
  syncnative.rw_read_unlock(r)
  syncnative.rw_write_lock(r)
  assert(!sync.rw_try_read(r))
  syncnative.rw_write_unlock(r)
  assert(sync.rw_try_read(r))
  syncnative.rw_read_unlock(r)

  os: [1]sync.Once
  o: [*]sync.Once = span(&os)
  runs: u32 = 0
  syncnative.once_enter(o) ? {
    runs = runs + 1
    syncnative.once_leave(o)
  }
  syncnative.once_enter(o) ? { runs = runs + 1 }
  assert(runs == u32(1))

  gs: [1]sync.WaitGroup
  g: [*]sync.WaitGroup = span(&gs)
  sync.wg_add(g, u32(2))
  syncnative.wg_done(g)
  syncnative.wg_done(g)
  syncnative.wg_wait(g)

  es: [1]sync.Event
  e: [*]sync.Event = span(&es)
  syncnative.event_set(e)
  syncnative.event_wait(e)
  assert(sync.event_is_set(e))
  sync.event_reset(e)
  assert(!sync.event_is_set(e))
  syncnative.relax()
  syncnative.yield()
  42
}
`
	module := syncModule(t, program)
	_, code, abnormal := buildAndRunFrom(t, "sync_native", New().WithPackageDir(module), syncShim(t, module))
	if abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
}

// The cheap misuses trap (stdlib/sync.oak, "Misuse contracts").
func TestE2EStdlibSyncMisuseTraps(t *testing.T) {
	cases := map[string]string{
		"unlock of an unlocked mutex": `  ms: [1]sync.Mutex
  m: [*]sync.Mutex = span(&ms)
  ignored: Bool = sync.mutex_unlock(m)
`,
		"unlock of an unlocked spin lock": `  ls: [1]sync.SpinLock
  l: [*]sync.SpinLock = span(&ls)
  sync.spin_unlock(l)
`,
		"write unlock without a writer": `  ms: [1]sync.RwMutex
  m: [*]sync.RwMutex = span(&ms)
  assert(sync.rw_try_read(m))
  ignored: u32 = sync.rw_write_unlock(m)
`,
		"read unlock without a reader": `  ms: [1]sync.RwMutex
  m: [*]sync.RwMutex = span(&ms)
  ignored: Bool = sync.rw_read_unlock(m)
`,
		"semaphore released past its range": `  ss: [1]sync.Semaphore
  s: [*]sync.Semaphore = span(&ss)
  sync.sem_init(s, u32(4294967295))
  ignored: Bool = sync.sem_release(s, u32(1))
`,
		"wait group raised past its range": `  gs: [1]sync.WaitGroup
  g: [*]sync.WaitGroup = span(&gs)
  sync.wg_add(g, u32(2147483647))
  sync.wg_add(g, u32(1))
`,
		"wait group raised by 2^31": `  gs: [1]sync.WaitGroup
  g: [*]sync.WaitGroup = span(&gs)
  sync.wg_add(g, u32(2147483648))
`,
		"once completed twice": `  os: [1]sync.Once
  o: [*]sync.Once = span(&os)
  sync.once_try_begin(o) ? | .Run => { } | .Ready => { } | .Busy => { }
  first: Bool = sync.once_complete(o)
  second: Bool = sync.once_complete(o)
`,
		"reader counted past 2^28 readers": `  ms: [1]sync.RwMutex
  m: [*]sync.RwMutex = span(&ms)
  i: u32 = 0
  while i < u32(268435456) {
    assert(sync.rw_try_read(m))
    i = i + 1
  }
  ignored: Bool = sync.rw_read_enter(m)
`,
		"wait group below zero": `  gs: [1]sync.WaitGroup
  g: [*]sync.WaitGroup = span(&gs)
  sync.wg_add(g, u32(1))
  first: Bool = sync.wg_done(g)
  second: Bool = sync.wg_done(g)
`,
		"once completed without being begun": `  os: [1]sync.Once
  o: [*]sync.Once = span(&os)
  ignored: Bool = sync.once_complete(o)
`,
		"sequence write ended without a begin": `  ss: [1]sync.SeqLock
  s: [*]sync.SeqLock = span(&ss)
  sync.seq_write_end(s)
`,
		"sequence write begun twice": `  ss: [1]sync.SeqLock
  s: [*]sync.SeqLock = span(&ss)
  sync.seq_write_begin(s)
  sync.seq_write_begin(s)
`,
	}
	for name, body := range cases {
		t.Run(name, func(t *testing.T) {
			program := "package main\n\nimport(\"sync\")\n\nmain: (): i32 {\n" + body + "  0\n}\n"
			exit, abnormal := buildPackageAndRun(t, New().WithPackageDir(syncModule(t, program)))
			if !abnormal && exit == 0 {
				t.Fatalf("expected a trap, got a clean exit")
			}
		})
	}
}

// The last transition inside each range succeeds, and a refused one is
// not a trap: the checks that precede the write are exact at the boundary
// (stdlib/sync.oak, "Misuse contracts"; the traps one step further are in
// TestE2EStdlibSyncMisuseTraps).
func TestE2EStdlibSyncRangeBoundaries(t *testing.T) {
	program := `package main

import("sync")

main: (): i32 {
  ss: [1]sync.Semaphore
  s: [*]sync.Semaphore = span(&ss)
  sync.sem_init(s, u32(4294967293))
  assert(!sync.sem_release(s, u32(2)))
  assert(sync.sem_available(s) == u32(4294967295))
  assert(sync.sem_try_acquire(s, u32(4294967295)))
  assert(sync.sem_available(s) == u32(0))
  assert(!sync.sem_release(s, u32(4294967295)))
  assert(sync.sem_available(s) == u32(4294967295))

  gs: [1]sync.WaitGroup
  g: [*]sync.WaitGroup = span(&gs)
  sync.wg_add(g, u32(2147483646))
  sync.wg_add(g, u32(0))
  sync.wg_add(g, u32(1))
  assert(sync.wg_count(g) == u32(2147483647))
  assert(!sync.wg_done(g))
  assert(sync.wg_count(g) == u32(2147483646))

  os: [1]sync.Once
  o: [*]sync.Once = span(&os)
  ran: u32 = sync.once_try_begin(o) ? | .Run => u32(1) | .Ready => u32(2) | .Busy => u32(3)
  assert(ran == u32(1))
  assert(!sync.once_complete(o))
  assert(sync.once_is_done(o))
  again: u32 = sync.once_try_begin(o) ? | .Run => u32(1) | .Ready => u32(2) | .Busy => u32(3)
  assert(again == u32(2))

  ms: [1]sync.RwMutex
  m: [*]sync.RwMutex = span(&ms)
  assert(sync.rw_read_enter(m))
  assert(sync.rw_try_read(m))
  assert(sync.rw_readers(m) == u32(2))
  assert(!sync.rw_read_unlock(m))
  assert(!sync.rw_read_unlock(m))
  assert(sync.rw_try_write(m))
  42
}
`
	want := interpretModule(t, syncModule(t, program))
	exit, abnormal := buildPackageAndRun(t, New().WithPackageDir(syncModule(t, program)))
	if abnormal || int64(exit) != want || exit != 42 {
		t.Fatalf("interpreter %d, compiled exit %d abnormal %v, want 42", want, exit, abnormal)
	}
}

// One lock of an array of locks is a one-element slice of the span. The C
// backend named the slice helper's span type by the record's own C name
// rather than the span typedef's (codegen/slices.go), so slicing a span of
// a library package's records did not compile.
func TestE2EStdlibSyncLockArraySlice(t *testing.T) {
	program := `package main

import("sync")

main: (): i32 {
  stripes: [4]sync.Mutex
  all: [*]sync.Mutex = span(&stripes)
  held: u32 = 0
  true ? {
    third: [*]sync.Mutex = all[u32(2):u32(3)]
    assert(sync.mutex_try_lock(third))
    assert(!sync.mutex_try_lock(third))
  }
  i: u32 = 0
  while i < u32(4) {
    true ? {
      one: [*]sync.Mutex = all[i:i + u32(1)]
      sync.mutex_is_locked(one) ? { held = held + i + u32(40) }
    }
    i = i + 1
  }
  i32_bits_u32(held)
}
`
	want := interpretModule(t, syncModule(t, program))
	exit, abnormal := buildPackageAndRun(t, New().WithPackageDir(syncModule(t, program)))
	if abnormal || int64(exit) != want || exit != 42 {
		t.Fatalf("interpreter %d, compiled exit %d abnormal %v, want 42", want, exit, abnormal)
	}
}

// syncThreadedProgram exports the worker loops over primitives the caller
// owns: the C harness below holds them in static storage, hands them in as
// spans, and runs the loops on pthreads. Oak has no way to start a thread;
// the harness is the platform layer.
const syncThreadedProgram = `package main

import("sync")
import("syncnative")

// Mutual exclusion: total is a plain cell, so a lost update or a torn
// read shows in the final sum (and to ThreadSanitizer as a race).
pub mutex_worker: (m: [*]sync.Mutex, total: [*]u64, n: u32): () {
  i: u32 = 0
  while i < n {
    syncnative.mutex_lock(m)
    total[0] = total[0] + u64(1)
    syncnative.mutex_unlock(m)
    i = i + 1
  }
}

// The try path under contention: spin on try_lock, yielding between tries.
pub mutex_try_worker: (m: [*]sync.Mutex, total: [*]u64, n: u32): () {
  i: u32 = 0
  while i < n {
    sync.mutex_try_lock(m) ? {
      total[0] = total[0] + u64(1)
      syncnative.mutex_unlock(m)
      i = i + 1
    } | { syncnative.yield() }
  }
}

pub spin_worker: (l: [*]sync.SpinLock, total: [*]u64, n: u32): () {
  i: u32 = 0
  while i < n {
    ignored: u32 = sync.spin_lock(l)
    total[0] = total[0] + u64(1)
    sync.spin_unlock(l)
    i = i + 1
  }
}

pub sem_setup: (s: [*]sync.Semaphore, permits: u32): () {
  sync.sem_init(s, permits)
}

// Thread id takes one permit on even rounds and two on odd ones (ids
// below wide) or always one. inside counts the permits held at this
// instant; it must never exceed the semaphore's permits.
pub sem_worker: (s: [*]sync.Semaphore, inside: [*]Atomic[u32], permits: u32, id: u32, wide: u32, n: u32): u32 {
  over: u32 = 0
  i: u32 = 0
  while i < n {
    want: u32 = id < wide && (i & u32(1)) == u32(1) ? u32(2) | u32(1)
    syncnative.sem_acquire(s, want)
    held: u32 = atomic_fetch_add_seq_cst(inside[0], want) + want
    held > permits ? { over = over + 1 }
    back: u32 = atomic_fetch_add_seq_cst(inside[0], u32(0) - want)
    syncnative.sem_release(s, want)
    i = i + 1
  }
  over
}

// A binary semaphore as a lock: the plain total needs its orderings.
pub sem_lock_worker: (s: [*]sync.Semaphore, total: [*]u64, n: u32): () {
  i: u32 = 0
  while i < n {
    syncnative.sem_acquire(s, u32(1))
    total[0] = total[0] + u64(1)
    syncnative.sem_release(s, u32(1))
    i = i + 1
  }
}

// A writer keeps pair[0] == pair[1] outside its critical section and
// breaks it inside; both are plain cells.
pub rw_writer: (m: [*]sync.RwMutex, pair: [*]u64, n: u32): () {
  i: u32 = 0
  while i < n {
    syncnative.rw_write_lock(m)
    pair[0] = pair[0] + u64(1)
    pair[1] = pair[1] + u64(1)
    syncnative.rw_write_unlock(m)
    i = i + 1
  }
}

// A reader must never see the pair torn. Returns the number of torn reads.
pub rw_reader: (m: [*]sync.RwMutex, pair: [*]u64, n: u32): u32 {
  torn: u32 = 0
  last: u64 = 0
  i: u32 = 0
  while i < n {
    syncnative.rw_read_lock(m)
    a: u64 = pair[0]
    b: u64 = pair[1]
    syncnative.rw_read_unlock(m)
    a != b || a < last ? { torn = torn + 1 }
    last = a
    i = i + 1
  }
  torn
}

// The try paths of the reader-writer mutex under contention.
pub rw_try_worker: (m: [*]sync.RwMutex, pair: [*]u64, n: u32): u32 {
  torn: u32 = 0
  i: u32 = 0
  while i < n {
    (i & u32(3)) == u32(0) ? {
      sync.rw_try_write(m) ? {
        pair[0] = pair[0] + u64(1)
        pair[1] = pair[1] + u64(1)
        syncnative.rw_write_unlock(m)
        i = i + 1
      } | { syncnative.yield() }
    } | {
      sync.rw_try_read(m) ? {
        pair[0] != pair[1] ? { torn = torn + 1 }
        syncnative.rw_read_unlock(m)
        i = i + 1
      } | { syncnative.yield() }
    }
  }
  torn
}

// Every thread races to initialize each once cell in turn (the harness
// walks the cells). The winner writes the plain value and counts itself
// in the plain runs; everyone then reads the value, which once_enter's
// return has published. Returns 1 when the value read is wrong.
pub once_visit: (o: [*]sync.Once, values: [*]u64, runs: [*]u32, i: u32): u32 {
  syncnative.once_enter(o) ? {
    runs[i] = runs[i] + u32(1)
    values[i] = u64(i) * u64(3) + u64(7)
    syncnative.once_leave(o)
  }
  values[i] != u64(i) * u64(3) + u64(7) ? u32(1) | u32(0)
}

pub wg_start: (g: [*]sync.WaitGroup, tasks: u32): () {
  sync.wg_add(g, tasks)
}

// A task writes its plain slot, then reports done.
pub wg_task: (g: [*]sync.WaitGroup, slots: [*]u64, id: u32, round: u32): () {
  slots[id] = u64(round) + u64(1)
  syncnative.wg_done(g)
}

// The waiter returns only after every task's write: it reads the plain
// slots. Returns how many were not written.
pub wg_join: (g: [*]sync.WaitGroup, slots: [*]u64, tasks: u32, round: u32): u32 {
  syncnative.wg_wait(g)
  missing: u32 = 0
  i: u32 = 0
  while i < tasks {
    slots[i] != u64(round) + u64(1) ? { missing = missing + 1 }
    i = i + 1
  }
  sync.wg_count(g) + missing
}

// The setter writes the plain value, then sets the event; a waiter reads
// it after event_wait.
pub event_fire: (e: [*]sync.Event, value: [*]u64, v: u64): () {
  value[0] = v
  syncnative.event_set(e)
}

pub event_await: (e: [*]sync.Event, value: [*]u64): u64 {
  syncnative.event_wait(e)
  value[0]
}

pub event_clear: (e: [*]sync.Event): () {
  sync.event_reset(e)
}

// One writer advances both payload cells together under the sequence lock.
pub seq_writer: (s: [*]sync.SeqLock, pair: [*]Atomic[u64], n: u32): () {
  i: u32 = 0
  while i < n {
    sync.seq_write_begin(s)
    atomic_store_release(pair[0], u64(i) + u64(1))
    atomic_store_release(pair[1], (u64(i) + u64(1)) * u64(3))
    sync.seq_write_end(s)
    i = i + 1
  }
}

// A reader takes n validated snapshots; each must be one version, and
// versions never go backwards. Returns the number of violations.
pub seq_reader: (s: [*]sync.SeqLock, pair: [*]Atomic[u64], n: u32): u32 {
  bad: u32 = 0
  last: u64 = 0
  i: u32 = 0
  while i < n {
    begin: u32 = sync.seq_read_begin(s)
    a: u64 = atomic_load_relaxed(pair[0])
    b: u64 = atomic_load_relaxed(pair[1])
    sync.seq_read_valid(s, begin) ? {
      b != a * u64(3) || a < last ? { bad = bad + 1 }
      last = a
      i = i + 1
    } | { syncnative.relax() }
  }
  bad
}

// Striped counters: each thread adds to its own stripe.
pub counter_worker: (stripes: [*]sync.Counter, id: u32, n: u32): () {
  i: u32 = 0
  while i < n {
    sync.counter_add(stripes, id, u64(1))
    i = i + 1
  }
}

pub counter_total: (stripes: [*]sync.Counter): u64 {
  sync.counter_sum(stripes)
}
`

const syncHarness = `
#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#ifndef N
#define N 200000u
#endif
#ifndef ROUNDS
#define ROUNDS 300u
#endif
#define MAXT 8
/* The layouts stdlib/sync.oak documents, pinned: the state word first, the
   parking key (cold) at 8, the two contended records on 128-byte lines. */
#include <stddef.h>
_Static_assert(sizeof(oak_sync__Mutex) == 16 && _Alignof(oak_sync__Mutex) == 8, "Mutex layout");
_Static_assert(offsetof(oak_sync__Mutex, state) == 0 && offsetof(oak_sync__Mutex, key) == 8, "Mutex offsets");
_Static_assert(sizeof(oak_sync__Semaphore) == 16 && offsetof(oak_sync__Semaphore, key) == 8, "Semaphore layout");
_Static_assert(sizeof(oak_sync__RwMutex) == 128 && _Alignof(oak_sync__RwMutex) == 128, "RwMutex layout");
_Static_assert(offsetof(oak_sync__RwMutex, state) == 0 && offsetof(oak_sync__RwMutex, key) == 8, "RwMutex offsets");
_Static_assert(sizeof(oak_sync__Once) == 16 && offsetof(oak_sync__Once, key) == 8, "Once layout");
_Static_assert(sizeof(oak_sync__WaitGroup) == 16 && offsetof(oak_sync__WaitGroup, key) == 8, "WaitGroup layout");
_Static_assert(sizeof(oak_sync__Event) == 16 && offsetof(oak_sync__Event, key) == 8, "Event layout");
_Static_assert(sizeof(oak_sync__SpinLock) == 4 && sizeof(oak_sync__SeqLock) == 4, "SpinLock and SeqLock layout");
_Static_assert(sizeof(oak_sync__Counter) == 128 && _Alignof(oak_sync__Counter) == 128, "Counter layout");
typedef struct { int id; u32 result; u64 wide; } arg_t;
static arg_t args[MAXT];
static pthread_t threads[MAXT];
static int spawn(int first, int count, void *(*fn)(void *)) {
  for (int i = first; i < first + count; i++) {
    args[i].id = i; args[i].result = 0; args[i].wide = 0;
    if (pthread_create(&threads[i], NULL, fn, &args[i]) != 0) return 0;
  }
  return 1;
}
static u32 join(int first, int count) {
  u32 sum = 0;
  for (int i = first; i < first + count; i++) { pthread_join(threads[i], NULL); sum += args[i].result; }
  return sum;
}

static oak_sync__Mutex mu[1];
static u64 mu_total[1];
#define MU (oak_span_oak_sync_Mutex){ mu, 1 }, (oak_span_u64){ mu_total, 1 }
static void *mutex_thread(void *a) { (void)a; oak_mutex_worker(MU, N); return NULL; }
static void *mutex_try_thread(void *a) { (void)a; oak_mutex_try_worker(MU, N / 4); return NULL; }

static oak_sync__SpinLock sl[1];
static u64 sl_total[1];
static void *spin_thread(void *a) { (void)a; oak_spin_worker((oak_span_oak_sync_SpinLock){ sl, 1 }, (oak_span_u64){ sl_total, 1 }, N / 4); return NULL; }

#define PERMITS 3u
static oak_sync__Semaphore sem[1];
static _Atomic(u32) sem_inside[1];
#define SEM (oak_span_oak_sync_Semaphore){ sem, 1 }
static void *sem_thread(void *a) {
  arg_t *arg = a;
  arg->result = oak_sem_worker(SEM, (oak_span_Atomic_u32){ sem_inside, 1 }, PERMITS, (u32)arg->id, 3, N / 4);
  return NULL;
}
static oak_sync__Semaphore bin[1];
static u64 bin_total[1];
static void *bin_thread(void *a) { (void)a; oak_sem_lock_worker((oak_span_oak_sync_Semaphore){ bin, 1 }, (oak_span_u64){ bin_total, 1 }, N / 2); return NULL; }

static oak_sync__RwMutex rw[1];
static u64 rw_pair[2];
#define RW (oak_span_oak_sync_RwMutex){ rw, 1 }, (oak_span_u64){ rw_pair, 2 }
static void *rw_writer_thread(void *a) { (void)a; oak_rw_writer(RW, N / 2); return NULL; }
static void *rw_reader_thread(void *a) { ((arg_t *)a)->result = oak_rw_reader(RW, N); return NULL; }
static void *rw_try_thread(void *a) { ((arg_t *)a)->result = oak_rw_try_worker(RW, N / 4); return NULL; }

#define ONCES 2000
static oak_sync__Once onces[ONCES];
static u64 once_values[ONCES];
static u32 once_runs[ONCES];
static void *once_thread(void *a) {
  arg_t *arg = a;
  for (u32 i = 0; i < ONCES; i++) {
    arg->result += oak_once_visit((oak_span_oak_sync_Once){ &onces[i], 1 }, (oak_span_u64){ once_values, ONCES }, (oak_span_u32){ once_runs, ONCES }, i);
  }
  return NULL;
}

static oak_sync__WaitGroup wg[1];
static u64 wg_slots[MAXT];
static u32 wg_round;
#define WG (oak_span_oak_sync_WaitGroup){ wg, 1 }
static void *wg_thread(void *a) { oak_wg_task(WG, (oak_span_u64){ wg_slots, MAXT }, (u32)((arg_t *)a)->id, wg_round); return NULL; }

static oak_sync__Event ev[1];
static u64 ev_value[1];
#define EV (oak_span_oak_sync_Event){ ev, 1 }
static void *event_thread(void *a) { ((arg_t *)a)->wide = oak_event_await(EV, (oak_span_u64){ ev_value, 1 }); return NULL; }

static oak_sync__SeqLock sq[1];
static _Atomic(u64) sq_pair[2];
#define SQ (oak_span_oak_sync_SeqLock){ sq, 1 }, (oak_span_Atomic_u64){ sq_pair, 2 }
static void *seq_writer_thread(void *a) { (void)a; oak_seq_writer(SQ, N); return NULL; }
static void *seq_reader_thread(void *a) { ((arg_t *)a)->result = oak_seq_reader(SQ, N / 2); return NULL; }

static oak_sync__Counter stripes[4];
static void *counter_thread(void *a) {
  oak_counter_worker((oak_span_oak_sync_Counter){ stripes, 4 }, (u32)((arg_t *)a)->id, N);
  return NULL;
}

int main(void) {
  // Mutex: four lockers and two try-lockers; no update is lost.
  if (!spawn(0, 4, mutex_thread) || !spawn(4, 2, mutex_try_thread)) return 20;
  join(0, 6);
  if (mu_total[0] != 4ull * N + 2ull * (N / 4)) { printf("mutex total %llu\n", (unsigned long long)mu_total[0]); return 1; }
  if (oak_sync__mutex_uis_ulocked((oak_span_oak_sync_Mutex){ mu, 1 })) { printf("mutex left locked\n"); return 1; }

  if (!spawn(0, 4, spin_thread)) return 21;
  join(0, 4);
  if (sl_total[0] != 4ull * (N / 4)) { printf("spin total %llu\n", (unsigned long long)sl_total[0]); return 2; }

  // Semaphore: six threads over three permits, three of them taking two
  // at a time on odd rounds; the permits held never exceed three.
  oak_sem_setup(SEM, PERMITS);
  if (!spawn(0, 6, sem_thread)) return 22;
  u32 over = join(0, 6);
  if (over != 0 || sem_inside[0] != 0) {
    printf("semaphore over %u inside %u\n", over, sem_inside[0]); return 3;
  }
  if (oak_sync__sem_uavailable(SEM) != PERMITS) { printf("semaphore ends with %u permits\n", oak_sync__sem_uavailable(SEM)); return 3; }
  oak_sem_setup((oak_span_oak_sync_Semaphore){ bin, 1 }, 1);
  if (!spawn(0, 4, bin_thread)) return 23;
  join(0, 4);
  if (bin_total[0] != 4ull * (N / 2)) { printf("binary semaphore total %llu\n", (unsigned long long)bin_total[0]); return 4; }

  // RwMutex: two writers, four readers, two threads on the try paths.
  if (!spawn(0, 2, rw_writer_thread) || !spawn(2, 4, rw_reader_thread) || !spawn(6, 2, rw_try_thread)) return 24;
  u32 torn = join(0, 8);
  u64 writes = 2ull * (N / 2) + 2ull * ((N / 4 + 3) / 4);
  if (torn != 0 || rw_pair[0] != rw_pair[1] || rw_pair[0] != writes) {
    printf("rwmutex torn %u pair %llu %llu want %llu\n", torn, (unsigned long long)rw_pair[0], (unsigned long long)rw_pair[1], (unsigned long long)writes); return 5;
  }
  if (oak_sync__rw_ureaders((oak_span_oak_sync_RwMutex){ rw, 1 }) != 0) { printf("rwmutex left with readers\n"); return 5; }

  // Once: eight threads race through 2000 cells; each ran exactly once.
  if (!spawn(0, 8, once_thread)) return 25;
  u32 bad = join(0, 8);
  for (int i = 0; i < ONCES; i++) if (once_runs[i] != 1) bad++;
  if (bad != 0) { printf("once: %u violations\n", bad); return 6; }

  // WaitGroup: the waiter sees every task's write, round after round.
  for (wg_round = 0; wg_round < ROUNDS; wg_round++) {
    oak_wg_start(WG, 4);
    if (!spawn(0, 4, wg_thread)) return 26;
    u32 missing = oak_wg_join(WG, (oak_span_u64){ wg_slots, MAXT }, 4, wg_round);
    join(0, 4);
    if (missing != 0) { printf("waitgroup round %u: %u missing\n", wg_round, missing); return 7; }
  }

  // Event: waiters see the value written before the set, whether they
  // arrive before it or after.
  for (u32 round = 0; round < ROUNDS; round++) {
    if (!spawn(0, 3, event_thread)) return 27;
    if (round & 1) sched_yield();
    oak_event_fire(EV, (oak_span_u64){ ev_value, 1 }, round + 1);
    join(0, 3);
    for (int i = 0; i < 3; i++) if (args[i].wide != round + 1) { printf("event round %u: saw %llu\n", round, (unsigned long long)args[i].wide); return 8; }
    oak_event_clear(EV);
  }

  // SeqLock: one writer, three readers; every validated snapshot is one
  // version.
  if (!spawn(0, 1, seq_writer_thread) || !spawn(1, 3, seq_reader_thread)) return 28;
  bad = join(0, 4);
  if (bad != 0) { printf("seqlock: %u inconsistent snapshots\n", bad); return 9; }

  if (!spawn(0, 4, counter_thread)) return 29;
  join(0, 4);
  u64 counted = oak_counter_total((oak_span_oak_sync_Counter){ stripes, 4 });
  if (counted != 4ull * N) {
    printf("counters %llu\n", (unsigned long long)counted); return 10;
  }
  printf("sync ok\n");
  return 0;
}
`

// runSyncHarness compiles the threaded program's C with the harness's main
// and the parking shim, and runs it; the exit code is the harness's verdict.
func runSyncHarness(t *testing.T, name string, ccFlags ...string) (string, int) {
	t.Helper()
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	module := syncModule(t, syncThreadedProgram)
	code, err := New().WithPackageDir(module).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	cPath := filepath.Join(dir, name+".c")
	binPath := filepath.Join(dir, name)
	if err := os.WriteFile(cPath, []byte(code+syncHarness), 0o644); err != nil {
		t.Fatal(err)
	}
	args := append([]string{"-std=c11", "-O2", "-pthread", "-Wno-parentheses-equality"}, ccFlags...)
	args = append(args, "-o", binPath, cPath, syncShim(t, module))
	if out, err := exec.Command(cc, args...).CombinedOutput(); err != nil {
		if len(ccFlags) > 0 {
			t.Skipf("cc does not accept %v: %s", ccFlags, out)
		}
		t.Fatalf("cc: %v\n%s", err, out)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 180*time.Second)
	defer cancel()
	run := exec.CommandContext(ctx, binPath)
	out, err := run.CombinedOutput()
	if ctx.Err() == context.DeadlineExceeded {
		t.Fatalf("%s did not finish (a lost wakeup or a deadlock):\n%s", name, out)
	}
	if err != nil {
		if exitErr, ok := err.(*exec.ExitError); ok {
			return string(out), exitErr.ExitCode()
		}
		t.Fatal(err)
	}
	return string(out), 0
}

// Every primitive between threads: the mutex, the spin lock and a binary
// semaphore lose no update of a plain counter; a counting semaphore never
// has more permits out than it holds; readers never see a writer's pair
// torn; each once cell's initializer runs exactly once and every caller
// reads its value; a wait group's waiter sees every task's write; an
// event's waiters see the setter's; a sequence lock's validated snapshots
// are single versions. The harness also pins every record's size,
// alignment and offsets (_Static_assert). A run that does not finish is a
// lost wakeup.
func TestE2EStdlibSyncThreaded(t *testing.T) {
	out, code := runSyncHarness(t, "sync_threads")
	if code != 0 || !strings.Contains(out, "sync ok") {
		t.Fatalf("exit %d:\n%s", code, out)
	}
}

// The same paths under ThreadSanitizer, at a smaller stress count. The
// protected data are plain cells, so the only thing ordering one critical
// section's accesses before the next is the release/acquire pair on the
// state word (Oak.Sync.mutex_data_race_free and its siblings); TSan
// reports any pair the orderings fail to order. Skips where cc lacks it.
func TestE2EStdlibSyncThreadSanitizer(t *testing.T) {
	out, code := runSyncHarness(t, "sync_tsan", "-fsanitize=thread", "-g", "-O1", "-DN=20000u", "-DROUNDS=100u")
	if code != 0 || !strings.Contains(out, "sync ok") || strings.Contains(out, "WARNING: ThreadSanitizer") {
		t.Fatalf("exit %d:\n%s", code, out)
	}
}

// A Sim test package may not touch atomics (docs/spec/110-testing.md), so
// the sync simulations are Property targets; this pins the reason.
func TestStdlibSyncRejectedUnderSimProfile(t *testing.T) {
	program := "package main\n\nimport(\"sync\")\n\nmain: (): i32 {\n  ms: [1]sync.Mutex\n  m: [*]sync.Mutex = span(&ms)\n  sync.mutex_try_lock(m) ? 0 | 1\n}\n"
	if _, err := New().WithPackageDir(syncModule(t, program)).WithSimulation(nil).Check().Get(); err == nil {
		t.Fatalf("a Sim profile accepted atomic storage")
	}
}
