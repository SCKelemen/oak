package modelcheck

import (
	"strings"
	"testing"
)

// The weak-memory litmus tests (docs/spec/66-memory-model.md; the shapes
// are the classic ones, as in Alglave, Maranget and Tautschnig, "Herding
// Cats", TOPLAS 2014, https://doi.org/10.1145/2627752). Each runs its
// threads to completion, records what their loads read in plain cells only
// its own thread touches, and checks the outcome in question once every
// thread has finished. An outcome the model allows must be reached, and one
// it forbids must never be.

// reached explores src and requires its check to fail: the outcome the
// check rules out is reachable.
func reached(t *testing.T, src string, opts Options) *Failure {
	t.Helper()
	report := explore(t, src, opts)
	if report.Failure == nil || report.Failure.Kind != "check" {
		t.Fatalf("want the outcome reached (a check failure), got %d executions, complete %v: %v", report.Executions, report.Complete, report.Failure)
	}
	return report.Failure
}

// forbidden explores src and requires every execution to pass.
func forbidden(t *testing.T, src string, opts Options) {
	t.Helper()
	report := explore(t, src, opts)
	if report.Failure != nil || !report.Complete {
		t.Fatalf("want the outcome never reached, got %d executions, complete %v: %v", report.Executions, report.Complete, report.Failure)
	}
}

func litmus(src string, replacements ...string) string {
	return strings.NewReplacer(replacements...).Replace(src)
}

// Store buffering: each thread stores to one cell, then loads the other.
// Both loads reading zero needs both to miss the other's store, which
// every order short of seq_cst allows and a seq_cst fence between the
// store and the load forbids.
const storeBuffering = `x: [1]Atomic[u32]
y: [1]Atomic[u32]
r: [2]u32

left: (): () {
  atomic_store_STORE(x[0], u32(1))
  FENCE
  r[0] = atomic_load_LOAD(y[0])
}

right: (): () {
  atomic_store_STORE(y[0], u32(1))
  FENCE
  r[1] = atomic_load_LOAD(x[0])
}

not_both_zero: (): Bool = r[0] == u32(1) || r[1] == u32(1)

main: (): i32 = 0
`

func TestStoreBuffering(t *testing.T) {
	sb := func(store, load, fence string) string {
		return litmus(storeBuffering, "STORE", store, "LOAD", load, "FENCE", fence)
	}
	opts := Options{Threads: []string{"left", "right"}, Check: "not_both_zero"}
	t.Run("relaxed", func(t *testing.T) { reached(t, sb("relaxed", "relaxed", ""), opts) })
	t.Run("release-acquire", func(t *testing.T) { reached(t, sb("release", "acquire", ""), opts) })
	t.Run("acq_rel fences", func(t *testing.T) { reached(t, sb("relaxed", "relaxed", "atomic_fence_acq_rel()"), opts) })
	t.Run("seq_cst", func(t *testing.T) { forbidden(t, sb("seq_cst", "seq_cst", ""), opts) })
	t.Run("seq_cst fences", func(t *testing.T) { forbidden(t, sb("relaxed", "relaxed", "atomic_fence_seq_cst()"), opts) })
	// Without stale reads the explorer runs the sequentially consistent
	// interleavings alone, version 1's exploration.
	t.Run("no stale reads", func(t *testing.T) {
		sc := opts
		sc.StaleReadBound = -1
		forbidden(t, sb("relaxed", "relaxed", ""), sc)
	})
}

// Message passing over atomic data: a reader that sees the flag reads the
// data stored before it only when the flag's store and load synchronize,
// directly or through fences (chapter 67 section 4).
const messagePassingAtomic = `data: [1]Atomic[u32]
flag: [1]Atomic[u32]
r: [2]u32

writer: (): () {
  atomic_store_relaxed(data[0], u32(42))
  WFENCE
  atomic_store_STORE(flag[0], u32(1))
}

reader: (): () {
  r[0] = atomic_load_LOAD(flag[0])
  RFENCE
  r[1] = atomic_load_relaxed(data[0])
}

delivered: (): Bool = r[0] == u32(0) || r[1] == u32(42)

main: (): i32 = 0
`

func TestMessagePassing(t *testing.T) {
	mp := func(store, load, writerFence, readerFence string) string {
		return litmus(messagePassingAtomic, "STORE", store, "LOAD", load, "WFENCE", writerFence, "RFENCE", readerFence)
	}
	opts := Options{Threads: []string{"writer", "reader"}, Check: "delivered"}
	t.Run("relaxed", func(t *testing.T) {
		failure := reached(t, mp("relaxed", "relaxed", "", ""), opts)
		if text := failure.Error(); !strings.Contains(text, "atomic_load_relaxed at 14:29 reads the initial value 0, not the latest store") {
			t.Fatalf("the schedule does not name the stale read:\n%s", text)
		}
	})
	t.Run("release only", func(t *testing.T) { reached(t, mp("release", "relaxed", "", ""), opts) })
	t.Run("acquire only", func(t *testing.T) { reached(t, mp("relaxed", "acquire", "", ""), opts) })
	t.Run("release-acquire", func(t *testing.T) { forbidden(t, mp("release", "acquire", "", ""), opts) })
	t.Run("seq_cst", func(t *testing.T) { forbidden(t, mp("seq_cst", "seq_cst", "", ""), opts) })
	t.Run("fence-acquire", func(t *testing.T) { forbidden(t, mp("relaxed", "acquire", "atomic_fence_release()", ""), opts) })
	t.Run("release-fence", func(t *testing.T) { forbidden(t, mp("release", "relaxed", "", "atomic_fence_acquire()"), opts) })
	t.Run("fence-fence", func(t *testing.T) {
		forbidden(t, mp("relaxed", "relaxed", "atomic_fence_release()", "atomic_fence_acquire()"), opts)
	})
	t.Run("fences on the wrong sides", func(t *testing.T) {
		reached(t, mp("relaxed", "relaxed", "atomic_fence_acquire()", "atomic_fence_release()"), opts)
	})
}

// Coherence: a thread's reads of one cell never go back in its
// modification order, whatever their orders, even with both reads free to
// be stale.
const coherence = `x: [1]Atomic[u32]
r: [2]u32

writer: (): () {
  atomic_store_relaxed(x[0], u32(1))
  atomic_store_relaxed(x[0], u32(2))
}

reader: (): () {
  r[0] = atomic_load_relaxed(x[0])
  r[1] = atomic_load_relaxed(x[0])
}

in_order: (): Bool = r[0] <= r[1]

latest_first: (): Bool = r[0] == u32(2)

main: (): i32 = 0
`

func TestCoherence(t *testing.T) {
	opts := Options{Threads: []string{"writer", "reader"}, Check: "in_order", StaleReadBound: 2}
	forbidden(t, coherence, opts)
	// The reads are free: the first may read any of the three values.
	opts.Check = "latest_first"
	reached(t, coherence, opts)
}

// Load buffering: each thread loads one cell, then stores to the other.
// Both loads reading the other thread's store needs a load to read a store
// its thread has not yet made, which the explorer never generates: a load
// reads only stores already made. RC11 forbids the outcome as well; C++
// allows it for relaxed atomics and AArch64 permits it, so a program may
// not rely on its absence (docs/notes/sanitizers-2026-11.md).
const loadBuffering = `x: [1]Atomic[u32]
y: [1]Atomic[u32]
r: [2]u32

left: (): () {
  r[0] = atomic_load_relaxed(x[0])
  atomic_store_relaxed(y[0], u32(1))
}

right: (): () {
  r[1] = atomic_load_relaxed(y[0])
  atomic_store_relaxed(x[0], u32(1))
}

not_both_one: (): Bool = r[0] == u32(0) || r[1] == u32(0)

main: (): i32 = 0
`

func TestLoadBufferingIsNotGenerated(t *testing.T) {
	forbidden(t, loadBuffering, Options{Threads: []string{"left", "right"}, Check: "not_both_one", StaleReadBound: 2})
}

// Independent reads of independent writes: two readers may disagree on the
// order of two stores to different cells under every order short of
// seq_cst.
const independentReads = `x: [1]Atomic[u32]
y: [1]Atomic[u32]
r: [4]u32

store_x: (): () { atomic_store_STORE(x[0], u32(1)) }

store_y: (): () { atomic_store_STORE(y[0], u32(1)) }

read_xy: (): () {
  r[0] = atomic_load_LOAD(x[0])
  r[1] = atomic_load_LOAD(y[0])
}

read_yx: (): () {
  r[2] = atomic_load_LOAD(y[0])
  r[3] = atomic_load_LOAD(x[0])
}

agree: (): Bool = r[0] == u32(0) || r[1] == u32(1) || r[2] == u32(0) || r[3] == u32(1)

main: (): i32 = 0
`

func TestIndependentReadsOfIndependentWrites(t *testing.T) {
	iriw := func(store, load string) string {
		return litmus(independentReads, "STORE", store, "LOAD", load)
	}
	opts := Options{Threads: []string{"store_x", "store_y", "read_xy", "read_yx"}, Check: "agree"}
	t.Run("relaxed", func(t *testing.T) { reached(t, iriw("relaxed", "relaxed"), opts) })
	t.Run("release-acquire", func(t *testing.T) { reached(t, iriw("release", "acquire"), opts) })
	t.Run("seq_cst", func(t *testing.T) { forbidden(t, iriw("seq_cst", "seq_cst"), opts) })
}

// A release sequence runs through another thread's read-modify-write: the
// joiner's acquire load of its own fetch_add synchronizes with the
// publisher's release store (chapter 67 section 2), so its read of the
// payload does not race, while a relaxed load would.
const releaseSequence = `flag: [1]Atomic[u32]
data: [1]u32

publisher: (): () {
  data[0] = u32(42)
  atomic_store_release(flag[0], u32(1))
}

joiner: (): () {
  prior: u32 = atomic_fetch_add_relaxed(flag[0], u32(1))
  prior == u32(1) ? {
    seen: u32 = atomic_load_LOAD(flag[0])
    seen == u32(2) ? { assert(data[0] == u32(42)) }
  }
}

main: (): i32 = 0
`

func TestReleaseSequenceThroughTheReadersOwnRMW(t *testing.T) {
	opts := Options{Threads: []string{"publisher", "joiner"}}
	forbidden(t, litmus(releaseSequence, "LOAD", "acquire"), opts)
	report := explore(t, litmus(releaseSequence, "LOAD", "relaxed"), opts)
	if report.Failure == nil || report.Failure.Kind != "data race" {
		t.Fatalf("a relaxed load does not synchronize: got %+v", report)
	}
}

// The executions run in rounds by their stale reads: an exploration that
// MaxExecutions stops has still run every sequentially consistent one when
// it stops in the next round, and says so.
func TestRoundsRunTheSequentiallyConsistentExecutionsFirst(t *testing.T) {
	src := litmus(messagePassingAtomic, "STORE", "release", "LOAD", "acquire", "WFENCE", "", "RFENCE", "")
	opts := Options{Threads: []string{"writer", "reader"}, Check: "delivered"}
	sc := opts
	sc.StaleReadBound = -1
	first := explore(t, src, sc)
	all := explore(t, src, opts)
	if !first.Complete || !all.Complete || all.StaleReadsExplored != 1 || all.Executions <= first.Executions+1 {
		t.Fatalf("sequentially consistent: %+v; with stale reads: %+v", first, all)
	}
	capped := opts
	capped.MaxExecutions = first.Executions + 1
	if report := explore(t, src, capped); report.Complete || report.StaleReadsExplored != 0 || report.Executions != capped.MaxExecutions {
		t.Fatalf("stopped in the second round: %+v", report)
	}
	capped.MaxExecutions = first.Executions - 1
	if report := explore(t, src, capped); report.Complete || report.StaleReadsExplored != -1 {
		t.Fatalf("stopped in the first round: %+v", report)
	}
}
