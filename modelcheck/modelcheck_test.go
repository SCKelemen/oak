package modelcheck

import (
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/compiler"
)

func model(t *testing.T, src string) *compiler.SemanticModel {
	t.Helper()
	m, err := compiler.New().WithSource("model.oak", src).SemanticModel().Get()
	if err != nil {
		t.Fatalf("compile: %v", err)
	}
	return m
}

func explore(t *testing.T, src string, opts Options) Report {
	t.Helper()
	report, err := Explore(model(t, src), opts)
	if err != nil {
		t.Fatalf("explore: %v", err)
	}
	return report
}

// Message passing: the payload is published by a release store and read
// after an acquire load sees it (docs/spec/66-memory-model.md section 4).
const messagePassing = `flag: [1]Atomic[u32]
data: [1]u32

producer: (): () {
  data[0] = u32(42)
  atomic_store_ORDER_W(flag[0], u32(1))
}

consumer: (): () {
  seen: u32 = atomic_load_ORDER_R(flag[0])
  seen == u32(1) ? { assert(data[0] == u32(42)) }
}

main: (): i32 = 0
`

func passing(write, read string) string {
	return strings.NewReplacer("ORDER_W", write, "ORDER_R", read).Replace(messagePassing)
}

func TestReleaseAcquirePublicationIsRaceFree(t *testing.T) {
	report := explore(t, passing("release", "acquire"), Options{Threads: []string{"producer", "consumer"}})
	if report.Failure != nil || !report.Complete {
		t.Fatalf("got %+v", report)
	}
	if report.Executions < 2 {
		t.Fatalf("explored %d schedules, want both orders", report.Executions)
	}
}

func TestRelaxedPublicationRaces(t *testing.T) {
	report := explore(t, passing("relaxed", "relaxed"), Options{Threads: []string{"producer", "consumer"}})
	if report.Failure == nil || report.Failure.Kind != "data race" {
		t.Fatalf("got %+v, want a data race", report)
	}
	if !strings.Contains(report.Failure.Message, "write") || !strings.Contains(report.Failure.Message, "read") {
		t.Fatalf("the race names neither access: %s", report.Failure.Message)
	}
}

// A load and a store are not one increment: some interleaving loses one.
const counter = `counter: [1]Atomic[u32]

split: (): () {
  v: u32 = atomic_load_relaxed(counter[0])
  atomic_store_relaxed(counter[0], v + u32(1))
}

fused: (): () {
  prior: u32 = atomic_fetch_add_relaxed(counter[0], u32(1))
}

two: (): Bool = atomic_load_relaxed(counter[0]) == u32(2)

main: (): i32 = 0
`

func TestLostUpdateFailsTheCheck(t *testing.T) {
	report := explore(t, counter, Options{Threads: []string{"split", "split"}, Check: "two"})
	if report.Failure == nil || report.Failure.Kind != "check" {
		t.Fatalf("got %+v, want the check to fail", report)
	}
	if len(report.Failure.Schedule) == 0 {
		t.Fatal("the failure has no schedule")
	}
}

func TestFetchAddKeepsBothIncrements(t *testing.T) {
	report := explore(t, counter, Options{Threads: []string{"fused", "fused"}, Check: "two"})
	if report.Failure != nil || !report.Complete {
		t.Fatalf("got %+v", report)
	}
}

// A spin-wait is finite: the spinning thread runs only when no other can.
const spinning = `ready: [1]Atomic[u32]
data: [1]u32

producer: (): () {
  data[0] = u32(7)
  atomic_store_release(ready[0], u32(1))
}

waiter: (): () {
  while atomic_load_acquire(ready[0]) == u32(0) { }
  assert(data[0] == u32(7))
}

idle: (): () { }

main: (): i32 = 0
`

func TestSpinWaitCompletes(t *testing.T) {
	report := explore(t, spinning, Options{Threads: []string{"waiter", "producer"}})
	if report.Failure != nil || !report.Complete {
		t.Fatalf("got %+v", report)
	}
}

func TestSpinWithoutWriterIsALivelock(t *testing.T) {
	report := explore(t, spinning, Options{Threads: []string{"waiter", "idle"}})
	if report.Failure == nil || report.Failure.Kind != "livelock" {
		t.Fatalf("got %+v, want a livelock", report)
	}
}

// A thread's failed assertion is reported with the schedule that led to it.
func TestAssertionFailureIsReported(t *testing.T) {
	src := strings.Replace(passing("release", "acquire"), "assert(data[0] == u32(42))", "assert(data[0] == u32(41))", 1)
	report := explore(t, src, Options{Threads: []string{"producer", "consumer"}})
	if report.Failure == nil || report.Failure.Kind != "error" || !strings.Contains(report.Failure.Message, "consumer") {
		t.Fatalf("got %+v, want the consumer's assertion", report)
	}
}

// A record field is a plain location of its own: publishing it needs the
// same release/acquire pair as an array element.
const fieldPublication = `Box: type = struct { value: u32, ready: Atomic[u32] }
boxes: [1]Box

producer: (): () {
  boxes[0].value = u32(9)
  atomic_store_ORDER_W(boxes[0].ready, u32(1))
}

consumer: (): () {
  atomic_load_ORDER_R(boxes[0].ready) == u32(1) ? { assert(boxes[0].value == u32(9)) }
}

main: (): i32 = 0
`

func TestRecordFieldPublication(t *testing.T) {
	field := func(write, read string) string {
		return strings.NewReplacer("ORDER_W", write, "ORDER_R", read).Replace(fieldPublication)
	}
	clean := explore(t, field("release", "acquire"), Options{Threads: []string{"producer", "consumer"}})
	if clean.Failure != nil || !clean.Complete {
		t.Fatalf("release/acquire: %+v", clean)
	}
	racy := explore(t, field("relaxed", "relaxed"), Options{Threads: []string{"producer", "consumer"}})
	if racy.Failure == nil || racy.Failure.Kind != "data race" {
		t.Fatalf("relaxed: got %+v, want a data race on the field", racy)
	}
}

// A thread that loops on plain memory never reaches a scheduling point:
// the watchdog reports it after StepTimeout, and the thread's next plain
// access unwinds it.
const stuck = `cell: [1]u32

stuck: (): () {
  while cell[0] == u32(0) { }
}

idle: (): () { }

main: (): i32 = 0
`

func TestStuckThreadIsReported(t *testing.T) {
	report := explore(t, stuck, Options{Threads: []string{"stuck", "idle"}, StepTimeout: 300 * time.Millisecond})
	if report.Failure == nil || report.Failure.Kind != "bound" || !strings.Contains(report.Failure.Message, "thread 0 (stuck) ran 300ms without reaching an atomic operation") {
		t.Fatalf("got %+v", report)
	}
}

// A scalar package global is a plain location like an array element: two
// unsynchronized increments race, and a release/acquire handoff orders a
// write before the read that sees it.
const globals = `counter: u32 = u32(0)
flag: [1]Atomic[u32]

bump: (): () { counter = counter + u32(1) }

publish: (): () {
  counter = u32(7)
  atomic_store_release(flag[0], u32(1))
}

observe: (): () {
  seen: u32 = atomic_load_acquire(flag[0])
  seen == u32(1) ? { assert(counter == u32(7)) }
}

relaxed_observe: (): () {
  seen: u32 = atomic_load_relaxed(flag[0])
  seen == u32(1) ? { assert(counter == u32(7)) }
}

main: (): i32 = 0
`

func TestScalarGlobalRaces(t *testing.T) {
	report := explore(t, globals, Options{Threads: []string{"bump", "bump"}})
	if report.Failure == nil || report.Failure.Kind != "data race" || !strings.Contains(report.Failure.Message, "write at 4:") {
		t.Fatalf("got %d executions: %v", report.Executions, report.Failure)
	}
}

func TestScalarGlobalPublication(t *testing.T) {
	if report := explore(t, globals, Options{Threads: []string{"publish", "observe"}}); report.Failure != nil || !report.Complete {
		t.Fatalf("release/acquire: %d executions: %v", report.Executions, report.Failure)
	}
	if report := explore(t, globals, Options{Threads: []string{"publish", "relaxed_observe"}}); report.Failure == nil || report.Failure.Kind != "data race" {
		t.Fatalf("relaxed: %d executions: %v", report.Executions, report.Failure)
	}
}

// Every scalar a package global can hold is a plain location: a u128
// global races like a u32 one. The state cache (states.go) depends on
// this, since a write nothing records would be state no fingerprint holds.
const wideGlobal = `total: u128 = u128(0)

bump: (): () { total = total + u128(1) }

main: (): i32 = 0
`

func TestWideScalarGlobalRaces(t *testing.T) {
	report := explore(t, wideGlobal, Options{Threads: []string{"bump", "bump"}})
	if report.Failure == nil || report.Failure.Kind != "data race" {
		t.Fatalf("got %d executions: %v", report.Executions, report.Failure)
	}
}
