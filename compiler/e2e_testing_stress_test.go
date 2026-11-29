package compiler

import (
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

// testing/stress on real threads (docs/spec/110-testing.md, "Real
// threads"): four pthreads increment a shared counter sixteen times each
// through an exported Oak loop, started together by the package's gate,
// each recording into its own cache-line-separated log with the harness's
// monotonic clock; after they join, the logs are merged into a history and
// checked for linearizability against a counter model. The correct counter
// is one fetch-add; the planted one loads and stores in two steps and
// loses updates. The correct twin must pass every round; the planted bug
// must be caught.
const stressProgram = `package main

import(std)
import("testing/simulation")
import("testing/stress")

pub Shared: type = struct(align: 128) { value: Atomic[u64] }

harness_now: (): c.UInt64 = c.extern("harness_now")

pub prepare: (gate: [*]stress.Gate, logs: [*]stress.ThreadLog, cell: [*]Shared, seed: u64): () {
  stress.gate_reset(gate)
  atomic_store_release(cell[0].value, u64(0))
  t: u32 = u32(0)
  while t < u32(4) {
    stress.log_reset(logs, t, seed * u64(2654435761) + u64(t) * u64(40503))
    t = t + u32(1)
  }
}

pub release: (gate: [*]stress.Gate): () { stress.gate_release(gate, u32(4)) }

// One thread: sixteen increments, each returning the new value.
pub worker: (gate: [*]stress.Gate, logs: [*]stress.ThreadLog, cell: [*]Shared, thread: u32, racy: u32): () {
  stress.gate_arrive(gate)
  i: u32 = u32(0)
  while i < u32(16) {
    stress.jitter(logs, thread, u32(40))
    op: u32 = stress.begin(logs, thread, u32(0), u64(0), u64(harness_now()))
    result: u64 = u64(0)
    racy != u32(0) ? {
      seen: u64 = atomic_load_acquire(cell[0].value)
      stress.jitter(logs, thread, u32(8))
      atomic_store_release(cell[0].value, seen + u64(1))
      result = seen + u64(1)
    } | { result = atomic_fetch_add_relaxed(cell[0].value, u64(1)) + u64(1) }
    stress.end(logs, thread, op, result, u64(harness_now()))
    i = i + u32(1)
  }
}

counter: (state: u64, op: simulation.Op): Option[u64] =
  op.ret == state + u64(1) ? { .Some(state + u64(1)) } | { .None }

// Sixty-four completed increments from zero have distinct return values
// 1..64 in every sequential execution, independent of the worker schedule.
// A duplicate is a second, directly checkable witness when a long history
// exhausts the generic search budget.
duplicate_increment: (h: []simulation.History): Bool {
  seen: u64 = 0
  i: u32 = 0
  while i < h[0].count {
    op: simulation.Op = h[0].ops[i]
    op.done != simulation.PENDING && op.ret > u64(0) && op.ret <= u64(64) ? {
      bit: u64 = u64(1) << (op.ret - u64(1))
      (seen & bit) != u64(0) ? { return true }
      seen = seen | bit
    }
    i = i + u32(1)
  }
  false
}

// Exercise the independent witness even on runs where every generic
// search finishes within its budget.
pub duplicate_control: (): Bool {
  h: [1]simulation.History
  h[0].count = 2
  h[0].ops[0].ret = 64
  h[0].ops[1].ret = 1
  distinct: Bool = !duplicate_increment(view(&h))
  h[0].ops[1].ret = 64
  duplicate: Bool = duplicate_increment(view(&h))
  h[0].ops[1].done = simulation.PENDING
  distinct && duplicate && !duplicate_increment(view(&h))
}

// 0 linearizable, 1 searched violation, 2 undecided, 3 duplicate witness.
pub verdict: (logs: [*]stress.ThreadLog): u32 {
  history: [1]simulation.History
  linearizer: [1]simulation.Linearizer
  stress.collect(logs, u32(4), span(&history))
  result: u32 = simulation.linearizable(span(&history), span(&linearizer), u64(0), counter, u32(2000000))
  result == simulation.UNKNOWN && duplicate_increment(view(&history)) ? u32(3) | result
}
`

const stressHarness = `
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#ifndef ROUNDS
#define ROUNDS 300
#endif
#ifndef RACY
#define RACY 0
#endif
/* The reporter hooks of oak test: this harness reads verdicts instead. */
void oak_test_host_fail(uint32_t id) { (void)id; abort(); }
void oak_test_host_fail_values(uint32_t id, uint64_t got, uint64_t want, uint32_t kind) { (void)id; (void)got; (void)want; (void)kind; abort(); }
void oak_test_host_discard(void) { abort(); }
void oak_test_host_classify(uint32_t id) { (void)id; }
void oak_test_host_liveness(uint32_t id) { (void)id; abort(); }
void oak_test_host_trace(uint32_t id, uint64_t a, uint64_t b) { (void)id; (void)a; (void)b; }
void oak_test_host_command(uint32_t kind, uint32_t target, uint32_t value) { (void)kind; (void)target; (void)value; }
uint32_t oak_test_host_command_limit(void) { return 0; }
uint64_t harness_now(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec + 1;
}
/* The harness owns the storage and hands it to the Oak loops as spans. */
static oak_testing_sstress__Gate gate[1];
static oak_testing_sstress__ThreadLog logs[4];
static oak_Shared cell[1];
#define GATE (oak_span_oak_testing_sstress_Gate){ gate, 1 }
#define LOGS (oak_span_oak_testing_sstress_ThreadLog){ logs, 4 }
#define CELL (oak_span_oak_Shared){ cell, 1 }
static void *run_worker(void *a) { oak_worker(GATE, LOGS, CELL, (u32)(long)a, RACY); return NULL; }
int main(void) {
  int violations = 0, undecided = 0, searched = 0;
  if (!oak_duplicate_control()) return 22;
  if (sizeof(logs[0]) % 128 != 0 || _Alignof(oak_testing_sstress__ThreadLog) != 128) return 21;
  for (int round = 0; round < ROUNDS; round++) {
    pthread_t threads[4];
    oak_prepare(GATE, LOGS, CELL, (u64)round + 1);
    for (long t = 0; t < 4; t++) if (pthread_create(&threads[t], NULL, run_worker, (void *)t) != 0) return 20;
    oak_release(GATE);
    for (int t = 0; t < 4; t++) pthread_join(threads[t], NULL);
    u32 v = oak_verdict(LOGS);
    if (v == 1) searched++;
    if (v == 1 || v == 3) violations++;
    if (v == 2) undecided++;
  }
  printf("rounds=%d violations=%d undecided=%d searched=%d\n", ROUNDS, violations, undecided, searched);
  return 0;
}
`

func runStressHarness(t *testing.T, name string, ccFlags ...string) string {
	t.Helper()
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	module := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/stress_check\noak 0.1.0\n",
		"main.oak": stressProgram,
	})
	code, err := New().WithPackageDir(module).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	cPath := filepath.Join(dir, name+".c")
	binPath := filepath.Join(dir, name)
	if err := os.WriteFile(cPath, []byte(code+stressHarness), 0o644); err != nil {
		t.Fatal(err)
	}
	args := append([]string{"-std=c11", "-O2", "-pthread", "-Wno-parentheses-equality"}, ccFlags...)
	args = append(args, "-o", binPath, cPath)
	if out, err := exec.Command(cc, args...).CombinedOutput(); err != nil {
		for _, flag := range ccFlags {
			if strings.HasPrefix(flag, "-fsanitize") {
				t.Skipf("cc does not accept %v: %s", ccFlags, out)
			}
		}
		t.Fatalf("cc: %v\n%s", err, out)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 300*time.Second)
	defer cancel()
	out, err := exec.CommandContext(ctx, binPath).CombinedOutput()
	if ctx.Err() == context.DeadlineExceeded {
		t.Fatalf("%s did not finish:\n%s", name, out)
	}
	if err != nil {
		t.Fatalf("%s: %v\n%s", name, err, out)
	}
	return string(out)
}

// The atomic counter is linearizable in every round, on real threads.
func TestE2ETestingStressCorrectCounter(t *testing.T) {
	out := runStressHarness(t, "stress_ok")
	if !strings.Contains(out, "violations=0 undecided=0") {
		t.Fatalf("the atomic counter must be linearizable in every round:\n%s", out)
	}
}

// The load-then-store counter loses updates between real threads, and the
// recorded history shows it: at least one round in three hundred is not
// linearizable (in practice most are; the count is logged). No round is
// left undecided.
func TestE2ETestingStressFindsLostUpdate(t *testing.T) {
	out := runStressHarness(t, "stress_racy", "-DRACY=1")
	t.Log(strings.TrimSpace(out))
	var rounds, violations, undecided, searched int
	_, err := fmt.Sscanf(out, "rounds=%d violations=%d undecided=%d searched=%d", &rounds, &violations, &undecided, &searched)
	if err != nil || rounds != 300 || searched < 1 || violations < searched || violations > rounds || undecided != 0 {
		t.Fatalf("expected a searched counterexample and a verdict for every round:\n%s", out)
	}
}

// The correct twin under ThreadSanitizer: the gate, the per-thread logs and
// the jitter generator share no unsynchronized memory, so recording a
// history introduces no race of its own. Skips where cc lacks TSan.
func TestE2ETestingStressThreadSanitizer(t *testing.T) {
	out := runStressHarness(t, "stress_tsan", "-fsanitize=thread", "-g", "-O1", "-DROUNDS=40")
	if strings.Contains(out, "WARNING: ThreadSanitizer") || !strings.Contains(out, "violations=0 undecided=0") {
		t.Fatalf("ThreadSanitizer run:\n%s", out)
	}
}
