package testrunner

import (
	"encoding/binary"
	"fmt"
	"math/rand"
	"os"
	"path/filepath"
	"testing"
	"time"
)

// The bundled testing/consistency example
// (docs/spec/111-test-properties.md sections 5 to 8): the classic
// anomalies as hand-written histories, the differential property against
// the brute-force oracle written in Oak, and the hierarchy implications.
func TestConsistencyExample(t *testing.T) {
	files := map[string]string{}
	for _, name := range []string{"oak.mod", "oak-trace.json", "consistency_test.oak"} {
		data, err := os.ReadFile(filepath.Join("..", "examples", "testing", "consistency", name))
		if err != nil {
			t.Fatal(err)
		}
		files[name] = string(data)
	}
	dir := fixture(t, files)
	// The differential properties must reach both verdicts of every
	// checker, or agreement would be vacuous: classes 0/1 linearizable
	// holds/violated, 10/11 sequential, 20/21 serializable, 30/31 causal,
	// 40 all four session guarantees hold.
	code, results, stderr := runCLI(t, "--runs", "400", "--cover", "0:40,1:40,10:40,11:20,20:40,21:20", "--run", "^(Test|PropertyOrder)", dir)
	if code != 0 {
		t.Fatalf("order checkers: exit %d %+v\n%s", code, results, stderr)
	}
	if len(results) != 16 {
		t.Fatalf("expected 15 anomaly tests and the differential property, got %d", len(results))
	}
	code, results, stderr = runCLI(t, "--runs", "400", "--cover", "30:20,31:20,40:20", "--run", "^PropertyObservation", dir)
	if code != 0 {
		t.Fatalf("observation checkers: exit %d %+v\n%s", code, results, stderr)
	}
}

// A Go reference for the order checkers: the textbook Wing-Gong search
// with Lowe's memoization of (placed set, state), written independently
// of the Oak implementation (recursive, a hash map, the precedence rule
// evaluated from the definition at every step).
type refOp struct {
	thread, kind uint32
	arg, ret     uint64
	call, done   uint64
}

const refPending = ^uint64(0)

const (
	refRealTime = iota
	refPerThread
	refUnordered
)

func refPrecedes(order int, a, b refOp) bool {
	if a.done == refPending {
		return false
	}
	switch order {
	case refRealTime:
		return a.done < b.call
	case refPerThread:
		return a.thread == b.thread && a.call < b.call
	}
	return false
}

// refRegister is the register model: kind 0 writes arg, kind 1 reads ret.
func refRegister(state uint64, op refOp) (uint64, bool) {
	if op.kind == 0 {
		return op.arg, true
	}
	return state, op.done == refPending || op.ret == state
}

type refKey struct{ mask, state uint64 }

func refHolds(ops []refOp, order int) (bool, int) {
	var required uint64
	for i, op := range ops {
		if op.done != refPending {
			required |= 1 << uint(i)
		}
	}
	seen := map[refKey]struct{}{}
	steps := 0
	var search func(mask, state uint64) bool
	search = func(mask, state uint64) bool {
		if mask&required == required {
			return true
		}
		for i, op := range ops {
			if mask&(1<<uint(i)) != 0 {
				continue
			}
			blocked := false
			for j, other := range ops {
				if j != i && mask&(1<<uint(j)) == 0 && refPrecedes(order, other, op) {
					blocked = true
					break
				}
			}
			if blocked {
				continue
			}
			steps++
			next, ok := refRegister(state, op)
			if !ok {
				continue
			}
			key := refKey{mask | 1<<uint(i), next}
			if _, dup := seen[key]; dup {
				continue
			}
			seen[key] = struct{}{}
			if search(key.mask, next) {
				return true
			}
		}
		return false
	}
	return search(0, 0), steps
}

// refHistory simulates `threads` clients of a register for `n` operations
// and returns the history; damage > 0 corrupts that many read results.
// Values are drawn from 0..values-1; one invocation in `pendingOneIn`
// never responds.
func refHistory(r *rand.Rand, n, threads, values, pendingOneIn, damage int) []refOp {
	var ops []refOp
	open := make([]int, threads)
	for i := range open {
		open[i] = -1
	}
	retired := make([]bool, threads)
	clock := uint64(0)
	state := uint64(0)
	applied := map[int]bool{}
	for len(ops) < n || anyOpen(open) {
		thread := r.Intn(threads)
		if open[thread] < 0 {
			if len(ops) >= n || retired[thread] {
				if allStuck(open, retired, len(ops) >= n) {
					break
				}
				continue
			}
			clock++
			op := refOp{thread: uint32(thread), kind: uint32(r.Intn(2)), arg: uint64(r.Intn(values)), call: clock, done: refPending}
			ops = append(ops, op)
			open[thread] = len(ops) - 1
			continue
		}
		i := open[thread]
		// The operation takes effect at some point while it is open.
		if !applied[i] {
			applied[i] = true
			if ops[i].kind == 0 {
				state = ops[i].arg
			} else {
				ops[i].ret = state
			}
			if r.Intn(2) == 0 {
				continue
			}
		}
		if pendingOneIn > 0 && r.Intn(pendingOneIn) == 0 {
			// Never responds; the thread issues nothing more.
			ops[i].ret = 0
			open[thread] = -1
			retired[thread] = true
			continue
		}
		clock++
		ops[i].done = clock
		open[thread] = -1
	}
	for d := 0; d < damage; d++ {
		i := r.Intn(len(ops))
		if ops[i].kind == 1 && ops[i].done != refPending {
			ops[i].ret = (ops[i].ret + 1 + uint64(r.Intn(values))) % uint64(values+1)
		}
	}
	return ops
}

func anyOpen(open []int) bool {
	for _, i := range open {
		if i >= 0 {
			return true
		}
	}
	return false
}

func allStuck(open []int, retired []bool, full bool) bool {
	for i := range open {
		if open[i] >= 0 || (!full && !retired[i]) {
			return false
		}
	}
	return true
}

func verdictOf(holds bool) uint32 {
	if holds {
		return 0
	}
	return 1
}

// encodeHistoryRow is the table row the Oak side decodes: the operation
// count, the three expected verdicts, a reserved word, then 40 bytes an
// operation.
func encodeHistoryRow(ops []refOp, lin, seq, ser uint32) []byte {
	row := make([]byte, 0, 20+40*len(ops))
	row = binary.LittleEndian.AppendUint32(row, uint32(len(ops)))
	row = binary.LittleEndian.AppendUint32(row, lin)
	row = binary.LittleEndian.AppendUint32(row, seq)
	row = binary.LittleEndian.AppendUint32(row, ser)
	row = binary.LittleEndian.AppendUint32(row, 0)
	return appendOps(row, ops)
}

func appendOps(row []byte, ops []refOp) []byte {
	for _, op := range ops {
		row = binary.LittleEndian.AppendUint32(row, op.thread)
		row = binary.LittleEndian.AppendUint32(row, op.kind)
		row = binary.LittleEndian.AppendUint64(row, op.arg)
		row = binary.LittleEndian.AppendUint64(row, op.ret)
		row = binary.LittleEndian.AppendUint64(row, op.call)
		row = binary.LittleEndian.AppendUint64(row, op.done)
	}
	return row
}

const historyTableSource = `package main

import(std)
import(testing)
import("testing/simulation")
import("testing/consistency")
import("time")
import("timenative")

register: (state: u64, op: simulation.Op): Option[u64] {
  op.kind == u32(0) ? { .Some(op.arg) } | {
    op.done == simulation.PENDING || op.ret == state ? { .Some(state) } | { .None }
  }
}

// A verdict of 3 in the row means "not asserted".
expect: (v: consistency.Verdict, want: u32, id: u32): () {
  want != u32(3) ? { test_check_eq_u32(v.result, want, id) }
}

TableHistories: (row: []u8): () {
  hs: [1]simulation.History
  h: [*]simulation.History = span(&hs)
  simulation.history_init(h)
  n: u32 = test_row_u32(row, u32(0))
  i: u32 = u32(0)
  while i < n {
    at: u32 = u32(20) + i * u32(40)
    h[0].ops[i] = simulation.Op { thread: test_row_u32(row, at), kind: test_row_u32(row, at + u32(4)), arg: test_row_u64(row, at + u32(8)), ret: test_row_u64(row, at + u32(16)), call: test_row_u64(row, at + u32(24)), done: test_row_u64(row, at + u32(32)), key: u64(0), outcome: simulation.OK }
    i = i + u32(1)
  }
  h[0].count = n
  // Without real-time order a violation must visit every reachable
  // (placed set, state): up to 2^14 sets times four states here.
  memo: [131072]u64
  budget: u32 = u32(4000000)
  expect(consistency.linearizable(h, u64(0), register, span(&memo), budget), test_row_u32(row, u32(4)), u32(1))
  expect(consistency.sequential(h, u64(0), register, span(&memo), budget), test_row_u32(row, u32(8)), u32(2))
  expect(consistency.serializable(h, u64(0), register, span(&memo), budget), test_row_u32(row, u32(12)), u32(3))
  // A table far too small forgets configurations; with real-time order
  // the search still finishes, and the verdict is the same.
  small: [64]u64
  expect(consistency.linearizable(h, u64(0), register, span(&small), budget), test_row_u32(row, u32(4)), u32(4))
}

// One row holds several histories. Each is checked repeat times between
// two readings of the monotonic clock, and the row then reports the total
// through the trace of a deliberate failure (event 900: nanoseconds, model
// steps of one pass), which is how a number leaves a test.
TableCost: (row: []u8): () {
  repeat: u32 = test_row_u32(row, u32(0))
  count: u32 = test_row_u32(row, u32(4))
  assert(count <= u32(8))
  hs: [8]simulation.History
  at: u32 = u32(8)
  k: u32 = u32(0)
  while k < count {
    n: u32 = test_row_u32(row, at)
    at = at + u32(4)
    i: u32 = u32(0)
    while i < n {
      hs[k].ops[i] = simulation.Op { thread: test_row_u32(row, at), kind: test_row_u32(row, at + u32(4)), arg: test_row_u64(row, at + u32(8)), ret: test_row_u64(row, at + u32(16)), call: test_row_u64(row, at + u32(24)), done: test_row_u64(row, at + u32(32)), key: u64(0), outcome: simulation.OK }
      at = at + u32(40)
      i = i + u32(1)
    }
    hs[k].count = n
    hs[k].clock = u64(0)
    k = k + u32(1)
  }
  one: [1]simulation.History
  memo: [262144]u64
  clock: [1]time.TimeSource
  timenative.timenative_source(span(&clock))
  started: i64 = time.time_monotonic(span(&clock)).nanos
  steps: u64 = u64(0)
  holds: u32 = u32(0)
  r: u32 = u32(0)
  while r < repeat {
    k = u32(0)
    while k < count {
      one[0] = hs[k]
      v: consistency.Verdict = consistency.linearizable(span(&one), u64(0), register, span(&memo), u32(4000000))
      test_check(v.result != consistency.UNKNOWN, u32(901))
      r == u32(0) ? {
        steps = steps + u64(v.steps)
        v.result == consistency.HOLDS ? { holds = holds + u32(1) }
      }
      k = k + u32(1)
    }
    r = r + u32(1)
  }
  refreshed: Bool = timenative.timenative_refresh(span(&clock))
  elapsed: i64 = time.time_monotonic(span(&clock)).nanos - started
  testing_trace(u32(900), u64_bits_i64(elapsed), steps)
  testing_trace(u32(902), u64(holds), u64(count))
  testing_fail(u32(900))
}
`

func historyTable(t *testing.T, target string, rows map[string][]byte) string {
	t.Helper()
	files := map[string]string{
		"oak.mod":          "module example.com/histories\noak 0.1.0\n",
		"history_test.oak": historyTableSource,
	}
	for name, row := range rows {
		files[filepath.Join("testdata", "oak", target, "rows", name)] = string(row)
	}
	return fixture(t, files)
}

// The Oak checkers agree with the Go reference on generated histories:
// up to 14 operations, three threads, overlapping and pending operations,
// about half of them damaged so that both verdicts occur for each order.
func TestConsistencyAgreesWithGoReference(t *testing.T) {
	r := rand.New(rand.NewSource(20261129))
	rows := map[string][]byte{}
	counts := map[string]int{}
	for i := 0; i < 240; i++ {
		ops := refHistory(r, 1+r.Intn(14), 3, 3, 6, r.Intn(3))
		lin, _ := refHolds(ops, refRealTime)
		seq, _ := refHolds(ops, refPerThread)
		ser, _ := refHolds(ops, refUnordered)
		if lin && !seq || seq && !ser {
			t.Fatalf("reference violates the hierarchy on %+v", ops)
		}
		counts[fmt.Sprintf("lin=%v seq=%v ser=%v", lin, seq, ser)]++
		rows[fmt.Sprintf("h%03d", i)] = encodeHistoryRow(ops, verdictOf(lin), verdictOf(seq), verdictOf(ser))
	}
	for _, class := range []string{"lin=true seq=true ser=true", "lin=false seq=true ser=true", "lin=false seq=false ser=true", "lin=false seq=false ser=false"} {
		if counts[class] < 5 {
			t.Fatalf("generated histories do not cover %q: %v", class, counts)
		}
	}
	dir := historyTable(t, "TableHistories", rows)
	code, results, stderr := runCLI(t, "--run", "^TableHistories$", "--max-bytes", "4096", "--timeout", "120s", dir)
	if code != 0 || len(results) != 1 || results[0].Cases != len(rows) {
		t.Fatalf("exit %d %+v\n%s", code, results, stderr)
	}
	t.Logf("240 histories agree; classes: %v", counts)
}

// Cost of the Oak search against the Go reference on the same histories
// (docs/spec/111-test-properties.md section 11). Both sides time
// themselves around the same loop: the Go reference with time.Now, the
// Oak checker with the native monotonic clock inside one compiled table
// row. Wall-clock numbers on a shared machine are indicative; that both
// decide every history the same way is asserted.
func TestConsistencyCostAgainstGoReference(t *testing.T) {
	if testing.Short() {
		t.Skip("timing run")
	}
	r := rand.New(rand.NewSource(7))
	const repeat = 300
	rows := map[string][]byte{}
	type shape struct {
		n, threads, damage int
		goPer              time.Duration
		goSteps            int
	}
	shapes := []shape{{n: 16, threads: 4}, {n: 32, threads: 4}, {n: 64, threads: 4}, {n: 64, threads: 8}, {n: 64, threads: 16}, {n: 32, threads: 4, damage: 1}, {n: 64, threads: 4, damage: 1}, {n: 64, threads: 8, damage: 1}}
	for index := range shapes {
		sh := &shapes[index]
		var histories [][]refOp
		for len(histories) < 8 {
			ops := refHistory(r, sh.n, sh.threads, 4, 0, sh.damage)
			if len(ops) != sh.n {
				continue
			}
			if lin, _ := refHolds(ops, refRealTime); lin != (sh.damage == 0) {
				continue
			}
			histories = append(histories, ops)
		}
		start := time.Now()
		for k := 0; k < repeat; k++ {
			for _, ops := range histories {
				lin, steps := refHolds(ops, refRealTime)
				if lin != (sh.damage == 0) {
					t.Fatal("reference is not deterministic")
				}
				if k == 0 {
					sh.goSteps += steps
				}
			}
		}
		sh.goPer = time.Since(start) / time.Duration(repeat*len(histories))
		row := binary.LittleEndian.AppendUint32(nil, repeat)
		row = binary.LittleEndian.AppendUint32(row, uint32(len(histories)))
		for _, ops := range histories {
			row = binary.LittleEndian.AppendUint32(row, uint32(len(ops)))
			row = appendOps(row, ops)
		}
		rows[fmt.Sprintf("s%d", index)] = row
	}
	// A table stops at its first failing row and every cost row fails by
	// design, so each shape is its own run of the same compiled package.
	for index, sh := range shapes {
		dir := historyTable(t, "TableCost", map[string][]byte{"row": rows[fmt.Sprintf("s%d", index)]})
		code, results, stderr := runCLI(t, "--run", "^TableCost$", "--max-bytes", "32768", "--timeout", "300s", dir)
		if code != 1 || len(results) != 1 || results[0].Failure != "row row: invariant:900" {
			t.Fatalf("cost row did not report: exit %d %+v\n%s", code, results, stderr)
		}
		var nanos, steps, holds, count uint64
		for _, event := range results[0].Trace {
			switch event.ID {
			case 900:
				nanos, steps = event.A, event.B
			case 902:
				holds, count = event.A, event.B
			}
		}
		wantHolds := uint64(0)
		if sh.damage == 0 {
			wantHolds = count
		}
		if count != 8 || holds != wantHolds || nanos == 0 {
			t.Fatalf("shape %+v: Oak decided %d of %d as holding in %dns", sh, holds, count, nanos)
		}
		oakPer := time.Duration(nanos / (repeat * count))
		t.Logf("n=%d threads=%d violation=%v: Go reference %v per check (%d model steps per history), Oak %v per check (%d model steps per history)",
			sh.n, sh.threads, sh.damage > 0, sh.goPer, sh.goSteps/8, oakPer, steps/count)
	}
}
