package testrunner

import (
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
)

// lawsExample reads the bundled testing/laws example
// (docs/spec/111-test-properties.md): algebraic, lattice, case-analysis
// and recognizer laws; the ledger's operation laws; the crash-safe store;
// and the standard library's replicated types.
func lawsExample(t *testing.T) map[string]string {
	t.Helper()
	files := map[string]string{}
	for _, name := range []string{"oak.mod", "oak-trace.json", "algebra_test.oak", "crdt_test.oak", "crdt_dots_test.oak", "crdt_ormap_test.oak", "crdt_sets_test.oak", "crdt_seq_test.oak", "ledger.oak", "ledger_test.oak", "store.oak", "store_test.oak"} {
		data, err := os.ReadFile(filepath.Join("..", "examples", "testing", "laws", name))
		if err != nil {
			t.Fatal(err)
		}
		files[name] = string(data)
	}
	return files
}

// Every instance in the example satisfies its law.
func TestLawsExample(t *testing.T) {
	dir := fixture(t, lawsExample(t))
	code, results, stderr := runCLI(t, "--runs", "60", dir)
	if code != 0 {
		t.Fatalf("oak test examples/testing/laws exited %d: %+v\n%s", code, results, stderr)
	}
	seen := map[string]bool{}
	for _, result := range results {
		if result.Status != "pass" {
			t.Fatalf("%s: %s %s", result.Name, result.Status, result.Failure)
		}
		seen[result.Name] = true
	}
	for _, name := range []string{
		"PropertyAlgebra", "TestViewOrder", "PropertyFirstTrueLaw", "PropertyEqualRangeLaw", "PropertyLattices", "PropertyBandsPartition", "TestBandsPartitionEveryByte",
		"TestDoorIsTotalAndDeterministic", "PropertyRecognizerDecides", "PropertyLedgerCommands",
		"PropertyCreditsCommute", "PropertyCreditsConverge", "SimStoreCommitIsAtomicAndDurable",
		"PropertyCausalFrontierLaws", "PropertyGCounterLaws", "PropertyPNCounterLaws", "PropertyLwwLaws",
		"PropertyMaxMinRegisterLaws",
		"PropertyAddWinsSetLaws", "PropertyRemoveWinsSetLaws", "PropertyMultiValueRegisterLaws",
		"PropertyEnableWinsFlagLaws", "PropertyDisableWinsFlagLaws",
		"PropertyGSetLaws", "PropertyTwoPSetLaws", "PropertyLwwSetLaws", "PropertyBoundedCounterLaws",
		"PropertySequenceLaws",
		"PropertyOrMapRegisterLaws", "PropertyOrMapSetLaws", "PropertyOrMapCounterLaws", "TestOrMapRemovalInFlight",
	} {
		if !seen[name] {
			t.Fatalf("missing %s in %+v", name, results)
		}
	}
}

const (
	lawTrace      = 1279350611
	lawInputTrace = 1279350612
)

func TestDedupLawRejectsIncorrectPrefixes(t *testing.T) {
	dir := fixture(t, map[string]string{
		"oak.mod": "module example.com/dedup-law\n",
		"laws_test.oak": `package main
import("testing/laws")
same_key: (a: u32, b: u32): Bool = (a >> u32(8)) == (b >> u32(8))
same_value: (a: u32, b: u32): Bool = a == b
check: (prefix: []u32): () {
  before: [3]u32 = [257, 258, 513]
  laws.law_dedup_by(view(&before), prefix, same_key, same_value, u32(7300))
}
TestWrongFirst: (): () {
  prefix: [2]u32 = [258, 513]
  check(view(&prefix))
}
TestMissingRun: (): () {
  prefix: [1]u32 = [257]
  check(view(&prefix))
}
TestExtraRun: (): () {
  prefix: [3]u32 = [257, 513, 1280]
  check(view(&prefix))
}`,
	})
	want := map[string][]TraceEvent{
		"TestWrongFirst": {{ID: lawInputTrace, A: 0}, {ID: lawTrace, A: 29, B: 12}},
		"TestMissingRun": {{ID: lawInputTrace, A: 2}, {ID: lawTrace, A: 29, B: 12}},
		"TestExtraRun":   {{ID: lawTrace, A: 29, B: 16}},
	}
	checkLawFailures(t, dir, "invariant:7300", want)
}

func TestStableSortLawRejectsIncorrectRecords(t *testing.T) {
	dir := fixture(t, map[string]string{
		"oak.mod": "module example.com/stable-law\n",
		"laws_test.oak": `package main
import("testing/laws")
key_order: (a: u32, b: u32): Ordering {
  x: u32 = a >> u32(8)
  y: u32 = b >> u32(8)
  x < y ? .Less | (x == y ? .Equal | .Greater)
}
same_record: (a: u32, b: u32): Bool = a == b
check: (out: []u32): () {
  before: [3]u32 = [513, 257, 514]
  laws.law_stable_sort_by(view(&before), out, key_order, same_record, u32(7301))
}
TestTiesReversed: (): () {
  rows: [3]u32 = [257, 514, 513]
  check(view(&rows))
}
TestLostPayload: (): () {
  rows: [3]u32 = [257, 513, 513]
  check(view(&rows))
}
TestShortOutput: (): () {
  rows: [2]u32 = [257, 513]
  check(view(&rows))
}`,
	})
	checkLawFailures(t, dir, "invariant:7301", map[string][]TraceEvent{
		"TestTiesReversed": {{ID: lawInputTrace, A: 0}, {ID: lawTrace, A: 33, B: 12}},
		"TestLostPayload":  {{ID: lawInputTrace, A: 2}, {ID: lawTrace, A: 33, B: 12}},
		"TestShortOutput":  {{ID: lawTrace, A: 33, B: 16}},
	})
}

func TestComparatorLawRejectsInconsistentOrders(t *testing.T) {
	dir := fixture(t, map[string]string{
		"oak.mod": "module example.com/comparator-law\n",
		"order_test.oak": `package main
import("cmp")
import("testing/laws")
bad_self: (a: u32, b: u32): Ordering =
  a == u32(2) && b == u32(2) ? .Greater | cmp.compare(a, b)
bad_reverse: (a: u32, b: u32): Ordering =
  a == u32(1) && b == u32(2) ? .Equal | cmp.compare(a, b)
cycle: (a: u32, b: u32): Ordering =
  a == b ? .Equal | ((a + u32(1)) % u32(3) == b ? .Less | .Greater)
// 0 ties with 1 and 1 ties with 2, but 0 is less than 2.
bad_tie: (a: u32, b: u32): Ordering =
  (a == u32(1) || b == u32(1)) ? .Equal | cmp.compare(a, b)
TestSelfA: (): () = laws.law_comparator(u32(2), u32(1), u32(0), bad_self, u32(7302))
TestSelfB: (): () = laws.law_comparator(u32(0), u32(2), u32(1), bad_self, u32(7302))
TestSelfC: (): () = laws.law_comparator(u32(0), u32(1), u32(2), bad_self, u32(7302))
TestReverseAB: (): () = laws.law_comparator(u32(2), u32(1), u32(0), bad_reverse, u32(7302))
TestReverseBC: (): () = laws.law_comparator(u32(0), u32(1), u32(2), bad_reverse, u32(7302))
TestReverseCA: (): () = laws.law_comparator(u32(1), u32(0), u32(2), bad_reverse, u32(7302))
TestCycle: (): () = laws.law_comparator(u32(0), u32(1), u32(2), cycle, u32(7302))
TestReversedCycle: (): () = laws.law_comparator(u32(2), u32(1), u32(0), cycle, u32(7302))
TestTie: (): () = laws.law_comparator(u32(0), u32(1), u32(2), bad_tie, u32(7302))
`,
	})
	checkLawFailures(t, dir, "invariant:7302", map[string][]TraceEvent{
		"TestSelfA":         {{ID: lawTrace, A: 34, B: 3}},
		"TestSelfB":         {{ID: lawTrace, A: 34, B: 3 | 1<<8 | 1<<32}},
		"TestSelfC":         {{ID: lawTrace, A: 34, B: 3 | 2<<8 | 2<<32}},
		"TestReverseAB":     {{ID: lawTrace, A: 34, B: 30 | 1<<32}},
		"TestReverseBC":     {{ID: lawTrace, A: 34, B: 30 | 1<<8 | 2<<32}},
		"TestReverseCA":     {{ID: lawTrace, A: 34, B: 30 | 2<<8}},
		"TestCycle":         {{ID: lawTrace, A: 34, B: 6}},
		"TestReversedCycle": {{ID: lawTrace, A: 34, B: 6}},
		"TestTie":           {{ID: lawTrace, A: 34, B: 6}},
	})
}

func TestFirstTrueLawRejectsIncorrectBoundaries(t *testing.T) {
	dir := fixture(t, map[string]string{
		"oak.mod": "module example.com/first-true-law\n",
		"boundary_test.oak": `package main
import("testing/laws")
never_called: (i: u32): Bool { assert(false); false }
TestOutOfRange: (): () = laws.law_first_true(u32(2), u32(0xffffffff), never_called, u32(7303))
early_true: (i: u32): Bool { assert(i <= u32(1)); i == u32(1) }
TestLateBoundary: (): () = laws.law_first_true(u32(0xffffffff), u32(0xffffffff), early_true, u32(7303))
late_false: (i: u32): Bool { assert(i <= u32(3)); i == u32(2) }
TestHole: (): () = laws.law_first_true(u32(5), u32(2), late_false, u32(7303))
TestFalseAtBoundary: (): () = laws.law_first_true(u32(1), u32(0), late_false, u32(7303))
`,
	})
	checkLawFailures(t, dir, "invariant:7303", map[string][]TraceEvent{
		"TestOutOfRange":      {{ID: lawTrace, A: 35, B: 27}},
		"TestLateBoundary":    {{ID: lawInputTrace, A: 1}, {ID: lawTrace, A: 35, B: 13}},
		"TestHole":            {{ID: lawInputTrace, A: 3}, {ID: lawTrace, A: 35, B: 14}},
		"TestFalseAtBoundary": {{ID: lawInputTrace, A: 0}, {ID: lawTrace, A: 35, B: 14}},
	})
}

func checkLawFailures(t *testing.T, dir, failure string, want map[string][]TraceEvent) {
	t.Helper()
	code, results, stderr := runCLI(t, dir)
	if code != 1 || len(results) != len(want) {
		t.Fatalf("expected %d failing law checks, got exit %d: %+v\n%s", len(want), code, results, stderr)
	}
	for _, result := range results {
		trace, ok := want[result.Name]
		if !ok || result.Failure != failure || !reflect.DeepEqual(result.Trace, trace) {
			t.Errorf("%s: got %s, trace %+v, want %s, trace %+v", result.Name, result.Failure, result.Trace, failure, trace)
		}
		delete(want, result.Name)
	}
}

// Mutation tests (docs/spec/111-test-properties.md section 10): each case
// breaks one instance or one line of a system under test in a single
// place and requires the ready-made property to reject it — with the
// stated invariant id, and with a trace event that names the law and the
// clause that broke. Where the input is a command history, the shrinker
// must reach the stated minimal history.
func TestLawsCatchMutations(t *testing.T) {
	type mutation struct {
		name     string
		file     string
		original string
		mutant   string
		run      string
		failure  string
		law      uint64
		clauses  []uint64 // acceptable clause codes (low byte of payload b)
		first    int64    // expected first case index, or -1
		second   int64    // expected second case index, or -1
		input    int64    // expected index, any, or noInput
		commands []Command
	}
	any := int64(-1)
	noInput := int64(-2) // the clause reports no element index
	const claimed = "sort.SortRange { start: 1, end: 3 }"
	cases := []mutation{
		// Algebra: one law each.
		{name: "saturating step is not idempotent", file: "algebra_test.oak",
			original: "clamp_100: (x: u64): u64 = x > u64(100) ? u64(100) | x",
			mutant:   "clamp_100: (x: u64): u64 = x >= u64(100) ? u64(100) | x + u64(1)",
			run:      "^PropertyAlgebra$", failure: "invariant:7001", law: 1, clauses: []uint64{0}, first: any, second: any, input: any},
		{name: "a midpoint from the left operand is not commutative", file: "algebra_test.oak",
			original: "midpoint: (a: u64, b: u64): u64 = (a & b) + ((a ^ b) >> u64(1))",
			mutant:   "midpoint: (a: u64, b: u64): u64 = a + ((b - a) >> u64(1))",
			run:      "^PropertyAlgebra$", failure: "invariant:7004", law: 4, clauses: []uint64{0}, first: any, second: any, input: any},
		{name: "shift without the sign fold does not round trip", file: "algebra_test.oak",
			original: "unzigzag: (x: u64): u64 = (x >> u64(1)) ^ (u64(0) - (x & u64(1)))",
			mutant:   "unzigzag: (x: u64): u64 = (x >> u64(1))",
			run:      "^PropertyAlgebra$", failure: "invariant:7003", law: 3, clauses: []uint64{0}, first: any, second: any, input: any},
		{name: "strict order is not reflexive", file: "algebra_test.oak",
			original: "le_u64: (a: u64, b: u64): Bool = a <= b",
			mutant:   "le_u64: (a: u64, b: u64): Bool = a < b",
			run:      "^PropertyAlgebra$", failure: "invariant:7013", law: 12, clauses: []uint64{7}, first: any, second: any, input: any},
		{name: "view order omits a pair", file: "algebra_test.oak",
			original: "slices.order(a, b) != Ordering.Greater", mutant: "false",
			run: "^TestViewOrder$", failure: "invariant:7015", law: 12, clauses: []uint64{7}, first: any, second: any, input: any},
		{name: "view order equates distinct prefixes", file: "algebra_test.oak",
			original: "slices.order(a, b) != Ordering.Greater", mutant: "true",
			run: "^TestViewOrder$", failure: "invariant:7015", law: 12, clauses: []uint64{5}, first: any, second: any, input: any},
		{name: "view order cycles on three lengths", file: "algebra_test.oak",
			original: "slices.order(a, b) != Ordering.Greater", mutant: "len(a) == len(b) || (len(a) + u32(1)) % u32(3) == len(b)",
			run: "^TestViewOrder$", failure: "invariant:7015", law: 12, clauses: []uint64{6}, first: any, second: any, input: any},
		{name: "length comparator ties one view with every other", file: "algebra_test.oak",
			original: "cmp.compare(len(a), len(b))", mutant: "(len(a) == u32(1) || len(b) == u32(1)) ? .Equal | cmp.compare(len(a), len(b))",
			run: "^TestViewOrder$", failure: "invariant:7017", law: 34, clauses: []uint64{6}, first: any, second: any, input: noInput},
		{name: "deadline schedule ends out of order", file: "algebra_test.oak",
			original: "times[7] = deadline+u32(1)", mutant: "times[7] = deadline-u32(1)",
			run: "^PropertyFirstTrueLaw$", failure: "invariant:7019", law: 35, clauses: []uint64{14}, first: any, second: any, input: 6},
		{name: "equal range reversed", file: "algebra_test.oak", original: claimed, mutant: "sort.SortRange { start: 3, end: 1 }",
			run: "^PropertyEqualRangeLaw$", failure: "invariant:7016", law: 28, clauses: []uint64{27}, first: any, second: any, input: noInput},
		{name: "equal range past view", file: "algebra_test.oak", original: claimed, mutant: "sort.SortRange { start: 1, end: 4294967295 }",
			run: "^PropertyEqualRangeLaw$", failure: "invariant:7016", law: 28, clauses: []uint64{27}, first: any, second: any, input: noInput},
		{name: "equal range excludes first match", file: "algebra_test.oak", original: claimed, mutant: "sort.SortRange { start: 2, end: 3 }",
			run: "^PropertyEqualRangeLaw$", failure: "invariant:7016", law: 28, clauses: []uint64{13}, first: any, second: any, input: 1},
		{name: "equal range includes smaller key", file: "algebra_test.oak", original: claimed, mutant: "sort.SortRange { start: 0, end: 3 }",
			run: "^PropertyEqualRangeLaw$", failure: "invariant:7016", law: 28, clauses: []uint64{29}, first: any, second: any, input: 0},
		{name: "equal range excludes last match", file: "algebra_test.oak", original: claimed, mutant: "sort.SortRange { start: 1, end: 2 }",
			run: "^PropertyEqualRangeLaw$", failure: "invariant:7016", law: 28, clauses: []uint64{14}, first: any, second: any, input: 2},
		{name: "equal range has a disjoint match", file: "algebra_test.oak", original: "k+u32(1), k+u32(2)]", mutant: "k+u32(1), k]",
			run: "^PropertyEqualRangeLaw$", failure: "invariant:7016", law: 28, clauses: []uint64{14}, first: any, second: any, input: 4},
		// Lattices: xor is associative and commutative but not idempotent;
		// a stamp merge without a total tiebreak is associative and
		// idempotent but not commutative.
		{name: "xor is not an idempotent join", file: "algebra_test.oak",
			original: "union: (a: u64, b: u64): u64 = (a | b)",
			mutant:   "union: (a: u64, b: u64): u64 = (a ^ b)",
			run:      "^PropertyLattices$", failure: "invariant:7110", law: 16, clauses: []uint64{10}, first: any, second: any, input: any},
		{name: "last writer wins without a total tiebreak is not commutative", file: "algebra_test.oak",
			original: "a.time < b.time || (a.time == b.time && a.value < b.value) ? b | a",
			mutant:   "a.time < b.time ? b | a",
			run:      "^PropertyLattices$", failure: "invariant:7116", law: 16, clauses: []uint64{9}, first: any, second: any, input: any},
		{name: "subtraction is not associative", file: "algebra_test.oak",
			original: "add_wrapping: (a: u64, b: u64): u64 = a + b",
			mutant:   "add_wrapping: (a: u64, b: u64): u64 = a - b",
			run:      "^PropertyAlgebra$", failure: "invariant:7005", law: 5, clauses: []uint64{0}, first: any, second: any, input: any},
		{name: "max in place of min: top is not the identity of meet", file: "algebra_test.oak",
			original: "min_u64: (a: u64, b: u64): u64 = b < a ? b | a",
			mutant:   "min_u64: (a: u64, b: u64): u64 = b < a ? a | b",
			run:      "^PropertyLattices$", failure: "invariant:7106", law: 30, clauses: []uint64{21}, first: any, second: any, input: any},
		// Case analysis: a gap at a boundary, an overlap at a boundary, a
		// class that can never fire, overlapping and missing transitions.
		{name: "gap at the boundary, sampled", file: "algebra_test.oak",
			original: "k == u32(1) ? { x >= u8(10) && x < u8(100) } |",
			mutant:   "k == u32(1) ? { x > u8(10) && x < u8(100) } |",
			run:      "^PropertyBandsPartition$", failure: "invariant:7201", law: 40, clauses: []uint64{25}, first: any, second: any, input: any},
		{name: "gap at the boundary, enumerated", file: "algebra_test.oak",
			original: "k == u32(1) ? { x >= u8(10) && x < u8(100) } |",
			mutant:   "k == u32(1) ? { x > u8(10) && x < u8(100) } |",
			run:      "^TestBandsPartitionEveryByte$", failure: "invariant:7211", law: 40, clauses: []uint64{25}, first: any, second: any, input: 10},
		{name: "overlap at the boundary, sampled", file: "algebra_test.oak",
			original: "k == u32(0) ? { x < u8(10) } |",
			mutant:   "k == u32(0) ? { x <= u8(10) } |",
			run:      "^PropertyBandsPartition$", failure: "invariant:7202", law: 41, clauses: []uint64{26}, first: 0, second: 1, input: any},
		{name: "overlap at the boundary, enumerated", file: "algebra_test.oak",
			original: "k == u32(0) ? { x < u8(10) } |",
			mutant:   "k == u32(0) ? { x <= u8(10) } |",
			run:      "^TestBandsPartitionEveryByte$", failure: "invariant:7212", law: 41, clauses: []uint64{26}, first: 0, second: 1, input: 10},
		{name: "a class that never fires", file: "algebra_test.oak",
			original: "(x < u8(100) ? u32(1) | u32(2))",
			mutant:   "(x < u8(100) ? u32(1) | u32(1))",
			run:      "^TestBandsPartitionEveryByte$", failure: "invariant:7216", law: 42, clauses: []uint64{28}, first: 2, second: any, input: any},
		{name: "a classifier result out of range", file: "algebra_test.oak",
			original: "(x < u8(100) ? u32(1) | u32(2))",
			mutant:   "(x < u8(100) ? u32(1) | u32(3))",
			run:      "^TestBandsPartitionEveryByte$", failure: "invariant:7215", law: 42, clauses: []uint64{27}, first: 3, second: any, input: 100},
		{name: "overlapping guards make the machine nondeterministic", file: "algebra_test.oak",
			original: "transition == u32(2) ? { state == u32(0) && event == u32(2) } |",
			mutant:   "transition == u32(2) ? { state == u32(0) } |",
			run:      "^TestDoorIsTotalAndDeterministic$", failure: "invariant:7222", law: 44, clauses: []uint64{26}, first: 0, second: 2, input: any},
		{name: "a legal event without a handler", file: "algebra_test.oak",
			original: "{ state == u32(2) && event == u32(3) }\n}",
			mutant:   "{ state == u32(2) && event == u32(0) }\n}",
			run:      "^TestDoorIsTotalAndDeterministic$", failure: "invariant:7221", law: 43, clauses: []uint64{25}, first: any, second: any, input: any},
		// Recognizers: unsound at zero, incomplete at one.
		{name: "bit trick without the zero test is unsound", file: "algebra_test.oak",
			original: "power_of_two_fast: (x: u64): Bool = x != u64(0) && (x & (x - u64(1))) == u64(0)",
			mutant:   "power_of_two_fast: (x: u64): Bool = (x & (x - u64(1))) == u64(0)",
			run:      "^PropertyRecognizerDecides$", failure: "invariant:7301", law: 45, clauses: []uint64{0}, first: any, second: any, input: any},
		{name: "bit trick that refuses one is incomplete", file: "algebra_test.oak",
			original: "power_of_two_fast: (x: u64): Bool = x != u64(0) && (x & (x - u64(1))) == u64(0)",
			mutant:   "power_of_two_fast: (x: u64): Bool = x > u64(1) && (x & (x - u64(1))) == u64(0)",
			run:      "^PropertyRecognizerDecides$", failure: "invariant:7302", law: 46, clauses: []uint64{0}, first: any, second: any, input: any},
		// Operations. Without deduplication a retried credit is applied
		// twice: one credit of 1 is the minimal history. Without the
		// funds check a transfer breaks the invariant: one transfer of 1.
		{name: "no deduplication: a retry is applied twice", file: "ledger.oak",
			original: "(s[0].seen & bit) != u64(0) ? { u64(1) } | {",
			mutant:   "false ? { u64(1) } | {",
			run:      "^PropertyLedgerCommands$", failure: "invariant:7601", law: 20, clauses: []uint64{11}, first: any, second: any, input: any,
			commands: []Command{{Kind: 0, Target: 0, Value: 1}}},
		{name: "no deduplication: replicas diverge under redelivery", file: "ledger.oak",
			original: "(s[0].seen & bit) != u64(0) ? { u64(1) } | {",
			mutant:   "false ? { u64(1) } | {",
			run:      "^PropertyCreditsConverge$", failure: "invariant:7603", law: 25, clauses: []uint64{14}, first: any, second: any, input: any},
		{name: "no funds check: the invariant is not preserved", file: "ledger.oak",
			original: "s[0].a >= c.value ? {",
			mutant:   "true ? {",
			run:      "^PropertyLedgerCommands$", failure: "invariant:7600", law: 24, clauses: []uint64{14}, first: any, second: any, input: any,
			commands: []Command{{Kind: 1, Target: 0, Value: 1}}},
		{name: "a result that depends on order does not commute", file: "ledger.oak",
			original: "      s[0].total = s[0].total + c.value\n      s[0].seen = s[0].seen | bit\n      u64(1)",
			mutant:   "      s[0].total = s[0].total + c.value\n      s[0].seen = s[0].seen | bit\n      u64(s[0].a) + u64(2)",
			run:      "^PropertyCreditsCommute$", failure: "invariant:7602", law: 21, clauses: []uint64{12}, first: any, second: any, input: any},
		// Storage. Updating the current slot in place leaves half of each
		// pair after a crash between its two syncs; acknowledging before
		// the last sync loses the commit.
		{name: "update in place is not atomic", file: "store.oak",
			original: "target: u32 = u32(1) - current",
			mutant:   "target: u32 = current",
			run:      "^SimStoreCommitIsAtomicAndDurable$", failure: "invariant:7500", law: 22, clauses: []uint64{0}, first: any, second: any, input: any},
		{name: "acknowledging before the last sync is not durable", file: "store.oak",
			original: "              sim_disk_fsync(disk, durable, volatile, flags, choices, data, u32(0))\n              done = true",
			mutant:   "              done = true",
			run:      "^SimStoreCommitIsAtomicAndDurable$", failure: "invariant:7501", law: 23, clauses: []uint64{0}, first: any, second: any, input: any},
	}
	base := lawsExample(t)
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			// Each case mutates its own fixture and runs its own test binary,
			// so the cases are independent; run them concurrently instead of
			// serially exceeding the default 10-minute test timeout under -race.
			t.Parallel()
			files := map[string]string{}
			for name, text := range base {
				files[name] = text
			}
			if strings.Count(files[c.file], c.original) != 1 {
				t.Fatalf("mutation site changed: %q occurs %d times in %s", c.original, strings.Count(files[c.file], c.original), c.file)
			}
			files[c.file] = strings.Replace(files[c.file], c.original, c.mutant, 1)
			dir := fixture(t, files)
			code, results, stderr := runCLI(t, "--run", c.run, "--runs", "400", dir)
			if code != 1 || len(results) != 1 || results[0].Failure != c.failure {
				t.Fatalf("mutation escaped or was misreported: exit %d %+v\n%s", code, results, stderr)
			}
			var law *TraceEvent
			var input *TraceEvent
			for i := range results[0].Trace {
				switch results[0].Trace[i].ID {
				case lawTrace:
					law = &results[0].Trace[i]
				case lawInputTrace:
					input = &results[0].Trace[i]
				}
			}
			if law == nil || law.A != c.law {
				t.Fatalf("trace does not name law %d: %+v", c.law, results[0].Trace)
			}
			clause := law.B & 0xff
			known := false
			for _, want := range c.clauses {
				known = known || clause == want
			}
			if !known {
				t.Fatalf("clause %d is not one of %v: %+v", clause, c.clauses, results[0].Trace)
			}
			if c.first >= 0 && int64((law.B>>8)&0xffffff) != c.first {
				t.Fatalf("first case index %d, want %d", (law.B>>8)&0xffffff, c.first)
			}
			if c.second >= 0 && int64((law.B>>32)&0xffffff) != c.second {
				t.Fatalf("second case index %d, want %d", (law.B>>32)&0xffffff, c.second)
			}
			if c.input >= 0 && (input == nil || int64(input.A) != c.input) {
				t.Fatalf("enumerated input index: %+v, want %d", input, c.input)
			}
			if c.input == noInput && input != nil {
				t.Fatalf("unexpected element witness: %+v", input)
			}
			if c.commands != nil && !reflect.DeepEqual(results[0].Commands, c.commands) {
				t.Fatalf("minimized history %+v, want %+v", results[0].Commands, c.commands)
			}
			// The decoded trace names the law for a reader.
			if text := strings.Join(results[0].TraceText, "\n"); !strings.Contains(text, "law") {
				t.Fatalf("trace text does not decode the law event: %q", text)
			}
			if results[0].Artifact != "" {
				code, replay, _ := runCLI(t, "--replay", results[0].Artifact, dir)
				if code != 1 || len(replay) != 1 || replay[0].Failure != "reproduced "+c.failure {
					t.Fatalf("replay: %d %+v", code, replay)
				}
			}
		})
	}
}

// A comparator can have a precondition. It must never see a row past the
// first mismatch, or any row when the proposed endpoints are invalid.
func TestEqualRangeLawStopsBeforeUnneededComparison(t *testing.T) {
	dir := fixture(t, map[string]string{
		"oak.mod": "module example.com/rangechecks\noak 0.1.0\n",
		"range_test.oak": `package main
import(std)
import(testing)
import("sort")
import("testing/laws")

compare: (row: u32, key: u32): Ordering {
  assert(row == key)
  .Equal
}

TestBounds: (): () {
  rows: [1]u32 = [9]
  laws.law_equal_range_by(view(&rows), u32(0), sort.SortRange { start: 0, end: 2 }, compare, u32(41))
}

TestFirstMismatch: (): () {
  rows: [2]u32 = [0, 9]
  laws.law_equal_range_by(view(&rows), u32(0), sort.SortRange { start: 1, end: 2 }, compare, u32(42))
}
`,
	})
	code, results, stderr := runCLI(t, dir)
	if code != 1 || len(results) != 2 {
		t.Fatalf("expected two law failures, got %d %+v\n%s", code, results, stderr)
	}
	want := map[string]string{"TestBounds": "invariant:41", "TestFirstMismatch": "invariant:42"}
	for _, result := range results {
		if result.Failure != want[result.Name] {
			t.Fatalf("%s: got %q, want %q", result.Name, result.Failure, want[result.Name])
		}
	}
}

// law_eventually_agree is a liveness failure, not a correctness one:
// nothing false was observed, the replicas had not yet agreed.
func TestLawsEventualAgreementIsLiveness(t *testing.T) {
	dir := fixture(t, map[string]string{
		"oak.mod": "module example.com/agree\noak 0.1.0\n",
		"agree_test.oak": `package main

import(std)
import(testing)
import("testing/laws")

same: (a: u32, b: u32): Bool = a == b

TestReplicasDisagree: (): () {
  replicas: [3]u32 = [u32(4), u32(4), u32(5)]
  laws.law_eventually_agree(view(&replicas), same, u32(9))
}

TestReplicasAgree: (): () {
  replicas: [3]u32 = [u32(4), u32(4), u32(4)]
  laws.law_eventually_agree(view(&replicas), same, u32(8))
}
`,
	})
	code, results, stderr := runCLI(t, dir)
	if code != 1 || len(results) != 2 {
		t.Fatalf("exit %d %+v\n%s", code, results, stderr)
	}
	for _, result := range results {
		switch result.Name {
		case "TestReplicasAgree":
			if result.Status != "pass" {
				t.Fatalf("agreeing replicas failed: %+v", result)
			}
		case "TestReplicasDisagree":
			if result.Failure != "liveness:9" || result.Class != "liveness" {
				t.Fatalf("disagreeing replicas: %+v", result)
			}
		}
	}
}

// The replicated-type properties bite (docs/spec/111-test-properties.md
// section 10). The package under test is the standard library's and cannot
// be mutated from a fixture, so each case breaks the adapter between the
// type and the laws in one place — a delta delivered without its removed
// entries, a join that keeps one side, an order read backward, a delivery
// that does not retry — and requires one of the stated invariants to fail.
func TestLawsCatchReplicatedTypeMutations(t *testing.T) {
	cases := []struct {
		name     string
		file     string
		original string
		mutant   string
		run      string
		failures []string
	}{
		{name: "a delta delivered without its removed entries", file: "crdt_dots_test.oak",
			original: "message.has_live, message.live, view(&message.dead)[u32(0):message.dead_count])",
			mutant:   "message.has_live, message.live, view(&message.dead)[u32(0):u32(0)])",
			run:      "^PropertyAddWinsSetLaws$", failures: []string{"invariant:7807", "invariant:7808"}},
		{name: "a dot store order that ignores removals", file: "crdt_dots_test.oak",
			original: "dots_seen(a, b.entries[i].dot) && !dots_holds(a, b.entries[i].key, b.entries[i].dot) ? { below = false }",
			mutant:   "false ? { below = false }",
			run:      "^PropertyAddWinsSetLaws$", failures: []string{"invariant:7804", "invariant:7805"}},
		{name: "a map key removal delivered without its removed entries", file: "crdt_ormap_test.oak",
			original: "msg: Msg { has_live: delta.has_live, live: delta.live, dead_count: delta.dead, dead: dead } }",
			mutant:   "msg: Msg { has_live: delta.has_live, live: delta.live, dead_count: operation == u32(1) ? u32(0) | delta.dead, dead: dead } }",
			run:      "^PropertyOrMapRegisterLaws$", failures: []string{"invariant:8007", "invariant:8008"}},
		{name: "a counter-valued map read from one entry", file: "crdt_ormap_test.oak",
			original: "(state.entries[i].key >> u64(32)) == u64(k) ? { sum = sum + (state.entries[i].key & u64(4294967295)) }",
			mutant:   "(state.entries[i].key >> u64(32)) == u64(k) ? { sum = (state.entries[i].key & u64(4294967295)) }",
			run:      "^PropertyOrMapCounterLaws$", failures: []string{"invariant:8052"}},
		{name: "a set order read backward", file: "crdt_sets_test.oak",
			original: "a.items[i].add <= b.items[j].add && a.items[i].rm <= b.items[j].rm ? { covered = true }",
			mutant:   "a.items[i].add >= b.items[j].add && a.items[i].rm >= b.items[j].rm ? { covered = true }",
			run:      "^PropertyLwwSetLaws$", failures: []string{"invariant:7923", "invariant:7924"}},
		{name: "a counter join that keeps one side", file: "crdt_sets_test.oak",
			original: "  merged: Bool = crdt.bcounter_merge(span(&out.w), view(&source.w)) ? | .Ok(n) => true | .Err(e) => false\n  assert(merged)\n  out",
			mutant:   "  out",
			run:      "^PropertyBoundedCounterLaws$", failures: []string{"invariant:7934", "invariant:7936", "invariant:7938", "invariant:7939", "invariant:7941"}},
		{name: "sequence deltas delivered once, without retry", file: "crdt_seq_test.oak",
			original: "  while sweep < logged {",
			mutant:   "  while sweep < u32(1) && sweep < logged {",
			run:      "^PropertySequenceLaws$", failures: []string{"invariant:7967"}},
	}
	base := lawsExample(t)
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			// As in TestLawsCatchMutations, each case has its own fixture and
			// compiled test binary, so the seven cases can run concurrently.
			t.Parallel()
			files := map[string]string{}
			for name, text := range base {
				files[name] = text
			}
			if strings.Count(files[c.file], c.original) != 1 {
				t.Fatalf("mutation site changed: %q occurs %d times in %s", c.original, strings.Count(files[c.file], c.original), c.file)
			}
			files[c.file] = strings.Replace(files[c.file], c.original, c.mutant, 1)
			dir := fixture(t, files)
			code, results, stderr := runCLI(t, "--run", c.run, "--runs", "2000", dir)
			if code != 1 || len(results) != 1 {
				t.Fatalf("mutation escaped: exit %d %+v\n%s", code, results, stderr)
			}
			for _, want := range c.failures {
				if results[0].Failure == want {
					return
				}
			}
			t.Fatalf("failure %q is not one of %v", results[0].Failure, c.failures)
		})
	}
}
