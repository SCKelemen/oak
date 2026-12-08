package prove

import (
	"math"
	"runtime"
	"strings"
	"sync"
	"testing"

	"github.com/SCKelemen/oak/object"
)

// The protocol explorer rests its verdicts on the interpreter: the states
// a projection reaches, and the value of an invariant or a liveness
// predicate on each. The interpreter's NaN for an operation is one choice
// of the many the language allows (docs/spec/20-types.md section 11.3.3),
// so every call the explorer makes runs with those NaNs tracked
// (prove/liveness.go), and an exploration in which one call reads which
// NaN it is gives no verdict.

const nanProtocols = `
// An effect takes the bits of 0/0: the data holds the interpreter's NaN.
Sign: protocol = {
  data { bits: u64, z: f64 }
  init { bits: u64(0), z: 0.0 }
  initial Idle
  compute: Idle -> Done then { data.bits = u64_bits_f64(data.z / data.z) }
  rest: Done -> Done
  fair compute
  eventually Done
}
sign_clear: invariant (s: SignState, d: SignData) { (d.bits >> u64(63)) == u64(0) }
sign_set: invariant (s: SignState, d: SignData) { s == SignState.Idle || (d.bits >> u64(63)) == u64(1) }

// A guard branches on the sign of a NaN the data holds: the reachable
// states themselves depend on the NaN, and so does liveness.
Branch: protocol = {
  data { x: f64, z: f64 }
  init { x: 1.0, z: 0.0 }
  initial Start
  make: Start -> Made then { data.x = data.z / data.z }
  up: Made -> Positive when (u64_bits_f64(data.x) >> u64(63)) == u64(0)
  down: Made -> Negative when (u64_bits_f64(data.x) >> u64(63)) == u64(1)
  fair make
  fair up
  fair down
  eventually Positive
  eventually Negative
}
never_negative: invariant (s: BranchState, d: BranchData) { s != BranchState.Negative }

// The exploration itself reads nothing of the NaN an effect stores; the
// predicates on its states do, or do not.
Hold: protocol = {
  data { x: f64, z: f64 }
  init { x: 1.0, z: 0.0 }
  initial Start
  make: Start -> Made then { data.x = data.z / data.z }
  fair make
  eventually Made
  eventually Made -> (u64_bits_f64(data.x) >> u64(63)) == u64(1)
}
held_sign: invariant (s: HoldState, d: HoldData) { (u64_bits_f64(d.x) >> u64(63)) == u64(0) }
held_is_nan: invariant (s: HoldState, d: HoldData) { s == HoldState.Start || is_nan(d.x) }

// A guard reads a package global computed at load from which NaN 0/0 is.
GI: u64 = u64_bits_f64(f64(0.0) / f64(0.0))
Gate: protocol = {
  initial Shut
  open: Shut -> Opened when (GI >> u64(63)) == u64(0)
  fair open
  eventually Opened
}

// Controls. Floats with allowlisted uses only: arithmetic, an IEEE
// comparison, is_nan.
Quiet: protocol = {
  data { x: f64, z: f64 }
  init { x: 1.0, z: 0.0 }
  initial Start
  make: Start -> Made then { data.x = data.z / data.z + 1.0 }
  up: Made -> Flagged when is_nan(data.x)
  down: Made -> Missed when data.x == data.x
  fair make
  fair up
  fair down
  eventually Flagged
  eventually Missed
}
never_missed: invariant (s: QuietState, d: QuietData) { s != QuietState.Missed }

// No floats at all.
Quantum: protocol = {
  data { budget: u32 }
  init { budget: u32(2) }
  initial Running
  tick: Running -> Running when data.budget > u32(1) then { data.budget = data.budget - u32(1) }
  tick: Running -> Yielded when data.budget <= u32(1) then { data.budget = u32(2) }
  resume: Yielded -> Running
  fair tick
  fair resume
  eventually Yielded
}
main: (): i32 = 0
`

type explorerRow struct {
	status Status
	detail string // a substring of the row's detail
}

// explorerRows are the verdicts the explorer may give over nanProtocols.
// Before the explorer tracked NaNs: sign_clear, never_negative and
// branch_live1 were decided, sign_set and branch_live2 refuted, held_sign
// decided and hold_live2 refuted, and gate_live1 decided — each on the
// positive quiet NaN this interpreter computes for 0/0.
var explorerRows = map[string]explorerRow{
	"sign_clear":     {Open, "the effect of step Compute reads which NaN an operation yields"},
	"sign_set":       {Open, "the effect of step Compute reads which NaN an operation yields"},
	"sign_live1":     {Open, "the effect of step Compute reads which NaN an operation yields"},
	"never_negative": {Open, "the guard of step Up reads which NaN an operation yields"},
	"branch_live1":   {Open, "the guard of step Up reads which NaN an operation yields"},
	"branch_live2":   {Open, "the guard of step Up reads which NaN an operation yields"},
	"held_sign":      {Open, "the predicate held_sign reads which NaN an operation yields"},
	"hold_live2":     {Open, "reads which NaN an operation yields"},
	"gate_live1":     {Open, "the guard of step Open reads GI, computed at load from which NaN an operation yielded"},

	"hold_live1":    {Decided, "holds on all 2 reachable states"},
	"held_is_nan":   {Decided, "holds on all 2 reachable states"},
	"never_missed":  {Decided, "holds on all 3 reachable states"},
	"quiet_live1":   {Decided, "holds on all 3 reachable states"},
	"quiet_live2":   {Refuted, "staying within {Flagged with {x: NaN, z: 0}}"},
	"quantum_live1": {Decided, "holds on all 3 reachable states"},
}

func checkExplorerRows(t *testing.T, results []Result) {
	t.Helper()
	seen := map[string]bool{}
	for _, r := range results {
		want, listed := explorerRows[r.Name]
		if !listed {
			continue
		}
		seen[r.Name] = true
		if r.Status != want.status || !strings.Contains(r.Detail, want.detail) {
			t.Errorf("%s is %s (%s), want %s with %q", r.Name, r.Status, r.Detail, want.status, want.detail)
		}
	}
	for name := range explorerRows {
		if !seen[name] {
			t.Errorf("no row for %s", name)
		}
	}
}

// TestExplorerTracksNaNs: an exploration in which an effect, a guard, an
// invariant, or a liveness predicate reads which NaN an operation yielded
// — or a global derived from one — is open, and names the element that
// read it. A NaN an effect stores stays some NaN in the explored state:
// a later predicate that reads its bits is open (held_sign), one that asks
// is_nan is decided (held_is_nan), and a counterexample trace prints it
// as NaN and nothing more (quiet_live2). Protocols whose floats meet only
// allowlisted uses, and protocols without floats, are decided as ever.
func TestExplorerTracksNaNs(t *testing.T) {
	results, err := Theorems(check(t, nanProtocols), 0)
	if err != nil {
		t.Fatal(err)
	}
	checkExplorerRows(t, results)
	for _, r := range results {
		if strings.Contains(r.Detail, "0x7ff") || strings.Contains(r.Detail, "9221120237041090560") {
			t.Errorf("%s prints the pattern of an operation's NaN: %s", r.Name, r.Detail)
		}
	}
}

// TestExplorationsRunTogether: one record per exploration, so whole runs
// at once give the verdicts of a run on one worker. Run it with -race.
func TestExplorationsRunTogether(t *testing.T) {
	model := check(t, nanProtocols)
	previous := runtime.GOMAXPROCS(1)
	serial, err := Theorems(model, 0)
	runtime.GOMAXPROCS(previous)
	if err != nil {
		t.Fatal(err)
	}
	checkExplorerRows(t, serial)
	if runtime.GOMAXPROCS(0) < 4 {
		defer runtime.GOMAXPROCS(runtime.GOMAXPROCS(4))
	}
	const runs = 8
	results := make([][]Result, runs)
	errs := make([]error, runs)
	var wg sync.WaitGroup
	for run := 0; run < runs; run++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			results[run], errs[run] = Theorems(model, 0)
		}()
	}
	wg.Wait()
	for run := 0; run < runs; run++ {
		if errs[run] != nil {
			t.Fatal(errs[run])
		}
		if len(results[run]) != len(serial) {
			t.Fatalf("run %d: %d results, the one-worker run has %d", run, len(results[run]), len(serial))
		}
		for i, r := range results[run] {
			if r.Name != serial[i].Name || r.Status != serial[i].Status || r.Detail != serial[i].Detail {
				t.Errorf("run %d: %s is %s (%s), and %s (%s) on one worker", run, r.Name, r.Status, r.Detail, serial[i].Status, serial[i].Detail)
			}
		}
	}
}

// TestStateIdentityOfSomeNaN: an explored state that holds an operation's
// NaN is one state whichever pattern the interpreter chose; it is not the
// state that holds a NaN pattern the program wrote, and two written
// patterns stay two states. The state keeps the value itself — no state is
// rebuilt from its key — so the NaN is still some NaN when a later step
// reads the data, through the copies the explorer makes too. Nothing here
// compares two values by identity.
func TestStateIdentityOfSomeNaN(t *testing.T) {
	nans := &object.NaNs{}
	pattern := func(bits uint64) *object.Float {
		return &object.Float{Value: math.Float64frombits(bits), Bits: 64}
	}
	data := func(x object.Object) object.Object {
		return &object.Record{Fields: map[string]object.Object{"x": x, "n": &object.Integer{Value: 1}}, Order: []string{"x", "n"}}
	}
	state := &object.ADTValue{TypeName: "S", Variant: ".Made"}
	someA := nans.Some(pattern(0x7FF8000000000000))
	someB := nans.Some(pattern(0xFFF0000000000001))
	some32 := nans.Some(&object.Float{Value: object.Float32FromBits(0x7FC00000), Bits: 32})
	writtenA := pattern(0x7FF8000000000000)
	writtenB := pattern(0xFFF0000000000001)

	graph := &liveGraph{index: map[string]int{}}
	first := graph.add(state, data(someA))
	if again := graph.add(state, data(someB)); again != first {
		t.Errorf("two states that differ only in which NaN an operation yielded are states %d and %d, want one", first, again)
	}
	written := graph.add(state, data(writtenA))
	if written == first {
		t.Errorf("a state holding an operation's NaN is the state holding the written pattern 0x7FF8000000000000")
	}
	if other := graph.add(state, data(writtenB)); other == written || other == first {
		t.Errorf("two written NaN patterns are one state, or the state of an operation's NaN")
	}
	if narrow := graph.add(state, data(some32)); narrow == first {
		t.Errorf("an f32 and an f64 operation's NaN are one state")
	}
	if len(graph.states) != 4 {
		t.Errorf("%d states, want 4", len(graph.states))
	}

	// The stored state, and a deep copy of it, still hold some NaN.
	for name, held := range map[string]object.Object{"the explored state": graph.states[first].data, "its deep copy": deepCopy(graph.states[first].data)} {
		if _, some := held.(*object.Record).Fields["x"].(object.SomeNaN); !some {
			t.Errorf("%s holds %T, not the operation's NaN it was given", name, held.(*object.Record).Fields["x"])
		}
	}
	// The trace printer says NaN, for an operation's NaN and no more.
	if text := graph.describe(first); text != ".Made with {n: 1, x: NaN}" {
		t.Errorf("the state prints as %q", text)
	}
	if nans.Observed() != 0 {
		t.Errorf("keying, copying and printing states counted %d observations", nans.Observed())
	}
}
