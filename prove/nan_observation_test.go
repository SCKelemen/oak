package prove

import (
	"fmt"
	"runtime"
	"strings"
	"sync"
	"testing"

	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/object"
)

// The exhaustive rung evaluates a body the lowering does not take with the
// NaNs of its operations tracked (enumerateCases, docs/spec/
// 125-verification.md section 3). The record of an evaluation is carried
// by its scopes, never by the process, so enumerations that run together
// do not see each other's NaNs.

// trackedFamily is a package of theorems that all take the tracked path (a
// u128 comparison keeps them out of both lowerings): some hold for every
// NaN, some read which NaN an operation yielded, some fail for every NaN.
func trackedFamily(copies int) (src string, want map[string]Status) {
	var b strings.Builder
	b.WriteString(`
R: type = struct { x: f64, n: u8 }
mk: (x: f64): R {
  r: R
  r.x = x
  r.n = u8(1)
  r
}
keep: (): Bool = u128(1) == u128(1)
ratio: (k: u8, d: u8): f64 = f64_round_u8(k) / f64_round_u8(d)
`)
	want = map[string]Status{}
	templates := []struct {
		name   string
		body   string
		status Status
	}{
		// 0/0 at k = 0: a NaN whose identity nothing reads.
		{"unequal", "!(mk(ratio(k, k)) == mk(ratio(k, k))) || k != u8(0)", Decided},
		{"is_nan", "keep() && (is_nan(ratio(k, k)) == (k == u8(0)))", Decided},
		{"carried", "keep() && (is_nan(sqrt(abs(-ratio(k, k) + 1.0))) == (k == u8(0)))", Decided},
		// The sign, the payload, the quiet bit: the implementation's.
		{"sign", "keep() && (u64_bits_f64(ratio(k, k)) >> u64(63)) == u64(0)", Open},
		{"sign_through_record", "keep() && (u64_bits_f64(mk(ratio(k, k)).x) >> u64(63)) == u64(0)", Open},
		{"number_wins", "keep() && min_num(ratio(k, k), f64(1.0)) == f64(1.0)", Open},
		// False for every NaN, and at numbers.
		{"equal", "keep() && ratio(k, k) == ratio(k, k)", Refuted},
		{"never_nan", "keep() && !is_nan(ratio(k, k))", Refuted},
	}
	for copy := 0; copy < copies; copy++ {
		for _, tmpl := range templates {
			name := fmt.Sprintf("%s_%d", tmpl.name, copy)
			fmt.Fprintf(&b, "%s: theorem (k: u8) { %s }\n", name, tmpl.body)
			want[name] = tmpl.status
		}
	}
	b.WriteString("main: (): i32 = 0\n")
	return b.String(), want
}

// TestTrackedEnumerationsRunTogether decides the family on one worker,
// then on every CPU with several whole runs at once: every verdict is the
// one-worker verdict, and the expected one. Run it with -race.
func TestTrackedEnumerationsRunTogether(t *testing.T) {
	src, want := trackedFamily(6)
	model := check(t, src)

	previous := runtime.GOMAXPROCS(1)
	serial, err := Theorems(model, 0)
	runtime.GOMAXPROCS(previous)
	if err != nil {
		t.Fatal(err)
	}
	if len(serial) != len(want) {
		t.Fatalf("%d results for %d theorems", len(serial), len(want))
	}
	for _, r := range serial {
		if r.Status != want[r.Name] {
			t.Errorf("%s is %s on one worker, want %s: %s", r.Name, r.Status, want[r.Name], r.Detail)
		}
		// The family exists to run on the tracked interpreter: every
		// theorem that calls keep() must be one no lowering takes. (The
		// record comparison of unequal_N is the lowerings' since they
		// took aggregate equality.)
		if !strings.HasPrefix(r.Name, "unequal_") && r.Exhaustive != ExhaustiveTracked {
			t.Errorf("the family left the tracked path: %s rests on %q, want %q (is keep() still something neither lowering takes?)", r.Name, r.Exhaustive, ExhaustiveTracked)
		}
		// And a verdict only that path gives: min_num beside a NaN made
		// from numbers is the number on the lowered claim, which knows
		// the NaN is quiet; the tracked interpreter leaves it open.
		if strings.HasPrefix(r.Name, "number_wins_") && r.Status != Open {
			t.Errorf("the family left the tracked path: %s is %s, which only the lowered claim decides", r.Name, r.Status)
		}
	}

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

// TestTrackedEnumerationRecoversUnclassifiedUse is the default for code
// nobody classified: a use of an operation's NaN that the representation
// stops — an identity comparison, an unchecked assertion to a Float — is
// an observation and a failed evaluation, never an answer; and a panic
// that is not about an operation's NaN is not swallowed.
func TestTrackedEnumerationRecoversUnclassifiedUse(t *testing.T) {
	nan := func(nans *object.NaNs) object.Object {
		zero := &object.Float{Value: 0, Bits: 64}
		return nans.Some(&object.Float{Value: zero.Value / zero.Value, Bits: 64})
	}
	unclassified := map[string]func(args ...object.Object) object.Object{
		"identity": func(args ...object.Object) object.Object {
			return evaluator.Bool(args[0] == args[1])
		},
		"assertion": func(args ...object.Object) object.Object {
			return evaluator.Bool(args[0].(*object.Float).Value == args[1].(*object.Float).Value)
		},
		"hash": func(args ...object.Object) object.Object {
			return evaluator.Bool(map[object.Object]bool{args[0]: true}[args[1]])
		},
	}
	for name, use := range unclassified {
		nans := &object.NaNs{}
		outcome := applyTracked(&object.Builtin{Fn: use}, []object.Object{nan(nans), nan(nans)}, nans)
		if _, failed := outcome.(*object.Error); !failed {
			t.Errorf("%s: an unclassified use of an operation's NaN answered %s", name, outcome.Inspect())
		}
		if nans.Observed() == 0 {
			t.Errorf("%s: an unclassified use of an operation's NaN was not counted", name)
		}
	}
	// A checked assertion takes the path for a value that is not a float.
	nans := &object.NaNs{}
	checked := &object.Builtin{Fn: func(args ...object.Object) object.Object {
		if _, isFloat := args[0].(*object.Float); isFloat {
			return evaluator.Bool(true)
		}
		return &object.Error{Message: "not a float"}
	}}
	if _, failed := applyTracked(checked, []object.Object{nan(nans)}, nans).(*object.Error); !failed {
		t.Errorf("a checked assertion to *object.Float took an operation's NaN for a Float")
	}

	defer func() {
		if recover() == nil {
			t.Errorf("a panic that does not name an operation's NaN was swallowed")
		}
	}()
	applyTracked(&object.Builtin{Fn: func(args ...object.Object) object.Object { panic("unrelated") }}, nil, &object.NaNs{})
}

// TestGlobalNaNIsSomeNaN: a package global whose initializer's operation
// yields a NaN holds some NaN, so a theorem that reads its bits is not
// decided on the pattern the interpreter computed when it loaded the
// package — in a body the lowering takes as well as one it does not.
func TestGlobalNaNIsSomeNaN(t *testing.T) {
	model := check(t, `
R: type = struct { x: f64, n: u8 }
mk: (x: f64): R {
  r: R
  r.x = x
  r.n = u8(1)
  r
}
keep: (): Bool = u128(1) == u128(1)
G: f64 = f64(0.0) / f64(0.0)
GR: R = mk(f64(0.0) / f64(0.0))
global_sign: theorem (k: u8) { (u64_bits_f64(G) >> u64(63)) == u64(0) }
global_sign_tracked: theorem (k: u8) { keep() && (u64_bits_f64(G) >> u64(63)) == u64(0) }
global_record_sign: theorem (k: u8) { keep() && (u64_bits_f64(GR.x) >> u64(63)) == u64(0) }
global_is_nan: theorem (k: u8) { keep() && is_nan(G) && is_nan(GR.x) && G != G }
main: (): i32 = 0
`)
	results, err := Theorems(model, 0)
	if err != nil {
		t.Fatal(err)
	}
	want := map[string]Status{"global_sign": Open, "global_sign_tracked": Open, "global_record_sign": Open, "global_is_nan": Decided}
	for _, r := range results {
		if r.Status != want[r.Name] {
			t.Errorf("%s is %s, want %s: %s", r.Name, r.Status, want[r.Name], r.Detail)
		}
	}
}
