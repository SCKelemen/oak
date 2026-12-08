package prove

import (
	"errors"
	"fmt"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/provetest"
)

// batteryFloor is the number of cases the battery has had: 48 when its table
// became test data, 164 with the review's battery, 188 with the integers
// that round to f32 and their true twins, 228 with the operators that have
// an f32 beside an f64 and theirs, 258 with the f32 literals a second
// rounding moves, the u128 that converts to a float, the conditionals typed
// by their context and the intrinsic on a tiny literal, and theirs, 284
// with the intrinsics called on literals alone, those with an f32 argument
// beside an f64, and theirs, 308 with the spans over a list literal that a
// callee stores through, the functions declared in a body (generic, with a
// record parameter, named like a builtin), and theirs, 326 with the arm's
// binders that have the name of a local or a parameter, and theirs, 356
// with the names a body declares before or after a function that calls
// them, by kind of name, and theirs, 477 with the names a rewrite moves,
// the instances of a generic function beside what their spelling names,
// the binders a call names, the float intrinsics above a later declaration
// of the body, the library's intrinsic beside a declaration of the
// program, and theirs, and five programs the front end refuses. The
// directory may grow; a battery smaller than this lost cases.
const batteryFloor = 477

// TestSoundnessFalseTheoremBattery is the B9 / G13 release gate: a corpus of
// distinct false, trapping, non-inductive, and stateful theorems spanning
// every prover rung (finite enumeration, word-level normalization, bit-level
// ROBDD, u128, quantifiers, refinements, constant tables, laws, protocols,
// floats, and package state).
//
// The cases are the files of testdata/false-theorems/cases, one law file
// each, whose header names the row to inspect, the exact status the Go
// ladder gives it (refuted or open, or rejected for a file the front end
// refuses) and, where it matters, a substring of the detail
// (internal/provetest reads the header). The root package's
// TestFalseTheoremBatteryInEverySolverMode runs the same files through the
// oak command in every solver mode.
//
// Invariant: NO case in this battery may EVER be reported Decided or Proved,
// under either the Go ladder (Theorems) or the deferred solver path
// (TheoremsWith + ResolvePending), with the Obligations syntax rewrite active.
//
// The mirror: a case whose header says `claim: true` is the true twin of the
// false case it is named after, the same claim with the right answer. It may
// NEVER be reported Refuted. A defect that computes a wrong value settles
// the false claim and refutes the true one, and the twin holds the second.
//
// A case whose header says `go: rejected` stands in a program the language
// refuses. The battery has five kinds: a name no source may write, such as
// a declaration named like a generated obligation or like a name of the
// compiler's (docs/spec/83-modules.md section 7); a type declared twice; a
// value let into a field of another type; a function declared in a body
// under a refinement's name; and a literal whose capture is outside the
// shape the compiler specializes. The front end rejects the file, with the
// rewrite and, where the header says `unrewritten: same`, without it, so
// the ladder has no model to read and no row to report: the claim is
// settled by nothing. The checks of the prover that a declaration named
// like an obligation would meet behind the front end are not reached from
// a file.
func TestSoundnessFalseTheoremBattery(t *testing.T) {
	cases, err := provetest.LoadBattery(filepath.Join("..", filepath.FromSlash(provetest.BatteryDir)))
	if err != nil {
		t.Fatal(err)
	}
	if len(cases) < batteryFloor {
		t.Fatalf("soundness battery has only %d cases, require at least %d", len(cases), batteryFloor)
	}

	checkResult := func(t *testing.T, mode string, tc provetest.Case, results []Result) {
		t.Helper()
		var found *Result
		for i := range results {
			if results[i].Name == tc.Theorem {
				found = &results[i]
				break
			}
		}
		if found == nil {
			t.Fatalf("%s: target row %q not found in %+v", mode, tc.Theorem, results)
		}
		switch settled := found.Status == Decided || found.Status == Proved; {
		case tc.True && found.Status == Refuted:
			t.Fatalf("SOUNDNESS VIOLATION (%s): the true theorem of %s reported %s (%s)", mode, tc.Name, found.Status, found.Detail)
		case !tc.True && settled:
			t.Fatalf("SOUNDNESS VIOLATION (%s): %s reported %s (%s)", mode, tc.Name, found.Status, found.Detail)
		}
		if found.Status != Status(tc.Go) {
			t.Errorf("%s: %s got status %s (%s), want %s", mode, tc.Name, found.Status, found.Detail, tc.Go)
		}
		if tc.Detail != "" && !strings.Contains(found.Detail, tc.Detail) {
			t.Errorf("%s: %s detail %q does not contain %q", mode, tc.Name, found.Detail, tc.Detail)
		}
	}

	// rejected holds a compilation of a case to the front end's rejection.
	rejected := func(t *testing.T, mode string, tc provetest.Case, comp compiler.Compilation) {
		t.Helper()
		_, err := comp.Check().Get()
		var diagnostics *compiler.DiagnosticError
		switch {
		case err == nil:
			t.Fatalf("%s: %s checks, and its header says the front end rejects it", mode, tc.Name)
		case !errors.As(err, &diagnostics):
			t.Fatalf("%s: %s failed without a diagnostic of the front end: %v", mode, tc.Name, err)
		case tc.Detail != "" && !strings.Contains(err.Error(), tc.Detail):
			t.Errorf("%s: %s is rejected with %q, which does not contain %q", mode, tc.Name, err, tc.Detail)
		}
	}

	for _, tc := range cases {
		t.Run(tc.Name, func(t *testing.T) {
			if tc.Go == provetest.Rejected {
				rejected(t, "check (with Obligations)", tc, compiler.New().WithSyntaxRewrite(Obligations).WithSource("battery.oak", tc.Source))
				if tc.Unrewritten {
					rejected(t, "check (raw)", tc, compiler.New().WithSource("battery_raw.oak", tc.Source))
				}
				return
			}

			// Compile with Obligations syntax rewrite.
			model, err := compiler.New().WithSyntaxRewrite(Obligations).WithSource("battery.oak", tc.Source).Check().Get()
			if err != nil {
				t.Fatalf("check (with Obligations) failed: %v", err)
			}

			// 1. Direct Go ladder: prove.Theorems(model, 0).
			goResults, err := Theorems(model, 0)
			if err != nil {
				t.Fatalf("Theorems: %v", err)
			}
			checkResult(t, "Theorems(go)", tc, goResults)

			// 2. Deferred solver path: TheoremsWith(model, 0, true) + ResolvePending
			// (declining each Pending row with Status 3 so goWitness & goDecider run).
			defResults, err := TheoremsWith(model, 0, true)
			if err != nil {
				t.Fatalf("TheoremsWith(deferred): %v", err)
			}
			verdicts := map[string]SolverVerdict{}
			for _, r := range defResults {
				if r.Status == Pending {
					verdicts[r.Name] = SolverVerdict{Status: 3}
				}
			}
			defResults = ResolvePending(defResults, verdicts,
				func(name string) (Result, bool) { return GoDecision(model, name, "") },
				func(name string) (Result, bool) { return GoWitness(model, name) })
			checkResult(t, "TheoremsWith(deferred)", tc, defResults)

			// 3. Also verify without Obligations rewrite when the header asks.
			if tc.Unrewritten {
				rawModel, err := compiler.New().WithSource("battery_raw.oak", tc.Source).Check().Get()
				if err != nil {
					t.Fatalf("check (raw) failed: %v", err)
				}
				rawResults, err := Theorems(rawModel, 0)
				if err != nil {
					t.Fatalf("Theorems(raw): %v", err)
				}
				checkResult(t, "Theorems(raw)", tc, rawResults)
			}
		})
	}
}

// TestProverFiftyRunDeterminism is the B9 determinism release gate: it runs a
// multi-rung theorem suite (finite enumeration, word-level algebra over u64
// and u128, bit-level ROBDD over u32 and u128, bounded quantifier, scalar law,
// protocol invariant, and concrete/trap refutations) 50 consecutive times and
// asserts byte-for-byte identical verdicts, statuses, counterexamples, and BDD
// node counts on every run.
func TestProverFiftyRunDeterminism(t *testing.T) {
	const src = `
// 1. Finite enumeration
enum_u8_xor: theorem (a: u8) { (a ^ a) == u8(0) }

// 2. Word-level algebra (u64 and u128)
word_u64_mul: theorem (a: u64, b: u64) { a * b == b * a }
word_u128_comm: theorem (a: u64, b: u64) {
  x: u128 = u128(a) + u128(b)
  x == u128(b) + u128(a)
}

// 3. Bit-level ROBDD (u32 and u128)
bdd_u32_carry: theorem (a: u32, b: u32) {
  (u64(a) + u64(b) >= (u64(1) << u64(32))) == (a + b < a)
}
bdd_u128_sat64: theorem (a: u64, b: u64) {
  exact: u128 = u128(a) + u128(b)
  sat: u64 = u64_saturating_add(a, b)
  exact > u128(18446744073709551615) ? sat == u64(18446744073709551615) | u128(sat) == exact
}

// 4. Bounded quantifier
quant_low_byte: theorem (y: u32) { exists (x: u8) { u32(x) == (y & u32(255)) } }

// 5. Scalar law (via Obligations)
join32: (a: u32, b: u32): u32 laws { associative, commutative } = a | b

// 6. Protocol invariant (via Obligations)
Counter: protocol = {
  data { n: u32 }
  init { n: u32(0) }
  initial On
  inc: On -> On when data.n < u32(10) then { data.n = data.n + u32(1) }
}
counter_bound: invariant (s: CounterState, d: CounterData) { d.n <= u32(10) }

// 7. Refutations (wrapping & trapping)
refute_u32_inc: theorem (x: u32) { x + u32(1) > x }
refute_u128_inc: theorem (x: u128) { x + u128(1) > x }
refute_shift_trap: theorem (x: u32, s: u32) { (x << s) == (x << s) }

main: (): i32 = 0
`
	model, err := compiler.New().WithSyntaxRewrite(Obligations).WithSource("determinism.oak", src).Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}

	serialize := func(results []Result) string {
		var b strings.Builder
		for _, r := range results {
			fmt.Fprintf(&b, "%s|%s|%v|%v|%s|%d|%s\n", r.Name, r.Status, r.Advisory, r.Invariant, r.Order, r.Nodes, r.Detail)
		}
		return b.String()
	}

	baseline, err := Theorems(model, 0)
	if err != nil {
		t.Fatalf("run 0: %v", err)
	}
	wantStatuses := map[string]Status{
		"enum_u8_xor":            Decided,
		"word_u64_mul":           Decided,
		"word_u128_comm":         Decided,
		"bdd_u32_carry":          Decided,
		"bdd_u128_sat64":         Decided,
		"quant_low_byte":         Decided,
		"law_join32_associative": Decided,
		"law_join32_commutative": Decided,
		"counter_bound":          Decided,
		"refute_u32_inc":         Refuted,
		"refute_u128_inc":        Refuted,
		"refute_shift_trap":      Refuted,
	}
	byName := map[string]Result{}
	for _, r := range baseline {
		byName[r.Name] = r
	}
	for name, want := range wantStatuses {
		if r, ok := byName[name]; !ok || r.Status != want {
			t.Fatalf("baseline %s: got %+v, want %s", name, r, want)
		}
	}

	expected := serialize(baseline)
	for run := 1; run < 50; run++ {
		got, err := Theorems(model, 0)
		if err != nil {
			t.Fatalf("run %d: %v", run, err)
		}
		actual := serialize(got)
		if actual != expected {
			t.Fatalf("run %d diverged from run 0:\n--- run 0 ---\n%s--- run %d ---\n%s", run, expected, run, actual)
		}
	}
}
