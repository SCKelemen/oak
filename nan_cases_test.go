package main

import (
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// The exhaustive rung settles a case for every NaN under every solver. An
// operation's NaN is some NaN (docs/spec/20-types.md section 11.3.3), so a
// lowered theorem gives each application a NaN leaf of its own, and an
// evaluation that sets the leaves is one lane's choice. The Go rung settles
// each case on the lowered claim with the NaN left open (asm/floats_nan.go
// Cases.At; prove/prove.go enumerateCases): true or false whichever NaN, or
// a trap that fires whichever, and one case that depends on which leaves the
// theorem open unless a later case refutes it. The Oak rung would not
// enumerate a theorem with NaN leaves at all (driver.oak nan_leaves): self
// left every theorem here open, "a case depends on which NaN an operation
// yields", and the default mode fell back to Go's rung. Now it evaluates
// each case with the NaN leaves unknown (lower.oak tri_case, the twin of
// Go's triEvaluator).
//
// The claims: a NaN test of an operation's result, true and false; a read
// of its payload, which depends on the NaN (open); a dependent case before
// a refuting one, which refutes at x = 5; the quiet bit, forced when no
// operand is signaling and open when one is; min, a narrowing, and a sum
// over a NaN, each a NaN; a truncation that traps on the NaN whichever it
// is; two parameters, the counterexample the first in the odometer's
// order; and IEEE comparisons with a NaN operand, unordered whichever NaN.
func TestOakSettlesACaseForEveryNaN(t *testing.T) {
	const source = `quotient: (x: u8): f64 = f64_round_u8(x) / 0.0
signaling: (x: u8): f64 = f64_bits_u64(u64(0x7FF0000000000001) + u64(x))

asks_nan: theorem (x: u8) { is_nan(quotient(x)) == (x == u8(0)) }
asks_nan_f: theorem (x: u8) { is_nan(quotient(x)) != (x == u8(0)) }
reads_payload: theorem (x: u8) { u64_bits_f64(quotient(x)) != u64(0x7FF8000000000001) }
depends_then_fails: theorem (x: u8) { x == u8(0) ? { u64_bits_f64(quotient(x)) != u64(0x7FF8000000000001) } | { x < u8(5) } }
quiet_known: theorem (x: u8) { (u64_bits_f64(quotient(x)) & u64(0x0008000000000000)) != u64(0) || x != u8(0) }
snan_quiet: theorem (x: u8) { (u64_bits_f64(signaling(x) + 1.0) & u64(0x0008000000000000)) != u64(0) }
snan_sum: theorem (x: u8) { is_nan(signaling(x) + 1.0) }
min_of_nan: theorem (x: u8) { is_nan(min(quotient(x), 1.0)) == (x == u8(0)) }
narrowed_nan: theorem (x: u8) { is_nan(f32_round_f64(quotient(x))) == (x == u8(0)) }
sum_of_nan: theorem (x: u8) { is_nan(quotient(x) + 1.0) == (x == u8(0)) }
traps_on_nan: theorem (x: u8) { x == u8(0) ? { i32_trunc_f64(quotient(x)) == i32(0) } | { true } }
two: theorem (b: Bool, x: u8) { b || is_nan(quotient(x)) == (x == u8(0)) }
two_f: theorem (b: Bool, x: u8) { b || !is_nan(quotient(x)) }
ordered: theorem (x: u8) { !(quotient(x) < 1.0) || x == u8(255) }
unordered: theorem (x: u8) { quotient(x) != quotient(x) == (x == u8(0)) }

main: (): i32 = 0
`
	want := map[string]string{
		"asks_nan": "decided", "asks_nan_f": "refuted",
		"reads_payload": "open", "depends_then_fails": "refuted",
		"quiet_known": "decided", "snan_quiet": "open", "snan_sum": "decided",
		"min_of_nan": "decided", "narrowed_nan": "decided", "sum_of_nan": "decided",
		"traps_on_nan": "refuted", "two": "decided", "two_f": "refuted",
		"ordered": "decided", "unordered": "decided",
	}
	// The detail each mode gives where it refutes: the first case false
	// whichever NaN, past the dependent one at x = 0, and the trap.
	details := map[string]*regexp.Regexp{
		"asks_nan_f":         regexp.MustCompile(`counterexample x = 0\b`),
		"depends_then_fails": regexp.MustCompile(`counterexample x = 5\b`),
		"traps_on_nan":       regexp.MustCompile(`the body traps at x=0\b`),
		"two_f":              regexp.MustCompile(`counterexample b = (0|false), x = 0\b`),
	}
	file := filepath.Join(t.TempDir(), "nan_cases.oak")
	if err := os.WriteFile(file, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	modes := [][]string{{"--solver", "self", "--cross", "none"}, nil, {"--solver", "go"}, {"--solver", "self", "--cross", "go"}}
	for _, mode := range modes {
		_, text := oak(t, append(append([]string{"prove"}, mode...), file)...)
		rows, lines := map[string]string{}, map[string]string{}
		for _, line := range strings.Split(text, "\n") {
			if fields := strings.Fields(line); len(fields) >= 2 && strings.HasSuffix(fields[1], ":") && fields[0] != "oak" {
				name := strings.TrimSuffix(fields[1], ":")
				rows[name], lines[name] = fields[0], line
			}
		}
		for name, status := range want {
			if rows[name] != status {
				t.Errorf("%v: want %s %s, got %q", mode, name, status, rows[name])
			}
		}
		for name, detail := range details {
			if !detail.MatchString(lines[name]) {
				t.Errorf("%v: %s: want %s, got %q", mode, name, detail, lines[name])
			}
		}
		if strings.Contains(text, "disagree") {
			t.Errorf("%v: a disagreement", mode)
		}
		if len(mode) == 4 && mode[3] == "go" && !strings.Contains(text, "the Go ladder agrees on 15 of 15 rows") {
			t.Errorf("%v: want the Go ladder to agree on every row", mode)
		}
		if t.Failed() {
			t.Fatalf("%v:\n%s", mode, text)
		}
	}
}

// The witness pass and the confirmation of a refuting path settle an
// input for every NaN too, over parameters no rung enumerates. An input
// where the claim fails, or a trap fires, whichever NaN the operations
// yield refutes the theorem (asm/theorem.go witnessRefutation and
// settled); one that depends on which NaN is passed over. The Oak side
// ran no witness pass over NaN leaves and confirmed no path there
// (driver.oak nan_leaves): self left each claim here open, "a failing
// assignment depends on which NaN an operation yields". Now it refutes
// what Go refutes, at the same input: +0.0 where a sum is zero, a NaN
// input where a product is a NaN, the trap a NaN's truncation fires, and
// the product the diagrams find over two f32s. A claim on which NaN a
// product is stays open, and so does a true claim the diagrams cannot
// prove over the abstracted product.
func TestOakRefutesForEveryNaN(t *testing.T) {
	const source = `zero_sum: theorem (x: f64) { x + 0.0 != 0.0 }
nan_prod: theorem (x: f64) { !is_nan(x * 0.0) }
payload: theorem (x: f64) { u64_bits_f64(x * 0.0) != u64(0x7FF8000000000000) }
holds: theorem (x: f64) { is_nan(x) || x * 1.0 == x }
trunc_trap: theorem (x: f64) { i32_trunc_f64(x * 0.0) == i32(0) }
small: theorem (x: f32, y: f32) { x * y != 4.0 || x != 2.0 || y != 2.0 }

main: (): i32 = 0
`
	want := map[string]string{
		"zero_sum":   "refuted   zero_sum: counterexample x=0x0p+00",
		"nan_prod":   "refuted   nan_prod: counterexample x=NaN(0xfffffffffffffffe)",
		"payload":    "open      payload:",
		"holds":      "open      holds:",
		"trunc_trap": "refuted   trunc_trap: the body traps at x=NaN(0xfffffffffffffffe)",
		"small":      "refuted   small: counterexample x=0x1p+01, y=0x1p+01",
	}
	file := filepath.Join(t.TempDir(), "nan_inputs.oak")
	if err := os.WriteFile(file, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	modes := [][]string{{"--solver", "self", "--cross", "none"}, nil, {"--solver", "go"}, {"--solver", "self", "--cross", "go"}}
	for _, mode := range modes {
		_, text := oak(t, append(append([]string{"prove"}, mode...), file)...)
		lines := map[string]string{}
		for _, line := range strings.Split(text, "\n") {
			if fields := strings.Fields(line); len(fields) >= 2 && strings.HasSuffix(fields[1], ":") && fields[0] != "oak" {
				lines[strings.TrimSuffix(fields[1], ":")] = line
			}
		}
		for name, prefix := range want {
			if !strings.HasPrefix(lines[name], prefix) {
				t.Errorf("%v: want %q, got %q", mode, prefix, lines[name])
			}
		}
		if strings.Contains(text, "disagree") {
			t.Errorf("%v: a disagreement", mode)
		}
		if len(mode) == 4 && mode[3] == "go" && !strings.Contains(text, "the Go ladder agrees on 6 of 6 rows") {
			t.Errorf("%v: want the Go ladder to agree on every row", mode)
		}
		if t.Failed() {
			t.Fatalf("%v:\n%s", mode, text)
		}
	}
}
