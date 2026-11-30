package main

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/prove"
)

func TestEvidenceCLIReplayWithoutSATSearch(t *testing.T) {
	dir := t.TempDir()
	saved := filepath.Join(dir, "proof.json")
	for _, tc := range []struct {
		file, name string
		exit       int
		detail     string
	}{
		{"scalar-widening", "no_wrap", 1, "4294967295"},
		{"scalar-widening", "widen_add", 0, "checked scalar proof"},
		{"scalar-widening", "wide", 0, "checked scalar proof"},
		{"scalar-shifts", "guarded_shift", 0, "checked scalar proof"},
		{"scalar-shifts", "boundary_shift", 1, "k=8 (shift count out of range: 8)"},
		{"scalar-shifts", "guarded_assert", 0, "checked scalar proof"},
		{"scalar-shifts", "boundary_assert", 1, "k=8 (assertion failed)"},
		{"scalar-conversions", "signed_roundtrip", 0, "checked scalar proof"},
		{"scalar-conversions", "signed_boundary", 1, "x=-128"},
		{"scalar-conversions", "signed_add", 1, "x=127"},
		{"scalar-conversions", "unsigned_roundtrip", 0, "checked scalar proof"},
		{"scalar-saturation", "clamp_signed", 0, "checked scalar proof"},
		{"scalar-saturation", "clamp_unsigned", 0, "checked scalar proof"},
		{"scalar-saturation", "sat_is_trunc", 1, "x=-129"},
		{"scalar-overflow", "guarded_increment", 0, "checked scalar proof"},
		{"scalar-overflow", "unguarded_increment", 1, "x=18446744073709551615 (arithmetic overflow in u64_trapping_add)"},
		{"scalar-overflow", "decrement_min", 1, "x=-128 (arithmetic overflow in i8_trapping_sub)"},
		{"scalar-overflow", "subtract_negative", 1, "x=127"},
		{"scalar-product", "wide_double", 0, "checked scalar proof"},
		{"scalar-product", "mixed_width", 0, "checked scalar proof"},
		{"scalar-product", "wrapped_before_widen", 1, "x=64"},
		{"scalar-product", "guarded_double", 0, "checked scalar proof"},
		{"scalar-product", "negate_min", 1, "x=-128 (arithmetic overflow in i8_trapping_mul)"},
		{"scalar-product", "saturate_min", 1, "x=-128"},
		{"scalar-product", "unsigned_boundary", 1, "x=128 (arithmetic overflow in u8_trapping_mul)"},
		{"scalar-division", "split_high", 0, "checked scalar proof"},
		{"scalar-division", "wider_divisor", 0, "checked scalar proof"},
		{"scalar-division", "wrap_before_div", 1, "x=255"},
		{"scalar-division", "skip_zero", 0, "checked scalar proof"},
		{"scalar-division", "zero_quotient", 1, "x=-128 (division by zero)"},
		{"scalar-division", "zero_remainder", 1, "x=255 (modulo by zero)"},
		{"scalar-division", "always_traps", 1, "(modulo by zero)"},
		{"scalar-computed-divisors", "shifted_divisor", 0, "checked scalar proof"},
		{"scalar-computed-divisors", "wrapped_divisor", 0, "checked scalar proof"},
		{"scalar-computed-divisors", "computed_zero", 1, "x=-128 (modulo by zero)"},
		{"scalar-computed-divisors", "divisor_overflow", 1, "x=31 (arithmetic overflow in u8_trapping_add)"},
		{"scalar-computed-divisors", "skipped_divisor_trap", 0, "checked scalar proof"},
		{"scalar-computed-divisors", "asserted_divisor", 1, "x=17 (assertion failed)"},
		{"scalar-signed-division", "rounds_to_zero", 0, "checked scalar proof"},
		{"scalar-signed-division", "negative_remainder", 1, "x=-7"},
		{"scalar-signed-division", "negative_quotient", 1, "x=-7"},
		{"scalar-signed-division", "wrapping_quotient", 0, "checked scalar proof"},
		{"scalar-signed-division", "wider_signed_divisor", 0, "checked scalar proof"},
		{"scalar-signed-division", "divide_before_widen", 1, "x=-128"},
		{"scalar-signed-division", "minimum_divisor", 0, "checked scalar proof"},
		{"unsigned-byte-division", "small_quotient", 0, "checked scalar proof"},
		{"unsigned-byte-division", "bounded_remainder", 0, "checked scalar proof"},
		{"unsigned-byte-division", "thirds", 0, "checked scalar proof"},
		{"unsigned-byte-division", "strict_thirds", 1, "x=255"},
		{"unsigned-byte-division", "quotient_trap", 1, "d=0 (division by zero)"},
		{"unsigned-byte-division", "remainder_trap", 1, "d=255 (modulo by zero)"},
	} {
		file := filepath.Join("prove", "testdata", tc.file+".oak")
		t.Run(tc.name, func(t *testing.T) {
			t.Setenv("OAK_SAT_SOLVER", "oak")
			var output, diagnostics bytes.Buffer
			code := oakCLI(&output, &diagnostics, "prove", "--certify", tc.name, file)
			var evidence prove.Evidence
			if code != tc.exit || json.Unmarshal(output.Bytes(), &evidence) != nil || len(evidence.Obligations) != 2 {
				t.Fatalf("generation: exit %d, %s", code, diagnostics.String())
			}
			if err := os.WriteFile(saved, output.Bytes(), 0600); err != nil {
				t.Fatal(err)
			}
			t.Setenv("OAK_SAT_SOLVER", "unavailable-evidence-producer")
			output.Reset()
			code = oakCLI(&output, &diagnostics, "prove", "--certify", tc.name, "--replay", saved, file)
			if code != tc.exit || !strings.Contains(output.String(), tc.detail) {
				t.Fatal(code, output.String(), diagnostics.String())
			}
			evidence.Obligations[1].FormulaSHA256 = strings.Repeat("0", 64)
			changed, err := json.Marshal(evidence)
			if err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(saved, changed, 0600); err != nil {
				t.Fatal(err)
			}
			output.Reset()
			if code = oakCLI(&output, &diagnostics, "prove", "--certify", tc.name, "--replay", saved, file); code != 2 || output.Len() != 0 {
				t.Fatal("accepted altered obligation")
			}
		})
	}
}

func TestSelfSolverSignedDivision(t *testing.T) {
	code, out := oak(t, "prove", "--solver", "self", "--cases", "1", "prove/testdata/scalar-signed-division.oak")
	if code != 1 || !strings.Contains(out, "4 decided, 3 refuted") || !strings.Contains(out, "Go ladder agrees on 7 of 7") ||
		!strings.Contains(out, "negative_remainder: counterexample x=-7") || !strings.Contains(out, "divide_before_widen: counterexample x=-128") {
		t.Fatal(code, out)
	}
}

func TestSelfSolverUnsignedByteDivision(t *testing.T) {
	code, out := oak(t, "prove", "--solver", "self", "--cases", "1", "prove/testdata/unsigned-byte-division.oak")
	if code != 1 || !strings.Contains(out, "3 decided, 3 refuted") || !strings.Contains(out, "Go ladder agrees on 6 of 6") ||
		!strings.Contains(out, "strict_thirds: counterexample x=255") || !strings.Contains(out, "quotient_trap: the body traps at d=0") ||
		!strings.Contains(out, "remainder_trap: the body traps at d=255") {
		t.Fatal(code, out)
	}
}

func TestScalarSATDisplaysSignedWitness(t *testing.T) {
	for _, solver := range []string{"oak", "cadical"} {
		t.Run(solver, func(t *testing.T) {
			if solver != "oak" {
				if _, err := exec.LookPath(solver); err != nil {
					t.Skip("external LRAT producer unavailable")
				}
			}
			t.Setenv("OAK_SAT_SOLVER", solver)
			status, out := oak(t, "prove", "--solver", "sat", "prove/testdata/scalar-conversions.oak")
			if status != 1 || !strings.Contains(out, "counterexample x=-128") || strings.Contains(out, "counterexample x=128") {
				t.Fatalf("exit %d: %s", status, out)
			}
		})
	}
}

func TestSelfProtocolBudgetAndReplay(t *testing.T) {
	file := "prove/testdata/unreachable-cycle.oak"
	code, out := oak(t, "prove", "--solver", "self", "--cases", "1", file)
	if code != 1 || !strings.Contains(out, "open      bounded:") || strings.Contains(out, "disagrees") {
		t.Fatal(code, out)
	}
	body, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	dir := writeTree(t, map[string]string{"broken.oak": strings.Replace(string(body), "n <= u8(2)", "n < u8(2)", 1)})
	code, out = oak(t, "prove", "--solver", "self", "--cases", "1", filepath.Join(dir, "broken.oak"))
	if code != 1 || !strings.Contains(out, "refuted   bounded:") || !strings.Contains(out, "replayed action ranks [0]") || strings.Contains(out, "disagrees") {
		t.Fatal(code, out)
	}
	const initialViolation = `Machine: protocol = {
  initial Start
  stamp(value: u32): Start -> Start
}
safe: theorem (s: MachineState) { false }
main: (): i32 = 0
`
	dir = writeTree(t, map[string]string{"initial.oak": initialViolation})
	code, out = oak(t, "prove", "--solver", "self", "--cases", "1", filepath.Join(dir, "initial.oak"))
	if code != 1 || !strings.Contains(out, "refuted   safe:") || !strings.Contains(out, "replayed action ranks []") || strings.Contains(out, "disagrees") {
		t.Fatal(code, out)
	}
}
