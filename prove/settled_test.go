package prove

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
)

const settledTestSource = `package main

enum_law: theorem (x: u8) { (x ^ u8(170)) ^ u8(170) == x }
word_law: theorem (a: u64, b: u64) { (a + b) * (a - b) == a * a - b * b }
diag_law: theorem (x: u32, y: u32) { (x & y) + (x | y) == x + y }
refuted_law: theorem (x: u8) { x + u8(1) != u8(0) }

loops_forever: (x: u32): u32 = x == u32(0) ? u32(0) | loops_forever(x - u32(1))
open_law: theorem (x: u32) { loops_forever(x) == u32(0) }

Gate: protocol = {
  initial Closed
  data { count: u8 }
  init { count: u8(0) }
  bump: Closed -> Closed when data.count < u8(2) then { data.count = data.count + u8(1) }
  open: Closed -> Open when data.count == u8(2)
  fair bump
  fair open
  eventually Open
}

gate_inductive: invariant (s: GateState, d: GateData) { d.count <= u8(2) }

main: (): i32 = 0
`

func checkSettledModel(t *testing.T, path, src string) *compiler.SemanticModel {
	t.Helper()
	model, err := compiler.New().WithSyntaxRewrite(Obligations).WithSource(path, src).Check().Get()
	if err != nil {
		t.Fatalf("check %s failed: %v", path, err)
	}
	return model
}

// TestCertifySettledResults is the regression gate for "a settled row cannot
// lack a certificate": every decided row of a model spanning the native
// evidence classes must emit a certificate that independently verifies, and
// a settled row that cannot be certified must be reported and left
// uncertified rather than keeping a bare Certified flag.
func TestCertifySettledResults(t *testing.T) {
	model := checkSettledModel(t, "settled.oak", settledTestSource)
	results, err := Theorems(model, 0)
	if err != nil {
		t.Fatalf("Theorems: %v", err)
	}

	gaps := CertifySettledResults(model, results, CertificateOptions{}, VerifyOptions{})
	if len(gaps) != 0 {
		for _, gap := range gaps {
			t.Errorf("%v", gap)
		}
		t.FailNow()
	}
	settled := 0
	for _, r := range results {
		if r.Advisory || !r.Settled() {
			continue
		}
		settled++
		if !r.Certified {
			t.Errorf("%s: settled row has no verified certificate", r.Name)
		}
	}
	if settled < 5 {
		t.Fatalf("expected the source to exercise at least 5 settled rows, got %d", settled)
	}

	// The pass is deterministic and idempotent: a second pass over rows it
	// already certified reaches the same verdicts.
	before := append([]Result(nil), results...)
	if gaps := CertifySettledResults(model, results, CertificateOptions{}, VerifyOptions{}); len(gaps) != 0 {
		t.Fatalf("second certification pass: %v", gaps)
	}
	for i := range results {
		if results[i].Certified != before[i].Certified || results[i].EvidenceClass != before[i].EvidenceClass {
			t.Fatalf("%s: certification is not idempotent: before (%s, %t), after (%s, %t)",
				results[i].Name, before[i].EvidenceClass, before[i].Certified, results[i].EvidenceClass, results[i].Certified)
		}
	}

	// A row that claims Certified without a certificate is not trusted: the
	// pass clears the flag and reports the gap.
	results = append(results,
		Result{Name: "ghost", Status: Decided, Detail: "all 1 cases", Certified: true},
		Result{Name: "lean_only", Status: Proved, Detail: "by Lean, from the projection", Certified: true},
	)
	gaps = CertifySettledResults(model, results, CertificateOptions{}, VerifyOptions{})
	if len(gaps) != 2 || gaps[0].Name != "ghost" || gaps[1].Name != "lean_only" {
		t.Fatalf("gaps = %+v, want ghost and lean_only", gaps)
	}
	for _, r := range results[len(results)-2:] {
		if r.Certified {
			t.Errorf("%s: unbacked settled row kept Certified=true", r.Name)
		}
	}
	if results[len(results)-1].EvidenceClass != EvidenceLean {
		t.Errorf("lean_only class = %q, want %q", results[len(results)-1].EvidenceClass, EvidenceLean)
	}

	err = ValidateSettledCertificates(model, results, CertificateOptions{}, VerifyOptions{})
	if err == nil || !strings.Contains(err.Error(), "ghost") || !strings.Contains(err.Error(), "lean_only") {
		t.Fatalf("ValidateSettledCertificates error = %v, want both gaps", err)
	}
}

// TestSettledStdlibHashRowsCarryCertificates runs the same invariant over a
// real standard-library law suite, not only synthetic rows.
func TestSettledStdlibHashRowsCarryCertificates(t *testing.T) {
	model, err := compiler.New().
		WithPackageDir("../spec/oak/stdlib_hash").
		WithSyntaxRewrite(Obligations).
		Check().Get()
	if err != nil {
		t.Fatalf("check stdlib_hash failed: %v", err)
	}
	results, err := Theorems(model, 0)
	if err != nil {
		t.Fatalf("Theorems(stdlib_hash): %v", err)
	}
	if len(results) == 0 {
		t.Fatal("stdlib_hash: expected theorems, got 0")
	}
	gaps := CertifySettledResults(model, results, CertificateOptions{}, VerifyOptions{})
	if len(gaps) != 0 {
		for _, gap := range gaps {
			t.Errorf("%v", gap)
		}
		t.FailNow()
	}
	for _, r := range results {
		if r.Settled() && !r.Advisory && !r.Certified {
			t.Errorf("%s: settled row has no verified certificate", r.Name)
		}
	}
}
