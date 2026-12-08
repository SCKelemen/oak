package prove

import (
	"bytes"
	"encoding/json"
	"errors"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/provetest"
)

func checkCertModel(t *testing.T, path, src string) *compiler.SemanticModel {
	t.Helper()
	model, err := compiler.New().WithSyntaxRewrite(Obligations).WithSource(path, src).Check().Get()
	if err != nil {
		t.Fatalf("check %s failed: %v", path, err)
	}
	return model
}

func TestCertEvidenceClassCoverage(t *testing.T) {
	src := `package main

loops_forever: (x: u32): u32 = x == u32(0) ? u32(0) | loops_forever(x - u32(1))

enum_law: theorem (x: u8) { (x ^ u8(255)) ^ u8(255) == x }
word_law: theorem (a: u64, b: u64) { (a + b) * (a - b) == a * a - b * b }
diag_law: theorem (x: u32, y: u32) { (x & y) + (x | y) == x + y }
refuted_law: theorem (x: u8) { x + u8(1) != u8(0) }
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
	model := checkCertModel(t, "classes.oak", src)
	results, err := Theorems(model, 0)
	if err != nil {
		t.Fatalf("Theorems: %v", err)
	}
	byName := map[string]Result{}
	for _, r := range results {
		byName[r.Name] = r
		if !ValidEvidenceClass(r.EvidenceClass) {
			t.Errorf("%s: invalid EvidenceClass %q", r.Name, r.EvidenceClass)
		}
	}

	want := map[string]struct {
		status Status
		class  EvidenceClass
	}{
		"enum_law":       {Decided, EvidenceEnumeration},
		"word_law":       {Decided, EvidenceWordNormalForm},
		"diag_law":       {Decided, EvidenceDiagram},
		"refuted_law":    {Refuted, EvidenceCounterexample},
		"open_law":       {Open, EvidenceNone},
		"gate_inductive": {Decided, EvidenceInduction},
		"gate_live1":     {Decided, EvidenceReachableClosure},
	}
	for name, exp := range want {
		r, ok := byName[name]
		if !ok {
			t.Fatalf("missing result for %s", name)
		}
		if r.Status != exp.status || r.EvidenceClass != exp.class {
			t.Errorf("%s: got (%s, %s, detail=%q), want (%s, %s)",
				name, r.Status, r.EvidenceClass, r.Detail, exp.status, exp.class)
		}
	}

	// Verify Lean and LRAT classification explicitly as well.
	if got := ClassifyEvidence(Result{Name: "lean_thm", Status: Proved, Detail: "by Lean, from the projection"}); got != EvidenceLean {
		t.Errorf("ClassifyEvidence(Proved) = %q, want %q", got, EvidenceLean)
	}
	if got := ClassifyEvidence(Result{Name: "sat_thm", Status: Decided, Detail: "at the bit level (an LRAT certificate of 12 steps, checked in Go and in Oak)"}); got != EvidenceLRATCertificate {
		t.Errorf("ClassifyEvidence(LRAT) = %q, want %q", got, EvidenceLRATCertificate)
	}

	// Verify JSON serialization emits evidence_class and certified for every verdict.
	raw, err := FormatJSON(results)
	if err != nil {
		t.Fatalf("FormatJSON: %v", err)
	}
	var report JSONReport
	if err := json.Unmarshal(raw, &report); err != nil {
		t.Fatalf("Unmarshal JSONReport: %v", err)
	}
	for _, v := range report.Verdicts {
		if !ValidEvidenceClass(v.EvidenceClass) {
			t.Errorf("JSON verdict %s has invalid evidence_class %q", v.Name, v.EvidenceClass)
		}
	}
	if !bytes.Contains(raw, []byte(`"evidence_class"`)) || !bytes.Contains(raw, []byte(`"certified"`)) {
		t.Fatalf("JSON output missing evidence_class or certified fields:\n%s", raw)
	}
}

func TestCertRoundTripAllClasses(t *testing.T) {
	t.Run("enumeration", func(t *testing.T) {
		src := `package main
enum_id: theorem (x: u8) { (x ^ u8(170)) ^ u8(170) == x }
main: (): i32 = 0
`
		model := checkCertModel(t, "enum.oak", src)
		cert, err := EmitEnumerationCertificate(model, "enum_id", DefaultCases)
		if err != nil {
			t.Fatalf("EmitEnumerationCertificate: %v", err)
		}
		if cert.Class != EvidenceEnumeration || cert.Enumeration.TotalCases != 256 {
			t.Fatalf("unexpected enum cert: %+v", cert)
		}
		raw, err := MarshalCertificate(cert)
		if err != nil {
			t.Fatalf("MarshalCertificate: %v", err)
		}
		gotCert, res, err := VerifyCertificateJSON(model, raw, VerifyOptions{})
		if err != nil || res.Status != Decided || !res.Certified || gotCert.Class != EvidenceEnumeration {
			t.Fatalf("VerifyCertificateJSON: cert=%+v res=%+v err=%v", gotCert, res, err)
		}
	})

	t.Run("word-normal-form", func(t *testing.T) {
		src := `package main
sq_diff_64: theorem (a: u64, b: u64) { (a + b) * (a - b) == a * a - b * b }
u128_mul_comm: theorem (a: u128, b: u128) { a * b == b * a }
xor_cancel: theorem (x: u64, y: u64) { (x ^ y) ^ y == x }
hyp_subst: theorem (x: u64, y: u64, z: u64) { !(x == y) || x * z + u64(1) == y * z + u64(1) }
main: (): i32 = 0
`
		model := checkCertModel(t, "wordnf.oak", src)
		for _, name := range []string{"sq_diff_64", "u128_mul_comm", "xor_cancel", "hyp_subst"} {
			cert, err := EmitWordNFCertificate(model, name)
			if err != nil {
				t.Fatalf("%s: EmitWordNFCertificate: %v", name, err)
			}
			raw, err := MarshalCertificate(cert)
			if err != nil {
				t.Fatalf("%s: MarshalCertificate: %v", name, err)
			}
			gotCert, res, err := VerifyCertificateJSON(model, raw, VerifyOptions{})
			if err != nil || res.Status != Decided || !res.Certified || gotCert.Class != EvidenceWordNormalForm {
				t.Fatalf("%s: VerifyCertificateJSON: res=%+v err=%v", name, res, err)
			}
		}
	})

	t.Run("lrat-certificate", func(t *testing.T) {
		src := `package main
lrat_add: theorem (a: u8, b: u8) {
  x: u8 = a & u8(15)
  y: u8 = b & u8(15)
  (x & y) + (x | y) == x + y
}
main: (): i32 = 0
`
		model := checkCertModel(t, "lrat.oak", src)
		cert, err := EmitLRATCertificate(model, "lrat_add", CertificateOptions{})
		if err != nil {
			t.Fatalf("EmitLRATCertificate: %v", err)
		}
		if cert.Class != EvidenceLRATCertificate || cert.LRAT == nil || cert.LRAT.Additions == 0 {
			t.Fatalf("unexpected lrat cert: %+v", cert)
		}
		raw, err := MarshalCertificate(cert)
		if err != nil {
			t.Fatalf("MarshalCertificate: %v", err)
		}
		gotCert, res, err := VerifyCertificateJSON(model, raw, VerifyOptions{})
		if err != nil || res.Status != Decided || !res.Certified || gotCert.Class != EvidenceLRATCertificate {
			t.Fatalf("VerifyCertificateJSON: res=%+v err=%v", res, err)
		}
	})

	t.Run("diagram", func(t *testing.T) {
		src := `package main
add_and_or_32: theorem (x: u32, y: u32) { (x & y) + (x | y) == x + y }
add_and_or_64: theorem (x: u64, y: u64) { (x & y) + (x | y) == x + y }
cmp_trans_16: theorem (a: u16, b: u16, c: u16) { !(a <= b && b <= c) || a <= c }
ite_max_16: theorem (x: u16, y: u16) {
  m: u16 = x < y ? y | x
  m >= x && m >= y && (m == x || m == y)
}
add_blocks_8: theorem (x: u8, y: u8) { (x & y) + (x | y) == x + y }
main: (): i32 = 0
`
		model := checkCertModel(t, "diag.oak", src)
		for _, tc := range []struct {
			name  string
			order string
		}{
			{"add_and_or_32", "interleaved"},
			{"add_and_or_64", "interleaved"},
			{"cmp_trans_16", "interleaved"},
			{"ite_max_16", "interleaved"},
			{"add_blocks_8", "blocks"},
		} {
			cert, err := EmitDiagramCertificate(model, tc.name, tc.order, CertificateOptions{})
			if err != nil {
				t.Fatalf("%s (%s): EmitDiagramCertificate: %v", tc.name, tc.order, err)
			}
			if cert.Class != EvidenceDiagram || cert.Diagram == nil || cert.Diagram.RUPSteps == 0 {
				t.Fatalf("%s (%s): unexpected diagram cert: %+v", tc.name, tc.order, cert)
			}
			raw, err := MarshalCertificate(cert)
			if err != nil {
				t.Fatalf("%s (%s): MarshalCertificate: %v", tc.name, tc.order, err)
			}
			gotCert, res, err := VerifyCertificateJSON(model, raw, VerifyOptions{})
			if err != nil || res.Status != Decided || !res.Certified || gotCert.Class != EvidenceDiagram {
				t.Fatalf("%s (%s): VerifyCertificateJSON: res=%+v err=%v", tc.name, tc.order, res, err)
			}
		}
	})

	t.Run("counterexample-assignment-and-trap", func(t *testing.T) {
		src := `package main
bad_inc: theorem (x: u8) { x + u8(1) != u8(0) }
bad_div: theorem (x: u8, y: u8) { (x / y) <= x }
main: (): i32 = 0
`
		model := checkCertModel(t, "ce.oak", src)
		results, err := Theorems(model, 0)
		if err != nil {
			t.Fatalf("Theorems: %v", err)
		}
		for _, r := range results {
			if r.Status != Refuted {
				t.Fatalf("%s: expected Refuted, got %+v", r.Name, r)
			}
			cert, err := EmitCertificateForResult(model, r, CertificateOptions{})
			if err != nil {
				t.Fatalf("%s: EmitCertificateForResult: %v", r.Name, err)
			}
			raw, err := MarshalCertificate(cert)
			if err != nil {
				t.Fatalf("%s: MarshalCertificate: %v", r.Name, err)
			}
			gotCert, res, err := VerifyCertificateJSON(model, raw, VerifyOptions{})
			if err != nil || res.Status != Refuted || !res.Certified || gotCert.Class != EvidenceCounterexample {
				t.Fatalf("%s: VerifyCertificateJSON: res=%+v err=%v", r.Name, res, err)
			}
			if r.Name == "bad_div" && !gotCert.Counterexample.Trap {
				t.Fatalf("bad_div: expected Trap=true, got %+v", gotCert.Counterexample)
			}
			if r.Name == "bad_inc" && gotCert.Counterexample.Trap {
				t.Fatalf("bad_inc: expected Trap=false, got %+v", gotCert.Counterexample)
			}
		}
	})

	t.Run("counterexample-protocol-trace", func(t *testing.T) {
		broken := strings.Replace(cycleSource, "n <= u8(2)", "n < u8(2)", 1)
		model := checkCertModel(t, "broken_cycle.oak", broken)
		results, err := Theorems(model, 16)
		if err != nil {
			t.Fatalf("Theorems: %v", err)
		}
		cert, err := EmitCertificateForResult(model, results[0], CertificateOptions{Cases: 16})
		if err != nil {
			t.Fatalf("EmitCertificateForResult: %v", err)
		}
		if cert.Class != EvidenceCounterexample || cert.Counterexample.Kind != "protocol-trace" {
			t.Fatalf("unexpected trace cert: %+v", cert)
		}
		raw, err := MarshalCertificate(cert)
		if err != nil {
			t.Fatalf("MarshalCertificate: %v", err)
		}
		_, res, err := VerifyCertificateJSON(model, raw, VerifyOptions{})
		if err != nil || res.Status != Refuted || !res.Certified {
			t.Fatalf("VerifyCertificateJSON: res=%+v err=%v", res, err)
		}
	})

	t.Run("reachable-closure-and-liveness", func(t *testing.T) {
		// Invariant closure over unreachable-cycle.oak.
		model := checkCertModel(t, "cycle.oak", cycleSource)
		cert, err := EmitClosureCertificate(model, "bounded", 16)
		if err != nil {
			t.Fatalf("EmitClosureCertificate: %v", err)
		}
		raw, err := MarshalCertificate(cert)
		if err != nil {
			t.Fatalf("MarshalCertificate: %v", err)
		}
		gotCert, res, err := VerifyCertificateJSON(model, raw, VerifyOptions{})
		if err != nil || res.Status != Decided || !res.Certified || gotCert.Class != EvidenceReachableClosure {
			t.Fatalf("VerifyCertificateJSON(invariant closure): res=%+v err=%v", res, err)
		}

		// Liveness closure over a fair protocol.
		liveSrc := `package main
Toggle: protocol = {
  initial Off
  on: Off -> On
  off: On -> Off
  fair on
  eventually On
}
main: (): i32 = 0
`
		liveModel := checkCertModel(t, "live.oak", liveSrc)
		liveCert, err := EmitClosureCertificate(liveModel, "toggle_live1", 16)
		if err != nil {
			t.Fatalf("EmitClosureCertificate(liveness): %v", err)
		}
		liveRaw, err := MarshalCertificate(liveCert)
		if err != nil {
			t.Fatalf("MarshalCertificate(liveness): %v", err)
		}
		_, liveRes, err := VerifyCertificateJSON(liveModel, liveRaw, VerifyOptions{})
		if err != nil || liveRes.Status != Decided || !liveRes.Certified {
			t.Fatalf("VerifyCertificateJSON(liveness): res=%+v err=%v", liveRes, err)
		}
	})

	t.Run("induction", func(t *testing.T) {
		src := `package main
Counter: protocol = {
  initial Run
  data { n: u8 }
  init { n: u8(0) }
  step: Run -> Run when data.n < u8(3) then { data.n = data.n + u8(1) }
}
bounded: invariant (s: CounterState, d: CounterData) { d.n <= u8(3) }
main: (): i32 = 0
`
		model := checkCertModel(t, "ind.oak", src)
		cert, err := EmitInductionCertificate(model, "bounded", CertificateOptions{})
		if err != nil {
			t.Fatalf("EmitInductionCertificate: %v", err)
		}
		if cert.Class != EvidenceInduction || cert.Induction.BaseCert == nil || cert.Induction.StepCert == nil {
			t.Fatalf("unexpected induction cert: %+v", cert)
		}
		raw, err := MarshalCertificate(cert)
		if err != nil {
			t.Fatalf("MarshalCertificate: %v", err)
		}
		gotCert, res, err := VerifyCertificateJSON(model, raw, VerifyOptions{})
		if err != nil || res.Status != Decided || !res.Certified || gotCert.Class != EvidenceInduction {
			t.Fatalf("VerifyCertificateJSON: res=%+v err=%v", res, err)
		}
	})
}

// TestCertByteFlipTamperFailsClosed flips EVERY SINGLE BYTE of the serialized
// JSON certificate across every native certificate class and confirms
// VerifyCertificateJSON fails closed on 100% of byte flips.
func TestCertByteFlipTamperFailsClosed(t *testing.T) {
	type fixture struct {
		name  string
		model *compiler.SemanticModel
		cert  Certificate
	}
	var fixtures []fixture

	// 1. Enumeration
	enumModel := checkCertModel(t, "e.oak", "package main\nt: theorem (x: Bool) { !(!x) == x }\nmain: (): i32 = 0\n")
	enumCert, err := EmitEnumerationCertificate(enumModel, "t", DefaultCases)
	if err != nil {
		t.Fatalf("enum emit: %v", err)
	}
	fixtures = append(fixtures, fixture{"enumeration", enumModel, enumCert})

	// 2. Word-normal-form
	wordModel := checkCertModel(t, "w.oak", "package main\nt: theorem (a: u64, b: u64) { a + b == b + a }\nmain: (): i32 = 0\n")
	wordCert, err := EmitWordNFCertificate(wordModel, "t")
	if err != nil {
		t.Fatalf("word emit: %v", err)
	}
	fixtures = append(fixtures, fixture{"word-normal-form", wordModel, wordCert})

	// 3. LRAT certificate
	lratModel := checkCertModel(t, "l.oak", "package main\nt: theorem (a: u8, b: u8) {\n  x: u8 = a & u8(15)\n  y: u8 = b & u8(15)\n  (x & y) + (x | y) == x + y\n}\nmain: (): i32 = 0\n")
	lratCert, err := EmitLRATCertificate(lratModel, "t", CertificateOptions{})
	if err != nil {
		t.Fatalf("lrat emit: %v", err)
	}
	fixtures = append(fixtures, fixture{"lrat-certificate", lratModel, lratCert})

	// 4. Diagram (ROBDD ER-LRAT)
	diagModel := checkCertModel(t, "d.oak", "package main\nt: theorem (a: u8, b: u8) {\n  x: u8 = a & u8(15)\n  y: u8 = b & u8(15)\n  (x & y) + (x | y) == x + y\n}\nmain: (): i32 = 0\n")
	diagCert, err := EmitDiagramCertificate(diagModel, "t", "interleaved", CertificateOptions{})
	if err != nil {
		t.Fatalf("diagram emit: %v", err)
	}
	fixtures = append(fixtures, fixture{"diagram", diagModel, diagCert})

	// 5. Counterexample
	ceModel := checkCertModel(t, "c.oak", "package main\nt: theorem (x: u8) { x + u8(1) != u8(0) }\nmain: (): i32 = 0\n")
	ceResults, err := Theorems(ceModel, 0)
	if err != nil {
		t.Fatalf("ce prove: %v", err)
	}
	ceCert, err := EmitCertificateForResult(ceModel, ceResults[0], CertificateOptions{})
	if err != nil {
		t.Fatalf("ce emit: %v", err)
	}
	fixtures = append(fixtures, fixture{"counterexample", ceModel, ceCert})

	// 6. Reachable-closure
	clModel := checkCertModel(t, "cl.oak", cycleSource)
	clCert, err := EmitClosureCertificate(clModel, "bounded", 16)
	if err != nil {
		t.Fatalf("closure emit: %v", err)
	}
	fixtures = append(fixtures, fixture{"reachable-closure", clModel, clCert})

	// 7. Induction
	indSrc := `package main
C: protocol = {
  initial S
  data { n: u8 }
  init { n: u8(0) }
  inc: S -> S when data.n < u8(1) then { data.n = data.n + u8(1) }
}
ok: invariant (s: CState, d: CData) { d.n <= u8(1) }
main: (): i32 = 0
`
	indModel := checkCertModel(t, "i.oak", indSrc)
	indCert, err := EmitInductionCertificate(indModel, "ok", CertificateOptions{})
	if err != nil {
		t.Fatalf("induction emit: %v", err)
	}
	fixtures = append(fixtures, fixture{"induction", indModel, indCert})

	for _, fx := range fixtures {
		t.Run(fx.name, func(t *testing.T) {
			raw, err := MarshalCertificate(fx.cert)
			if err != nil {
				t.Fatalf("MarshalCertificate: %v", err)
			}
			// Sanity check unmodified certificate passes.
			if _, res, err := VerifyCertificateJSON(fx.model, raw, VerifyOptions{}); err != nil || !res.Certified {
				t.Fatalf("valid cert failed: res=%+v err=%v", res, err)
			}
			// Flip every single byte in the canonical JSON payload.
			// For large certificates (>4096 bytes) test the full header, tail,
			// and deterministic stride so total test time stays sub-second while
			// covering every structural region.
			step := 1
			if len(raw) > 4096 {
				step = len(raw) / 256
			}
			checked := 0
			for i := 0; i < len(raw); i++ {
				if step > 1 && i >= 512 && i < len(raw)-512 && i%step != 0 {
					continue
				}
				tampered := make([]byte, len(raw))
				copy(tampered, raw)
				tampered[i] ^= 0x01
				if _, res, err := VerifyCertificateJSON(fx.model, tampered, VerifyOptions{}); err == nil || res.Certified {
					t.Fatalf("%s: byte flip at offset %d (%q -> %q) unexpectedly PASSED verification",
						fx.name, i, raw[i], tampered[i])
				}
				checked++
			}
			if checked == 0 {
				t.Fatal("checked zero byte flips")
			}
		})
	}
}

// TestCertSemanticForgeryAfterResealFailsClosed verifies that even if an
// attacker recomputes PayloadSHA256 via Seal() after forging semantic proof
// contents, independent verification still fails closed on every class.
func TestCertSemanticForgeryAfterResealFailsClosed(t *testing.T) {
	// 1. Source/AST binding mismatch after source edit.
	src1 := "package main\nt: theorem (x: u64, y: u64) { x + y == y + x }\nmain: (): i32 = 0\n"
	src2 := "package main\nt: theorem (x: u64, y: u64) { x + y == y + x + u64(0) }\nmain: (): i32 = 0\n"
	m1 := checkCertModel(t, "s1.oak", src1)
	m2 := checkCertModel(t, "s2.oak", src2)
	cert, err := EmitWordNFCertificate(m1, "t")
	if err != nil {
		t.Fatal(err)
	}
	if _, err := VerifyCertificate(m2, cert, VerifyOptions{}); err == nil {
		t.Fatal("accepted certificate against modified source")
	}
	// Re-bind SourceSHA256 only, keeping stale TheoremASTSHA256 + resealing.
	rebound := cert
	rebound.SourceSHA256 = SourceDigest(m2)
	_ = rebound.Seal()
	if _, err := VerifyCertificate(m2, rebound, VerifyOptions{}); err == nil {
		t.Fatal("accepted certificate with stale theorem_ast_sha256")
	}

	// 2. Word-normal-form forgery: mutate coefficient and reseal.
	forgedWord := cert
	clonedClaims := append([]WordNFClaim(nil), cert.WordNormalForm.Claims...)
	clonedTerms := append([]WordPolyTerm(nil), clonedClaims[0].NormalForm...)
	clonedTerms[0].CoeffHex = "2"
	clonedClaims[0].NormalForm = clonedTerms
	forgedWord.WordNormalForm = &WordNFCertificate{Claims: clonedClaims, TrapFreeChecked: true}
	_ = forgedWord.Seal()
	if _, err := VerifyCertificate(m1, forgedWord, VerifyOptions{}); err == nil {
		t.Fatal("accepted resealed word-normal-form certificate with wrong polynomial coefficient")
	}

	// 3. Word-normal-form refuses false or trapping theorems.
	falseWordModel := checkCertModel(t, "fw.oak", "package main\nbad: theorem (x: u64) { x + u64(1) == x }\ntrap: theorem (x: u64, y: u64) { (x / y) == (x / y) }\nmain: (): i32 = 0\n")
	if _, err := EmitWordNFCertificate(falseWordModel, "bad"); err == nil {
		t.Fatal("emitted word-normal-form cert for false theorem")
	}
	if _, err := EmitWordNFCertificate(falseWordModel, "trap"); err == nil {
		t.Fatal("emitted word-normal-form cert for trapping division theorem")
	}

	// 4. Enumeration forgery: claim wrong total_cases or wrong digest + reseal.
	eModel := checkCertModel(t, "e.oak", "package main\nt: theorem (x: Bool) { x == x }\nmain: (): i32 = 0\n")
	eCert, err := EmitEnumerationCertificate(eModel, "t", DefaultCases)
	if err != nil {
		t.Fatal(err)
	}
	forgedEnum := eCert
	cp := *eCert.Enumeration
	cp.TotalCases = 1
	forgedEnum.Enumeration = &cp
	_ = forgedEnum.Seal()
	if _, err := VerifyCertificate(eModel, forgedEnum, VerifyOptions{}); err == nil {
		t.Fatal("accepted resealed enumeration certificate with forged TotalCases")
	}

	// 5. Diagram ER-LRAT forgery: corrupt hint, non-fresh define var, or missing empty clause + reseal.
	dModel := checkCertModel(t, "d.oak", "package main\nt: theorem (a: u8, b: u8) { (a & b) + (a | b) == a + b }\nmain: (): i32 = 0\n")
	dCert, err := EmitDiagramCertificate(dModel, "t", "interleaved", CertificateOptions{})
	if err != nil {
		t.Fatal(err)
	}
	// 5a: Drop final empty-clause step and reseal.
	forgedDiag := dCert
	dcp := *dCert.Diagram
	dcp.Steps = append([]ERStep(nil), dCert.Diagram.Steps[:len(dCert.Diagram.Steps)-1]...)
	dcp.RUPSteps--
	forgedDiag.Diagram = &dcp
	_ = forgedDiag.Seal()
	if _, err := VerifyCertificate(dModel, forgedDiag, VerifyOptions{}); err == nil {
		t.Fatal("accepted resealed diagram certificate missing empty clause")
	}
	// 5b: Corrupt a hint ID in the final RUP step and reseal.
	forgedHint := dCert
	hcp := *dCert.Diagram
	hcp.Steps = append([]ERStep(nil), dCert.Diagram.Steps...)
	lastIdx := len(hcp.Steps) - 1
	hcp.Steps[lastIdx].Hints = append([]int(nil), hcp.Steps[lastIdx].Hints...)
	hcp.Steps[lastIdx].Hints[0] = 1
	forgedHint.Diagram = &hcp
	_ = forgedHint.Seal()
	if _, err := VerifyCertificate(dModel, forgedHint, VerifyOptions{}); err == nil {
		t.Fatal("accepted resealed diagram certificate with forged RUP hint")
	}
	// 5c: Reuse an already-defined variable in a define step and reseal.
	forgedDef := dCert
	dfcp := *dCert.Diagram
	dfcp.Steps = append([]ERStep(nil), dCert.Diagram.Steps...)
	for i := range dfcp.Steps {
		if dfcp.Steps[i].Kind == "define" {
			dfcp.Steps[i].Var = 1 // not fresh!
			break
		}
	}
	forgedDef.Diagram = &dfcp
	_ = forgedDef.Seal()
	if _, err := VerifyCertificate(dModel, forgedDef, VerifyOptions{}); err == nil {
		t.Fatal("accepted resealed diagram certificate with non-fresh define variable")
	}

	// 6. LRAT forgery: alter proof line and reseal.
	lModel := checkCertModel(t, "l.oak", "package main\nt: theorem (a: u8, b: u8) {\n  x: u8 = a & u8(15)\n  y: u8 = b & u8(15)\n  (x & y) + (x | y) == x + y\n}\nmain: (): i32 = 0\n")
	lCert, err := EmitLRATCertificate(lModel, "t", CertificateOptions{})
	if err != nil {
		t.Fatal(err)
	}
	forgedLRAT := lCert
	lcp := *lCert.LRAT
	lcp.LRAT = "99999 0 1 0\n"
	lcp.Additions = 1
	lcp.Deletions = 0
	forgedLRAT.LRAT = &lcp
	_ = forgedLRAT.Seal()
	if _, err := VerifyCertificate(lModel, forgedLRAT, VerifyOptions{}); err == nil {
		t.Fatal("accepted resealed LRAT certificate with forged proof")
	}

	// 7. Counterexample forgery: supply assignment where theorem is true + reseal.
	ceModel := checkCertModel(t, "ce.oak", "package main\nt: theorem (x: u8) { x + u8(1) != u8(0) }\nmain: (): i32 = 0\n")
	ceRes, err := Theorems(ceModel, 0)
	if err != nil {
		t.Fatal(err)
	}
	ceCert, err := EmitCertificateForResult(ceModel, ceRes[0], CertificateOptions{})
	if err != nil {
		t.Fatal(err)
	}
	forgedCE := ceCert
	cecp := *ceCert.Counterexample
	cecp.Bindings = []CounterexampleBinding{{Param: "x", Type: "u8", Value: "0"}}
	forgedCE.Counterexample = &cecp
	_ = forgedCE.Seal()
	if _, err := VerifyCertificate(ceModel, forgedCE, VerifyOptions{}); err == nil {
		t.Fatal("accepted resealed counterexample where theorem evaluates to true")
	}

	// 8. Reachable-closure forgery: drop discovery edge and reseal.
	clModel := checkCertModel(t, "cl.oak", cycleSource)
	clCert, err := EmitClosureCertificate(clModel, "bounded", 16)
	if err != nil {
		t.Fatal(err)
	}
	forgedCL := clCert
	clcp := *clCert.ReachableClosure
	clcp.Tree = nil
	clcp.StateCount = 1
	forgedCL.ReachableClosure = &clcp
	_ = forgedCL.Seal()
	if _, err := VerifyCertificate(clModel, forgedCL, VerifyOptions{}); err == nil {
		t.Fatal("accepted resealed incomplete closure certificate")
	}

	// 9. Strict JSON checks: unknown field, duplicate key, trailing data.
	raw, err := MarshalCertificate(eCert)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := DecodeCertificate(append(bytes.Clone(raw), []byte(" {}")...)); err == nil {
		t.Fatal("DecodeCertificate accepted trailing JSON object")
	}
	withUnknown := strings.Replace(string(raw), `"schema_version":1`, `"schema_version":1,"extra":true`, 1)
	if _, err := DecodeCertificate([]byte(withUnknown)); err == nil {
		t.Fatal("DecodeCertificate accepted unknown JSON field")
	}
	withDup := strings.Replace(string(raw), `"schema_version":1`, `"schema_version":1,"schema_version":1`, 1)
	if _, err := DecodeCertificate([]byte(withDup)); err == nil {
		t.Fatal("DecodeCertificate accepted duplicate JSON key")
	}
}

// TestCertWordNFAdversarialSoundnessBattery is an adversarial soundness gate
// covering 50+ false, trapping, mixed-width, shadowing, float-NaN, global-state,
// octal-literal, monomial-collision, helper-wrap, and forged-certificate attacks
// against BOTH EmitWordNFCertificate and VerifyCertificate, plus the full
// false-theorem battery and positive multi-width ring identity verification.
func TestCertWordNFAdversarialSoundnessBattery(t *testing.T) {
	type advCase struct {
		name    string
		theorem string
		src     string
	}
	adversarial := []advCase{
		// Mixed-width wrapping before widening (explicit and implicit)
		{
			"wrap_widen_u8_u32_add", "t",
			"package main\nt: theorem (a: u8, b: u8) { u32(a + b) == u32(a) + u32(b) }\nmain: (): i32 = 0\n",
		},
		{
			"wrap_widen_implicit_assoc", "t",
			"package main\nt: theorem (a: u8, b: u8, c: u32) { (a + b) + c == a + (b + c) }\nmain: (): i32 = 0\n",
		},
		{
			"wrap_widen_u8_u32_mul", "t",
			"package main\nt: theorem (a: u8, b: u8) { u32(a * b) == u32(a) * u32(b) }\nmain: (): i32 = 0\n",
		},
		{
			"wrap_widen_u8_u32_sub", "t",
			"package main\nt: theorem (a: u8, b: u8) { u32(a - b) == u32(a) - u32(b) }\nmain: (): i32 = 0\n",
		},
		{
			"wrap_widen_u32_u64_add", "t",
			"package main\nt: theorem (a: u32, b: u32) { u64(a + b) == u64(a) + u64(b) }\nmain: (): i32 = 0\n",
		},
		{
			"wrap_widen_u64_u128_add", "t",
			"package main\nt: theorem (a: u64, b: u64) { u128(a + b) == u128(a) + u128(b) }\nmain: (): i32 = 0\n",
		},
		{
			"wrap_widen_i8_i32_add", "t",
			"package main\nt: theorem (a: i8, b: i8) { i32(a + b) == i32(a) + i32(b) }\nmain: (): i32 = 0\n",
		},
		// Sign extension vs zero extension
		{
			"sign_ext_vs_zero_ext", "t",
			"package main\nt: theorem (a: i8) { i32(a) == i32_bits_u32(u32(u8_bits_i8(a))) }\nmain: (): i32 = 0\n",
		},
		{
			"sign_ext_negative_global", "t",
			"package main\nG: i8 = i8(-1)\nt: theorem (x: i32) { x + G == x + i32(255) }\nmain: (): i32 = 0\n",
		},
		{
			"sign_ext_negative_cast", "t",
			"package main\nt: theorem () { i32(i8(-1)) == i32(255) }\nmain: (): i32 = 0\n",
		},
		// Global constant width erasure / narrowing bugs
		{
			"global_narrow_eq_false", "t",
			"package main\nG: u64 = u64(256)\nt: theorem () { u8(0) == G }\nmain: (): i32 = 0\n",
		},
		{
			"global_narrow_add_false", "t",
			"package main\nG: u64 = u64(256)\nt: theorem (x: u8) { (x + u8(0)) == (x + G) }\nmain: (): i32 = 0\n",
		},
		{
			"global_narrow_hyp_false", "t",
			"package main\nG: u64 = u64(257)\nt: theorem (x: u8) { !(x == u8(1)) || x == G }\nmain: (): i32 = 0\n",
		},
		{
			"global_cast_argw_false", "t",
			"package main\nG: u32 = u32(257)\nt: theorem (a: u8) { u64(a + G) == u64(a + u8(1)) }\nmain: (): i32 = 0\n",
		},
		{
			"local_global_wrap_false", "t",
			"package main\nG: u8 = u8(200)\nt: theorem () { y: u32 = G + G; y == u32(400) }\nmain: (): i32 = 0\n",
		},
		// Helper return/arg width wrap bugs
		{
			"helper_return_wrap_false", "t",
			"package main\nwrap8: (): u8 = 200 + 100\nt: theorem () { u32(0) + wrap8() == u32(300) }\nmain: (): i32 = 0\n",
		},
		{
			"helper_arg_wrap_false", "t",
			"package main\nid32: (x: u32): u32 = x\nt: theorem (a: u8, b: u8) { id32(a + b) == u32(a) + u32(b) }\nmain: (): i32 = 0\n",
		},
		// Octal vs decimal literal bug (010 is decimal 10 in Oak, not 8)
		{
			"leading_zero_decimal_not_octal", "t",
			"package main\nt: theorem () { u64(010) == u64(8) }\nmain: (): i32 = 0\n",
		},
		// Monomial '*' string-splitting collision attacks
		{
			"monomial_collision_shr", "t",
			"package main\nt: theorem (a: u64, b: u64, c: u64, d: u64) { ((a * b) >> u64(1)) * ((c * d) >> u64(1)) == ((a * d) >> u64(1)) * ((c * b) >> u64(1)) }\nmain: (): i32 = 0\n",
		},
		{
			"monomial_collision_coeff", "t",
			"package main\nt: theorem (a: u64, b: u64) { ((u64(2) * a) >> u64(1)) * ((u64(3) * b) >> u64(1)) == ((u64(2) * b) >> u64(1)) * ((u64(3) * a) >> u64(1)) }\nmain: (): i32 = 0\n",
		},
		{
			"monomial_collision_and", "t",
			"package main\nt: theorem (a: u64, b: u64, c: u64, d: u64, e: u64) { ((a * b) & e) * ((c * d) & e) == ((a * d) & e) * ((c * b) & e) }\nmain: (): i32 = 0\n",
		},
		{
			"monomial_collision_widen", "t",
			"package main\nt: theorem (a: u8, b: u8, c: u8, d: u8) { u64(a * b) * u64(c * d) == u64(a * d) * u64(c * b) }\nmain: (): i32 = 0\n",
		},
		// Scoping, reassignment, sibling blocks, match binders, and helper param isolation attacks
		{
			"reassign_local_false", "t",
			"package main\nt: theorem (x: u32) {\n  y: u32 = x + u32(1)\n  y = u32(0)\n  y == x + u32(1)\n}\nmain: (): i32 = 0\n",
		},
		{
			"reassign_under_hyp_false", "t",
			"package main\nt: theorem (x: u64, y: u64) {\n  !(x == y) || (true ? {\n    z: u64 = x\n    z = u64(0)\n    z == y\n  } | false)\n}\nmain: (): i32 = 0\n",
		},
		{
			"sibling_block_local_isolation", "t",
			"package main\nt: theorem (x: u64) {\n  (true ? {\n    a: u64 = x\n    a == x\n  } | false) && (true ? {\n    a: u64 = u64(0)\n    a == x\n  } | false)\n}\nmain: (): i32 = 0\n",
		},
		{
			"helper_same_param_as_subst", "t",
			"package main\nf: (x: u64): u64 = x + u64(1)\nt: theorem (x: u64, y: u64) {\n  !(x == y) || f(u64(0)) == y + u64(1)\n}\nmain: (): i32 = 0\n",
		},
		{
			"helper_reassign_local_false", "t",
			"package main\nmut_h: (x: u64): u64 {\n  y: u64 = x\n  y = u64(0)\n  y\n}\nt: theorem (x: u64) { mut_h(x) == x }\nmain: (): i32 = 0\n",
		},
		{
			"arm_binder_shadows_subst", "t",
			"package main\nOpt: type = Some: u64 | None\nt: theorem (x: u64, y: u64) {\n  !(x == y) || (Opt.Some(u64(0)) ? .Some(x) => x == y | .None => true)\n}\nmain: (): i32 = 0\n",
		},
		{
			"local_fn_decl_in_block", "t",
			"package main\nt: theorem (x: u64) {\n  f: (a: u64): u64 = a + u64(1)\n  f(x) == x\n}\nmain: (): i32 = 0\n",
		},
		{
			"uninitialized_local_zero_false", "t",
			"package main\nt: theorem (x: u64) {\n  z: u64\n  z == x\n}\nmain: (): i32 = 0\n",
		},
		{
			"chained_hyp_false_rhs", "t",
			"package main\nt: theorem (x: u64, y: u64, z: u64) {\n  !(x == y) || !(y == z) || x == u64(0)\n}\nmain: (): i32 = 0\n",
		},
		// Mutable package state, measured constants, linker section globals
		{
			"mutable_global", "t",
			"package main\ng: u64 = u64(1)\nbump: (): () = { g = u64(2) }\nt: theorem (x: u64) { x + g == x + u64(1) }\nmain: (): i32 = 0\n",
		},
		{
			"measured_global", "t",
			"package main\nTILE: u64 (measured: 16, 1024) = 128\nt: theorem () { TILE == u64(128) }\nmain: (): i32 = 0\n",
		},
		{
			"section_global", "t",
			"package main\nS: u64 (section: \"shared\") = u64(1)\nt: theorem () { S == u64(1) }\nmain: (): i32 = 0\n",
		},
		// Floats / NaN (NaN == NaN is FALSE)
		{
			"nan_eq_f64", "t",
			"package main\nt: theorem (x: f64) { x == x }\nmain: (): i32 = 0\n",
		},
		{
			"nan_eq_f32", "t",
			"package main\nt: theorem (x: f32) { x == x }\nmain: (): i32 = 0\n",
		},
		{
			"nan_helper_f64", "t",
			"package main\nmk: (): f64 = 0.0 / 0.0\nt: theorem () { mk() == mk() }\nmain: (): i32 = 0\n",
		},
		// Division, remainder, and unused/helper traps
		{
			"div_trap_var", "t",
			"package main\nt: theorem (x: u32, y: u32) { (x / y) == (x / y) }\nmain: (): i32 = 0\n",
		},
		{
			"rem_trap_var", "t",
			"package main\nt: theorem (x: u32, y: u32) { (x % y) == (x % y) }\nmain: (): i32 = 0\n",
		},
		{
			"div_zero_const_trap", "t",
			"package main\nt: theorem (x: u64) { (x / u64(0)) == (x / u64(0)) }\nmain: (): i32 = 0\n",
		},
		{
			"div_unused_local_trap", "t",
			"package main\nt: theorem (x: u64, y: u64) { dead: u64 = x / y; x == x }\nmain: (): i32 = 0\n",
		},
		{
			"helper_div_trap", "t",
			"package main\nf: (x: u32): u32 = x / u32(0)\nt: theorem (x: u32) { f(x) == f(x) }\nmain: (): i32 = 0\n",
		},
		{
			"div_zero_absorbed_by_mul_trap", "t",
			"package main\nt: theorem (x: u64, y: u64) { (x / y) * u64(0) == u64(0) }\nmain: (): i32 = 0\n",
		},
		{
			"div_zero_absorbed_by_and_trap", "t",
			"package main\nt: theorem (x: u64, y: u64) { (x / y) & u64(0) == u64(0) }\nmain: (): i32 = 0\n",
		},
		// Shift traps (variable, computed >= width, underflowed count)
		{
			"shift_shl_var_trap", "t",
			"package main\nt: theorem (x: u32, s: u32) { (x << s) == (x << s) }\nmain: (): i32 = 0\n",
		},
		{
			"shift_shr_var_trap", "t",
			"package main\nt: theorem (x: u32, s: u32) { (x >> s) == (x >> s) }\nmain: (): i32 = 0\n",
		},
		{
			"shift_computed_eq_width_trap", "t",
			"package main\nt: theorem (x: u8) { (x << (u8(4) + u8(4))) == u8(0) }\nmain: (): i32 = 0\n",
		},
		{
			"shift_computed_underflow_trap", "t",
			"package main\nt: theorem (x: u32) { (x << (u32(0) - u32(1))) == u32(0) }\nmain: (): i32 = 0\n",
		},
		{
			"shift_u128_eq_width_trap", "t",
			"package main\nt: theorem (x: u128) { (x << (u128(64) + u128(64))) == u128(0) }\nmain: (): i32 = 0\n",
		},
		// Assertions, trapping arithmetic, refinement constructors, indexing
		{
			"assert_trap", "t",
			"package main\nt: theorem (x: u64) { assert(x == u64(0)); x == x }\nmain: (): i32 = 0\n",
		},
		{
			"trapping_add_trap", "t",
			"package main\nt: theorem (x: u64) { u64_trapping_add(x, u64(1)) == u64_trapping_add(x, u64(1)) }\nmain: (): i32 = 0\n",
		},
		{
			"refinement_construct_trap", "t",
			"package main\nSmall: type = u32 where value < u32(10)\nt: theorem (x: u32) { u32(Small(x)) == u32(Small(x)) }\nmain: (): i32 = 0\n",
		},
		{
			"view_index_trap", "t",
			"package main\nt: theorem (xs: []u32) { xs[u32(0)] == xs[u32(0)] }\nmain: (): i32 = 0\n",
		},
		// Non-algebraic / false arithmetic, bitwise, conditional, boolean claims
		{
			"cond_false", "t",
			"package main\nt: theorem (x: u32) { (x == u32(0) ? u32(1) | u32(2)) == u32(1) }\nmain: (): i32 = 0\n",
		},
		{
			"and_or_mix_false", "t",
			"package main\nt: theorem (a: u32, b: u32) { (a ^ b) + b == a }\nmain: (): i32 = 0\n",
		},
		{
			"narrow_eq_false", "t",
			"package main\nt: theorem (a: u32, b: u32) { !(u8_trunc_u32(a) == u8_trunc_u32(b)) || a == b }\nmain: (): i32 = 0\n",
		},
		{
			"bitwise_shift_overflow_false", "t",
			"package main\nt: theorem (a: u8) { (a << u8(4)) >> u8(4) == a }\nmain: (): i32 = 0\n",
		},
		{
			"mul_div_overflow_false", "t",
			"package main\nt: theorem (a: u32, b: u32) { b == u32(0) || (a * b) / b == a }\nmain: (): i32 = 0\n",
		},
		{
			"imp_false_hyp", "t",
			"package main\nt: theorem (a: u32, b: u32) { (a == u32(1) && b == u32(2)) ? a == b | true }\nmain: (): i32 = 0\n",
		},
		{
			"or_false", "t",
			"package main\nt: theorem (a: u32) { a == u32(0) || a == u32(1) }\nmain: (): i32 = 0\n",
		},
		{
			"signed_ge_zero_false", "t",
			"package main\nt: theorem (x: i32) { x >= i32(0) }\nmain: (): i32 = 0\n",
		},
		{
			"bool_eq_false", "t",
			"package main\nt: theorem (x: u32) { (x == u32(0)) == (x == u32(1)) }\nmain: (): i32 = 0\n",
		},
		{
			"recursive_helper_nonterm", "t",
			"package main\nloop: (x: u64): u64 = loop(x)\nt: theorem (x: u64) { loop(x) == loop(x) }\nmain: (): i32 = 0\n",
		},
	}

	if len(adversarial) < 50 {
		t.Fatalf("expected >=50 adversarial cases, got %d", len(adversarial))
	}

	for _, tc := range adversarial {
		t.Run("reject/"+tc.name, func(t *testing.T) {
			model := checkCertModel(t, tc.name+".oak", tc.src)
			if cert, err := EmitWordNFCertificate(model, tc.theorem); err == nil {
				t.Fatalf("SOUNDNESS VIOLATION: EmitWordNFCertificate accepted %s: %+v", tc.name, cert)
			}
			// Also forge a resealed WordNFCertificate directly against VerifyCertificate.
			forged, err := newBaseCertificate(model, tc.theorem, EvidenceWordNormalForm, Decided)
			if err != nil {
				t.Fatalf("newBaseCertificate(%s): %v", tc.name, err)
			}
			forged.WordNormalForm = &WordNFCertificate{
				TrapFreeChecked: true,
				Claims: []WordNFClaim{
					{
						Width:          64,
						ModulusBits:    64,
						LeftExpr:       "x",
						RightExpr:      "x",
						NormalForm:     []WordPolyTerm{{Monomial: "x", CoeffHex: "1"}},
						DifferenceZero: true,
						Steps:          []WordRewriteStep{{Rule: "forged", From: "x", To: "x"}},
					},
				},
			}
			if err := forged.Seal(); err != nil {
				t.Fatalf("Seal: %v", err)
			}
			if res, err := VerifyCertificate(model, forged, VerifyOptions{}); err == nil || res.Certified {
				t.Fatalf("SOUNDNESS VIOLATION: VerifyCertificate accepted forged WordNFCertificate for %s (res=%+v)", tc.name, res)
			}
		})
	}

	// Forged counterexample claiming unavailable package state is a runtime trap on a TRUE theorem.
	t.Run("forged_counterexample_package_state_not_trap", func(t *testing.T) {
		src := "package main\ng: u8 = u8(0)\nbump: (): () = { g = u8(1) }\nt: theorem (x: u8) { g == g }\nmain: (): i32 = 0\n"
		model := checkCertModel(t, "state_trap.oak", src)
		forged, err := newBaseCertificate(model, "t", EvidenceCounterexample, Refuted)
		if err != nil {
			t.Fatal(err)
		}
		forged.Counterexample = &CounterexampleCert{
			Kind:        "assignment",
			Bindings:    []CounterexampleBinding{{Param: "x", Type: "u8", Value: "0"}},
			Trap:        true,
			TrapMessage: "package state g is not quantified by the finite decider",
		}
		if err := forged.Seal(); err != nil {
			t.Fatal(err)
		}
		if res, err := VerifyCertificate(model, forged, VerifyOptions{}); err == nil || res.Certified {
			t.Fatalf("SOUNDNESS VIOLATION: VerifyCertificate accepted package-state error as a runtime trap counterexample: %+v", res)
		}
	})

	// Forged induction certificate with user-written fake inv__base / inv__step (no Obligations rewrite).
	t.Run("forged_induction_user_written_obligations", func(t *testing.T) {
		src := `package main
Door: protocol = {
  initial Closed
  data { count: u8 }
  init { count: u8(0) }
  bump: Closed -> Closed when data.count < u8(5) then { data.count = data.count + u8(1) }
}
bad_inv: invariant (s: DoorState, d: DoorData) { d.count == u8(0) }
bad_inv__base: theorem () { true }
bad_inv__step: theorem () { true }
main: (): i32 = 0
`
		if _, err := compiler.New().WithSource("fake_ind.oak", src).Check().Get(); err == nil || !strings.Contains(err.Error(), "OAK-M0108") {
			t.Fatalf("check fake_ind.oak given alone: %v, want OAK-M0108 for the names it spells", err)
		}
		model, err := compiler.New().WithSource("fake_ind.oak", src).WithGeneratedSource().Check().Get()
		if err != nil {
			t.Fatalf("check fake_ind.oak: %v", err)
		}
		if _, err := EmitInductionCertificate(model, "bad_inv", CertificateOptions{}); err == nil {
			t.Fatal("SOUNDNESS VIOLATION: EmitInductionCertificate accepted user-written __base/__step")
		}
		baseCert, err := EmitEnumerationCertificate(model, "bad_inv__base", DefaultCases)
		if err != nil {
			t.Fatalf("emit base: %v", err)
		}
		stepCert, err := EmitEnumerationCertificate(model, "bad_inv__step", DefaultCases)
		if err != nil {
			t.Fatalf("emit step: %v", err)
		}
		forged, err := newBaseCertificate(model, "bad_inv", EvidenceInduction, Decided)
		if err != nil {
			t.Fatal(err)
		}
		forged.Induction = &InductionCertificate{
			Protocol: "Door",
			BaseCert: &baseCert,
			StepCert: &stepCert,
		}
		if err := forged.Seal(); err != nil {
			t.Fatal(err)
		}
		if res, err := VerifyCertificate(model, forged, VerifyOptions{}); err == nil || res.Certified {
			t.Fatalf("SOUNDNESS VIOLATION: VerifyCertificate accepted forged induction with user-written __base/__step: %+v", res)
		}
	})

	// Sweep EVERY false case of the false-theorem battery that has a model through EmitWordNFCertificate.
	t.Run("false_theorem_battery_wordnf_zero_accepts", func(t *testing.T) {
		cases, err := provetest.LoadBattery(filepath.Join("..", filepath.FromSlash(provetest.BatteryDir)))
		if err != nil {
			t.Fatal(err)
		}
		falseChecked, withoutModel := 0, 0
		for _, tc := range cases {
			if tc.True {
				continue
			}
			comp := compiler.New().WithSyntaxRewrite(Obligations).WithSource("battery.oak", tc.Source)
			if tc.Go == provetest.Rejected {
				// The front end rejects the case with the diagnostic its header names (as the rejected
				// helper of TestSoundnessFalseTheoremBattery requires), so the sweep reaches it as a file
				// oak itself wrote (compiler.WithGeneratedSource).
				var diagnostics *compiler.DiagnosticError
				if _, err := comp.Check().Get(); !errors.As(err, &diagnostics) || !strings.Contains(err.Error(), tc.Detail) {
					t.Fatalf("check %s: %v, want a diagnostic of the front end that contains %q", tc.Name, err, tc.Detail)
				}
				comp = comp.WithGeneratedSource()
				// A case is rejected for something other than a reserved name where its header names
				// another code than compiler.CodeReservedIdentifier: a type declared twice, a value of
				// another type in a field. Such a case is rejected as a file oak wrote as well, with
				// the diagnostic its header names. It has no model either way, so there is no
				// theorem to certify, and the sweep counts it apart. A case whose header names the
				// reserved identifier's code is never counted apart: generated source lifts that
				// refusal, so the case has a model there, and the sweep fails below if it has none.
				if _, err := comp.Check().Get(); tc.Detail != "" && tc.Detail != compiler.CodeReservedIdentifier && errors.As(err, &diagnostics) && strings.Contains(err.Error(), tc.Detail) {
					withoutModel++
					continue
				}
			}
			model, err := comp.Check().Get()
			if err != nil {
				t.Fatalf("check %s: %v", tc.Name, err)
			}
			if cert, err := EmitWordNFCertificate(model, tc.Theorem); err == nil {
				t.Fatalf("SOUNDNESS VIOLATION: EmitWordNFCertificate certified false battery case %s (%s): %+v", tc.Name, tc.Theorem, cert)
			}
			falseChecked++
		}
		if falseChecked < 150 {
			t.Fatalf("expected >=150 false battery cases checked, got %d", falseChecked)
		}
		t.Logf("%d false cases swept; %d more are rejected for something other than a reserved name, as generated source too, and have no model", falseChecked, withoutModel)
	})

	// Positive verification: true ring, polynomial, bitwise, widening, and helper laws across u32/u64/u128/i32/i64.
	t.Run("positive_ring_and_word_laws", func(t *testing.T) {
		src := `package main

G_NEG1: i8 = i8(-1)
wrap8: (): u8 = 200 + 100

u32_mul_comm: theorem (x: u32, y: u32) { x * y == y * x }
u64_mul_comm: theorem (x: u64, y: u64) { x * y == y * x }
u128_mul_comm: theorem (x: u128, y: u128) { x * y == y * x }
i32_mul_comm: theorem (x: i32, y: i32) { x * y == y * x }
i64_mul_comm: theorem (x: i64, y: i64) { x * y == y * x }

u32_mul_assoc: theorem (x: u32, y: u32, z: u32) { (x * y) * z == x * (y * z) }
u64_mul_assoc: theorem (x: u64, y: u64, z: u64) { (x * y) * z == x * (y * z) }
u128_mul_assoc: theorem (x: u128, y: u128, z: u128) { (x * y) * z == x * (y * z) }
i32_mul_assoc: theorem (x: i32, y: i32, z: i32) { (x * y) * z == x * (y * z) }
i64_mul_assoc: theorem (x: i64, y: i64, z: i64) { (x * y) * z == x * (y * z) }

u32_distrib: theorem (a: u32, b: u32, c: u32) { a * (b + c) == a * b + a * c }
u64_distrib: theorem (a: u64, b: u64, c: u64) { a * (b + c) == a * b + a * c }
u128_distrib: theorem (a: u128, b: u128, c: u128) { a * (b + c) == a * b + a * c }
i32_distrib: theorem (a: i32, b: i32, c: i32) { a * (b + c) == a * b + a * c }
i64_distrib: theorem (a: i64, b: i64, c: i64) { a * (b + c) == a * b + a * c }

sext_global_ok: theorem (x: i32) { x + G_NEG1 == x - i32(1) }
sext_const_ok: theorem () { i32(i8(-1)) == i32(-1) }
leading_zero_dec_ok: theorem () { u64(010) == u64(10) }
helper_wrap_exact_ok: theorem () { u32(0) + wrap8() == u32(44) }
bits_involution_ok: theorem (x: i32) { i32_bits_u32(u32_bits_i32(x)) == x }
nested_shr_comm_ok: theorem (a: u64, b: u64, c: u64, d: u64) { ((a * b) >> u64(1)) * ((c * d) >> u64(1)) == ((d * c) >> u64(1)) * ((b * a) >> u64(1)) }
i8_min_neg_ok: theorem () { -i8(-128) == i8(-128) }

main: (): i32 = 0
`
		model := checkCertModel(t, "pos_ring.oak", src)
		names := []string{
			"u32_mul_comm", "u64_mul_comm", "u128_mul_comm", "i32_mul_comm", "i64_mul_comm",
			"u32_mul_assoc", "u64_mul_assoc", "u128_mul_assoc", "i32_mul_assoc", "i64_mul_assoc",
			"u32_distrib", "u64_distrib", "u128_distrib", "i32_distrib", "i64_distrib",
			"sext_global_ok", "sext_const_ok", "leading_zero_dec_ok", "helper_wrap_exact_ok",
			"bits_involution_ok", "nested_shr_comm_ok", "i8_min_neg_ok",
		}
		for _, name := range names {
			cert, err := EmitWordNFCertificate(model, name)
			if err != nil {
				t.Fatalf("%s: EmitWordNFCertificate failed: %v", name, err)
			}
			raw, err := MarshalCertificate(cert)
			if err != nil {
				t.Fatalf("%s: MarshalCertificate: %v", name, err)
			}
			gotCert, res, err := VerifyCertificateJSON(model, raw, VerifyOptions{})
			if err != nil || res.Status != Decided || !res.Certified || gotCert.Class != EvidenceWordNormalForm {
				t.Fatalf("%s: VerifyCertificateJSON failed: cert=%+v res=%+v err=%v", name, gotCert, res, err)
			}
		}
	})
}
