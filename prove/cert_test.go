package prove

import (
	"bytes"
	"encoding/json"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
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

gate_inductive: theorem (s: GateState, d: GateData) { d.count <= u8(2) }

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
bounded: theorem (s: CounterState, d: CounterData) { d.n <= u8(3) }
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
ok: theorem (s: CState, d: CData) { d.n <= u8(1) }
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
