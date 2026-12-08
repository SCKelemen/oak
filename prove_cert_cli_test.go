package main

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/prove"
)

func TestProveCertCLIRequireCertificate(t *testing.T) {
	dir := t.TempDir()

	// 1. All certifiable theorems across enumeration, word-normal-form, diagram,
	//    induction, and reachable-closure -> exit 0 and every row certified.
	certifiablePath := filepath.Join(dir, "certifiable.oak")
	certifiableSrc := strings.Join([]string{
		"package main",
		"",
		"enum_ok: theorem (x: u8) { (x ^ u8(85)) ^ u8(85) == x }",
		"word_ok: theorem (a: u64, b: u64) { (a + b) * (a - b) == a * a - b * b }",
		"diag_ok: theorem (x: u32, y: u32) { (x & y) + (x | y) == x + y }",
		"",
		"Door: protocol = {",
		"  initial Closed",
		"  data { count: u8 }",
		"  init { count: u8(0) }",
		"  inc: Closed -> Closed when data.count < u8(2) then { data.count = data.count + u8(1) }",
		"  open: Closed -> Open when data.count == u8(2)",
		"  fair inc",
		"  fair open",
		"  eventually Open",
		"}",
		"",
		"door_ok: invariant (s: DoorState, d: DoorData) { d.count <= u8(2) }",
		"",
		"main: (): i32 = 0",
		"",
	}, "\n")
	if err := os.WriteFile(certifiablePath, []byte(certifiableSrc), 0o644); err != nil {
		t.Fatal(err)
	}

	code, out := oak(t, "prove", "--solver", "go", "--require", "certificate", "--json", certifiablePath)
	if code != 0 {
		t.Fatalf("--require certificate on certifiable file: exit=%d, want 0\n%s", code, out)
	}
	var report prove.JSONReport
	if err := json.Unmarshal([]byte(out), &report); err != nil {
		t.Fatalf("invalid JSON report: %v\n%s", err, out)
	}
	if report.Summary.Decided != 7 || report.Summary.Certified != 7 {
		t.Fatalf("unexpected summary: %+v\n%s", report.Summary, out)
	}
	byName := map[string]prove.JSONVerdict{}
	for _, v := range report.Verdicts {
		byName[v.Name] = v
	}
	wantClasses := map[string]prove.EvidenceClass{
		"enum_ok":    prove.EvidenceEnumeration,
		"word_ok":    prove.EvidenceWordNormalForm,
		"diag_ok":    prove.EvidenceDiagram,
		"door_ok":    prove.EvidenceInduction,
		"door_live1": prove.EvidenceReachableClosure,
	}
	for name, wantClass := range wantClasses {
		v, ok := byName[name]
		if !ok {
			t.Fatalf("missing verdict %q in %+v", name, report.Verdicts)
		}
		if v.Status != prove.Decided || !v.Certified || v.EvidenceClass != wantClass {
			t.Errorf("%s: got (status=%s, class=%s, certified=%v), want (decided, %s, true)",
				name, v.Status, v.EvidenceClass, v.Certified, wantClass)
		}
	}

	// Plain text mode also exits 0 under --require certificate.
	if code, out := oak(t, "prove", "--solver", "go", "--require", "certificate", certifiablePath); code != 0 {
		t.Fatalf("text --require certificate exit=%d, want 0\n%s", code, out)
	}

	// Default --require none exits 0 and still populates evidence_class in JSON.
	code, out = oak(t, "prove", "--solver", "go", "--require", "none", "--json", certifiablePath)
	if code != 0 {
		t.Fatalf("--require none exit=%d, want 0\n%s", code, out)
	}
	var plainReport prove.JSONReport
	if err := json.Unmarshal([]byte(out), &plainReport); err != nil {
		t.Fatalf("unmarshal plain report: %v", err)
	}
	for _, v := range plainReport.Verdicts {
		if !prove.ValidEvidenceClass(v.EvidenceClass) || v.EvidenceClass == prove.EvidenceNone {
			t.Errorf("plain --json %s: unexpected evidence_class %q", v.Name, v.EvidenceClass)
		}
		if v.Certified {
			t.Errorf("plain --json %s: expected certified=false without --require certificate", v.Name)
		}
	}

	// 2. Uncertified decided theorem (u128 BDD inequality without CNF):
	//    passes without --require certificate, FAILS with exit 1 under --require certificate.
	uncertPath := filepath.Join(dir, "uncertified_u128.oak")
	uncertSrc := strings.Join([]string{
		"package main",
		"u128_order: theorem (x: u128, y: u128) { (x < y) || (y <= x) }",
		"main: (): i32 = 0",
		"",
	}, "\n")
	if err := os.WriteFile(uncertPath, []byte(uncertSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	if code, out := oak(t, "prove", "--solver", "go", uncertPath); code != 0 {
		t.Fatalf("u128_order without --require: exit=%d, want 0\n%s", code, out)
	}
	code, out = oak(t, "prove", "--solver", "go", "--require", "certificate", "--json", uncertPath)
	if code != 1 {
		t.Fatalf("u128_order with --require certificate: exit=%d, want 1\n%s", code, out)
	}
	// oak() combines stdout+stderr; locate the JSON object starting with '{'.
	jsonStart := strings.IndexByte(out, '{')
	if jsonStart < 0 {
		t.Fatalf("expected JSON report in output:\n%s", out)
	}
	if !strings.Contains(out[:jsonStart], "--require certificate") && !strings.Contains(out, "--require certificate") {
		t.Fatalf("expected explicit --require certificate reason in output:\n%s", out)
	}
	var uncertReport prove.JSONReport
	if err := json.Unmarshal([]byte(out[jsonStart:]), &uncertReport); err != nil {
		t.Fatalf("unmarshal uncertified report: %v\n%s", err, out)
	}
	if len(uncertReport.Verdicts) != 1 || uncertReport.Verdicts[0].Status != prove.Decided || uncertReport.Verdicts[0].Certified {
		t.Fatalf("expected decided+uncertified verdict, got %+v", uncertReport.Verdicts)
	}

	// 3. Refuted and open theorems -> exit 1 with accurate evidence_class + certified.
	badPath := filepath.Join(dir, "refuted_open.oak")
	badSrc := strings.Join([]string{
		"package main",
		"loops_forever: (x: u32): u32 = x == u32(0) ? u32(0) | loops_forever(x - u32(1))",
		"bad_thm: theorem (x: u8) { x + u8(1) != u8(0) }",
		"open_thm: theorem (x: u32) { loops_forever(x) == u32(0) }",
		"main: (): i32 = 0",
		"",
	}, "\n")
	if err := os.WriteFile(badPath, []byte(badSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	code, out = oak(t, "prove", "--solver", "go", "--require", "certificate", "--json", badPath)
	if code != 1 {
		t.Fatalf("refuted/open under --require certificate: exit=%d, want 1\n%s", code, out)
	}
	var badReport prove.JSONReport
	if err := json.Unmarshal([]byte(out), &badReport); err != nil {
		t.Fatalf("unmarshal badReport: %v\n%s", err, out)
	}
	badByName := map[string]prove.JSONVerdict{}
	for _, v := range badReport.Verdicts {
		badByName[v.Name] = v
	}
	if v := badByName["bad_thm"]; v.Status != prove.Refuted || v.EvidenceClass != prove.EvidenceCounterexample || !v.Certified {
		t.Fatalf("bad_thm = %+v, want refuted/counterexample/certified=true", v)
	}
	if v := badByName["open_thm"]; v.Status != prove.Open || v.EvidenceClass != prove.EvidenceNone || v.Certified {
		t.Fatalf("open_thm = %+v, want open/none/certified=false", v)
	}

	// 4. Usage errors: invalid --require value and --require certificate --solver self.
	if code, _ := oak(t, "prove", "--require", "bogus", certifiablePath); code != 2 {
		t.Fatalf("--require bogus exit=%d, want 2", code)
	}
	if code, _ := oak(t, "prove", "--require", "certificate", "--solver", "self", certifiablePath); code != 2 {
		t.Fatalf("--require certificate --solver self exit=%d, want 2", code)
	}
}

func TestProveCertCLIDefaultAndSAT(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "bit_laws.oak")
	src := strings.Join([]string{
		"package main",
		"add_and_or: theorem (a: u16, b: u16) { (a & b) + (a | b) == a + b }",
		"ring_mul: theorem (a: u64, b: u64) { a * b == b * a }",
		"main: (): i32 = 0",
		"",
	}, "\n")
	if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}

	// Default solver (oak) with --require certificate --json.
	code, out := oak(t, "prove", "--require", "certificate", "--json", path)
	if code != 0 {
		t.Fatalf("default solver --require certificate exit=%d, want 0\n%s", code, out)
	}
	var oakReport prove.JSONReport
	if err := json.Unmarshal([]byte(out), &oakReport); err != nil {
		t.Fatalf("unmarshal oak report: %v\n%s", err, out)
	}
	if oakReport.Summary.Decided != 2 || oakReport.Summary.Certified != 2 {
		t.Fatalf("oak summary = %+v\n%s", oakReport.Summary, out)
	}

	// --solver sat with --require certificate --json exercises LRAT certification
	// dual-checked by internal/lrat (Go) and prove/solver/lrat.oak (Oak).
	satPath := filepath.Join(dir, "sat_law.oak")
	satSrc := strings.Join([]string{
		"package main",
		"add_and_or_8: theorem (a: u8, b: u8) {",
		"  x: u8 = a & u8(15)",
		"  y: u8 = b & u8(15)",
		"  (x & y) + (x | y) == x + y",
		"}",
		"main: (): i32 = 0",
		"",
	}, "\n")
	if err := os.WriteFile(satPath, []byte(satSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	code, out = oak(t, "prove", "--solver", "sat", "--require", "certificate", "--json", satPath)
	if code != 0 {
		t.Fatalf("--solver sat --require certificate exit=%d, want 0\n%s", code, out)
	}
	var satReport prove.JSONReport
	if err := json.Unmarshal([]byte(out), &satReport); err != nil {
		t.Fatalf("unmarshal sat report: %v\n%s", err, out)
	}
	if len(satReport.Verdicts) != 1 || satReport.Verdicts[0].Status != prove.Decided ||
		satReport.Verdicts[0].EvidenceClass != prove.EvidenceLRATCertificate || !satReport.Verdicts[0].Certified {
		t.Fatalf("sat verdict = %+v, want decided/lrat-certificate/certified=true\n%s", satReport.Verdicts, out)
	}
}
