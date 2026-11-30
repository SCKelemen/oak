package main

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/prove"
)

func TestProveJSONDecidedRefutedOpenAndExitCodes(t *testing.T) {
	dir := t.TempDir()

	// 1. All decided -> exit 0, valid structured JSON with spans.
	allDecidedPath := filepath.Join(dir, "decided.oak")
	allDecidedSrc := strings.Join([]string{
		"package main",
		"",
		"wraps: theorem (x: u8) { x + u8(0) == x }",
		"wide_xor: theorem (x: u32, y: u32) { (x ^ y) ^ y == x }",
		"main: (): i32 = 0",
		"",
	}, "\n")
	if err := os.WriteFile(allDecidedPath, []byte(allDecidedSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	code, out := oak(t, "prove", "--json", "--solver", "go", allDecidedPath)
	if code != 0 {
		t.Fatalf("all-decided exit = %d, want 0\n%s", code, out)
	}
	var decidedReport prove.JSONReport
	if err := json.Unmarshal([]byte(out), &decidedReport); err != nil {
		t.Fatalf("invalid JSON for all-decided: %v\n%s", err, out)
	}
	if decidedReport.SchemaVersion != prove.JSONSchemaVersion {
		t.Fatalf("schema_version = %d, want %d", decidedReport.SchemaVersion, prove.JSONSchemaVersion)
	}
	if decidedReport.Summary.Total != 2 || decidedReport.Summary.Decided != 2 || decidedReport.Summary.Refuted != 0 || decidedReport.Summary.Open != 0 {
		t.Fatalf("summary = %+v", decidedReport.Summary)
	}
	if len(decidedReport.Verdicts) != 2 || decidedReport.Verdicts[0].Name != "wraps" || decidedReport.Verdicts[0].Line != 3 || decidedReport.Verdicts[0].Column != 1 {
		t.Fatalf("verdicts = %+v", decidedReport.Verdicts)
	}
	if decidedReport.Verdicts[0].File != allDecidedPath {
		t.Fatalf("file = %q, want %q", decidedReport.Verdicts[0].File, allDecidedPath)
	}

	// Deterministic across repeated runs.
	code2, out2 := oak(t, "prove", "--json", "--solver", "go", allDecidedPath)
	if code2 != 0 || out != out2 {
		t.Fatalf("output not deterministic (code=%d):\n%s\nvs\n%s", code2, out, out2)
	}

	// 2. Mixed decided, refuted (with counterexample), and open -> exit 1.
	mixedPath := filepath.Join(dir, "mixed.oak")
	mixedSrc := strings.Join([]string{
		"package main",
		"",
		"loops_forever: (x: u32): u32 = x == u32(0) ? u32(0) | loops_forever(x - u32(1))",
		"",
		"add_commutes: theorem (x: u8, y: u8) { x + y == y + x }",
		"never_zero: theorem (x: u8) { x + u8(1) != u8(0) }",
		"open_rec: theorem (x: u32) { loops_forever(x) == u32(0) }",
		"",
		"main: (): i32 = 0",
		"",
	}, "\n")
	if err := os.WriteFile(mixedPath, []byte(mixedSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	code, out = oak(t, "prove", "--json", "--solver", "go", mixedPath)
	if code != 1 {
		t.Fatalf("mixed exit = %d, want 1\n%s", code, out)
	}
	var mixedReport prove.JSONReport
	if err := json.Unmarshal([]byte(out), &mixedReport); err != nil {
		t.Fatalf("invalid JSON for mixed: %v\n%s", err, out)
	}
	if mixedReport.Summary.Total != 3 || mixedReport.Summary.Decided != 1 || mixedReport.Summary.Refuted != 1 || mixedReport.Summary.Open != 1 {
		t.Fatalf("mixed summary = %+v", mixedReport.Summary)
	}
	byName := map[string]prove.JSONVerdict{}
	for _, v := range mixedReport.Verdicts {
		byName[v.Name] = v
	}
	if v := byName["add_commutes"]; v.Status != prove.Decided || v.Line != 5 || v.Column != 1 {
		t.Fatalf("add_commutes = %+v", v)
	}
	if v := byName["never_zero"]; v.Status != prove.Refuted || v.Line != 6 || v.Column != 1 || v.Counterexample["x"] != "255" {
		t.Fatalf("never_zero = %+v, want refuted with counterexample x=255 at line 6:1", v)
	}
	if v := byName["open_rec"]; v.Status != prove.Open || v.Line != 7 || v.Column != 1 || v.Detail == "" {
		t.Fatalf("open_rec = %+v, want open with reason at line 7:1", v)
	}

	// 3. No theorems -> exit 0 with valid empty JSON array.
	emptyPath := filepath.Join(dir, "empty.oak")
	if err := os.WriteFile(emptyPath, []byte("package main\n\nmain: (): i32 = 0\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	code, out = oak(t, "prove", "--json", "--solver", "go", emptyPath)
	if code != 0 {
		t.Fatalf("empty exit = %d, want 0\n%s", code, out)
	}
	var emptyReport prove.JSONReport
	if err := json.Unmarshal([]byte(out), &emptyReport); err != nil {
		t.Fatalf("invalid JSON for empty: %v\n%s", err, out)
	}
	if emptyReport.SchemaVersion != prove.JSONSchemaVersion || emptyReport.Summary.Total != 0 || emptyReport.Verdicts == nil || len(emptyReport.Verdicts) != 0 {
		t.Fatalf("empty report = %+v", emptyReport)
	}

	// 4. Compilation error and usage error -> exit 2.
	brokenPath := filepath.Join(dir, "broken.oak")
	if err := os.WriteFile(brokenPath, []byte("package main\n\nmain: (): i32 = true\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if code, _ := oak(t, "prove", "--json", "--solver", "go", brokenPath); code != 2 {
		t.Fatalf("broken compile exit = %d, want 2", code)
	}
	if code, _ := oak(t, "prove", "--json", "--solver", "self", allDecidedPath); code != 2 {
		t.Fatalf("--json --solver self exit = %d, want 2", code)
	}
}
