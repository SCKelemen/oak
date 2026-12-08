package prove

import (
	"bytes"
	"context"
	"encoding/json"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/compiler"
)

func TestResultLocationsSingleFileAndProtocols(t *testing.T) {
	src := strings.Join([]string{
		"package main", // line 1
		"",
		"loops_forever: (x: u32): u32 = x == u32(0) ? u32(0) | loops_forever(x - u32(1))", // line 3
		"",
		"add_commutes: theorem (x: u8, y: u8) { x + y == y + x }",   // line 5
		"never_zero: theorem (x: u8) { x + u8(1) != u8(0) }",        // line 6
		"open_rec: theorem (x: u32) { loops_forever(x) == u32(0) }", // line 7
		"",
		"Door: protocol = {", // line 9
		"  initial Closed",
		"  data { count: u8 }",
		"  init { count: u8(0) }",
		"  open: Closed -> Open when data.count == u8(0) then { data.count = u8(1) }", // line 13
		"  open: Closed -> Open when data.count < u8(2) then { data.count = u8(2) }",  // line 14
		"  close: Open -> Closed",
		"  fair open",
		"  eventually Open", // line 17
		"}",
		"",
		"door_bounded: invariant (s: DoorState, d: DoorData) { d.count <= u8(2) }", // line 20
		"",
		"Pair: type = { v: u8 }",
		"operator(+) pair_add: (a: Pair, b: Pair): Pair laws { commutative } = Pair{ v: a.v + b.v }", // line 23
		"",
		"main: (): i32 = 0",
		"",
	}, "\n")

	model, err := compiler.New().WithSyntaxRewrite(Obligations).WithSource("laws.oak", src).Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}
	results, err := Theorems(model, 0)
	if err != nil {
		t.Fatalf("Theorems failed: %v", err)
	}
	byName := map[string]Result{}
	for _, r := range results {
		byName[r.Name] = r
	}

	checks := []struct {
		name     string
		status   Status
		wantLine int
		wantCol  int
	}{
		{"add_commutes", Decided, 5, 1},
		{"never_zero", Refuted, 6, 1},
		{"open_rec", Open, 7, 1},
		{"door_bounded", Decided, 20, 1},
		{"door_live1", Decided, 17, 3},
		{"law_pair_add_commutative", Decided, 23, 13},
	}
	for _, tc := range checks {
		r, ok := byName[tc.name]
		if !ok {
			t.Fatalf("missing result %q in %+v", tc.name, results)
		}
		if r.Status != tc.status {
			t.Errorf("%s: status = %s (%s), want %s", tc.name, r.Status, r.Detail, tc.status)
		}
		if r.File != "laws.oak" {
			t.Errorf("%s: File = %q, want laws.oak", tc.name, r.File)
		}
		if r.Line != tc.wantLine || r.Column != tc.wantCol {
			t.Errorf("%s: loc = %d:%d, want %d:%d", tc.name, r.Line, r.Column, tc.wantLine, tc.wantCol)
		}
		if r.EndLine < r.Line || (r.EndLine == r.Line && r.EndColumn <= r.Column) {
			t.Errorf("%s: invalid end location %d:%d for start %d:%d", tc.name, r.EndLine, r.EndColumn, r.Line, r.Column)
		}
	}

	// Guard exclusivity advisory row should also carry a valid location inside Door.
	foundAdvisory := false
	for _, r := range results {
		if r.Advisory {
			foundAdvisory = true
			if r.File != "laws.oak" || r.Line != 13 {
				t.Errorf("advisory %q: loc = %s:%d:%d, want laws.oak:13:*", r.Name, r.File, r.Line, r.Column)
			}
		}
	}
	if !foundAdvisory {
		t.Fatalf("expected guard-exclusivity advisory row in %+v", results)
	}
}

func TestResultLocationsMultiFilePackage(t *testing.T) {
	dir := t.TempDir()
	write := func(name, body string) string {
		p := filepath.Join(dir, name)
		if err := os.WriteFile(p, []byte(body), 0o644); err != nil {
			t.Fatal(err)
		}
		return p
	}
	write("oak.mod", "module example.com/proveloc\n")
	write("a.oak", "package main\n\nfirst_thm: theorem (x: u8) { x == x }\nmain: (): i32 = 0\n")
	write("b.oak", "package main\n\n\nsecond_thm: theorem (x: u8) { x + u8(1) != u8(0) }\n")

	model, err := compiler.New().WithPackageDir(dir).WithSyntaxRewrite(Obligations).Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}
	results, err := TheoremsWithContext(context.Background(), model, 0)
	if err != nil {
		t.Fatalf("TheoremsWithContext failed: %v", err)
	}
	byName := map[string]Result{}
	for _, r := range results {
		byName[r.Name] = r
	}
	if r := byName["first_thm"]; r.Status != Decided || !strings.HasSuffix(r.File, "a.oak") || r.Line != 3 || r.Column != 1 {
		t.Fatalf("first_thm = %+v, want decided at a.oak:3:1", r)
	}
	if r := byName["second_thm"]; r.Status != Refuted || !strings.HasSuffix(r.File, "b.oak") || r.Line != 4 || r.Column != 1 {
		t.Fatalf("second_thm = %+v, want refuted at b.oak:4:1", r)
	}
}

func TestParseCounterexample(t *testing.T) {
	cases := []struct {
		name   string
		detail string
		want   map[string]string
	}{
		{
			name:   "interpreter spaces",
			detail: "counterexample x = 255, y = 255",
			want:   map[string]string{"x": "255", "y": "255"},
		},
		{
			name:   "bit-level compact",
			detail: "counterexample x=4294967295",
			want:   map[string]string{"x": "4294967295"},
		},
		{
			name:   "signed negative and float",
			detail: "counterexample b=-2, f=0x1.8p+00",
			want:   map[string]string{"b": "-2", "f": "0x1.8p+00"},
		},
		{
			name:   "nan with oak solver suffix and crosscheck",
			detail: "counterexample x=NaN(0x7fc00000) (lowered and decided in Oak); the Go lowering and decider agree (12 nodes)",
			want:   map[string]string{"x": "NaN(0x7fc00000)"},
		},
		{
			name:   "enumerated in oak suffix",
			detail: "counterexample x = 255 (enumerated in Oak); the Go interpreter agrees",
			want:   map[string]string{"x": "255"},
		},
		{
			name:   "record with internal commas",
			detail: "counterexample f = {alpha: true, beta: true, gamma: true}, n = 3",
			want:   map[string]string{"f": "{alpha: true, beta: true, gamma: true}", "n": "3"},
		},
		{
			name:   "qualified enum variants",
			detail: "counterexample a = A.Busy, b = B.Busy",
			want:   map[string]string{"a": "A.Busy", "b": "B.Busy"},
		},
		{
			name:   "trap refutation with parameter",
			detail: "the body traps at x=0x1.8p+00 (lowered and decided in Oak)",
			want:   map[string]string{"x": "0x1.8p+00"},
		},
		{
			name:   "trap refutation without parameters",
			detail: "the body traps",
			want:   nil,
		},
		{
			name:   "no parameters",
			detail: "counterexample (no parameters)",
			want:   nil,
		},
		{
			name:   "non counterexample detail",
			detail: "all 65536 cases",
			want:   nil,
		},
		{
			name:   "liveness prose not misparsed",
			detail: "eventually Yielded: counterexample with no fairness declared: from Running",
			want:   nil,
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got := ParseCounterexample(tc.detail)
			if !reflect.DeepEqual(got, tc.want) {
				t.Fatalf("ParseCounterexample(%q) = %#v, want %#v", tc.detail, got, tc.want)
			}
		})
	}
}

func TestFormatJSONDeterministicAndSchema(t *testing.T) {
	src := strings.Join([]string{
		"loops_forever: (x: u32): u32 = x == u32(0) ? u32(0) | loops_forever(x - u32(1))",
		"wraps: theorem (x: u8) { x + u8(0) == x }",
		"never_zero: theorem (x: u8) { x + u8(1) != u8(0) }",
		"wide_decided: theorem (x: u32) { (x ^ u32(1)) ^ u32(1) == x }",
		"open_rec: theorem (x: u32) { loops_forever(x) == u32(0) }",
		"main: (): i32 = 0",
		"",
	}, "\n")
	model := check(t, src)
	results, err := TheoremsWithContext(context.Background(), model, 0)
	if err != nil {
		t.Fatalf("TheoremsWithContext: %v", err)
	}

	first, err := FormatJSON(results)
	if err != nil {
		t.Fatalf("FormatJSON: %v", err)
	}
	second, err := FormatJSON(results)
	if err != nil {
		t.Fatalf("FormatJSON (second): %v", err)
	}
	if !bytes.Equal(first, second) {
		t.Fatalf("FormatJSON must be deterministic:\n%s\nvs\n%s", first, second)
	}

	var report JSONReport
	if err := json.Unmarshal(first, &report); err != nil {
		t.Fatalf("unmarshal report: %v\n%s", err, first)
	}
	if report.SchemaVersion != JSONSchemaVersion {
		t.Fatalf("schema_version = %d, want %d", report.SchemaVersion, JSONSchemaVersion)
	}
	if report.Summary.Total != 4 || report.Summary.Decided != 2 || report.Summary.Refuted != 1 || report.Summary.Open != 1 {
		t.Fatalf("unexpected summary: %+v", report.Summary)
	}
	byName := map[string]JSONVerdict{}
	for _, v := range report.Verdicts {
		byName[v.Name] = v
	}

	if v := byName["wraps"]; v.Status != Decided || v.Line != 2 || v.Column != 1 || v.Counterexample != nil {
		t.Fatalf("wraps verdict = %+v", v)
	}
	if v := byName["never_zero"]; v.Status != Refuted || v.Line != 3 || v.Column != 1 || v.Counterexample["x"] != "255" {
		t.Fatalf("never_zero verdict = %+v", v)
	}
	if v := byName["open_rec"]; v.Status != Open || v.Line != 5 || v.Column != 1 || v.Counterexample != nil {
		t.Fatalf("open_rec verdict = %+v", v)
	}

	// Empty results must serialize verdicts as an empty JSON array, not null.
	emptyJSON, err := FormatJSON(nil)
	if err != nil {
		t.Fatalf("FormatJSON(nil): %v", err)
	}
	if !strings.Contains(string(emptyJSON), `"verdicts": []`) {
		t.Fatalf("empty FormatJSON must contain empty verdicts array:\n%s", emptyJSON)
	}
}

func TestTheoremsWithContextCancellation(t *testing.T) {
	src := `
add_commutes: theorem (x: u8, y: u8) { x + y == y + x }
never_zero: theorem (x: u8) { x + u8(1) != u8(0) }
main: (): i32 = 0
`
	model := check(t, src)

	// 1. Pre-cancelled context must return promptly with all theorems marked
	// open ("cancelled"), never decided or refuted.
	cancelledCtx, cancel := context.WithCancel(context.Background())
	cancel()

	start := time.Now()
	results, err := TheoremsWithContext(cancelledCtx, model, 0)
	elapsed := time.Since(start)
	if err != nil {
		t.Fatalf("TheoremsWithContext(cancelled): %v", err)
	}
	if elapsed > 200*time.Millisecond {
		t.Fatalf("pre-cancelled TheoremsWithContext took %v, expected prompt return", elapsed)
	}
	if len(results) != 2 {
		t.Fatalf("got %d results, want 2: %+v", len(results), results)
	}
	for _, r := range results {
		if r.Status != Open {
			t.Errorf("%s: status = %s, want open when cancelled", r.Name, r.Status)
		}
		if r.Detail != "cancelled" {
			t.Errorf("%s: detail = %q, want %q", r.Name, r.Detail, "cancelled")
		}
		if r.Line <= 0 {
			t.Errorf("%s: expected source line on cancelled result, got %+v", r.Name, r)
		}
	}

	// 2. Active deadline during a heavy enumeration must stop promptly and
	// report "budget exceeded" rather than decided or refuted.
	slowSrc := `
spin: (x: u8, y: u8): u8 = {
  i: u8 = u8(0)
  acc: u8 = x
  while i < u8(60) {
    acc = acc + y + u8(1)
    i = i + u8(1)
  }
  acc
}
slow_prop: theorem (x: u8, y: u8) { spin(x, y) == spin(x, y) }
main: (): i32 = 0
`
	slowModel := check(t, slowSrc)
	budgetCtx, cancelBudget := context.WithTimeout(context.Background(), 15*time.Millisecond)
	defer cancelBudget()

	start = time.Now()
	slowResults, err := TheoremsWithContext(budgetCtx, slowModel, DefaultCases)
	elapsed = time.Since(start)
	if err != nil {
		t.Fatalf("TheoremsWithContext(timeout): %v", err)
	}
	if elapsed > 500*time.Millisecond {
		t.Fatalf("budgeted TheoremsWithContext took %v after 15ms timeout", elapsed)
	}
	if len(slowResults) != 1 {
		t.Fatalf("got %d results, want 1: %+v", len(slowResults), slowResults)
	}
	if slowResults[0].Status == Refuted {
		t.Fatalf("timed-out theorem must not be reported as refuted: %+v", slowResults[0])
	}
	// If it did not finish inside 15ms, it must report open + "budget exceeded".
	if slowResults[0].Status == Open && slowResults[0].Detail != "budget exceeded" {
		t.Fatalf("open timed-out theorem detail = %q, want %q", slowResults[0].Detail, "budget exceeded")
	}
}

func TestTheoremsWithContextNoExternalBinaries(t *testing.T) {
	shimDir := t.TempDir()
	logFile := filepath.Join(shimDir, "invoked.log")
	for _, bin := range []string{"cc", "clang", "gcc", "ld", "lean", "cadical", "kissat", "oak"} {
		script := "#!/bin/sh\necho " + bin + " >> " + logFile + "\nexit 99\n"
		if err := os.WriteFile(filepath.Join(shimDir, bin), []byte(script), 0o755); err != nil {
			t.Fatal(err)
		}
	}
	t.Setenv("PATH", shimDir)
	t.Setenv("CC", filepath.Join(shimDir, "cc"))

	src := `
add_commutes: theorem (x: u8, y: u8) { x + y == y + x }
wide_xor: theorem (x: u32, y: u32) { (x ^ y) ^ y == x }
never_zero: theorem (x: u8) { x + u8(1) != u8(0) }
main: (): i32 = 0
`
	results, err := TheoremsWithContext(context.Background(), check(t, src), 0)
	if err != nil {
		t.Fatalf("TheoremsWithContext failed under failing shims: %v", err)
	}
	if len(results) != 3 {
		t.Fatalf("got %d results, want 3", len(results))
	}
	if data, err := os.ReadFile(logFile); err == nil && len(data) > 0 {
		t.Fatalf("in-process prover invoked external binary:\n%s", data)
	}
}

func TestTheoremsForNamesWithContext(t *testing.T) {
	src := `
a: theorem (x: u8) { x == x }
b: theorem (x: u8) { x + u8(1) != u8(0) }
c: theorem (x: u8) { x + u8(0) == x }
main: (): i32 = 0
`
	results, err := TheoremsForNamesWithContext(context.Background(), check(t, src), []string{"b"}, 0)
	if err != nil {
		t.Fatalf("TheoremsForNamesWithContext: %v", err)
	}
	if len(results) != 1 || results[0].Name != "b" || results[0].Status != Refuted {
		t.Fatalf("got %+v, want only refuted theorem b", results)
	}
}
