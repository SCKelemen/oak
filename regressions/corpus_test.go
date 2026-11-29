package regressions

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

func TestParseCase(t *testing.T) {
	c, err := ParseCase("area/name", []byte(`// What the program checks.
// width: a second line of description may look like a field.
// finding: c-backend F1; redteam-memory-safety MS-1
// roadmap: A1, A5
// probe: c-backend/p15/p.oak
// frontend: accept
// build: exit 7 stdout "a\tb\n"
// sanitize: clean
// prove: decided holds
// prove: refuted|open fails
main: (): i32 = 7
// finding: not part of the header
`))
	if err != nil {
		t.Fatal(err)
	}
	if c.Title != "What the program checks." || c.Roadmap != "A1, A5" || !slices.Equal(c.Probes, []string{"c-backend/p15/p.oak"}) {
		t.Errorf("title %q, roadmap %q, probes %q", c.Title, c.Roadmap, c.Probes)
	}
	if want := []Finding{{"c-backend", "F1"}, {"redteam-memory-safety", "MS-1"}}; !slices.Equal(c.Findings, want) {
		t.Errorf("findings %v, want %v", c.Findings, want)
	}
	if !c.Frontend.Accept || c.Build == nil || c.Build.Exit != 7 || c.Build.Stdout == nil || *c.Build.Stdout != "a\tb\n" || !c.Sanitize {
		t.Errorf("frontend %v, build %v, sanitize %v", c.Frontend, c.Build, c.Sanitize)
	}
	if len(c.Prove) != 2 || c.Prove[0].String() != "decided holds" || c.Prove[1].String() != "refuted|open fails" {
		t.Errorf("prove %v", c.Prove)
	}
	for _, lane := range Lanes {
		if !c.HasLane(lane) || c.Expectation(lane) == "" {
			t.Errorf("lane %s: stated %v, expectation %q", lane, c.HasLane(lane), c.Expectation(lane))
		}
	}

	rejected, err := ParseCase("area/rejected", []byte("// Rejected.\n// finding: type-system F2\n// roadmap: A6\n// frontend: reject OAK-T0602\nx: u8\n"))
	if err != nil {
		t.Fatal(err)
	}
	if rejected.Frontend.Accept || rejected.Frontend.Code != "OAK-T0602" || rejected.HasLane(LaneBuild) || rejected.HasLane(LaneSanitize) || rejected.HasLane(LaneProve) {
		t.Errorf("rejected case: %+v", rejected)
	}
	if trap, err := ParseCase("area/trap", []byte("// Traps.\n// finding: c-backend F1\n// roadmap: A1\n// frontend: accept\n// build: trap\n")); err != nil || !trap.Build.Trap {
		t.Errorf("trap case: %+v, %v", trap, err)
	}
}

// Every way a header can be wrong is an error that names what to fix: a
// header that parsed by accident would be a lane that never runs.
func TestParseCaseRejectsMalformedHeaders(t *testing.T) {
	const fields = "// finding: c-backend F1\n// roadmap: A1\n// frontend: accept\n"
	for _, tc := range []struct{ name, source, want string }{
		{"no header", "main: (): i32 = 0\n", "must start with"},
		{"no description", fields, "must start with"},
		{"no finding", "// Title.\n// roadmap: A1\n// frontend: accept\n", "no `// finding:` line"},
		{"finding without a label", "// Title.\n// finding: the C backend, item 1\n", "is not `<report> F<n>`"},
		{"no roadmap row", "// Title.\n// finding: c-backend F1\n// frontend: accept\n", "no roadmap row"},
		{"roadmap in words", "// Title.\n// finding: c-backend F1\n// roadmap: the gates\n", "is not a row"},
		{"no frontend verdict", "// Title.\n// finding: c-backend F1\n// roadmap: A1\n", "no frontend verdict"},
		{"misspelled lane", "// Title.\n" + fields + "// sanitise: clean\n", `unknown key "sanitise"`},
		{"prose among the fields", "// Title.\n" + fields + "// and one more remark\n", "every header line is `key: value`"},
		{"empty field", "// Title.\n" + fields + "// build:\n", "build has no value"},
		{"field stated twice", "// Title.\n" + fields + "// build: exit 1\n// build: exit 2\n", "build is stated twice"},
		{"unknown verdict", "// Title.\n// finding: c-backend F1\n// roadmap: A1\n// frontend: maybe\n", "is not accept, reject"},
		{"malformed code", "// Title.\n// finding: c-backend F1\n// roadmap: A1\n// frontend: reject T0602\n", "is not accept, reject"},
		{"exit status out of range", "// Title.\n" + fields + "// build: exit 256\n", "not a number from 0 to 255"},
		{"unquoted output", "// Title.\n" + fields + "// build: exit 0 stdout hello\n", "not a quoted Go string"},
		{"unknown build result", "// Title.\n" + fields + "// build: ok\n", "is not `exit N`"},
		{"sanitize without build", "// Title.\n" + fields + "// sanitize: clean\n", "sanitize needs a build line"},
		{"sanitize not clean", "// Title.\n" + fields + "// build: exit 0\n// sanitize: dirty\n", "is not clean"},
		{"unknown status", "// Title.\n" + fields + "// prove: settled t\n", "not a list of distinct statuses"},
		{"status listed twice", "// Title.\n" + fields + "// prove: open|open t\n", "not a list of distinct statuses"},
		{"theorem stated twice", "// Title.\n" + fields + "// prove: decided t\n// prove: open t\n", "theorem t is stated twice"},
		{"prove without a theorem", "// Title.\n" + fields + "// prove: decided\n", "is not `status theorem`"},
		{"build of a rejected program", "// Title.\n// finding: c-backend F1\n// roadmap: A1\n// frontend: reject\n// build: exit 0\n", "has no build or prove expectation"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			_, err := ParseCase("area/case", []byte(tc.source))
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("error %v, want one containing %q", err, tc.want)
			}
		})
	}
}

func TestParseLedger(t *testing.T) {
	ledger, err := ParseLedger([]byte(`# A comment.

area/one  build     c-backend F1 #836
area/one  sanitize  c-backend F1
`))
	if err != nil {
		t.Fatal(err)
	}
	if len(ledger.Entries) != 2 || !ledger.Has("area/one", LaneBuild) || !ledger.Has("area/one", LaneSanitize) || ledger.Has("area/one", LaneProve) {
		t.Fatalf("entries %+v", ledger.Entries)
	}
	if first := ledger.Entries[0]; first.Note != "c-backend F1 #836" || first.Line != 3 {
		t.Errorf("first entry %+v", first)
	}
	for _, tc := range []struct{ name, text, want string }{
		{"no finding", "area/one build\n", "want `case lane finding"},
		{"unknown lane", "area/one native c-backend F1\n", `unknown lane "native"`},
		{"listed twice", "area/one build x\narea/one build y\n", "is listed twice"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := ParseLedger([]byte(tc.text)); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("error %v, want one containing %q", err, tc.want)
			}
		})
	}
}

func TestLedgerCheckFindsStaleEntries(t *testing.T) {
	c, err := ParseCase("area/one", []byte("// Title.\n// finding: c-backend F1\n// roadmap: A1\n// frontend: accept\n// build: exit 0\n"))
	if err != nil {
		t.Fatal(err)
	}
	ledger, err := ParseLedger([]byte("area/one build x\narea/one prove x\narea/gone build x\n"))
	if err != nil {
		t.Fatal(err)
	}
	errs := ledger.Check([]Case{c})
	if len(errs) != 2 || !strings.Contains(errs[0].Error(), "states no prove expectation") || !strings.Contains(errs[1].Error(), "no case area/gone") {
		t.Fatalf("errors %v", errs)
	}
}

// The whole rule table of the ledger. The first two rows are the gate; the
// third is what keeps a fix on another branch from turning the test red.
func TestJudge(t *testing.T) {
	lenient, strict, ci := Mode{}, Mode{Strict: true}, Mode{RequireLanes: true}
	for _, tc := range []struct {
		name                    string
		passed, skipped, listed bool
		mode                    Mode
		want                    Verdict
		fails                   bool
	}{
		{"unlisted lane passes", true, false, false, lenient, Pass, false},
		{"unlisted lane fails", false, false, false, lenient, Regression, true},
		{"listed lane fails", false, false, true, lenient, KnownFailure, false},
		{"listed lane passes", true, false, true, lenient, NowPasses, false},
		{"listed lane passes at the release gate", true, false, true, strict, NowPasses, true},
		{"listed lane fails at the release gate", false, false, true, strict, KnownFailure, false},
		{"unlisted lane fails at the release gate", false, false, false, strict, Regression, true},
		{"lane cannot run", false, true, false, lenient, Skipped, false},
		{"listed lane cannot run", false, true, true, strict, Skipped, false},
		{"lane cannot run in CI", false, true, false, ci, Skipped, true},
		{"listed lane cannot run in CI", false, true, true, ci, Skipped, true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got, fails := Judge(tc.passed, tc.skipped, tc.listed, tc.mode)
			if got != tc.want || fails != tc.fails {
				t.Fatalf("Judge = (%s, fails %v), want (%s, fails %v)", got, fails, tc.want, tc.fails)
			}
		})
	}
}

// TestCorpusFiles checks the committed corpus without running a compiler:
// every header parses, every cited report is in the repository, and the
// ledger names only lanes that cases state.
func TestCorpusFiles(t *testing.T) {
	cases, err := LoadCases("cases")
	if err != nil {
		t.Fatal(err)
	}
	if len(cases) == 0 {
		t.Fatal("the corpus is empty")
	}
	for _, c := range cases {
		for _, finding := range c.Findings {
			report := filepath.Join("..", filepath.FromSlash(ReportsDir), finding.Report+".md")
			if _, err := os.Stat(report); err != nil {
				t.Errorf("%s: finding %s cites a report that is not in %s: %v", c.Name, finding, ReportsDir, err)
			}
		}
	}
	text, err := os.ReadFile("ledger.txt")
	if err != nil {
		t.Fatal(err)
	}
	ledger, err := ParseLedger(text)
	if err != nil {
		t.Fatal(err)
	}
	for _, err := range ledger.Check(cases) {
		t.Error(err)
	}
}
