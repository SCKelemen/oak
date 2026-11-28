package prove

import (
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"
)

// Quint's examples as golden tests (golden/quint/README.md,
// docs/notes/quint-lean-2026-11.md): each file under golden/quint ports one
// or more specifications from quint-co/quint's examples directory to Oak
// protocols and theorems, and states, for every row `oak prove` produces,
// the status Oak must reach and the verdict Quint's own sources give.
//
// The expectation lines are the golden:
//
//	// expect "<row>" <decided|refuted|open|proved> quint=<holds|violated|witness|none> ["<detail substring>"]
//
// quint=holds means Quint reports the property holds, so Oak must decide
// it; violated and witness (an observation: a reachable state, stated in
// Oak as an invariant whose refutation is the witness) mean Oak must
// refute it; none marks a row with no Quint counterpart (Oak's own
// exclusivity reading). The set of rows is exact: a row Oak produces
// without an expectation, or an expectation no row meets, fails, so a
// change in what the prover reports surfaces here first.

var quintExpectLine = regexp.MustCompile(`^// expect "([^"]+)" (decided|refuted|open|proved) quint=(holds|violated|witness|none)(?: "([^"]*)")?\s*$`)

type quintExpectation struct {
	row, status, quint, detail string
}

func quintExpectations(t *testing.T, path, src string) (map[string]quintExpectation, []string) {
	t.Helper()
	expect := map[string]quintExpectation{}
	var sources []string
	for i, line := range strings.Split(src, "\n") {
		if strings.HasPrefix(line, "// quint: ") {
			sources = append(sources, strings.TrimPrefix(line, "// quint: "))
			continue
		}
		if !strings.HasPrefix(line, "// expect ") {
			continue
		}
		m := quintExpectLine.FindStringSubmatch(line)
		if m == nil {
			t.Fatalf("%s:%d: malformed expectation %q", path, i+1, line)
		}
		if _, dup := expect[m[1]]; dup {
			t.Fatalf("%s:%d: row %q expected twice", path, i+1, m[1])
		}
		expect[m[1]] = quintExpectation{row: m[1], status: m[2], quint: m[3], detail: m[4]}
	}
	return expect, sources
}

// quintConsistent says whether an Oak status agrees with Quint's verdict.
func quintConsistent(status Status, quint string) bool {
	switch quint {
	case "holds":
		return status == Decided || status == Proved
	case "violated", "witness":
		return status == Refuted
	}
	return true
}

func TestQuintGoldenExamples(t *testing.T) {
	files, err := filepath.Glob(filepath.Join("..", "golden", "quint", "*.oak"))
	if err != nil {
		t.Fatal(err)
	}
	if len(files) == 0 {
		t.Fatal("no golden/quint examples")
	}
	for _, path := range files {
		t.Run(filepath.Base(path), func(t *testing.T) {
			raw, err := os.ReadFile(path)
			if err != nil {
				t.Fatal(err)
			}
			src := string(raw)
			expect, sources := quintExpectations(t, path, src)
			if len(sources) == 0 {
				t.Fatalf("%s names no Quint source (a `// quint: examples/...` line)", path)
			}
			for _, e := range expect {
				if !quintConsistent(Status(e.status), e.quint) {
					t.Errorf("row %q: expectation %s contradicts Quint's verdict %s", e.row, e.status, e.quint)
				}
			}
			results, err := Theorems(check(t, src), 0)
			if err != nil {
				t.Fatal(err)
			}
			seen := map[string]bool{}
			for _, r := range results {
				seen[r.Name] = true
				e, ok := expect[r.Name]
				if !ok {
					t.Errorf("row %q (%s: %s) has no expectation", r.Name, r.Status, r.Detail)
					continue
				}
				if string(r.Status) != e.status {
					t.Errorf("row %q: %s, golden says %s (quint=%s)\n  detail: %s", r.Name, r.Status, e.status, e.quint, r.Detail)
				}
				if e.detail != "" && !strings.Contains(r.Detail, e.detail) {
					t.Errorf("row %q: detail lacks %q\n  detail: %s", r.Name, e.detail, r.Detail)
				}
			}
			var missing []string
			for row := range expect {
				if !seen[row] {
					missing = append(missing, row)
				}
			}
			sort.Strings(missing)
			if len(missing) != 0 {
				t.Errorf("expected rows the prover did not report: %s", strings.Join(missing, ", "))
			}
		})
	}
}

// The expectation parser refuses what it does not understand rather than
// skipping it: a typo must not drop a row from the golden.
func TestQuintGoldenExpectationFormat(t *testing.T) {
	for _, line := range []string{
		`// expect "x" decided quint=holds`,
		`// expect "a: b" refuted quint=none "two words"`,
	} {
		if quintExpectLine.FindStringSubmatch(line) == nil {
			t.Errorf("rejected well-formed %q", line)
		}
	}
	for _, line := range []string{
		`// expect x decided quint=holds`,
		`// expect "x" decide quint=holds`,
		`// expect "x" decided quint=maybe`,
		`// expect "x" decided`,
	} {
		if quintExpectLine.FindStringSubmatch(line) != nil {
			t.Errorf("accepted malformed %q", line)
		}
	}
	if !quintConsistent(Decided, "holds") || quintConsistent(Decided, "violated") || quintConsistent(Refuted, "holds") || !quintConsistent(Refuted, "witness") {
		t.Error("consistency table wrong")
	}
}
