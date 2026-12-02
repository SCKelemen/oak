package main

import (
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/prove"
)

type markdownTable struct {
	headers []string
	rows    [][]string
	line    int
}

// parseMarkdownTables extracts every GitHub-flavored Markdown pipe table from
// content and fails the test if any table is non-rectangular.
func parseMarkdownTables(t *testing.T, content string) []markdownTable {
	t.Helper()
	lines := strings.Split(content, "\n")
	var tables []markdownTable
	for i := 0; i < len(lines); i++ {
		trimmed := strings.TrimSpace(lines[i])
		if !strings.HasPrefix(trimmed, "|") {
			continue
		}
		if i+1 >= len(lines) || !isMarkdownSeparatorRow(lines[i+1]) {
			continue
		}
		headers := splitMarkdownRow(trimmed)
		sepCols := splitMarkdownRow(strings.TrimSpace(lines[i+1]))
		if len(sepCols) != len(headers) {
			t.Fatalf("PORTING_LEDGER.md:%d: separator has %d columns, header has %d", i+2, len(sepCols), len(headers))
		}
		tbl := markdownTable{headers: headers, line: i + 1}
		j := i + 2
		for j < len(lines) {
			rowLine := strings.TrimSpace(lines[j])
			if !strings.HasPrefix(rowLine, "|") {
				break
			}
			cols := splitMarkdownRow(rowLine)
			if len(cols) != len(headers) {
				t.Fatalf("PORTING_LEDGER.md:%d: row has %d columns, want %d (%s)", j+1, len(cols), len(headers), rowLine)
			}
			tbl.rows = append(tbl.rows, cols)
			j++
		}
		tables = append(tables, tbl)
		i = j - 1
	}
	return tables
}

func splitMarkdownRow(line string) []string {
	line = strings.TrimSpace(line)
	line = strings.TrimPrefix(line, "|")
	line = strings.TrimSuffix(line, "|")
	parts := strings.Split(line, "|")
	for i := range parts {
		parts[i] = strings.TrimSpace(parts[i])
	}
	return parts
}

func isMarkdownSeparatorRow(line string) bool {
	trimmed := strings.TrimSpace(line)
	if !strings.HasPrefix(trimmed, "|") {
		return false
	}
	cols := splitMarkdownRow(trimmed)
	if len(cols) == 0 {
		return false
	}
	for _, col := range cols {
		clean := strings.Trim(col, ":- ")
		if clean != "" || !strings.Contains(col, "---") {
			return false
		}
	}
	return true
}

var backtickCodeRE = regexp.MustCompile("`([^`]+)`")
var oakTheoremDeclRE = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_]*\s*:\s*theorem\b`)

func extractBacktickTokens(cell string) []string {
	matches := backtickCodeRE.FindAllStringSubmatch(cell, -1)
	out := make([]string, 0, len(matches))
	for _, m := range matches {
		out = append(out, m[1])
	}
	return out
}

func countOakTheoremsAtPath(t *testing.T, relPath string) int {
	t.Helper()
	info, err := os.Stat(relPath)
	if err != nil {
		t.Fatalf("stat %s: %v", relPath, err)
	}
	var files []string
	if info.IsDir() {
		matches, err := filepath.Glob(filepath.Join(relPath, "*.oak"))
		if err != nil {
			t.Fatalf("glob %s: %v", relPath, err)
		}
		files = matches
	} else {
		files = []string{relPath}
	}
	total := 0
	for _, f := range files {
		raw, err := os.ReadFile(f)
		if err != nil {
			t.Fatalf("read %s: %v", f, err)
		}
		for _, line := range strings.Split(string(raw), "\n") {
			s := strings.TrimSpace(line)
			if strings.HasPrefix(s, "//") {
				continue
			}
			if oakTheoremDeclRE.MatchString(s) {
				total++
			}
		}
	}
	return total
}

func TestSpecPortingLedgerValidAndVerified(t *testing.T) {
	raw, err := os.ReadFile(filepath.Join("spec", "oak", "PORTING_LEDGER.md"))
	if err != nil {
		t.Fatalf("read spec/oak/PORTING_LEDGER.md: %v", err)
	}
	tables := parseMarkdownTables(t, string(raw))
	if len(tables) < 5 {
		t.Fatalf("expected at least 5 tables (summary + 4 categories) in PORTING_LEDGER.md, got %d", len(tables))
	}

	validStates := map[string]bool{
		"ported":    true,
		"partial":   true,
		"lean-only": true,
	}

	ledgerRows := 0
	seenSuites := map[string]bool{}
	for _, tbl := range tables {
		if len(tbl.headers) != 6 || tbl.headers[0] != "Area" || tbl.headers[1] != "Lean Modules" ||
			tbl.headers[2] != "Native Oak Suite" || tbl.headers[3] != "Native Theorems" ||
			tbl.headers[4] != "State" || tbl.headers[5] != "Notes" {
			continue
		}
		for rIdx, row := range tbl.rows {
			ledgerRows++
			area, leanCell, oakCell, countCell, state := row[0], row[1], row[2], row[3], row[4]

			if !validStates[state] {
				t.Errorf("table line %d row %d (%s): invalid state %q", tbl.line, rIdx+1, area, state)
			}

			// Verify every cited Lean module path exists under spec/lean/Oak/.
			leanPaths := extractBacktickTokens(leanCell)
			if len(leanPaths) == 0 {
				t.Errorf("table line %d row %d (%s): must cite at least one Lean module path", tbl.line, rIdx+1, area)
			}
			for _, lp := range leanPaths {
				full := filepath.Join("spec", "lean", "Oak", filepath.FromSlash(lp))
				if _, err := os.Stat(full); err != nil {
					t.Errorf("table line %d row %d (%s): cited Lean module %q does not exist at %s", tbl.line, rIdx+1, area, lp, full)
				}
			}

			// Verify Native Theorems count is an integer matching disk counts.
			wantCount, err := strconv.Atoi(countCell)
			if err != nil || wantCount < 0 {
				t.Errorf("table line %d row %d (%s): invalid Native Theorems count %q", tbl.line, rIdx+1, area, countCell)
				continue
			}

			oakPaths := extractBacktickTokens(oakCell)
			if state == "lean-only" {
				if len(oakPaths) != 0 || wantCount != 0 {
					t.Errorf("table line %d row %d (%s): lean-only row must have no native suite and 0 theorems (got paths=%v, count=%d)",
						tbl.line, rIdx+1, area, oakPaths, wantCount)
				}
				continue
			}
			if len(oakPaths) == 0 {
				t.Errorf("table line %d row %d (%s): %s row must cite at least one Native Oak Suite path", tbl.line, rIdx+1, area, state)
				continue
			}
			actualCount := 0
			for _, op := range oakPaths {
				if !strings.HasPrefix(op, "spec/oak/") && !strings.HasPrefix(op, "isa/arm64/") {
					t.Errorf("table line %d row %d (%s): Native Oak Suite path %q must be under spec/oak/ or isa/arm64/",
						tbl.line, rIdx+1, area, op)
					continue
				}
				if _, err := os.Stat(filepath.FromSlash(op)); err != nil {
					t.Errorf("table line %d row %d (%s): cited Native Oak Suite %q does not exist: %v",
						tbl.line, rIdx+1, area, op, err)
					continue
				}
				seenSuites[op] = true
				actualCount += countOakTheoremsAtPath(t, filepath.FromSlash(op))
			}
			if actualCount != wantCount {
				t.Errorf("table line %d row %d (%s): Native Theorems=%d, actual count on disk=%d",
					tbl.line, rIdx+1, area, wantCount, actualCount)
			}
		}
	}
	if ledgerRows < 25 {
		t.Fatalf("expected comprehensive ledger covering all Lean categories (>=25 rows), got %d", ledgerRows)
	}

	// Ensure every spec/oak/stdlib_* package on disk is represented in the ledger.
	stdlibMains, err := filepath.Glob(filepath.Join("spec", "oak", "stdlib_*", "main.oak"))
	if err != nil {
		t.Fatalf("glob stdlib packages: %v", err)
	}
	for _, mainPath := range stdlibMains {
		pkgPath := filepath.ToSlash(filepath.Dir(mainPath))
		if !seenSuites[pkgPath] {
			t.Errorf("native stdlib law package %q is missing from spec/oak/PORTING_LEDGER.md", pkgPath)
		}
	}
}

func TestSpecPortingLedgerNewStdlibSuitesAllDecided(t *testing.T) {
	newSuites := []string{
		"spec/oak/stdlib_endian",
		"spec/oak/stdlib_bitset",
		"spec/oak/stdlib_bytes",
		"spec/oak/stdlib_buffer",
		"spec/oak/stdlib_utf8",
		"spec/oak/stdlib_array_list",
		"spec/oak/stdlib_hash",
	}
	totalDecided := 0
	for _, dir := range newSuites {
		dir := dir
		t.Run(filepath.Base(dir), func(t *testing.T) {
			model, err := compiler.New().
				WithPackageDir(dir).
				WithSyntaxRewrite(prove.Obligations).
				Check().Get()
			if err != nil {
				t.Fatalf("check %s failed: %v", dir, err)
			}
			results, err := prove.Theorems(model, 0)
			if err != nil {
				t.Fatalf("prove.Theorems(%s): %v", dir, err)
			}
			if len(results) == 0 {
				t.Fatalf("%s: expected theorems, got 0", dir)
			}
			for _, r := range results {
				if r.Status != prove.Decided {
					t.Errorf("%s/%s: status=%s (%s), want decided", dir, r.Name, r.Status, r.Detail)
				}
				if !prove.ValidEvidenceClass(r.EvidenceClass) || r.EvidenceClass == prove.EvidenceNone {
					t.Errorf("%s/%s: invalid evidence class %q", dir, r.Name, r.EvidenceClass)
				}
				totalDecided++
			}
		})
	}
	if totalDecided < 120 {
		t.Fatalf("expected >=120 decided theorems across new stdlib suites, got %d", totalDecided)
	}
}
