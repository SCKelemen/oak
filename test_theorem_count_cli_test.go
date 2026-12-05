package main

import (
	"fmt"
	"regexp"
	"strconv"
	"strings"
	"testing"
)

// TestTestCountsTheTheoremsThatProveDischarges holds the theorems `oak
// test` lists and counts for a package's test files to the ones `oak prove`
// of the same directory discharges (docs/spec/110-testing.md, "Theorems in
// test files"; docs/spec/125-verification.md section 4.2). A theorem in a
// nested module of a test file was discharged by `oak prove` and neither
// listed nor counted by `oak test`: of the three here, one false, a run
// said `1 theorem`.
func TestTestCountsTheTheoremsThatProveDischarges(t *testing.T) {
	dir := writeTree(t, map[string]string{
		"oak.mod": "module example.com/m\noak 0.1.0\n",
		"m.oak":   "package m\n\npub f: (n: u32): u32 = n + u32(1)\n",
		"m_test.oak": "package m\n\nimport(testing)\n\nTestTop: (): () { test_check(f(u32(1)) == u32(2), u32(1)) }\n\n" +
			"top_holds: theorem (x: u8) { x == x }\n\nmodule inner {\n  holds: theorem (x: u8) { x == x }\n  module deep {\n    never: theorem (x: u8) { x != x }\n  }\n}\n",
	})
	code, out := oak(t, "prove", "--solver", "go", dir)
	summary := regexp.MustCompile(`(?m)^oak prove: (.*)$`).FindStringSubmatch(out)
	if code != 1 || summary == nil {
		t.Fatalf("oak prove: exit %d, want 1 for the false theorem, with a summary:\n%s", code, out)
	}
	discharged := 0
	for _, count := range regexp.MustCompile(`\d+`).FindAllString(summary[1], -1) {
		n, err := strconv.Atoi(count)
		if err != nil {
			t.Fatal(err)
		}
		discharged += n
	}
	if discharged != 3 || strings.Count(out, "refuted ") != 1 {
		t.Fatalf("oak prove discharges %d theorems, want the three of the test file, one refuted:\n%s", discharged, out)
	}
	code, out = oak(t, "test", "--list", dir)
	if listed := strings.Count(out, " (theorem, checked by oak prove)\n"); code != 0 || listed != discharged {
		t.Fatalf("oak test --list: exit %d, %d theorems listed where oak prove discharges %d:\n%s", code, listed, discharged, out)
	}
	code, out = oak(t, "test", "--run", "^nothing$", dir)
	if want := fmt.Sprintf("oak test: %d theorems in test files are not checked by oak test; run: oak prove %q\n", discharged, dir); code != 2 || !strings.Contains(out, want) {
		t.Fatalf("oak test: exit %d, want 2 for a run that selects nothing, with the line %q:\n%s", code, want, out)
	}
}
