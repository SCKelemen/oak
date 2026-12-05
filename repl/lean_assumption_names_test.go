package repl

import (
	"strings"
	"testing"
)

// TestLeanNamesABorrowWrittenAsAnArgument: the Lean statement of an
// assumption over a symbolic region names the two borrows
// (docs/spec/15-diagnostics.md section 11). A borrow written as an
// argument has no name in the program, and the statement names it as the
// diagnostic does, by its position. It printed the checker's own name,
// which ends in the address of the call, so two sessions over one text
// printed two statements.
func TestLeanNamesABorrowWrittenAsAnArgument(t *testing.T) {
	inputs := []string{
		"take: (a: [*]u8, b: [*]u8): () { a[0] = b[0] }",
		"f: (n: u32): u8 = { buf: [16]u8\n parent: [*]u8 = span(&buf)\n unsafe { take(parent[0:8], parent[4:n]) }\n 0 }",
	}
	statement := func() string {
		t.Helper()
		s := NewSession(t.TempDir())
		for _, input := range inputs {
			if _, err := s.Submit(input); err != nil {
				t.Fatal(err)
			}
		}
		text, err := s.LeanObligations()
		if err != nil {
			t.Fatal(err)
		}
		return text
	}
	first, second := statement(), statement()
	if first != second {
		t.Errorf("two sessions over one text print two statements:\n%s\n----\n%s", first, second)
	}
	const want = "-- `(argument 2)` is a symbolic region, `(argument 1)` is [0, 8); constrain the symbolic region(s) and prove."
	if !strings.Contains(first, want) {
		t.Errorf("the statement lacks\n  %s\n%s", want, first)
	}
	for _, line := range strings.Split(first, "\n") {
		if strings.Contains(line, "$argument") || strings.Contains(line, "0x") {
			t.Errorf("the statement holds a name of the checker's or an address: %s", line)
		}
	}
}
