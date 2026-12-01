package repl

import (
	"fmt"
	"runtime/debug"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/parser"
)

// The parser's limits hold for each input of a session
// (docs/spec/10-syntax.md section 15). An input nested past the limit is
// one error, as any input that does not parse is, and the session reads the
// next line; an input of a hundred thousand mistakes is told about
// parser.MaxSyntaxErrors of them. An input at the limit is evaluated, and
// so are a line of 20,000 additions and a function of 2,000 guard clauses
// in a row, each longer than the limit has levels: what stands in a row
// is not nested. The session runs on a stack of 64 MiB, one eighth of what
// a goroutine's stack can grow to: the review's three million parentheses
// ended the process.
func TestSessionHoldsTheParsersLimits(t *testing.T) {
	const (
		limit     = parser.MaxNestingDepth
		clauses   = 2000
		additions = 20000
	)
	nested := func(parentheses int, value string) string {
		return strings.Repeat("(", parentheses) + value + strings.Repeat(")", parentheses)
	}
	var guards strings.Builder
	guards.WriteString("pick: (x: u32): u32 { ")
	for i := 0; i < clauses; i++ {
		fmt.Fprintf(&guards, "x == u32(%d) ? { return u32(%d) }; ", i, i+1)
	}
	guards.WriteString("u32(0) }")
	previous := debug.SetMaxStack(64 << 20)
	defer debug.SetMaxStack(previous)

	// The input is level 1 and its expression level 2, so the parenthesis
	// that stands past the limit is as many as the limit has levels. A sum
	// is one level for its left operand: three parentheses fewer than that
	// around one reach the limit.
	stdout, stderr, status := run(t, strings.Join([]string{
		nested(100*limit, "1"),
		nested(limit-3, "40 + 2"),
		strings.Repeat(") ", 100000),
		"7",
		guards.String(),
		fmt.Sprintf("pick(u32(%d))", clauses-1),
		fmt.Sprintf("pick(u32(%d))", clauses),
		"1" + strings.Repeat("+1", additions),
	}, "\n")+"\n")
	if got, want := answers(stdout), []string{"", "42", "", "7", ": fn(u32) -> u32", fmt.Sprint(clauses), "0", fmt.Sprint(additions + 1), "\nGoodbye!"}; strings.Join(got, "|") != strings.Join(want, "|") {
		t.Errorf("answers %q, want %q", got, want)
	}
	if strings.Contains(stdout, CONTINUATION_PROMPT) {
		t.Errorf("an input past a limit was read as the beginning of a longer one")
	}
	if n := strings.Count(stderr, "syntax failed:"); n != 2 {
		t.Errorf("want two inputs that do not parse, got %d", n)
	}
	deep := fmt.Sprintf("error[%s]: 1:%d: nesting is deeper than %d levels here", parser.CodeNestingLimit, limit, limit)
	if n := strings.Count(stderr, "error["+parser.CodeNestingLimit+"]"); n != 1 || !strings.Contains(stderr, deep) {
		t.Errorf("want the nesting limit once, as %q, got %d:\n%.600s", deep, n, stderr)
	}
	if n := strings.Count(stderr, "error["+parser.CodeStrayToken+"]"); n != parser.MaxSyntaxErrors {
		t.Errorf("the input of 100000 mistakes is told about %d, want %d", n, parser.MaxSyntaxErrors)
	}
	if note := fmt.Sprintf("note: %d syntax errors is the limit", parser.MaxSyntaxErrors); strings.Count(stderr, note) != 1 {
		t.Errorf("want the note that the parser stopped once:\n%.600s", stderr)
	}
	if status != 1 {
		t.Errorf("exit status %d, want 1", status)
	}
}
