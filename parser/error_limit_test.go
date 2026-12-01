package parser

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
)

// The limit on the syntax errors of one file (docs/spec/10-syntax.md
// section 15; limits.go). The review's 400 KB of `try` printed 100,000
// diagnostics, and five thousand unclosed function literals 49,999.

// errorFloods are sources of nothing but mistakes, n of them. They differ
// in who finds the mistake: the scanner, whose malformed tokens the parser
// reports as it reads them; a statement; an expression; and the lowering of
// returns, which runs when the whole file has been read.
//
// readsOn marks the two floods the parser does not stop reading at the
// limit, each for its reason. A `?` looks for its branches as far as the
// file goes (positionalArmsAhead), once for each conditional: the limit
// bounds how often, not how far. The lowering reports a mistake about a
// return when the file has been read.
var errorFloods = []struct {
	name    string
	readsOn bool
	build   func(n int) string
}{
	{"illegal characters", false, func(n int) string { return repeat("@", n) }},
	{"illegal characters on lines", false, func(n int) string { return repeat("@\n", n) }},
	{"invalid escapes", false, func(n int) string { return repeat("s := \"\\q\"\n", n) }},
	{"closing parentheses", false, func(n int) string { return repeat(")", n) }},
	{"closing braces on lines", false, func(n int) string { return repeat("}\n", n) }},
	{"operators without operands", false, func(n int) string { return repeat("x := 1 +;\n", n) }},
	{"comments that end where they begin", false, func(n int) string { return repeat("/*", n) }},
	{"statements that are not one", false, func(n int) string { return inMain(repeat("  x: = 1\n", n)) }},
	{"conditionals without branches", true, func(n int) string { return inMain("  " + repeat("a ? ", n)) }},
	{"values returned from unit functions", true, func(n int) string { return repeat("f: (): () { return 1 }\n", n) }},
}

// countingSource counts the tokens the parser takes from its source, read
// and looked at.
type countingSource struct {
	token.LookaheadSource
	taken int
}

func (c *countingSource) NextToken() token.Token {
	c.taken++
	return c.LookaheadSource.NextToken()
}

func (c *countingSource) Peek(offset int) token.Token {
	c.taken++
	return c.LookaheadSource.Peek(offset)
}

// limitNotes returns the notes of d that say the parser stopped.
func limitNotes(d *diagnostic.Diagnostic) []string {
	var notes []string
	for _, advice := range d.Advice {
		if advice.Kind == diagnostic.AdviceNote && strings.Contains(advice.Message, "syntax errors is the limit") {
			notes = append(notes, advice.Message)
		}
	}
	return notes
}

// TestSyntaxErrorLimit: a file of a hundred thousand mistakes is told
// about MaxSyntaxErrors of them. Each is an error where it stands, the last
// one says that the parser stopped there, and the parser has read no more
// of the file than the mistakes it reported.
func TestSyntaxErrorLimit(t *testing.T) {
	const mistakes = 100000
	for _, flood := range errorFloods {
		t.Run(flood.name, func(t *testing.T) {
			input := flood.build(mistakes)
			for _, normalize := range []bool{true, false} {
				var tokens token.Source = scanner.New(input)
				if normalize {
					tokens = layout.New(tokens)
				}
				counted := &countingSource{LookaheadSource: token.NewCursor(tokens)}
				p := New(counted)
				var program any
				withStack(func() { program = p.ParseProgram() })
				label := fmt.Sprintf("layout=%v", normalize)
				if program == nil {
					t.Fatalf("%s: no program", label)
				}
				diagnostics := p.Diagnostics()
				if len(diagnostics) != MaxSyntaxErrors || len(p.Errors()) != MaxSyntaxErrors {
					t.Fatalf("%s: %d diagnostics and %d errors, want %d of each:%s", label, len(diagnostics), len(p.Errors()), MaxSyntaxErrors, firstDiagnostics(diagnostics))
				}
				for i, d := range diagnostics {
					notes := limitNotes(d)
					switch last := i == len(diagnostics)-1; {
					case last && len(notes) != 1:
						t.Errorf("%s: the last error carries %d notes about the limit, want one: %s", label, len(notes), d.PlainText())
					case last && !strings.Contains(notes[0], fmt.Sprint(MaxSyntaxErrors)):
						t.Errorf("%s: the note does not give the limit: %s", label, notes[0])
					case !last && len(notes) != 0:
						t.Errorf("%s: error %d of %d says the parser stopped: %s", label, i+1, len(diagnostics), d.PlainText())
					}
					if d.Code == CodeNestingLimit {
						t.Errorf("%s: a flood of errors is reported as nesting: %s", label, d.PlainText())
					}
				}
				if !flood.readsOn && counted.taken > 64*MaxSyntaxErrors {
					t.Errorf("%s: the parser took %d tokens of a source of %d mistakes to report %d of them", label, counted.taken, mistakes, MaxSyntaxErrors)
				}
			}
		})
	}
}

// The limit is the number of errors reported, and the note belongs to the
// one that reaches it: a file with one mistake fewer carries no note, and a
// file with one more reports no more.
func TestSyntaxErrorLimitIsExact(t *testing.T) {
	mistakes := func(n int) string { return repeat("}\n", n) + "main: (): i32 = 0\n" }
	for _, tc := range []struct {
		mistakes, reported int
		stopped            bool
	}{
		{1, 1, false},
		{MaxSyntaxErrors - 1, MaxSyntaxErrors - 1, false},
		{MaxSyntaxErrors, MaxSyntaxErrors, true},
		{MaxSyntaxErrors + 1, MaxSyntaxErrors, true},
	} {
		program, p := parseInput(mistakes(tc.mistakes), true)
		diagnostics := p.Diagnostics()
		if len(diagnostics) != tc.reported {
			t.Fatalf("%d mistakes: %d diagnostics, want %d:%s", tc.mistakes, len(diagnostics), tc.reported, firstDiagnostics(diagnostics))
		}
		for i, d := range diagnostics {
			if d.Code != CodeStrayToken || d.Range.Start.Line != i {
				t.Errorf("%d mistakes: error %d is %s at line %d, want %s at line %d", tc.mistakes, i+1, d.Code, d.Range.Start.Line+1, CodeStrayToken, i+1)
			}
		}
		if stopped := len(limitNotes(diagnostics[len(diagnostics)-1])) == 1; stopped != tc.stopped {
			t.Errorf("%d mistakes: the last error says the parser stopped: %v, want %v", tc.mistakes, stopped, tc.stopped)
		}
		// A parser that stops returns what it had read: here nothing, and
		// the function after the mistakes when it reads that far.
		if want := map[bool]int{true: 0, false: 1}[tc.stopped]; len(program.Statements) != want {
			t.Errorf("%d mistakes: the tree holds %d statement(s), want %d", tc.mistakes, len(program.Statements), want)
		}
	}
}

// A statement at the top level of a file is a rule of the file, held when
// the parse is done and told about ten times (top_level.go): its count is
// its own, and neither limit applies to the other.
func TestTopLevelStatementsKeepTheirOwnCount(t *testing.T) {
	const statements = 4 * MaxSyntaxErrors
	p := New(layout.New(scanner.New(repeat("f()\n", statements))))
	program := p.ParseProgram()
	p.RejectTopLevelStatements(program)
	diagnostics := p.Diagnostics()
	if len(diagnostics) != topLevelStatementLimit {
		t.Fatalf("%d diagnostics, want %d:%s", len(diagnostics), topLevelStatementLimit, firstDiagnostics(diagnostics))
	}
	for _, d := range diagnostics {
		if d.Code != CodeTopLevelStatement || len(limitNotes(d)) != 0 {
			t.Errorf("want %s without the note of the error limit, got %s", CodeTopLevelStatement, d.PlainText())
		}
	}
}
