package parser

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
)

// A REPL directive is not source syntax (docs/spec/10-syntax.md section 1):
// the parser a compilation unit goes through reports the colon as a token
// that cannot begin a statement, at the colon, with and without layout, and
// builds no directive node.
func TestREPLDirectiveIsASyntaxErrorInSource(t *testing.T) {
	cases := []struct {
		name, input  string
		line, column int // 1-based position of the directive's colon
	}{
		{"first line", ":help\nmain: (): i32 = 0\n", 1, 1},
		{"with an argument list", ":typeof(1 + 2)\nmain: (): i32 = 0\n", 1, 1},
		{"after a declaration", "main: (): i32 = 0\n:exit\n", 2, 1},
		{"in a block", "main: (): i32 {\n  :typeof 3\n  0\n}\n", 2, 3},
		{"spaced, in a block", "main: (): i32 {\n  : exit\n  0\n}\n", 2, 3},
		{"no such directive", ":nonsense\nmain: (): i32 = 0\n", 1, 1},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			for _, normalize := range []bool{false, true} {
				var src token.Source = scanner.New(tc.input)
				if normalize {
					src = layout.New(src)
				}
				p := New(src)
				program := p.ParseProgram()
				diags := p.Diagnostics()
				if len(diags) != 1 {
					t.Fatalf("layout=%v: want one syntax error, got %d: %v", normalize, len(diags), p.Errors())
				}
				d := diags[0]
				if d.Code != CodeStrayToken || d.Range.Start.Line+1 != tc.line || d.Range.Start.Character+1 != tc.column {
					t.Errorf("layout=%v: want %s at %d:%d, got %s at %d:%d (%s)", normalize, CodeStrayToken, tc.line, tc.column, d.Code, d.Range.Start.Line+1, d.Range.Start.Character+1, d.Message)
				}
				if strings.Contains(d.Message, "REPL") {
					t.Errorf("layout=%v: a source file's message names the REPL: %s", normalize, d.Message)
				}
				for _, stmt := range program.Statements {
					if _, directive := stmt.(*ast.REPLCommand); directive {
						t.Errorf("layout=%v: a directive node reached the program", normalize)
					}
				}
			}
		})
	}
}

// Mistakes of layout and punctuation leave a `:` where no statement begins.
// They used to be read as directives and answered with the REPL's list of
// commands; a source file's messages never name the REPL.
func TestSourceMessagesNeverNameTheREPL(t *testing.T) {
	for name, input := range map[string]string{
		"over-indented line":    "main: (): i32 =\n  n: i32 = 3\n    m: i32 = 4\n  n + m - 7\n",
		"dedent mismatch":       "main: (): i32 =\n    n: i32 = 3\n  m: i32 = 4\n    n + m - 7\n",
		"double colon":          "Shape: type = | Circle: i32 | Empty\nmain: (): i32 {\n  s: Shape = Shape::Empty\n  0\n}\n",
		"missing comma":         "add: (a: i32 b: i32): i32 = a + b\nmain: (): i32 = add(1, 2)\n",
		"unclosed parenthesis":  "main: (): i32 {\n  x: u32 = (1 + \n  y: u32 = 2\n  0\n}\n",
		"colon with no name":    "main: (): i32 {\n  :\n  0\n}\n",
		"colon before a number": ":3\nmain: (): i32 = 0\n",
	} {
		t.Run(name, func(t *testing.T) {
			p := New(layout.New(scanner.New(input)))
			p.ParseProgram()
			if len(p.Errors()) == 0 {
				t.Fatal("want a syntax error")
			}
			for _, d := range p.Diagnostics() {
				if strings.Contains(d.Message, "REPL") {
					t.Errorf("%d:%d: the message names the REPL: %s", d.Range.Start.Line+1, d.Range.Start.Character+1, d.Message)
				}
			}
		})
	}
}

// The REPL's parser reads a directive as a top-level item of its input, and
// only there.
func TestREPLParserReadsDirectives(t *testing.T) {
	for _, tc := range []struct {
		input, name string
		arguments   int
	}{
		{":help", "help", 0},
		{":exit", "exit", 0},
		{":quit", "quit", 0},
		{":clear", "clear", 0},
		{":reset", "reset", 0},
		{":obligations", "obligations", 0},
		{":strict", "strict", 0},
		{":lean", "lean", 0},
		{":typeof(1 + 2)", "typeof", 1},
		{":typeof([3]u8)", "typeof", 1},
		{":ptrsize()", "ptrsize", 0},
		{":ptrsize(32)", "ptrsize", 1},
		{":intsize(64)", "intsize", 1},
	} {
		t.Run(tc.input, func(t *testing.T) {
			p := NewREPL(scanner.New(tc.input))
			program := p.ParseProgram()
			if errs := p.Errors(); len(errs) != 0 {
				t.Fatalf("unexpected errors: %v", errs)
			}
			if len(program.Statements) != 1 {
				t.Fatalf("want one item, got %d", len(program.Statements))
			}
			directive, ok := program.Statements[0].(*ast.REPLCommand)
			if !ok || directive == nil {
				t.Fatalf("want a directive, got %T", program.Statements[0])
			}
			if directive.Name != tc.name || len(directive.Args) != tc.arguments {
				t.Fatalf("got :%s with %d argument(s), want :%s with %d", directive.Name, len(directive.Args), tc.name, tc.arguments)
			}
		})
	}

	t.Run("unknown directive", func(t *testing.T) {
		p := NewREPL(scanner.New(":nonsense"))
		program := p.ParseProgram()
		if errs := p.Errors(); len(errs) != 1 || !strings.Contains(errs[0], "unknown REPL command: nonsense") {
			t.Fatalf("want the REPL's own message, got %v", errs)
		}
		// A directive that did not parse leaves nothing behind, not a nil
		// node in the statement list.
		if len(program.Statements) != 0 {
			t.Fatalf("want no item, got %d", len(program.Statements))
		}
	})

	t.Run("not inside a block", func(t *testing.T) {
		p := NewREPL(scanner.New("f: (): i32 {\n  :help\n  0\n}\n"))
		p.ParseProgram()
		diags := p.Diagnostics()
		if len(diags) != 1 || diags[0].Code != CodeStrayToken || diags[0].Range.Start.Line+1 != 2 || diags[0].Range.Start.Character+1 != 3 {
			t.Fatalf("want %s at 2:3, got %v", CodeStrayToken, p.Errors())
		}
	})

	t.Run("source text still parses", func(t *testing.T) {
		p := NewREPL(scanner.New("x: i32 = 5\nx + 1\n"))
		program := p.ParseProgram()
		if errs := p.Errors(); len(errs) != 0 || len(program.Statements) != 2 {
			t.Fatalf("want two statements and no errors, got %d and %v", len(program.Statements), errs)
		}
	})
}
