package parser

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
)

// A source file holds its package clause, its imports and declarations
// (docs/spec/83-modules.md section 2). The review found a statement at the
// top level accepted and never run: a call that wrote nothing, and half a
// million string literals that vetted clean (v1 review, syntax-frontend F6).
// RejectTopLevelStatements is the file rule. The grammar is the one the REPL
// reads, and it is unchanged: without the rule every source here parses
// clean, as it did.

// sourceTokens scans input, through layout when normalize is set.
func sourceTokens(input string, normalize bool) token.Source {
	if normalize {
		return layout.New(scanner.New(input))
	}
	return scanner.New(input)
}

// sourceFile parses input and applies the file rule to the tree.
func sourceFile(input string, normalize bool) (*ast.Program, *Parser) {
	p := New(sourceTokens(input, normalize))
	program := p.ParseProgram()
	p.RejectTopLevelStatements(program)
	return program, p
}

// topLevelStatements each hold one statement at the top level, among
// declarations a file may hold.
var topLevelStatements = []struct {
	name   string
	input  string
	form   string // the noun the diagnostic names the statement by
	line   int    // the 1-based position of the statement's first token
	column int
}{
	{"call", "f: (): i32 = 1\nf()\nmain: (): i32 = 0\n", "a call", 2, 1},
	{"call through a package", "import(\"host\")\nhost.host_write_all(host.host_stdout(), text_literal(\"top\\n\"))\nmain: (): i32 = 0\n", "a call", 2, 1},
	{"runtime assertion", "assert(1 == 1)\nmain: (): i32 = 0\n", "a call", 1, 1},
	{"integer literal", "1\nmain: (): i32 = 0\n", "an expression", 1, 1},
	{"empty string literal", "\"\"\nmain: (): i32 = 0\n", "an expression", 1, 1},
	{"boolean literal", "main: (): i32 = 0\ntrue\n", "an expression", 2, 1},
	{"identifier", "x: i32 = 1\nx\nmain: (): i32 = 0\n", "an expression", 2, 1},
	{"sum", "main: (): i32 = 0\n1 + 2\n", "an expression", 2, 1},
	{"parenthesized expression", "main: (): i32 = 0\n(1)\n", "an expression", 2, 1},
	{"negation", "main: (): i32 = 0\n-1\n", "an expression", 2, 1},
	{"variant", "main: (): i32 = 0\n.None\n", "an expression", 2, 1},
	{"array literal", "main: (): i32 = 0\n[1, 2]\n", "an expression", 2, 1},
	{"record literal", "P: type = struct { x: i32 }\nP { x: 1 }\nmain: (): i32 = 0\n", "an expression", 2, 1},
	{"conditional", "x: i32 = 1\nx == 1 ? true => 1 | false => 2\nmain: (): i32 = 0\n", "an expression", 2, 1},
	{"word that is no keyword", "extern f: (): i32 = 0\nmain: (): i32 = 0\n", "an expression", 1, 1},
	{"assignment", "x: i32 = 1\nx = 2\nmain: (): i32 = x\n", "an assignment", 2, 1},
	{"second statement of a line", "x: i32 = 1; x = 2\nmain: (): i32 = x\n", "an assignment", 1, 13},
	{"index assignment", "a: [4]u8\na[0] = u8(1)\nmain: (): i32 = 0\n", "an assignment", 2, 1},
	{"field assignment", "P: type = struct { x: i32 }\np: P\np.x = 3\nmain: (): i32 = p.x\n", "an assignment", 3, 1},
	{"assignment through a call and an index", "main: (): i32 = 0\n  rows(1)[2].x = 3\n", "an assignment", 2, 3},
	{"discard", "f: (): i32 = 1\n_ = f()\nmain: (): i32 = 0\n", "a discard", 2, 1},
	{"discarded claim", "_ = static_assert(1 == 1)\nmain: (): i32 = 0\n", "a discard", 1, 1},
	{"block", "{\n  y: i32 = 1\n}\nmain: (): i32 = 0\n", "a block", 1, 1},
	{"order block", "order tree {\n}\nmain: (): i32 = 0\n", "an order block", 1, 1},
	{"loop", "i: i32 = 0\nwhile i < 3 {\n  i = i + 1\n}\nmain: (): i32 = i\n", "a loop", 2, 1},
	{"break", "break\nmain: (): i32 = 0\n", "a break", 1, 1},
	{"unsafe block", "buf: [16]u8\nunsafe {\n  a: [*]u8 = span(&buf)\n}\nmain: (): i32 = 0\n", "an unsafe block", 2, 1},
}

// A statement at the top level of a file is one OAK-P1007 at its first
// token, with and without layout, and the tree still holds it: the rule
// reports, it does not drop.
func TestTopLevelStatementIsAnError(t *testing.T) {
	for _, tc := range topLevelStatements {
		t.Run(tc.name, func(t *testing.T) {
			for _, normalize := range []bool{false, true} {
				plain := New(sourceTokens(tc.input, normalize))
				held := len(plain.ParseProgram().Statements)
				if errors := plain.Errors(); len(errors) != 0 {
					t.Fatalf("layout=%v: the grammar rejects the source, which the REPL reads: %v", normalize, errors)
				}
				program, p := sourceFile(tc.input, normalize)
				diagnostics := p.Diagnostics()
				if len(diagnostics) != 1 {
					t.Fatalf("layout=%v: want one diagnostic, got %d: %v", normalize, len(diagnostics), p.Errors())
				}
				d := diagnostics[0]
				if d.Code != CodeTopLevelStatement || d.Severity != diagnostic.SeverityError || d.Category != diagnostic.CategoryParser {
					t.Errorf("layout=%v: want an error %s of the parser, got %s %s [%s]", normalize, CodeTopLevelStatement, d.Severity, d.Code, d.Category)
				}
				if got := fmt.Sprintf("%d:%d", d.Range.Start.Line+1, d.Range.Start.Character+1); got != fmt.Sprintf("%d:%d", tc.line, tc.column) {
					t.Errorf("layout=%v: reported at %s, want %d:%d", normalize, got, tc.line, tc.column)
				}
				if want := tc.form + " cannot stand at the top level of a file"; !strings.HasPrefix(d.Message, want) {
					t.Errorf("layout=%v: message %q does not begin %q", normalize, d.Message, want)
				}
				if err := d.Validate(); err != nil {
					t.Errorf("layout=%v: %v", normalize, err)
				}
				if len(program.Statements) != held {
					t.Errorf("layout=%v: the tree holds %d statements, the grammar read %d", normalize, len(program.Statements), held)
				}
			}
		})
	}
}

// What a file may hold is no diagnostic: the package clause, every import
// form, every declaration form, a nested module of declarations, and a
// `static_assert` claim (docs/spec/40-records.md section 6b), which is
// decided at compile time and never run.
func TestTopLevelDeclarationsAreAccepted(t *testing.T) {
	for _, input := range []string{
		"package main\n",
		"import(std)\n",
		"import(\"example.com/hello/geometry\")\n",
		"geo := import(\"example.com/hello/geometry\")\n",
		"h: { Key: type, hash: (Key) -> u64 } = import(\"example.com/hello/fnv\")\n",
		"{ area, scale } := import(\"example.com/hello/geometry\")\n",
		"open import(\"example.com/hello/geometry\")\n",
		"count: u32 = 0\n",
		"count := u32(0)\n",
		"counter: Atomic[u64]\n",
		"main: (): i32 = 0\n",
		"main: (): i32 {\n  x: i32 = 1\n  x = 2\n  f()\n  x\n}\n",
		"pub scale: (v: i32): i32 = v * 2\n",
		"add(l: u32, r: u32): u32 = l + r\n",
		"fn add(a: i32, b: i32): i32 = a + b\n",
		"fn (d: Dev) emit(ch: i32): i32 = ch\n",
		"operator(+) add: (a: V, b: V): V = a\n",
		"export(\"oak_add\") pub add: (a: i32, b: i32): i32 = a + b\n",
		"law: theorem (a: u32) { a == a }\n",
		"Point: type = struct { x: i32, y: i32 }\n",
		"Color: type = Red | Green | Blue\n",
		"pub(opaque) Point: type = struct { x: i32, y: i32 }\n",
		"Reader: interface = fn (self) read(buf: [*]u8) -> u32\n",
		"bin: tag = { endian: string, bytes: u32 }\n",
		"Door: protocol = {\n  initial Closed\n  open: Closed -> Open\n}\n",
		"module units {\n  pub scale: (v: i32): i32 = v * 2\n  static_assert(1 == 1)\n}\n",
		"static_assert(size_of[u32]() == u32(4))\n",
		"static_assert(1 == 1)\nmain: (): i32 = 0\n",
		";\n",
		"",
	} {
		for _, normalize := range []bool{false, true} {
			if _, p := sourceFile(input, normalize); len(p.Diagnostics()) != 0 {
				t.Errorf("layout=%v: %q: %v", normalize, input, p.Errors())
			}
		}
	}
}

// The body of a nested module is a package's single file
// (docs/spec/83-modules.md section 3.5): a statement there is the same
// error, and says where it stands.
func TestNestedModuleBodyHoldsDeclarations(t *testing.T) {
	_, p := sourceFile("module units {\n  pub scale: (v: i32): i32 = v * 2\n  scale(1)\n}\nmain: (): i32 = units.scale(2)\n", true)
	diagnostics := p.Diagnostics()
	if len(diagnostics) != 1 {
		t.Fatalf("want one diagnostic, got %v", p.Errors())
	}
	d := diagnostics[0]
	if d.Code != CodeTopLevelStatement || d.Range.Start.Line+1 != 3 || d.Range.Start.Character+1 != 3 ||
		!strings.HasPrefix(d.Message, "a call cannot stand in the body of a nested module") {
		t.Errorf("want %s at 3:3 naming the module body, got %s at %d:%d: %s", CodeTopLevelStatement, d.Code, d.Range.Start.Line+1, d.Range.Start.Character+1, d.Message)
	}
}

// The help says where the statement belongs. `main: () { }` reads as a
// function and is a variable of type () followed by a block, so the help
// spells the function; a runtime `assert` is pointed at `static_assert`.
func TestTopLevelStatementHelp(t *testing.T) {
	for _, tc := range []struct{ input, help string }{
		{"f: (): i32 = 1\nf()\n", "move it into a function; a program starts at main"},
		{"main: () { }\n", "main: () before it declares a variable; a function is written with its parameter list, main: (): () { ... }"},
		{"total: i32 {\n  1\n}\n", "total: i32 before it declares a variable; a function is written with its parameter list, total: (): i32 { ... }"},
		{"total: i32\n{\n  1\n}\n", "move it into a function; a program starts at main"},
		{"assert(1 == 1)\n", "state a fact the compiler decides with static_assert(...), or move the assertion into a function"},
	} {
		_, p := sourceFile(tc.input, true)
		diagnostics := p.Diagnostics()
		if len(diagnostics) != 1 || diagnostics[0].Code != CodeTopLevelStatement {
			t.Errorf("%q: want one %s, got %v", tc.input, CodeTopLevelStatement, p.Errors())
			continue
		}
		if rendered := diagnostics[0].PlainText(); !strings.HasSuffix(rendered, "\n  = help: "+tc.help) {
			t.Errorf("%q: want the help %q, got:\n%s", tc.input, tc.help, rendered)
		}
	}
}

// A file of nothing but statements is one mistake made many times: the
// first ten are reported and the rest are counted. The reviewer's file of
// 524,288 empty string literals is ten diagnostics and a count, not half a
// million diagnostics.
func TestTopLevelStatementsAreCounted(t *testing.T) {
	for _, tc := range []struct {
		statements int
		note       string
	}{
		{topLevelStatementLimit, ""},
		{topLevelStatementLimit + 1, "1 more statement of this file is not listed"},
		{4096, "4086 more statements of this file are not listed"},
	} {
		_, p := sourceFile(strings.Repeat("\"\"\n", tc.statements)+"main: (): i32 = 0\n", true)
		diagnostics := p.Diagnostics()
		if len(diagnostics) != topLevelStatementLimit {
			t.Fatalf("%d statements: want %d diagnostics, got %d", tc.statements, topLevelStatementLimit, len(diagnostics))
		}
		for i, d := range diagnostics {
			if d.Code != CodeTopLevelStatement || d.Range.Start.Line != i {
				t.Errorf("%d statements: diagnostic %d is %s on line %d", tc.statements, i, d.Code, d.Range.Start.Line+1)
			}
		}
		rendered := diagnostics[len(diagnostics)-1].PlainText()
		if tc.note == "" && strings.Contains(rendered, "not listed") || !strings.Contains(rendered, tc.note) {
			t.Errorf("%d statements: want the note %q on the last diagnostic, got:\n%s", tc.statements, tc.note, rendered)
		}
	}
}

// A source with syntax errors gets no second opinion: what the parser
// recovered from them is not what the programmer wrote, and the statements
// it recovered would each be reported after the mistake that made them.
func TestSyntaxErrorsSilenceTheFileRule(t *testing.T) {
	for _, input := range []string{
		"f: (): i32 = 1\nf(\nmain: (): i32 = 0\n",
		"x: i32 = 1 }\nx = 2\n",
		"defer f()\nf()\n",
	} {
		_, p := sourceFile(input, true)
		if len(p.Errors()) == 0 {
			t.Errorf("%q: want a syntax error", input)
		}
		for _, d := range p.Diagnostics() {
			if d.Code == CodeTopLevelStatement {
				t.Errorf("%q: %s beside a syntax error: %s", input, d.Code, d.Message)
			}
		}
	}
}
