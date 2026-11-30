package parser

import (
	"regexp"
	"testing"

	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
)

// tokenKindName matches the name the compiler gives a kind of token, which
// is no text a program contains.
var tokenKindName = regexp.MustCompile(`\b(IDENTITY|INT|FLOAT|STRING|EOF|ILLEGAL|TRIVIA|COMMENT)\b`)

// A syntax error names a token as the source spells it, and it is about
// the token it is reported at (docs/spec/15-diagnostics.md sections 4 and
// 10). The re-run of the review found "expected next token to be 'INT',
// received INT" for `Less: i8 = -1`: the message printed the names of two
// token kinds, and it described the token after the one that was wrong, at
// that token's position. The review had "expected next token to be
// 'IDENTITY', received INT" for a negative literal pattern
// (adt-patterns-records F18).
func TestSyntaxErrorsSpellTheTokenTheyBlame(t *testing.T) {
	cases := []struct {
		name, input  string
		line, column int // 1-based start of the primary range
		message      string
	}{
		{"negative default of a variant", "Cmp: type =\n  | Less: i8 = -1\n  | Equal: i8 = 0\n", 2, 16, "expected an integer, a string or a record literal, found '-'"},
		{"negative literal pattern", "f: (x: i32): i32 = x ? | -1 => 0 | _ => 1\n", 1, 26, "expected a pattern, found '-'"},
		{"match without arms", "main: (): i32 = 1 ?", 1, 20, "expected a pattern, found end of input"},
		{"record field that is not a name", "P: type = struct { 5: i32 }\n", 1, 20, "expected an identifier, found '5'"},
		{"field access that is not a name", "main: (): i32 {\n  p.5\n}\n", 2, 5, "expected an identifier, found '5'"},
		{"struct layout without its fields", "S: type = struct(packed) 5\n", 1, 26, "expected '{', found '5'"},
		{"argument without its comma", "x := foo(1 2)", 1, 12, "expected next token to be ')', received '2'"},
		{"group the input ends in", "(", 1, 2, "expected next token to be ')', received end of input"},
		{"import without its path", "import 5\n", 1, 8, "expected next token to be '(', received '5'"},
		{"token that begins no statement", "main: (): i32 {\n  : 1\n}\n", 2, 3, "unexpected ':': not a statement"},
		{"token that begins no type", "x: 5 = 1\n", 1, 4, "unexpected token in type expression: '5'"},
		{"token that begins no declared type", "T: type = +\n", 1, 11, "expected record type, type alias, or variant list after '=', got '+'"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			for _, normalize := range []bool{false, true} {
				var src token.Source = scanner.New(tc.input)
				if normalize {
					src = layout.New(src)
				}
				p := New(src)
				p.ParseProgram()
				found := false
				for _, d := range p.Diagnostics() {
					if d.Message == tc.message && d.Range.Start.Line+1 == tc.line && d.Range.Start.Character+1 == tc.column {
						found = true
					}
					if kind := tokenKindName.FindString(d.Message); kind != "" {
						t.Errorf("layout=%v: the message names the token kind %s: %s", normalize, kind, d.Message)
					}
				}
				if !found {
					t.Errorf("layout=%v: want %q at %d:%d, got:", normalize, tc.message, tc.line, tc.column)
					for _, d := range p.Diagnostics() {
						t.Errorf("  %s %d:%d %s", d.Code, d.Range.Start.Line+1, d.Range.Start.Character+1, d.Message)
					}
				}
			}
		})
	}
}
