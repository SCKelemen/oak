package parser

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
)

// TestCoreSyntaxCodes is the structural test (docs/spec/15-diagnostics.md
// section 12) of the core syntax codes (section 2): each input raises its
// condition's stable code at the expected position, with and without
// layout, whatever the wording.
func TestCoreSyntaxCodes(t *testing.T) {
	cases := []struct {
		code, input  string
		line, column int    // 1-based start of the primary range
		message      string // a fragment of the current wording
	}{
		{CodeUnexpectedToken, "x := foo(1 2)", 1, 12, "expected next token to be ')'"},
		{CodeExpectedExpression, "x := 1 +", 1, 9, "expected an expression, found end of input"},
		{CodeExpectedExpression, "x := 1 + )", 1, 8, `expected operand after "+"`},
		{CodeStrayToken, "}", 1, 1, "no block is open here"},
		{CodeUnclosedBlock, "fn f(): () = {", 1, 14, "missing closing brace"},
		{CodeMalformedToken, `s := "hello`, 1, 6, "unclosed string literal"},
		{CodeMalformedNumber, "x := 99999999999999999999999", 1, 6, "integer literal out of range"},
		{CodeMalformedNumber, "x := 2r102", 1, 6, "invalid radix literal"},
		{CodeExpectedType, "x: = 1", 1, 4, "unexpected token in type expression: '='"},
		{CodeExpectedType, "T: type = 3", 1, 11, "expected record type, type alias, or variant list after '=', got '3'"},
		{CodeReturnRule, "x: i32 = true ? { return 3 } | 0", 1, 19, "return is only allowed inside a function body"},
		{CodeReturnRule, "f: (): u32 {\n  return\n}", 2, 3, "return needs the function's value"},
		{CodeConditionalThirdArm, "x := c ? a | b | d", 1, 16, "a `?` conditional has two arms and this `|` would start a third"},
		{CodeUnexpectedToken, "p := P { x: 1 y: 2 }", 1, 15, "expected ',' or '}' after record field value"},
	}
	for _, tc := range cases {
		t.Run(tc.code+"/"+tc.input, func(t *testing.T) {
			for _, normalize := range []bool{false, true} {
				var src token.Source = scanner.New(tc.input)
				if normalize {
					src = layout.New(src)
				}
				p := New(src)
				p.ParseProgram()
				found := false
				for _, d := range p.Diagnostics() {
					if string(d.Code) == tc.code && strings.Contains(d.Message, tc.message) &&
						d.Range.Start.Line+1 == tc.line && d.Range.Start.Character+1 == tc.column {
						found = true
					}
				}
				if !found {
					t.Errorf("layout=%v: want %s %q at %d:%d, got:", normalize, tc.code, tc.message, tc.line, tc.column)
					for _, d := range p.Diagnostics() {
						t.Errorf("  %s %d:%d %s", d.Code, d.Range.Start.Line+1, d.Range.Start.Character+1, d.Message)
					}
				}
			}
		})
	}
}
