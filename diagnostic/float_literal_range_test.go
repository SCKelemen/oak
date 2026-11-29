package diagnostic

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// A diagnostic on a floating-point literal is positioned at the literal,
// like one on an integer literal: docs/spec/20-types.md section 11.3.2
// makes a floating-point literal in an integer context "an error at the
// literal". The literal had no range, so the error printed no position.
func TestFloatLiteralHasARange(t *testing.T) {
	literal := &ast.FloatLiteral{
		Token: token.Token{TokenKind: token.FLOAT, Literal: "1.5", Line: 2, Column: 16, EndLine: 2, EndColumn: 19},
		Text:  "1.5",
		Value: 1.5,
	}
	if got, want := NodeToRange(literal), testRange(1, 15, 18); got != want {
		t.Fatalf("NodeToRange = %+v, want %+v", got, want)
	}
	d := NewDiagnosticFromNode(literal, "typechecker", "floating-point literal 1.5 in integer context u64")
	if text := d.PlainText(); !strings.Contains(text, ": 2:16: floating-point literal 1.5") {
		t.Fatalf("PlainText() does not carry the literal's position:\n%s", text)
	}
}
