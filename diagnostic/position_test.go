package diagnostic

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/token"
)

// The position of a diagnostic (docs/spec/15-diagnostics.md section 10).

func sourceToken(kind token.TokenKind, literal string, line, column int) token.Token {
	return token.Token{TokenKind: kind, Literal: literal, Line: line, Column: column, EndLine: line, EndColumn: column + len(literal)}
}

// The first token of a file is at line 1, column 1, which is LSP's 0:0. A
// diagnostic there was printed without a position, because the renderer
// read a start of 0:0 as "none": `Node: type = struct { next: Node }` on the
// first line gave "error[OAK-T0000]: [type error] recursive value type ...",
// and the same declaration one line down gave "2:1:".
func TestFirstLineFirstColumnIsAPosition(t *testing.T) {
	declaration := &ast.ADTType{Token: sourceToken(token.IDENT, "Node", 1, 1)}
	d := NewDiagnosticFromNodeWithCode(declaration, "typechecker", "OAK-T0000", "recursive value type Node has infinite size")
	if !d.HasPosition() {
		t.Fatalf("a diagnostic at line 1, column 1 has no position: range %+v", d.Range)
	}
	if got, want := d.PlainText(), "error[OAK-T0000]: 1:1: recursive value type Node has infinite size"; got != want {
		t.Fatalf("PlainText() = %q, want %q", got, want)
	}
}

// The zero range is the one value that names no place: a diagnostic about a
// file or a build as a whole.
func TestDiagnosticWithoutARangeHasNoPosition(t *testing.T) {
	d := NewDiagnosticWithCode(lsp.Range{}, "compiler", "OAK-C0201", "the root package declares no main")
	if d.HasPosition() {
		t.Fatal("a diagnostic built without a range has a position")
	}
	if got, want := d.PlainText(), "error[OAK-C0201]: the root package declares no main"; got != want {
		t.Fatalf("PlainText() = %q, want %q", got, want)
	}
	d.File = "main.oak"
	if got, want := d.PlainText(), "error[OAK-C0201]: main.oak:1:1: the root package declares no main"; got != want {
		t.Fatalf("PlainText() with a file = %q, want %q", got, want)
	}
}

// NodeToRange knew a closed list of node kinds and gave every other kind
// the zero range, so a diagnostic reported at a field assignment, a return,
// an if or a type parameter had no position although the node carries its
// token. Every node that carries a token has that token's range.
func TestEveryNodeKindHasItsTokensRange(t *testing.T) {
	tok := sourceToken(token.ASSIGN, "=", 8, 10)
	want := TokenToRange(&tok)
	for _, node := range []ast.Node{
		&ast.IndexAssignmentStatement{Token: tok},
		&ast.IfStatement{Token: tok},
		&ast.ReturnStatement{Token: tok},
		&ast.BreakStatement{Token: tok},
		&ast.DeferStatement{Token: tok},
		&ast.UnsafeBlock{Token: tok},
		&ast.FunctionTypeExpression{Token: tok},
		&ast.QuantifierExpression{Token: tok},
		&ast.FieldAccessorExpression{Token: tok},
		&ast.WildcardPattern{Token: tok},
		&ast.LiteralPattern{Token: tok},
		&ast.InterfaceMethod{Token: tok},
		&ast.TypeParameter{Token: tok},
		&ast.TagDeclaration{Token: tok},
		&ast.PackageStatement{Token: tok},
		&ast.ModuleDeclaration{Token: tok},
		&ast.ImportStatement{Token: tok},
		&ast.ImportExpression{Token: tok},
		&ast.ProtocolDeclaration{Token: tok},
		&ast.ConcurrentDeclaration{Token: tok},
		&ast.LiteralsDeclaration{Token: tok},
		&ast.REPLCommand{Token: tok},
		// Kinds the list did know keep their range.
		&ast.Identifier{Token: tok},
		&ast.AssignmentStatement{Token: tok},
		&ast.MatchExpression{Token: tok},
	} {
		if got := NodeToRange(node); got != want {
			t.Errorf("NodeToRange(%T) = %+v, want %+v", node, got, want)
		}
		if d := NewDiagnosticFromNode(node, "typechecker", "message"); !d.HasPosition() {
			t.Errorf("a diagnostic at a %T has no position", node)
		}
	}
}

// A node a compiler pass built carries a token without a line. Its
// diagnostic names no place; it used to name line 0, column 0.
func TestTokenWithoutALineIsNotAPosition(t *testing.T) {
	synthesized := &ast.Identifier{Token: token.Token{TokenKind: token.IDENT, Literal: "x"}, Value: "x"}
	if got := NodeToRange(synthesized); got != (lsp.Range{}) {
		t.Fatalf("NodeToRange of a node without a line = %+v, want the zero range", got)
	}
	d := NewDiagnosticFromNode(synthesized, "typechecker", "undefined variable: x")
	if d.HasPosition() {
		t.Fatalf("a diagnostic at a token without a line has a position: %+v", d.Range)
	}
	if got, want := d.PlainText(), "error[OAK-T0000]: undefined variable: x"; got != want {
		t.Fatalf("PlainText() = %q, want %q", got, want)
	}
	if got := NodeToRange(&ast.Program{}); got != (lsp.Range{}) {
		t.Fatalf("NodeToRange of a node without a token = %+v, want the zero range", got)
	}
}
