package diagnostic

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/token"
)

// A token of syntax the compiler generated has no place of its own in a
// source file. Its record (token.Generated) says which clause of the
// program asked for the code, and every projection a diagnostic takes its
// place from reads it (docs/spec/15-diagnostics.md section 10): the range,
// the file and the package are the clause's, and the diagnostic says what
// was generated.

func generatedIdentifier(generated *token.Generated, line int) *ast.Identifier {
	return &ast.Identifier{
		Token: token.Token{
			SemanticContext: "#__derive_hash_S",
			TokenKind:       token.IDENT,
			Literal:         "x",
			Line:            line,
			Column:          7,
			Synthetic:       true,
			Generated:       generated,
		},
		Value: "x",
	}
}

func TestADiagnosticAboutGeneratedSyntaxIsAtItsClause(t *testing.T) {
	clause := &token.Generated{What: "derive.hash of S", Package: "example.com/app", File: "main.oak", Line: 2, Column: 23, EndLine: 2, EndColumn: 34}
	want := lsp.Range{Start: lsp.Position{Line: 1, Character: 22}, End: lsp.Position{Line: 1, Character: 33}}
	for _, line := range []int{0, 41} {
		// A builder's token has no line; a token of generated text has a
		// line of that text. Neither is a line of a file.
		node := generatedIdentifier(clause, line)
		if got := NodeToRange(node); got != want {
			t.Errorf("line %d: the range is %v, want the clause's %v", line, got, want)
		}
		if got := TokenPairToRange(&node.Token, &node.Token); got != want {
			t.Errorf("line %d: the range of a pair is %v, want the clause's %v", line, got, want)
		}
		if pkg, file := NodeOrigin(node); pkg != "example.com/app" || file != "main.oak" {
			t.Errorf("line %d: the origin is %q, %q, want the clause's", line, pkg, file)
		}
		for name, d := range map[string]*Diagnostic{
			"NewDiagnosticFromNode":          NewDiagnosticFromNode(node, "typechecker", "cannot widen i32 to u64"),
			"NewDiagnosticFromNodeWithCode":  NewDiagnosticFromNodeWithCode(node, "typechecker", "OAK-T0000", "cannot widen i32 to u64"),
			"NewDiagnosticFromToken":         NewDiagnosticFromToken(&node.Token, "typechecker", "cannot widen i32 to u64"),
			"NewDiagnosticFromTokenWithCode": NewDiagnosticFromTokenWithCode(&node.Token, "typechecker", "OAK-T0000", "cannot widen i32 to u64"),
		} {
			if d.Range != want {
				t.Errorf("%s: the diagnostic is at %v, want the clause's %v", name, d.Range, want)
			}
			if len(d.Advice) != 1 || d.Advice[0].Kind != AdviceNote || d.Advice[0].Message != "in the code the compiler generated for derive.hash of S" {
				t.Errorf("%s: the diagnostic does not say what was generated: %v", name, d.Advice)
			}
		}
		d := NewDiagnosticFromNodeWithCode(node, "typechecker", "OAK-T0000", "cannot widen i32 to u64")
		if d.Package != "example.com/app" || d.File != "main.oak" {
			t.Errorf("line %d: the diagnostic is in %q, %q, want the clause's package and file", line, d.Package, d.File)
		}
	}
}

// Generated syntax that is the text of a file a reader can open keeps its
// own lines, in that file: the literals kernel is stdlib/literals.oak.
func TestGeneratedSyntaxFromAFileKeepsItsLines(t *testing.T) {
	node := generatedIdentifier(&token.Generated{Package: "example.com/app", File: "<stdlib>/literals.oak"}, 41)
	node.Token.EndLine, node.Token.EndColumn = 41, 8
	want := lsp.Range{Start: lsp.Position{Line: 40, Character: 6}, End: lsp.Position{Line: 40, Character: 7}}
	d := NewDiagnosticFromNodeWithCode(node, "discipline", "OAK-D0103", "loop in literals_teddy_build has no statically evident bound")
	if d.Range != want || d.File != "<stdlib>/literals.oak" || d.Package != "example.com/app" {
		t.Errorf("the diagnostic is at %v in %q, %q; want %v in the library file", d.Range, d.Package, d.File, want)
	}
	if len(d.Advice) != 0 {
		t.Errorf("a line of a library file needs no note: %v", d.Advice)
	}
}

// Generated syntax that no clause asked for has no place: a line of the
// generated text would name a place in no file.
func TestGeneratedSyntaxWithoutAClauseHasNoPlace(t *testing.T) {
	node := generatedIdentifier(&token.Generated{What: "the entry of the witness"}, 12)
	d := NewDiagnosticFromNodeWithCode(node, "typechecker", "OAK-T0000", "cannot widen i32 to u64")
	if d.HasPosition() || d.File != "" {
		t.Errorf("the diagnostic is at %v in %q, want no place", d.Range, d.File)
	}
	if len(d.Advice) != 1 {
		t.Errorf("the diagnostic does not say what was generated: %v", d.Advice)
	}
}

// Source syntax is untouched: the range of its token and the origin of its
// stamp.
func TestSourceSyntaxKeepsItsPlace(t *testing.T) {
	node := generatedIdentifier(nil, 3)
	node.Token.SemanticContext = "example.com/app#main.oak"
	node.Token.EndLine, node.Token.EndColumn = 3, 8
	d := NewDiagnosticFromNode(node, "typechecker", "undefined variable: x")
	if want := (lsp.Range{Start: lsp.Position{Line: 2, Character: 6}, End: lsp.Position{Line: 2, Character: 7}}); d.Range != want || d.File != "main.oak" || d.Package != "example.com/app" || len(d.Advice) != 0 {
		t.Errorf("the diagnostic is at %v in %q, %q with %v", d.Range, d.Package, d.File, d.Advice)
	}
}
