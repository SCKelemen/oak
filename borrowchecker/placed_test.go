package borrowchecker

import (
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// Every diagnostic of the borrow checker names a place
// (docs/spec/15-diagnostics.md section 10). Eighteen checks of the builtin
// borrow forms had no code of their own and were reported through a helper
// that took no node: `view_as() argument must be a view variable`, with no
// line. Each names the call or the argument now. The check this test first
// named, of a subslice whose source is written in place, is gone: that
// program borrows what its bound form borrows and is accepted (defect D27
// of docs/notes/library-language-requests-2026-11.md).
func TestABorrowFormErrorIsAtTheFormOrItsArgument(t *testing.T) {
	for _, tt := range []struct {
		name, source, want string
		line               int
		at                 string
	}{
		{
			name:   "a scalar view of a call",
			source: "P: type = struct { x: u32, y: u32 }\nmain: (): i32 {\n  ps: [2]P\n  ps[0].x = u32(42)\n  v: []P = view(&ps)\n  w: []u32 = view_as[u32](subslice(v, u32(0), u32(2)))\n  i32_bits_u32(w[0])\n}\n",
			want:   "view_as() argument must be a view variable",
			line:   6, at: "subslice(v, u32(0), u32(2))",
		},
	} {
		t.Run(tt.name, func(t *testing.T) {
			bc := checkSource(t, tt.source)
			d := findBorrowDiagnostic(t, bc, CodeBorrowGeneric)
			if d.Title != tt.want {
				t.Fatalf("the error reads %q, want %q", d.Title, tt.want)
			}
			if !d.HasPosition() || d.Range.Start.Line+1 != tt.line {
				t.Fatalf("the error is at %v, want line %d: %s", d.Range, tt.line, d.PlainText())
			}
			// The token of a call is its parenthesis: the place is on the
			// argument the message is about.
			line := strings.Split(tt.source, "\n")[d.Range.Start.Line]
			if start := strings.Index(line, tt.at); d.Range.Start.Character < start || d.Range.Start.Character > start+len(tt.at) {
				t.Errorf("the error is at column %d of %q, want it on %q", d.Range.Start.Character+1, line, tt.at)
			}
		})
	}
}

// A report that gives no node goes around the helper: the diagnostic
// would have no place. No call of the two reporting functions passes nil.
func TestNoBorrowReportIsBuiltWithoutANode(t *testing.T) {
	files, err := filepath.Glob("*.go")
	if err != nil {
		t.Fatal(err)
	}
	fset := token.NewFileSet()
	calls := 0
	for _, name := range files {
		if strings.HasSuffix(name, "_test.go") {
			continue
		}
		text, err := os.ReadFile(name)
		if err != nil {
			t.Fatal(err)
		}
		file, err := parser.ParseFile(fset, name, text, 0)
		if err != nil {
			t.Fatal(err)
		}
		ast.Inspect(file, func(n ast.Node) bool {
			call, isCall := n.(*ast.CallExpr)
			if !isCall || len(call.Args) == 0 {
				return true
			}
			selector, isSelector := call.Fun.(*ast.SelectorExpr)
			if !isSelector || selector.Sel.Name != "reportBorrow" && selector.Sel.Name != "addError" {
				return true
			}
			calls++
			if node, isIdent := call.Args[0].(*ast.Ident); isIdent && node.Name == "nil" {
				t.Errorf("%s: %s is called without a node; the diagnostic would name no place", fset.Position(call.Pos()), selector.Sel.Name)
			}
			return true
		})
	}
	if calls < 50 {
		t.Fatalf("found %d reports, which is too few to be the checker's", calls)
	}
}
