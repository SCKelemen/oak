package typechecker

import (
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"strings"
	"testing"

	oakast "github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	oaktoken "github.com/SCKelemen/oak/token"
)

// Every type error names a place (docs/spec/15-diagnostics.md section 10;
// placed.go). A check that works on types has no syntax in hand, and its
// error is reported at the construct the checker is in.

// The merge of an intersection's fields reads types, not syntax: its error
// had no line.
func TestAnErrorOfATypeLevelCheckIsAtTheConstruct(t *testing.T) {
	const source = "A: type = struct { x: i32 }\nB: type = A & { x: u8 }\n\nmain: (): i32 = 0\n"
	tc := setupTypeChecker(source)
	tc.CheckProgram(parseProgram(source))
	for _, d := range tc.Diagnostics() {
		if !strings.Contains(d.Title, "intersection type: field x has conflicting types") {
			continue
		}
		if !d.HasPosition() || d.Range.Start.Line != 1 {
			t.Errorf("the conflict is at %v, want the intersection on line 2: %s", d.Range, d.PlainText())
		}
		return
	}
	t.Fatalf("no conflict was reported: %v", tc.Diagnostics())
}

// Each constructor of the checker's diagnostics places a diagnostic that
// has no node of its own at the construct being checked, and leaves a
// diagnostic that has one where its node is.
func TestEveryConstructorPlacesADiagnostic(t *testing.T) {
	at := func(line int) *oakast.Identifier {
		return &oakast.Identifier{Token: oaktoken.Token{TokenKind: oaktoken.IDENT, Literal: "x", Line: line, Column: 3, EndLine: line, EndColumn: 4}, Value: "x"}
	}
	tc := setupTypeChecker("main: (): i32 = 0\n")
	tc.checking = at(7)
	own := at(9)
	constructors := map[string]func(node oakast.Node){
		"addError":                      func(node oakast.Node) { tc.addError(node, "a type error") },
		"addCodedError":                 func(node oakast.Node) { tc.addCodedError(node, CodeTypeMismatch, "a type error") },
		"addTypeDiagnostic":             func(node oakast.Node) { tc.addTypeDiagnostic(node, CodeTypeMismatch, "a type error") },
		"addTypeWarning":                func(node oakast.Node) { tc.addTypeWarning(node, CodeGuardWrap, "a warning") },
		"addTypeInformation":            func(node oakast.Node) { tc.addTypeInformation(node, CodeGuardWrap, "a finding") },
		"addResourceDiagnosticWithCode": func(node oakast.Node) { tc.addResourceDiagnosticWithCode(node, CodeTypeMismatch, "a resource error") },
	}
	for name, construct := range constructors {
		for _, tt := range []struct {
			node oakast.Node
			line int
		}{{nil, 7}, {(*oakast.Identifier)(nil), 7}, {own, 9}} {
			before := len(tc.Diagnostics())
			construct(tt.node)
			added := tc.Diagnostics()[before:]
			if len(added) != 1 {
				t.Fatalf("%s added %d diagnostics", name, len(added))
			}
			if d := added[0]; !d.HasPosition() || d.Range.Start.Line+1 != tt.line {
				t.Errorf("%s: the diagnostic is at %v, want line %d", name, d.Range, tt.line)
			}
		}
	}
	// Outside every construct there is no place to give.
	tc.checking = nil
	before := len(tc.Diagnostics())
	tc.addError(nil, "about the program")
	if d := tc.Diagnostics()[before]; d.HasPosition() {
		t.Errorf("a diagnostic about the program as a whole is at %v", d.Range)
	}
	_ = diagnostic.SeverityError
}

// A constructor that builds a diagnostic from a bare range without asking
// placeOf goes around the helper: the diagnostic would have no place while
// the checker knows one. Every such call is in a function that asks.
func TestNoTypeDiagnosticIsBuiltWithoutAskingForAPlace(t *testing.T) {
	files, err := filepath.Glob("*.go")
	if err != nil {
		t.Fatal(err)
	}
	fset := token.NewFileSet()
	found := 0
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
		for _, decl := range file.Decls {
			fn, isFunction := decl.(*ast.FuncDecl)
			if !isFunction || fn.Body == nil {
				continue
			}
			var bare []token.Pos
			asks := false
			ast.Inspect(fn.Body, func(n ast.Node) bool {
				call, isCall := n.(*ast.CallExpr)
				if !isCall {
					return true
				}
				selector, isSelector := call.Fun.(*ast.SelectorExpr)
				if !isSelector {
					return true
				}
				switch selector.Sel.Name {
				case "placeOf":
					asks = true
				case "NewDiagnostic", "NewDiagnosticWithCode":
					if pkg, isPackage := selector.X.(*ast.Ident); isPackage && pkg.Name == "diagnostic" {
						bare = append(bare, call.Pos())
					}
				}
				return true
			})
			found += len(bare)
			if !asks {
				for _, pos := range bare {
					t.Errorf("%s: %s builds a diagnostic from a bare range without asking placeOf for a node", fset.Position(pos), fn.Name.Name)
				}
			}
		}
	}
	if found == 0 {
		t.Fatal("found no diagnostic built from a bare range: the test reads the wrong files")
	}
}
