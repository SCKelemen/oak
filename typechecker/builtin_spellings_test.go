package typechecker

import (
	"go/ast"
	"go/parser"
	"go/token"
	"sort"
	"strconv"
	"testing"

	oakast "github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
)

// builtinTypeSpellings (sum_instances.go) is a second list of the names
// that parseTypeExpression reads as a type of the language without a
// declaration: the refusal of a record over a parameter spelled like a
// type in scope asks it. The first list is the identifier case of
// parseTypeExpression, written twice (the second copy resolves the
// members of an intersection). These tests hold the three to one another:
// the source of each copy names exactly the list's spellings, and each
// spelling of the list resolves to a type of the language in a checker
// that has no declaration.

// notTypeSpellings are the names the identifier case reads and no type
// parameter can be confused with: the unit type is no identifier, and
// Atomic without its carrier is an error where it stands.
var notTypeSpellings = map[string]bool{"()": true, "Atomic": true}

// spellingsOfTheIdentifierCase returns the string literals of the cases
// of `switch ident.Value` in the function named name of typechecker.go.
func spellingsOfTheIdentifierCase(t *testing.T, name string) []string {
	t.Helper()
	file, err := parser.ParseFile(token.NewFileSet(), "typechecker.go", nil, 0)
	if err != nil {
		t.Fatal(err)
	}
	var spellings []string
	found := false
	for _, declaration := range file.Decls {
		function, isFunction := declaration.(*ast.FuncDecl)
		if !isFunction || function.Name.Name != name || function.Body == nil {
			continue
		}
		ast.Inspect(function.Body, func(node ast.Node) bool {
			statement, isSwitch := node.(*ast.SwitchStmt)
			if !isSwitch {
				return true
			}
			tag, isSelector := statement.Tag.(*ast.SelectorExpr)
			if !isSelector || tag.Sel.Name != "Value" {
				return true
			}
			if receiver, isName := tag.X.(*ast.Ident); !isName || receiver.Name != "ident" {
				return true
			}
			found = true
			for _, clause := range statement.Body.List {
				for _, value := range clause.(*ast.CaseClause).List {
					literal, isLiteral := value.(*ast.BasicLit)
					if !isLiteral || literal.Kind != token.STRING {
						t.Fatalf("%s: a case of the identifier switch is no string literal", name)
					}
					spelling, err := strconv.Unquote(literal.Value)
					if err != nil {
						t.Fatal(err)
					}
					spellings = append(spellings, spelling)
				}
			}
			return true
		})
	}
	if !found {
		t.Fatalf("%s has no `switch ident.Value`: the identifier case moved, and this test with it", name)
	}
	sort.Strings(spellings)
	return spellings
}

func TestBuiltinTypeSpellingsAreTheIdentifierCases(t *testing.T) {
	var want []string
	for spelling := range builtinTypeSpellings {
		want = append(want, spelling)
	}
	sort.Strings(want)
	for _, function := range []string{"parseTypeExpression", "parseTypeExpressionNonIntersection"} {
		var got []string
		for _, spelling := range spellingsOfTheIdentifierCase(t, function) {
			if !notTypeSpellings[spelling] {
				got = append(got, spelling)
			}
		}
		missing, extra := difference(want, got), difference(got, want)
		if len(missing) != 0 {
			t.Errorf("%s does not read %v as a type of the language, and builtinTypeSpellings lists them", function, missing)
		}
		if len(extra) != 0 {
			t.Errorf("%s reads %v as a type of the language without a declaration, and builtinTypeSpellings does not list them: a parameter of that spelling under a record would not be refused", function, extra)
		}
	}
}

func difference(left, right []string) []string {
	in := make(map[string]bool, len(right))
	for _, name := range right {
		in[name] = true
	}
	var only []string
	for _, name := range left {
		if !in[name] {
			only = append(only, name)
		}
	}
	return only
}

func TestBuiltinTypeSpellingsResolveWithoutADeclaration(t *testing.T) {
	for spelling := range builtinTypeSpellings {
		tc := New(object.NewEnvironment())
		resolved := tc.parseTypeExpression(&oakast.Identifier{Value: spelling})
		if resolved == nil {
			t.Errorf("%s resolves to no type in a checker without a declaration", spelling)
			continue
		}
		if nominal, isNominal := resolved.(*ADTType); isNominal {
			t.Errorf("%s resolves to the nominal type %s, the answer for a name nothing declares: it is no type of the language", spelling, nominal.Name)
		}
		if errors := tc.Errors(); len(errors) != 0 {
			t.Errorf("%s: %v", spelling, errors)
		}
	}
}
