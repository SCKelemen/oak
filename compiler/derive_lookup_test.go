package compiler

import (
	"go/ast"
	"go/parser"
	"go/token"
	"sort"
	"strings"
	"testing"
)

// A derive looks a type's name up in one place (library request D80).
//
// A derived function is written from the declaration of a type
// (docs/spec/83-modules.md section 6.6), so the derive asks the program's
// declarations for the names its request writes: the request's own type,
// the member of a record, the payload of a variant, the argument of an
// instance. A program may declare a type under the name of a builtin
// type, and where such a name is written alone as a type the checker
// reads the builtin (docs/spec/20-types.md section 11.0c). A derive that
// asked the declarations first wrote a function over the declaration's
// shape for values the checker had typed as the builtin. Beside most
// declarations the checker then refused the generated function, in text
// the program never wrote; beside `f32: type = struct { }` it accepted
// it, and the equality of a record with an `f32` member compared nothing
// of the member.
//
// The rule is asked in one function, declaredType, and the table of the
// declarations is read in one, declaration. This test reads derive.go
// and holds that no other place of it reads the table: a look-up added
// beside these two would read a builtin's name as the declaration again
// without a row of the table below (TestADeriveReadsABuiltinsNameAsChecked)
// having to notice.
func TestADeriveLooksATypeUpInOnePlace(t *testing.T) {
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "derive.go", nil, 0)
	if err != nil {
		t.Fatal(err)
	}
	// How each function of the file may use the table of declarations,
	// and which may ask declaration.
	uses := map[string]string{
		"lowerDerived": "write", // fills it from the program
		"declaration":  "read",  // the one look-up
		"instantiate":  "write", // registers an instance under its mangled name
		"orderingName": "range", // finds the type named Ordering by its variants
	}
	asks := map[string]int{
		"declaredType": 1, // a name written alone where a type stands
		"instantiate":  2, // the base of an application; the name an instance takes
	}

	found := map[string][]string{}
	asked := map[string]int{}
	builtinAsked := false
	for _, decl := range file.Decls {
		fn, isFunc := decl.(*ast.FuncDecl)
		if !isFunc || fn.Body == nil {
			continue
		}
		name := fn.Name.Name
		written := map[ast.Expr]bool{}
		ranged := map[ast.Expr]bool{}
		indexed := map[ast.Expr]bool{}
		ast.Inspect(fn.Body, func(node ast.Node) bool {
			switch n := node.(type) {
			case *ast.AssignStmt:
				for _, target := range n.Lhs {
					if index, isIndex := target.(*ast.IndexExpr); isIndex {
						written[index.X] = true
					}
				}
			case *ast.RangeStmt:
				ranged[n.X] = true
			case *ast.IndexExpr:
				indexed[n.X] = true
			case *ast.CallExpr:
				callee, isSelector := n.Fun.(*ast.SelectorExpr)
				if !isSelector {
					break
				}
				if callee.Sel.Name == "declaration" {
					asked[name]++
				}
				if pkg, isName := callee.X.(*ast.Ident); isName && pkg.Name == "typechecker" && callee.Sel.Name == "BuiltinType" && name == "declaredType" {
					builtinAsked = true
				}
			}
			return true
		})
		ast.Inspect(fn.Body, func(node ast.Node) bool {
			table, isSelector := node.(*ast.SelectorExpr)
			if !isSelector || table.Sel.Name != "types" {
				return true
			}
			use := "other"
			switch {
			case written[table]:
				use = "write"
			case ranged[table]:
				use = "range"
			case indexed[table]:
				use = "read"
			}
			found[name] = append(found[name], use)
			return true
		})
	}

	var names []string
	for name := range found {
		names = append(names, name)
	}
	for name := range uses {
		if _, present := found[name]; !present {
			names = append(names, name)
		}
	}
	sort.Strings(names)
	for _, name := range names {
		got := strings.Join(found[name], ", ")
		if want := uses[name]; got != want {
			t.Errorf("derive.go: %s uses the table of declarations as %q, and the rule gives it %q: a name written alone where a type stands is looked up through declaredType, which asks the builtin types first", name, got, want)
		}
	}
	names = names[:0]
	for name := range asked {
		names = append(names, name)
	}
	for name := range asks {
		if _, present := asked[name]; !present {
			names = append(names, name)
		}
	}
	sort.Strings(names)
	for _, name := range names {
		if asked[name] != asks[name] {
			t.Errorf("derive.go: %s asks declaration %d times, and the rule gives it %d: declaration reads a name as the program's declaration whatever it is, which is right for the base of an application and for no name that stands alone", name, asked[name], asks[name])
		}
	}
	if !builtinAsked {
		t.Errorf("derive.go: declaredType does not ask typechecker.BuiltinType")
	}
}
