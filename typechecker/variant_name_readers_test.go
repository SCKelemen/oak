package typechecker

import (
	goast "go/ast"
	goparser "go/parser"
	gotoken "go/token"
	gotypes "go/types"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"
)

// namesCompared are the comparisons of two declared names, and of the
// name of a declaration's variant with anything, that the tree writes
// outside VariantNamesDeclaration, each with what it compares. None of
// them asks whether a variant stands under its declaration's name in a
// tree whose packages have been given their internal names.
var namesCompared = map[string]string{
	"asm/check.go: param.Name.Value != other.Name.Value":                     "a parameter of an assembly unit's signature and the parameter of the Oak declaration at its place",
	"codegen/codegen.go: param.Name.Value != first.Parameters[i].Name.Value": "the parameters of two functions at one place, for functions that share a body",
	"compiler/protocols.go: a.Name.Value == b.Name.Value":                    "two optional parameters of a protocol's transitions",
	"internal/doccmd/doccmd.go: v.Name.Value == d.Name.Value":                "a variant's name and its declaration's, in a file parsed for its documentation, before any package is renamed",
	"lsp/server/completion.go: adt.Variants[0].Name.Value == adt.Name.Value": "a variant's name and its declaration's, in the file the language server parsed, before any package is renamed",
	"lsp/server/intellisense.go: checkedFn.Name.Value != fn.Name.Value":      "the names of two functions",
	"lsp/server/intellisense.go: d.Variants[0].Name.Value == d.Name.Value":   "a variant's name and its declaration's, in the file the language server parsed, before any package is renamed",
	"nativegen/horizontal_reduction.go: param.Name.Value == decl.Name.Value": "a parameter of a function and a variable its body declares",
}

// nameValue reports whether e is `<base>.Name.Value`, and its base.
func nameValue(e goast.Expr) (goast.Expr, bool) {
	value, isSelector := e.(*goast.SelectorExpr)
	if !isSelector || value.Sel.Name != "Value" {
		return nil, false
	}
	name, isSelector := value.X.(*goast.SelectorExpr)
	if !isSelector || name.Sel.Name != "Name" {
		return nil, false
	}
	return name.X, true
}

// A type that is another type, a declaration that names itself, a record
// and a record composition each have one variant under the declaration's
// own name, and a stage tells them by that. In a package that is not the
// root the declaration has an internal name, and the variant of a type
// that is another type keeps the name the program wrote, as every variant
// does (docs/spec/83-modules.md section 7). So the two names are compared
// in one place, VariantNamesDeclaration, which knows both spellings. The
// first form of the change of library request D88 moved five readers
// there and missed a sixth, which was written `v.Name.Value !=
// decl.Name.Value` in this package: the declaration that names itself was
// then refused in every package but the root.
//
// This test reads the source of the tree. It finds every comparison of
// two names of the form `x.Name.Value`, and every comparison of the name
// of an element of a declaration's variants (`x.Variants[i].Name.Value`)
// with anything, outside that one function, and holds each to a list
// that says what it compares. A new one fails here until it asks the
// function or is listed with what it compares. A variant's name compared
// with a plain string, as a look-up of a label is written, is not found
// by this test.
func TestAVariantsNameIsComparedWithItsDeclarationsInOnePlace(t *testing.T) {
	root := ".."
	found := map[string]bool{}
	files := 0
	err := filepath.WalkDir(root, func(path string, entry fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if entry.IsDir() {
			name := entry.Name()
			if name == ".git" || name == "testdata" || name == "node_modules" {
				return filepath.SkipDir
			}
			// A directory with a module file of its own is no part of
			// this module.
			if path != root {
				if _, statErr := os.Stat(filepath.Join(path, "go.mod")); statErr == nil {
					return filepath.SkipDir
				}
			}
			return nil
		}
		if !strings.HasSuffix(path, ".go") || strings.HasSuffix(path, "_test.go") {
			return nil
		}
		file, parseErr := goparser.ParseFile(gotoken.NewFileSet(), path, nil, 0)
		if parseErr != nil {
			// A file the Go parser does not read is no part of a build.
			return nil
		}
		files++
		relative := filepath.ToSlash(strings.TrimPrefix(path, root+string(filepath.Separator)))
		for _, declaration := range file.Decls {
			if function, isFunction := declaration.(*goast.FuncDecl); isFunction && relative == "typechecker/recursive_types.go" && function.Name.Name == "VariantNamesDeclaration" {
				continue
			}
			goast.Inspect(declaration, func(node goast.Node) bool {
				comparison, isBinary := node.(*goast.BinaryExpr)
				if !isBinary || (comparison.Op != gotoken.EQL && comparison.Op != gotoken.NEQ) {
					return true
				}
				left, leftIsName := nameValue(comparison.X)
				right, rightIsName := nameValue(comparison.Y)
				ofVariants := func(base goast.Expr, isName bool) bool {
					return isName && strings.Contains(gotypes.ExprString(base), ".Variants[")
				}
				if (leftIsName && rightIsName) || ofVariants(left, leftIsName) || ofVariants(right, rightIsName) {
					found[relative+": "+gotypes.ExprString(comparison)] = true
				}
				return true
			})
		}
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	if files < 300 {
		t.Fatalf("read %d Go files of the tree from %s", files, root)
	}
	var keys []string
	for key := range found {
		keys = append(keys, key)
	}
	sort.Strings(keys)
	for _, key := range keys {
		if _, listed := namesCompared[key]; !listed {
			t.Errorf("%s compares a declared name outside VariantNamesDeclaration: if it asks whether a variant stands under its declaration's name, ask that function, which knows the internal name of a declaration in a package; if it compares something else, say what in namesCompared", key)
		}
	}
	for key, what := range namesCompared {
		if !found[key] {
			t.Errorf("namesCompared lists %s (%s), which the tree no longer writes", key, what)
		}
	}
	t.Logf("%d files read; %d comparisons outside the one function, each listed", files, len(keys))
}
