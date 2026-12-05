package compiler_test

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/internal/genericargs"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/prove"
	"github.com/SCKelemen/oak/scanner"
)

// The faces of library request D91 (docs/notes/library-language-requests-
// 2026-11.md): what the argument of a generic package's import was read
// as in the instance, one module for each. A generic package is a
// directory, so none of them can stand in the corpus, which holds one
// file a case (regressions/README.md, "Findings tested elsewhere"); each
// is a row of the table of internal/genericargs, named here by what was
// found, and held to what `oak vet` says of it, to the value its main
// gives in the interpreter, and to what the decider written in Go says of
// its theorem, which states that value.
var genericPackageFaces = []struct {
	// was is what the compilers before the repair made of the module.
	name, row, was string
}{
	{"a type of a package that is not the root", "own/package/size", "OAK-M0108"},
	{"a type of a module nested in the root", "own/nested/size", "OAK-M0108"},
	{"a type of a package two imports from the root", "own/two-away/value", "OAK-M0108"},
	{"an imported type", "imported/root/size", "OAK-M0108"},
	{"an imported type read by a method", "imported/package/method", "OAK-M0108"},
	{"a type of a module nested in the importer", "nested-module/root/match", "OAK-M0108"},
	{"a type a selective import binds", "selective/root/field", "OAK-M0302"},
	{"a type an open import binds", "open/package/element", "OAK-M0302"},
	{"an application of a generic type of a package", "own/package/applied-read", "OAK-M0108"},
	{"an imported type, the import written below", "import-order/root/the-arguments-package-imported-after", "OAK-M0302"},
	{"an argument under the name of another parameter, swapped", "spelled-like/root/another-parameter-swapped-size", "48 for 42"},
	{"an argument under the name of another parameter, three of them", "spelled-like/root/another-parameter-rotated-size", "44 for 42"},
	{"an argument under the name of another parameter, the other a builtin", "spelled-like/root/another-parameter-chained-size", "41 for 42"},
	{"a parameter of the package named like a builtin", "spelled-like/package/a-parameter-named-like-a-builtin", "43 for 42"},
	{"an argument under the name of a value parameter", "spelled-like/root/a-value-parameter", "OAK-T1002"},
	{"an argument under the name of a member of the package", "spelled-like/root/a-member-of-the-package", "41 for 42"},
	{"an argument under the name of a parameter of a function", "spelled-like/root/a-parameter-of-a-function", "OAK-T1003"},
	{"an argument under the name of a local", "spelled-like/root/a-local-of-a-function", "OAK-T1003"},
	{"an argument under the name of a type parameter of a function", "spelled-like/root/a-type-parameter-of-a-function", "48 for 42"},
	{"an argument under the name of an alias of the package", "spelled-like/root/an-alias-of-the-package", "OAK-M0107"},
	{"an argument under a name the package imports by name", "spelled-like/root/a-selective-name-of-the-package", "OAK-R0303"},
	{"an argument before a dot under the name of an alias", "spelled-like/root/an-alias-of-the-package-before-a-dot", "OAK-M0107"},
	{"an argument under the name of a function a parameter holds", "spelled-like/root/a-function-held-under-a-builtins-name", "OAK-R0303"},
	{"an argument under the name of a member of a sealed signature", "spelled-like/package/a-type-member-of-a-sealed-signature", "OAK-M0113"},
	{"an application and a type named for it", "one-identity/root/an-application-and-Wrap_u8", "35 for 42"},
	{"an application and a type named for it, in a package", "one-identity/package/an-application-and-Wrap_8", "OAK-M0108"},
	{"an array type and a type named for it", "one-identity/root/an-array-and-u8_2", "36 for 42"},
	{"a field of the package under the parameter's name", "own-label/root/a-field-read", "7 for 42"},
	{"a method of the package under the parameter's name", "own-label/root/a-method", "7 for 42"},
	{"a function's parameter under the value parameter's name", "own-binder/root/a-parameter-under-the-value-parameters-name", "accepted, and the C compiler stopped"},
	{"a module nested in the generic package", "nested-in-the-package/root/a-module-that-reads-the-parameter", "OAK-M0101"},
	{"a derive over a record of the parameter", "behind-the-pass/package/a-derive-over-a-record-of-the-parameter", "OAK-M0108"},
	{"a generic function of the package at the parameter", "behind-the-pass/nested/a-generic-function-written-at-the-parameter", "OAK-M0108"},
	{"the package's text spelling its argument", "own-text/root/spells-its-argument", "accepted"},
	{"a value outside its kind", "no-argument/root/a-value-outside-its-kind", "accepted"},
	{"a type its package keeps private", "no-argument/root/a-type-its-package-keeps-private", "OAK-M0108"},
	{"a name its package does not declare", "no-argument/package/a-name-its-package-does-not-declare", "OAK-M0108"},
	{"a function of a package", "no-argument/root/a-function-of-a-package", "OAK-M0108"},
	{"a constant of the importer, in a package", "no-argument/package/a-constant-of-the-importer", "OAK-M0108"},
	{"a method declared on the parameter", "method-on-the-parameter/root/a-type-of-the-importer", "accepted"},
	{"the parameter called under a local of its name, at a builtin", "lost-use/root/a-callee-under-a-local-at-a-builtin", "accepted"},
	{"the parameter called under a local of its name, at a declared type", "lost-use/package/a-callee-under-a-local-at-a-declared-type", "OAK-M0108"},
	{"the parameter as a type argument under a local of its name", "lost-use/root/a-type-argument-under-a-local-at-a-builtin", "accepted"},
}

var faceCode = regexp.MustCompile(`OAK-[A-Z][0-9]+`)

// TestGenericPackageArgumentFaces holds each face to what the language
// says of it (docs/spec/83-modules.md section 6.7).
func TestGenericPackageArgumentFaces(t *testing.T) {
	rows := map[string]genericargs.Row{}
	for _, row := range genericargs.Rows() {
		rows[row.Name()] = row
	}
	for _, face := range genericPackageFaces {
		face := face
		t.Run(strings.ReplaceAll(face.name, " ", "_"), func(t *testing.T) {
			row, listed := rows[face.row]
			if !listed {
				t.Fatalf("the table has no row %s", face.row)
			}
			dir := t.TempDir()
			for name, text := range row.Files {
				file := filepath.Join(dir, filepath.FromSlash(name))
				if err := os.MkdirAll(filepath.Dir(file), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(file, []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			// What `oak vet` says.
			model, err := compiler.New().WithPackageDir(dir).WithCodegenChecks().SemanticModel().Get()
			if row.Code != "" {
				if err == nil {
					t.Fatalf("accepted, and the chapter refuses it with %s (before: %s)", row.Code, face.was)
				}
				if got := faceCode.FindString(err.Error()); got != row.Code {
					t.Fatalf("refused with %s, want %s (before: %s)\n%v", got, row.Code, face.was, err)
				}
				return
			}
			if err != nil {
				t.Fatalf("refused (before: %s)\n%v", face.was, err)
			}
			if _, err := compiler.New().WithPackageDir(dir).WithCodegenChecks().EmitC().Get(); err != nil {
				t.Fatalf("checked, and no C is emitted (before: %s)\n%v", face.was, err)
			}
			// What main gives.
			env := object.NewEnvironment()
			env.SetCheckedTypes(model.TypeChecker)
			if stopped, isError := evaluator.Eval(model.Tree.Root, env).(*object.Error); isError {
				t.Fatalf("the interpreter stopped: %s", stopped.Message)
			}
			result := evaluator.Eval(parser.New(layout.New(scanner.New("main()"))).ParseProgram(), env)
			if value, isInteger := result.(*object.Integer); !isInteger || value.Value != genericargs.Gives {
				t.Fatalf("main gives %s, want %d (before: %s)", result.Inspect(), genericargs.Gives, face.was)
			}
			// What the decider says of the theorem that states it.
			proved, err := compiler.New().WithPackageDir(dir).WithSyntaxRewrite(prove.Obligations).Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			results, err := prove.Theorems(proved, prove.DefaultCases)
			if err != nil {
				t.Fatal(err)
			}
			verdict := "not stated"
			for _, result := range results {
				if result.Name == "gives" {
					verdict = string(result.Status)
				}
			}
			if verdict != string(prove.Decided) {
				t.Fatalf("the theorem gives is %s, want %s (before: %s)", verdict, prove.Decided, face.was)
			}
		})
	}
	if len(genericPackageFaces) < 35 {
		t.Fatal(fmt.Sprintf("%d faces: the list lost some", len(genericPackageFaces)))
	}
}
