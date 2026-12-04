package asm

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"sort"
	"strings"
	"testing"
)

// callByNameSites are the functions of this package that read a call by
// the name it is spelled with: a `case "u8", ...` over a callee's name,
// or typechecker.ConversionParts. A refinement may carry a primitive's
// or a conversion's name (docs/spec/94-assembler.md §9, "A refinement
// named like a primitive"), so each of them either asks refinementCall
// first, is reached only behind a caller that did, or reads a name that
// is not a callee's; which, is said beside it. A site that is not here
// fails the test: say what keeps a refinement from it, then add it.
var callByNameSites = map[string]string{
	// The lowering: lower takes a guard before its constructor arm and
	// refuses a marked construction no guard took; the others ask
	// refinementCall.
	"verify.go oakLowering.lower":                 "asks refinementCall before the constructor arm",
	"verify.go oakLowering.operandContract":       "takes the guard's base, then asks refinementCall",
	"verify.go oakLowering.constantIndexValue":    "asks refinementCall",
	"floats_lowering.go oakLowering.floatWidthOf": "asks refinementCall",
	"verify.go oakLowering.checkedForm":           "after lo.functions, asks refinementCall",
	"verify.go oakLowering.checkedValue":          "behind checkedForm",
	// The Go twin of the serializer written in Oak.
	"syntax.go syntaxWriter.exprNode":        "asks refinementCall before any builtin",
	"syntax.go syntaxWriter.namedSourceType": "behind exprNode's conversion arm",
	// The native lane: a refinement under a name read here leaves the
	// function to the C backend and the unit to its Oak body.
	"primitive_refinement.go nativeBuiltinSpelling": "the list of the names read",
	// Classifications.
	"call_application.go finiteApplicationBuiltin": "both callers ask refinementCall first",
	// The scalar fragment reads only calls the checker marked intrinsic.
	"scalar_source.go scalarReader.conversion": "requires ast.CallIntrinsic",
	// Readers of a type's name: in a type position a primitive's name is
	// the primitive, whatever the program declares under it.
	"verify.go contractBits":                        "a type's name",
	"verify.go globalArrayShape":                    "a type's name",
	"check.go contractClass":                        "a type's name",
	"check.go spanShape":                            "a type's name",
	"scalar_source.go scalarWidth":                  "a type's name",
	"native_certificate.go nativeCertificateScalar": "a type's name",
}

func TestCallsReadByNameAreListed(t *testing.T) {
	entries, err := os.ReadDir(".")
	if err != nil {
		t.Fatal(err)
	}
	found := map[string]bool{}
	fset := token.NewFileSet()
	for _, entry := range entries {
		name := entry.Name()
		if !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		file, err := parser.ParseFile(fset, name, nil, 0)
		if err != nil {
			t.Fatal(err)
		}
		for _, decl := range file.Decls {
			fn, isFunc := decl.(*ast.FuncDecl)
			if !isFunc || fn.Body == nil {
				continue
			}
			owner := fn.Name.Name
			if fn.Recv != nil && len(fn.Recv.List) == 1 {
				recv := fn.Recv.List[0].Type
				if star, isStar := recv.(*ast.StarExpr); isStar {
					recv = star.X
				}
				if ident, isIdent := recv.(*ast.Ident); isIdent {
					owner = ident.Name + "." + owner
				}
			}
			ast.Inspect(fn.Body, func(n ast.Node) bool {
				switch node := n.(type) {
				case *ast.CallExpr:
					if sel, isSel := node.Fun.(*ast.SelectorExpr); isSel && sel.Sel.Name == "ConversionParts" {
						found[name+" "+owner] = true
					}
				case *ast.CaseClause:
					for _, value := range node.List {
						if lit, isLit := value.(*ast.BasicLit); isLit && lit.Kind == token.STRING && lit.Value == `"u8"` {
							found[name+" "+owner] = true
						}
					}
				}
				return true
			})
		}
	}
	var unlisted, gone []string
	for site := range found {
		if _, listed := callByNameSites[site]; !listed {
			unlisted = append(unlisted, site)
		}
	}
	for site := range callByNameSites {
		if !found[site] {
			gone = append(gone, site)
		}
	}
	sort.Strings(unlisted)
	sort.Strings(gone)
	if len(unlisted) > 0 || len(gone) > 0 {
		t.Fatal(fmt.Sprintf("functions that read a call by its name and are not listed: %v\nlisted and no longer reading one: %v", unlisted, gone))
	}
}
