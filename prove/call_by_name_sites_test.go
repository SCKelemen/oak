package prove

import (
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"sort"
	"strings"
	"testing"
)

// callByNameSites are the functions of this package that read a name the
// way a builtin's call is spelled: a `case "u8", ...` over a name, or
// typechecker.ConversionParts. The detection is asm's
// (asm/call_by_name_sites_test.go). A refinement may take a primitive's or
// a conversion's name (compiler/e2e_refinement_globals_test.go), and
// `u8(x)` is then its construction, which traps where the predicate fails
// (docs/spec/20-types.md section 12). So each site that reads a callee
// asks the checker's mark (ast.CallRefinement) first, or is reached only
// behind a caller that did; every other site reads a type's name, which a
// type position resolves to the primitive whatever the program declares
// under it. Which of the two it is, is said beside it. A site that is not
// here fails the test: say what keeps a refinement's construction from
// it, then add it.
var callByNameSites = map[string]string{
	// The lowering of a theorem over u128 (u128_bits.go).
	"u128_bits.go u128Lowerer.lowerCall":       "asks constructedRefinement first",
	"u128_bits.go u128Lowerer.inferScalarInfo": "asks constructedRefinement first",
	"u128_bits.go u128BuiltinCallee":           "the callee of a call no checker typed, for constructedRefinement",
	"u128_bits.go u128ScalarInfo":              "a type's name; lowerCall and inferScalarInfo pass it a callee only after constructedRefinement",
	// Word normal form, the certificate rung.
	"cert_wordnf.go wordNFContext.evalInvocation": "refuses ast.CallRefinement first and reads a callee only under ast.CallIntrinsic",
	"cert_wordnf.go parseWordIntName":             "a type's name; evalInvocation passes it a callee only under ast.CallIntrinsic",
	// The Lean projection's totality.
	"lean_source.go isKnownTotalLeanBuiltin": "behind projectionRequiresTotality, which takes ast.CallRefinement first",
	// The protocol fragments.
	"synthesis.go scalarConversionName": "behind synthesisPredicate and protocolScalarSyntax.expr, which refuse ast.CallRefinement first",
	// Readers of a type: a checked type names its refinement
	// (PrimitiveType.Refinement), and a type position reads a
	// primitive's spelling as the primitive.
	"cert.go defaultCounterexampleValue":   "a checked type",
	"cert.go parsePrimitiveCounterexample": "a type's name",
	"domains.go enumerableInteger":         "a type's name",
	"prove.go scalarObject":                "a checked type",
	"witness.go theoremDriver":             "a parameter's type's name",
}

func TestProverCallsReadByNameAreListed(t *testing.T) {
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
		t.Fatalf("functions that read a call by its name and are not listed: %v\nlisted and no longer reading one: %v", unlisted, gone)
	}
}
