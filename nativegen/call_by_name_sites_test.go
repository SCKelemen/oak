package nativegen

import (
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"sort"
	"strings"
	"testing"
)

// The lane reads a call by the name it is spelled with: the scalar
// constructors, the named conversions, the checked arithmetic family,
// the float intrinsics. A refinement may carry any of those names
// (docs/spec/94-assembler.md §9, "A refinement named like a primitive"),
// and one check keeps it from every such reading:
// asm.NativePrimitiveRefinement, asked before a function is lowered.
// Two things are held here. Every function that starts a lowering
// (calls compileArm64 or compileRV64) asks the check. And the functions
// that read a call by its name are listed; all of them run inside a
// lowering, behind the check. One that is not listed fails the test: see
// that it is reached only from a lowering, then add it.
var loweringEntries = []string{
	"nativegen.go Compile",
	"nativegen.go CompileSession.CompileFor",
}

var callByNameSites = map[string]string{
	// Inside a lowering.
	"nativegen.go generator.ownExpr":                       "lowers a body CompileFor checked",
	"nativegen.go generator.typeOf":                        "lowers a body CompileFor checked",
	"nativegen.go isConversion":                            "asked while lowering",
	"nativegen.go mentionsCall":                            "asked while lowering",
	"nativegen.go mentionsFloat":                           "asked while lowering",
	"loop_array_homes.go generator.resultHomeLoopTrapFree": "asked while lowering",
	"vector_map.go mapShapeFor":                            "asked while lowering",
	"rv64.go rvGenerator.expr":                             "lowers a body CompileFor checked",
	"rv64_simd.go rvMentionsFloat":                         "asked while lowering",
	// Before one: they choose what to expand or to offer, and what they
	// choose is lowered through CompileFor, the callees it reaches
	// walked by the check.
	"inline.go instructionHelperWithin": "chooses a helper to expand; the expansion's caller is checked with its callees",
	"realize.go straightLineUnsigned":   "chooses a candidate; its realization is compiled through CompileFor",
}

func TestCallsReadByNameStandBehindTheRefinementCheck(t *testing.T) {
	entries, err := os.ReadDir(".")
	if err != nil {
		t.Fatal(err)
	}
	starts, asks, reads := map[string]bool{}, map[string]bool{}, map[string]bool{}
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
			site := name + " " + owner
			ast.Inspect(fn.Body, func(n ast.Node) bool {
				switch node := n.(type) {
				case *ast.CallExpr:
					sel, isSel := node.Fun.(*ast.SelectorExpr)
					if !isSel {
						return true
					}
					switch sel.Sel.Name {
					case "compileArm64", "compileRV64":
						starts[site] = true
					case "NativePrimitiveRefinement":
						asks[site] = true
					case "ConversionParts", "ArithmeticParts", "FloatIntrinsicName":
						reads[site] = true
					}
				case *ast.CaseClause:
					for _, value := range node.List {
						if lit, isLit := value.(*ast.BasicLit); isLit && lit.Kind == token.STRING && lit.Value == `"u8"` {
							reads[site] = true
						}
					}
				}
				return true
			})
		}
	}
	keys := func(set map[string]bool) []string {
		var out []string
		for key := range set {
			out = append(out, key)
		}
		sort.Strings(out)
		return out
	}
	if got, want := strings.Join(keys(starts), "\n"), strings.Join(loweringEntries, "\n"); got != want {
		t.Errorf("the functions that start a lowering are\n%s\nwant\n%s", got, want)
	}
	for site := range starts {
		if !asks[site] {
			t.Errorf("%s starts a lowering without asking asm.NativePrimitiveRefinement", site)
		}
	}
	listed := map[string]bool{}
	for site := range callByNameSites {
		listed[site] = true
	}
	if got, want := strings.Join(keys(reads), "\n"), strings.Join(keys(listed), "\n"); got != want {
		t.Errorf("the functions that read a call by its name are\n%s\nwant\n%s", got, want)
	}
}
