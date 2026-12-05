package asmtest

import (
	"go/parser"
	"go/token"
	"io/fs"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/layout"
	oakparser "github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// MarkLibraryCalls reads a call by its spelling. Only a test may stand in
// for the checker that way: no file of the module that is not a test
// imports this package.
func TestOnlyTestsImportThisPackage(t *testing.T) {
	const path = "github.com/SCKelemen/oak/asm/asmtest"
	root := filepath.Join("..", "..")
	files := 0
	err := filepath.WalkDir(root, func(name string, entry fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if entry.IsDir() {
			if base := entry.Name(); name != root && (strings.HasPrefix(base, ".") || base == "testdata" || base == "node_modules") {
				return filepath.SkipDir
			}
			return nil
		}
		if !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			return nil
		}
		file, err := parser.ParseFile(token.NewFileSet(), name, nil, parser.ImportsOnly)
		if err != nil {
			return nil // not this test's to judge
		}
		files++
		for _, spec := range file.Imports {
			if imported, _ := strconv.Unquote(spec.Path.Value); imported == path {
				t.Errorf("%s imports %s: only a test may mark a call by its spelling", name, path)
			}
		}
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	if files < 100 {
		t.Fatalf("walked %d Go files from %s: the module was not found", files, root)
	}
}

func TestMarkLibraryCallsMarksTheSpelledCallsOnly(t *testing.T) {
	source := "f: (x: u32, p: u64) -> u32 = {\n  y: u32 = arm64.rev32(x) + other.rev32(x) + plain(x)\n  s: []u8 = c.borrow[u8](p, y)\n  arm64.rbit32(simd.ctz_u32(y))\n}\n"
	p := oakparser.New(layout.New(scanner.New(source)))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatal(errs)
	}
	if got := MarkLibraryCalls(program); got != 4 {
		t.Errorf("marked %d calls, want 4 (rev32, borrow, rbit32, ctz_u32)", got)
	}
	if got := MarkLibraryCalls(program); got != 0 {
		t.Errorf("a second pass marked %d more calls", got)
	}
	fn := program.Statements[0].(*ast.FunctionStatement)
	if MarkLibraryCalls(fn) != 0 {
		t.Errorf("the function's calls were not all reached from the program")
	}
}
