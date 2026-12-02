package asm

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"io/fs"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
)

// TestObserveChecked holds the observer to what ObserveChecked says of it:
// it is handed every function CheckWithFacts is asked about with the
// checker's answer, the findings are the ones the checker gives without
// it, a unit that comes through Check is not handed over, nothing is
// handed over once stop was called, and a stop removes its own observer
// and no later one.
func TestObserveChecked(t *testing.T) {
	parse := func(declaration, body string) (*Function, func() []string) {
		unit, errors := ParseUnit("observe.oakasm", declaration+" = {\n"+body+"\n}\n")
		if len(errors) != 0 {
			t.Fatal(errors)
		}
		signature, err := parseSignature(declaration)
		if err != nil {
			t.Fatal(err)
		}
		function := unit.Functions[0]
		return function, func() []string { return CheckWithFacts(function, signature, nil, nil) }
	}
	sum, checkSum := parse("sum: (a: u32, b: u32) -> u32", "  bind w0 = a\n  bind w1 = b\n  add w0, w0, w1\n  ret")
	// A load of an element with no guard before it: the checker refuses.
	read, checkRead := parse("read: (v: []u32, i: u32) -> u32", "  bind x0, w1 = v\n  bind w2 = i\n  ldr w0, [x0, w2, uxtw #2]\n  ret")

	admittedAlone, refusedAlone := checkSum(), checkRead()
	if len(admittedAlone) != 0 || len(refusedAlone) == 0 {
		t.Fatalf("the test wants one function the checker admits and one it refuses, and has findings %v and %v", admittedAlone, refusedAlone)
	}

	var seen []string
	stop := ObserveChecked(func(fn *Function, admitted bool) {
		seen = append(seen, fmt.Sprintf("%s %t", fn.Name, admitted))
	})
	admitted, refused := checkSum(), checkRead()
	signature, err := parseSignature("sum: (a: u32, b: u32) -> u32")
	if err != nil {
		t.Fatal(err)
	}
	Check(sum, signature, nil) // a hand-written unit's door: not observed
	stop()
	checkSum()
	checkRead()

	if want := []string{sum.Name + " true", read.Name + " false"}; !reflect.DeepEqual(seen, want) {
		t.Errorf("the observer saw %v, want %v", seen, want)
	}
	if !reflect.DeepEqual(admitted, admittedAlone) || !reflect.DeepEqual(refused, refusedAlone) {
		t.Errorf("the findings with an observer are %v and %v, and without one %v and %v", admitted, refused, admittedAlone, refusedAlone)
	}

	// A stop that comes late removes nothing but its own observer.
	var first, second int
	stopFirst := ObserveChecked(func(*Function, bool) { first++ })
	stopSecond := ObserveChecked(func(*Function, bool) { second++ })
	stopFirst()
	checkSum()
	if first != 0 || second != 1 {
		t.Errorf("after the first observer's stop, the first saw %d functions and the second %d, want 0 and 1: a stale stop removed the observer that replaced its own", first, second)
	}
	stopSecond()
	stopSecond() // and a second call of it is nothing
	checkSum()
	if first != 0 || second != 1 {
		t.Errorf("after both stops, the observers saw %d and %d functions, want 0 and 1", first, second)
	}
}

// TestNoBuildObservesChecked holds what ObserveChecked says of itself:
// nothing in a build sets an observer. No Go file of the module outside
// its tests names the function, the file that declares it apart. The
// observer is handed the function the verifier and the encoder read next,
// so the hook is for tests, where an observer that broke its word would
// break only the test that set it.
func TestNoBuildObservesChecked(t *testing.T) {
	root, err := moduleRoot()
	if err != nil {
		t.Fatal(err)
	}
	const name = "ObserveChecked"
	files, declared := 0, 0
	err = filepath.WalkDir(root, func(path string, entry fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if entry.IsDir() {
			// A directory the go tool does not read: hidden, or data.
			if base := entry.Name(); path != root && (strings.HasPrefix(base, ".") || strings.HasPrefix(base, "_") || base == "node_modules") {
				return filepath.SkipDir
			}
			return nil
		}
		if !strings.HasSuffix(path, ".go") || strings.HasSuffix(path, "_test.go") {
			return nil
		}
		source, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		files++
		if !bytes.Contains(source, []byte(name)) {
			return nil
		}
		set := token.NewFileSet()
		file, err := parser.ParseFile(set, path, source, parser.SkipObjectResolution)
		if err != nil {
			return err
		}
		ast.Inspect(file, func(node ast.Node) bool {
			if decl, isDecl := node.(*ast.FuncDecl); isDecl && decl.Recv == nil && decl.Name.Name == name && file.Name.Name == "asm" {
				declared++
				// The declaration's own name is not a use; its body is read.
				if decl.Body != nil {
					ast.Inspect(decl.Body, func(inner ast.Node) bool {
						if ident, isIdent := inner.(*ast.Ident); isIdent && ident.Name == name {
							t.Errorf("%s: %s names itself", set.Position(ident.Pos()), name)
						}
						return true
					})
				}
				return false
			}
			if ident, isIdent := node.(*ast.Ident); isIdent && ident.Name == name {
				relative, _ := filepath.Rel(root, set.Position(ident.Pos()).Filename)
				t.Errorf("%s:%d names asm.%s outside a test: nothing in a build may set an observer of the seam checker (asm/observe.go)", relative, set.Position(ident.Pos()).Line, name)
			}
			return true
		})
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	if declared != 1 {
		t.Errorf("found %d declarations of asm.%s in %d files, want one: the test no longer reads the hook it holds", declared, name, files)
	}
	if files < 100 {
		t.Errorf("read %d Go files under %s: the test no longer walks the module", files, root)
	}
}

// moduleRoot is the directory of the module's go.mod, above the test's.
func moduleRoot() (string, error) {
	dir, err := os.Getwd()
	if err != nil {
		return "", err
	}
	for {
		if _, err := os.Stat(filepath.Join(dir, "go.mod")); err == nil {
			return dir, nil
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			return "", fmt.Errorf("no go.mod above the test's directory")
		}
		dir = parent
	}
}
