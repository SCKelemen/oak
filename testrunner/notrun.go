package testrunner

import (
	"fmt"
	"path/filepath"
	"reflect"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/token"
)

// NotRun is a declaration that reads as a test and that `oak test` does not
// register (docs/spec/110-testing.md, "What a run does not register"). Only
// the top-level functions and concurrent declarations of the *_test.oak
// files register tests, so a function with a test's name in a nested
// module, inside a body or in another file of the package is compiled and
// never run. A run names each in a line of its own, so that it passes over
// none without a word; the line changes no status.
type NotRun struct {
	Name string
	// File is the file's name in the package directory; Line and Column
	// are the place of the declared name.
	File         string
	Line, Column int
	// Concurrent marks a `concurrent` declaration; every other one is a
	// function.
	Concurrent bool
	// Reason says why the runner does not register the declaration.
	Reason string
}

// line is the line a run prints for the declaration, of the package in
// dir.
func (n NotRun) line(dir string) string {
	name := n.Name
	if n.Concurrent {
		name += " (concurrent)"
	}
	return fmt.Sprintf("oak test: %s:%d:%d: %s is not run: %s", filepath.Join(dir, n.File), n.Line, n.Column, name, n.Reason)
}

// nearTestName reports the prefix and the kind of a name that is a test
// prefix followed by a digit, by a letter outside ASCII or by nothing
// (`Test1`, `TestÉcole`, `Test`). Such a name is no test's: a test's name
// continues with an uppercase ASCII letter or an underscore (testKind). It
// is no word either, as a prefix followed by a lowercase letter is
// (`Testing`, `Simple`, `Tables`), which the runner says nothing of.
func nearTestName(name string) (prefix, kind string) {
	for _, p := range testPrefixes {
		if !strings.HasPrefix(name, p.prefix) {
			continue
		}
		if len(name) == len(p.prefix) {
			return p.prefix, p.kind
		}
		if next := name[len(p.prefix)]; next >= '0' && next <= '9' || next >= 0x80 {
			return p.prefix, p.kind
		}
	}
	return "", ""
}

// findUnregistered fills NotRun and NestedTheorems from the package's
// files (docs/spec/110-testing.md, "What a run does not register"). A
// declaration reads as a test by the runner's own rule and by nothing
// wider: a function whose name testKind takes, or a concurrent
// declaration.
//
//   - In a test file, below the top level, the name decides: at the top
//     level that name is registered or its declaration refused.
//   - In another file of the package the name and the declaration decide:
//     what the top level of a test file would register. A function of the
//     program that happens to begin with a prefix (`TableLookup: (i: u32):
//     u32`) is the program's.
//   - At the top level of a test file, a function declared as a kind's
//     test whose name is the kind's prefix followed by a digit, by a letter
//     outside ASCII or by nothing (nearTestName).
//
// A file that is no test file and does not parse is the build's to report,
// not this search's.
func (p *Package) findUnregistered() {
	search := func(name string, test bool, root any) {
		found := unregistered{file: name, test: test, seen: map[visited]struct{}{}}
		found.walk(reflect.ValueOf(root), nil, "")
		p.NotRun = append(p.NotRun, found.notRun...)
		p.NestedTheorems = append(p.NestedTheorems, found.theorems...)
	}
	for _, file := range p.tests {
		search(file.name, true, file.tree.Root)
	}
	for _, file := range p.plain {
		tree, err := compiler.New().WithSource(filepath.Join(p.Dir, file.name), file.text).Parse().Get()
		if err != nil || tree == nil || tree.Root == nil {
			continue
		}
		search(file.name, false, tree.Root)
	}
	sort.SliceStable(p.NotRun, func(i, j int) bool {
		a, b := p.NotRun[i], p.NotRun[j]
		if a.File != b.File {
			return a.File < b.File
		}
		if a.Line != b.Line {
			return a.Line < b.Line
		}
		return a.Column < b.Column
	})
	sort.SliceStable(p.NestedTheorems, func(i, j int) bool { return p.NestedTheorems[i].Name < p.NestedTheorems[j].Name })
}

// unregistered is the search of one file.
type unregistered struct {
	file     string
	test     bool // a *_test.oak file
	notRun   []NotRun
	theorems []Test
	seen     map[visited]struct{}
}

// visited is a node the walk has entered.
type visited struct {
	pointer uintptr
	of      reflect.Type
}

var tokenType = reflect.TypeOf(token.Token{})

// walk visits every declaration under v. modules are the nested modules
// around it, outermost first, and body is the declaration whose body holds
// it, empty at the level of a package.
func (u *unregistered) walk(v reflect.Value, modules []string, body string) {
	switch v.Kind() {
	case reflect.Interface:
		if !v.IsNil() {
			u.walk(v.Elem(), modules, body)
		}
	case reflect.Pointer:
		if v.IsNil() {
			return
		}
		node := visited{v.Pointer(), v.Type()}
		if _, again := u.seen[node]; again {
			return
		}
		u.seen[node] = struct{}{}
		switch declaration := v.Interface().(type) {
		case *ast.ModuleDeclaration:
			if declaration.Name != nil {
				modules = append(modules[:len(modules):len(modules)], declaration.Name.Value)
			}
		case *ast.FunctionStatement:
			if declaration.Name != nil {
				u.function(declaration, modules, body)
				body = declaration.Name.Value
			}
		case *ast.ConcurrentDeclaration:
			if declaration.Name != nil {
				u.concurrent(declaration, modules, body)
				body = declaration.Name.Value
			}
		}
		u.walk(v.Elem(), modules, body)
	case reflect.Struct:
		if v.Type() == tokenType {
			return
		}
		for i := 0; i < v.NumField(); i++ {
			if v.Type().Field(i).IsExported() {
				u.walk(v.Field(i), modules, body)
			}
		}
	case reflect.Slice, reflect.Array:
		for i := 0; i < v.Len(); i++ {
			u.walk(v.Index(i), modules, body)
		}
	case reflect.Map:
		for _, key := range v.MapKeys() {
			u.walk(v.MapIndex(key), modules, body)
		}
	}
}

func (u *unregistered) function(fn *ast.FunctionStatement, modules []string, body string) {
	name := fn.Name.Value
	kind := testKind(name)
	switch {
	case !u.test:
		if kind != "" && validateTest(fn, kind) == nil {
			u.add(fn.Name, false, u.file+" is not a *_test.oak file")
		}
	case len(modules) == 0 && body == "":
		// Discover registers a name the rule takes, or refuses its
		// declaration.
		if prefix, near := nearTestName(name); kind == "" && near != "" && takesSignature(fn, near) {
			u.add(fn.Name, false, fmt.Sprintf("a test's name is %s followed by an uppercase ASCII letter or an underscore", prefix))
		}
	default:
		if kind != "" {
			u.add(fn.Name, false, below(modules, body, "functions"))
		}
		if fn.Theorem && body == "" {
			u.theorems = append(u.theorems, Test{Name: strings.Join(modules, ".") + "." + name, File: u.file, Line: fn.Token.Line, Kind: "theorem"})
		}
	}
}

func (u *unregistered) concurrent(declaration *ast.ConcurrentDeclaration, modules []string, body string) {
	switch {
	case !u.test:
		u.add(declaration.Name, true, u.file+" is not a *_test.oak file")
	case len(modules) != 0 || body != "":
		u.add(declaration.Name, true, below(modules, body, "declarations"))
	}
}

func (u *unregistered) add(name *ast.Identifier, concurrent bool, reason string) {
	u.notRun = append(u.notRun, NotRun{Name: name.Value, File: u.file, Line: name.Token.Line, Column: name.Token.Column, Concurrent: concurrent, Reason: reason})
}

// below says where a declaration of a test file stands when it is not at
// the top level: in the body that holds it, or else in its nested module.
func below(modules []string, body, registered string) string {
	where := "declared inside the body of " + body
	if body == "" {
		where = "declared in the nested module " + modules[len(modules)-1]
	}
	return where + "; only top-level " + registered + " of *_test.oak files register tests"
}
