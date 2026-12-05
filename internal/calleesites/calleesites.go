// Package calleesites reads Go sources of the compiler for the places
// that read the callee of a call as a name.
//
// A call written `name(...)` means a declaration of the program before it
// means a compiler builtin (docs/spec/83-modules.md section 3.4). The type
// checker decides which a call is and writes it on the call
// (ast.CallBinding), and a stage behind the checker reads that. A stage
// that compares the callee's spelling instead can take a declaration of
// the program for a builtin, or a builtin for a declaration: under `view:
// type = u16 where value > 5` the borrow checker refused the construction
// `view(x)` by the builtin's rule.
//
// So each stage has the functions that decide what a call is, in a file
// of its own, and a test that holds its sources to them: no other
// function reads the callee as a name, but the ones the test records with
// what they do with the name. The emitter's test
// (codegen/callee_sites_test.go) was the first; this package is what the
// tests of the other stages share. It reads source and builds nothing.
package calleesites

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"path/filepath"
	"sort"
	"strings"
)

// Sites is what a set of sources holds.
type Sites struct {
	// Named counts, for each function, the places that read the callee
	// of a call as a name: the field `Function` asserted to an
	// identifier, by an assertion or by a case of a type switch.
	Named map[string]int
	// Where holds the position of each such place, by function.
	Where map[string][]string
	// Binding names the functions that read what the checker wrote on a
	// call: the field `CheckedBinding`.
	Binding map[string]bool
	// File names the file each function is declared in.
	File map[string]string
}

// Read reads the Go files given. A function is named as it is declared: a
// method by its receiver's type, a dot, and its name.
func Read(paths ...string) (Sites, error) {
	sites := Sites{Named: map[string]int{}, Where: map[string][]string{}, Binding: map[string]bool{}, File: map[string]string{}}
	set := token.NewFileSet()
	for _, path := range paths {
		file, err := parser.ParseFile(set, path, nil, 0)
		if err != nil {
			return sites, err
		}
		for _, decl := range file.Decls {
			fn, isFunction := decl.(*ast.FuncDecl)
			if !isFunction || fn.Body == nil {
				continue
			}
			name := functionName(fn)
			sites.File[name] = filepath.Base(path)
			found := func(at token.Pos) {
				sites.Named[name]++
				sites.Where[name] = append(sites.Where[name], set.Position(at).String())
			}
			ast.Inspect(fn.Body, func(n ast.Node) bool {
				switch node := n.(type) {
				case *ast.TypeAssertExpr:
					if calleeField(node.X) && node.Type != nil && identifierType(node.Type) {
						found(node.Pos())
					}
				case *ast.TypeSwitchStmt:
					var subject ast.Expr
					switch assign := node.Assign.(type) {
					case *ast.AssignStmt:
						if len(assign.Rhs) == 1 {
							subject = assign.Rhs[0]
						}
					case *ast.ExprStmt:
						subject = assign.X
					}
					assertion, isAssertion := subject.(*ast.TypeAssertExpr)
					if !isAssertion || !calleeField(assertion.X) {
						return true
					}
					for _, clause := range node.Body.List {
						for _, typ := range clause.(*ast.CaseClause).List {
							if identifierType(typ) {
								found(node.Pos())
							}
						}
					}
				case *ast.SelectorExpr:
					if node.Sel.Name == "CheckedBinding" {
						sites.Binding[name] = true
					}
				}
				return true
			})
		}
	}
	return sites, nil
}

// ReadDir reads the Go files of a directory that are no tests. With names
// given it reads those files of the directory and no others.
func ReadDir(dir string, names ...string) (Sites, error) {
	var paths []string
	if len(names) != 0 {
		for _, name := range names {
			paths = append(paths, filepath.Join(dir, name))
		}
		return Read(paths...)
	}
	all, err := filepath.Glob(filepath.Join(dir, "*.go"))
	if err != nil {
		return Sites{}, err
	}
	for _, path := range all {
		if !strings.HasSuffix(path, "_test.go") {
			paths = append(paths, path)
		}
	}
	return Read(paths...)
}

// Record is one function that reads the callee of a call as a name outside
// the stage's deciding functions: how many places, and what they do with
// the name.
type Record struct {
	Sites int
	What  string
}

// Hold reports what keeps the sources from the rule, one line each, sorted:
//
//   - a function of deciders, which are the stage's functions that say
//     what a call is, that is gone, or that does not read the checker's
//     binding;
//   - a function that reads the callee of a call as a name and is neither
//     a decider nor recorded;
//   - a record whose function is gone, whose count moved, or that does not
//     say what the function does with the name.
//
// The record is exact, so that a new reading is written down with its
// reason, which is where a reviewer reads that it does not decide what a
// call is by its spelling.
func (sites Sites) Hold(deciders []string, recorded map[string]Record) []string {
	var problems []string
	decides := map[string]bool{}
	for _, name := range deciders {
		decides[name] = true
		switch {
		case sites.File[name] == "":
			problems = append(problems, fmt.Sprintf("%s is named as a function that decides what a call is, and the sources have none of the name", name))
		case !sites.Binding[name]:
			problems = append(problems, fmt.Sprintf("%s decides what a call is and does not read what the checker bound the call to (ast.CallBinding)", name))
		}
	}
	for name, count := range sites.Named {
		if decides[name] {
			continue
		}
		record, known := recorded[name]
		switch {
		case !known:
			problems = append(problems, fmt.Sprintf("%s reads the callee of a call as a name (%s) and is not recorded: ask one of the stage's deciding functions, or record what the read does with the name", name, strings.Join(sites.Where[name], ", ")))
		case record.Sites != count:
			problems = append(problems, fmt.Sprintf("%s reads the callee of a call as a name at %d places, and %d are recorded (%s)", name, count, record.Sites, strings.Join(sites.Where[name], ", ")))
		}
	}
	for name, record := range recorded {
		if _, present := sites.Named[name]; !present {
			problems = append(problems, fmt.Sprintf("%s is recorded and no longer reads the callee of a call as a name: take the record out", name))
		}
		if strings.TrimSpace(record.What) == "" {
			problems = append(problems, fmt.Sprintf("%s is recorded without what its read does", name))
		}
	}
	sort.Strings(problems)
	return problems
}

func functionName(fn *ast.FuncDecl) string {
	if fn.Recv == nil || len(fn.Recv.List) != 1 {
		return fn.Name.Name
	}
	receiver := fn.Recv.List[0].Type
	if star, isStar := receiver.(*ast.StarExpr); isStar {
		receiver = star.X
	}
	if index, isIndex := receiver.(*ast.IndexExpr); isIndex {
		receiver = index.X
	}
	if named, isNamed := receiver.(*ast.Ident); isNamed {
		return named.Name + "." + fn.Name.Name
	}
	return fn.Name.Name
}

func identifierType(expr ast.Expr) bool {
	star, isStar := expr.(*ast.StarExpr)
	if !isStar {
		return false
	}
	named, isNamed := star.X.(*ast.SelectorExpr)
	return isNamed && named.Sel.Name == "Identifier"
}

func calleeField(expr ast.Expr) bool {
	selector, isSelector := expr.(*ast.SelectorExpr)
	return isSelector && selector.Sel.Name == "Function"
}
