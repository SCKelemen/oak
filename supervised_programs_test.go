package main

import (
	"fmt"
	"go/ast"
	"go/build"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"testing"
)

// Every program a command starts is started through internal/childproc,
// which ends it with the command (docs/spec/115-tooling.md section 1,
// "Signals"). Found on 2026-12-04: eleven calls started one with os/exec
// themselves, and those programs went on when a signal or a time limit
// ended the command.
//
// The test reads every Go file that the oak command links and that is not
// a test, and fails on a program that is constructed there and not handed
// to the supervisor, unless the call is on the list below with its reason.

// outsideTheSupervisor are the functions that construct a program and
// start it themselves, each with why it may.
var outsideTheSupervisor = map[string]string{
	"bitwisecheck/extraction.go: extractArchive": "the decompressor of the bitwise checker's installation; no command of oak and no program under tools/ reaches the package, only tests of ./compiler do, and the package ends its programs itself, by its context",
	"bitwisecheck/process.go: runProcess":        "the programs of the bitwise checker's installation, as above",
}

// supervisedStarts are the functions of internal/childproc that take a
// program and start it.
var supervisedStarts = map[string]bool{"Run": true, "Output": true, "CombinedOutput": true, "Start": true, "RunForeground": true}

// directStarts are the methods of a program that start it.
var directStarts = map[string]bool{"Run": true, "Output": true, "CombinedOutput": true, "Start": true}

// linkedGoFiles lists the Go files of the packages of this module that the
// root package imports, itself included, that are not tests: the files
// the go tool would build here, and the ones it leaves out for another
// system.
func linkedGoFiles(t *testing.T) []string {
	t.Helper()
	module := ""
	manifest, err := os.ReadFile("go.mod")
	if err != nil {
		t.Fatal(err)
	}
	for _, line := range strings.Split(string(manifest), "\n") {
		if rest, found := strings.CutPrefix(strings.TrimSpace(line), "module "); found {
			module = strings.TrimSpace(rest)
			break
		}
	}
	if module == "" {
		t.Fatal("go.mod names no module")
	}
	var files []string
	seen := map[string]bool{".": true}
	for queue := []string{"."}; len(queue) > 0; queue = queue[1:] {
		dir := queue[0]
		pkg, err := build.Default.ImportDir(dir, 0)
		if err != nil {
			t.Fatalf("%s: %v", dir, err)
		}
		for _, list := range [][]string{pkg.GoFiles, pkg.CgoFiles, pkg.IgnoredGoFiles} {
			for _, name := range list {
				if !strings.HasSuffix(name, "_test.go") {
					files = append(files, filepath.Join(dir, name))
				}
			}
		}
		for _, imported := range pkg.Imports {
			rest, local := strings.CutPrefix(imported, module+"/")
			if !local {
				continue
			}
			next := filepath.FromSlash(rest)
			if !seen[next] {
				seen[next] = true
				queue = append(queue, next)
			}
		}
	}
	sort.Strings(files)
	return files
}

// importedAs is the name a file gives the package of path, or "".
func importedAs(file *ast.File, path string) string {
	for _, spec := range file.Imports {
		if imported, err := strconv.Unquote(spec.Path.Value); err != nil || imported != path {
			continue
		}
		if spec.Name != nil {
			return spec.Name.Name
		}
		return path[strings.LastIndex(path, "/")+1:]
	}
	return ""
}

// selects reports whether call is pkg.name(...), for one of names.
func selects(call *ast.CallExpr, pkg string, names map[string]bool) bool {
	selector, isSelector := call.Fun.(*ast.SelectorExpr)
	if !isSelector || !names[selector.Sel.Name] {
		return false
	}
	qualifier, isIdentifier := selector.X.(*ast.Ident)
	return isIdentifier && pkg != "" && qualifier.Name == pkg
}

// isProgramType reports whether a parameter's type is a pointer to the
// program type of os/exec, which the file imports as execName.
func isProgramType(parameter ast.Expr, execName string) bool {
	pointer, isPointer := parameter.(*ast.StarExpr)
	if !isPointer {
		return false
	}
	selector, isSelector := pointer.X.(*ast.SelectorExpr)
	if !isSelector || selector.Sel.Name != "Cmd" {
		return false
	}
	qualifier, isIdentifier := selector.X.(*ast.Ident)
	return isIdentifier && qualifier.Name == execName
}

// A use is what a function does with the programs it holds: the ones it
// hands to the supervisor and the ones it starts itself, by the variable
// that holds each or by the call that constructs it.
type programUse struct {
	handed, started           map[string]bool
	handedCalls, startedCalls map[*ast.CallExpr]bool
}

// useOf reads what a function body does with programs. starters are the
// functions of the package that hand a parameter of theirs to the
// supervisor, each with that parameter's place: a program given to one is
// handed to the supervisor too.
func useOf(body *ast.BlockStmt, childprocName string, starters map[string]int) programUse {
	use := programUse{handed: map[string]bool{}, started: map[string]bool{}, handedCalls: map[*ast.CallExpr]bool{}, startedCalls: map[*ast.CallExpr]bool{}}
	hand := func(program ast.Expr) {
		switch program := program.(type) {
		case *ast.Ident:
			use.handed[program.Name] = true
		case *ast.CallExpr:
			use.handedCalls[program] = true
		}
	}
	ast.Inspect(body, func(node ast.Node) bool {
		call, isCall := node.(*ast.CallExpr)
		if !isCall {
			return true
		}
		if selects(call, childprocName, supervisedStarts) && len(call.Args) == 1 {
			hand(call.Args[0])
		}
		if helper, isIdentifier := call.Fun.(*ast.Ident); isIdentifier {
			if place, starts := starters[helper.Name]; starts && place < len(call.Args) {
				hand(call.Args[place])
			}
		}
		if selector, isSelector := call.Fun.(*ast.SelectorExpr); isSelector && directStarts[selector.Sel.Name] && len(call.Args) == 0 {
			switch program := selector.X.(type) {
			case *ast.Ident:
				use.started[program.Name] = true
			case *ast.CallExpr:
				use.startedCalls[program] = true
			}
		}
		return true
	})
	return use
}

func TestProgramsAreStartedThroughTheSupervisor(t *testing.T) {
	const supervisor = "github.com/SCKelemen/oak/internal/childproc"
	constructors := map[string]bool{"Command": true, "CommandContext": true}
	// What starts a process without os/exec.
	processes := map[string]map[string]bool{"os": {"StartProcess": true}, "syscall": {"ForkExec": true, "StartProcess": true, "Exec": true}}
	paths := linkedGoFiles(t)
	if len(paths) < 500 {
		t.Fatalf("%d Go files are linked, which is not the tree", len(paths))
	}
	set := token.NewFileSet()
	packages := map[string][]*ast.File{}
	names := map[*ast.File]string{}
	for _, path := range paths {
		if filepath.Dir(path) == filepath.Join("internal", "childproc") {
			continue
		}
		file, err := parser.ParseFile(set, path, nil, parser.SkipObjectResolution)
		if err != nil {
			t.Fatal(err)
		}
		packages[filepath.Dir(path)] = append(packages[filepath.Dir(path)], file)
		names[file] = filepath.ToSlash(path)
	}
	constructed, supervised := 0, 0
	outside := map[string]bool{}
	for _, files := range packages {
		// The functions of the package that take a program and hand it
		// to the supervisor, as the run command's does for the user's
		// program.
		starters := map[string]int{}
		for _, file := range files {
			execName, childprocName := importedAs(file, "os/exec"), importedAs(file, supervisor)
			if execName == "" || childprocName == "" {
				continue
			}
			for _, declaration := range file.Decls {
				function, isFunction := declaration.(*ast.FuncDecl)
				if !isFunction || function.Body == nil {
					continue
				}
				use := useOf(function.Body, childprocName, nil)
				place := 0
				for _, field := range function.Type.Params.List {
					isProgram := isProgramType(field.Type, execName)
					for _, name := range field.Names {
						if isProgram && use.handed[name.Name] && !use.started[name.Name] {
							starters[function.Name.Name] = place
						}
						place++
					}
					if len(field.Names) == 0 {
						place++
					}
				}
			}
		}
		for _, file := range files {
			execName, childprocName := importedAs(file, "os/exec"), importedAs(file, supervisor)
			for _, declaration := range file.Decls {
				function, isFunction := declaration.(*ast.FuncDecl)
				if !isFunction || function.Body == nil {
					continue
				}
				where := fmt.Sprintf("%s: %s", names[file], function.Name.Name)
				// The programs the function constructs, by the variable
				// each is given to.
				var constructions []*ast.CallExpr
				held := map[*ast.CallExpr]string{}
				ast.Inspect(function.Body, func(node ast.Node) bool {
					switch node := node.(type) {
					case *ast.AssignStmt:
						for i, value := range node.Rhs {
							call, isCall := value.(*ast.CallExpr)
							if !isCall || !selects(call, execName, constructors) || i >= len(node.Lhs) {
								continue
							}
							if variable, isIdentifier := node.Lhs[i].(*ast.Ident); isIdentifier {
								held[call] = variable.Name
							}
						}
					case *ast.ValueSpec:
						for i, value := range node.Values {
							if call, isCall := value.(*ast.CallExpr); isCall && selects(call, execName, constructors) && i < len(node.Names) {
								held[call] = node.Names[i].Name
							}
						}
					case *ast.CallExpr:
						if selects(node, execName, constructors) {
							constructions = append(constructions, node)
						}
						for pkg, starts := range processes {
							if selects(node, importedAs(file, pkg), starts) {
								t.Errorf("%s starts a process without os/exec, at %s", where, set.Position(node.Pos()))
							}
						}
					}
					return true
				})
				if len(constructions) == 0 {
					continue
				}
				use := useOf(function.Body, childprocName, starters)
				for _, construction := range constructions {
					constructed++
					variable, isHeld := held[construction]
					if (use.handedCalls[construction] || (isHeld && use.handed[variable])) && !use.startedCalls[construction] && !(isHeld && use.started[variable]) {
						supervised++
						continue
					}
					outside[where] = true
					if _, listed := outsideTheSupervisor[where]; !listed {
						t.Errorf("%s constructs a program at %s and does not start it through internal/childproc: a signal or a time limit that ends the command leaves the program running. Hand it to childproc.Run, Output, CombinedOutput, Start or RunForeground, or list the function in outsideTheSupervisor with the reason", where, set.Position(construction.Pos()))
					}
				}
			}
		}
	}
	for where := range outsideTheSupervisor {
		if !outside[where] {
			t.Errorf("%s is listed as starting a program outside the supervisor and does not: take it off the list", where)
		}
	}
	t.Logf("%d Go files linked; %d programs constructed outside internal/childproc, %d started through it, %d functions on the list", len(paths), constructed, supervised, len(outside))
}
