package compiler

import (
	"bytes"
	"fmt"
	goast "go/ast"
	goparser "go/parser"
	goprinter "go/printer"
	gotoken "go/token"
	"reflect"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/opt"
	"github.com/SCKelemen/oak/regressions"
)

// The source inliner copies statements, expressions and scalar locals, and
// no declaration: a helper whose body declares a function, a generic
// function, an extern binding, a method or a type keeps its call
// (inlinableBodyWithScalarLocals; docs/spec/90-backend.md section 12). A
// declaration means something by the body it stands in, to the checker
// and to the analyses behind it, and a copy stands in another: the copy of
// a declared function made `oak vet` and a build give two answers
// (copied_bodies_test.go).
//
// The three tests of this file hold the rule from three sides: the
// inliner's own source, where one place copies a body and one gate stands
// before it; a helper with a declaration in each place a body can hold
// one; and the programs of the regression corpus and the library, where
// no expansion adds a declaration to a function.

// TestTheInlinerCopiesABodyThroughOneGate reads compiler/inline.go. It
// holds the places where the pass copies syntax to a closed list, in
// which one place copies a body; the making of a candidate to one
// function, behind the judgment of the body; and that judgment to
// refusing a declaration of a function without a condition. A change that
// adds a place where syntax is copied, or another way a body becomes a
// candidate's, fails here until the list says what it copies.
func TestTheInlinerCopiesABodyThroughOneGate(t *testing.T) {
	fset := gotoken.NewFileSet()
	file, err := goparser.ParseFile(fset, "inline.go", nil, 0)
	if err != nil {
		t.Fatal(err)
	}
	render := func(node goast.Node) string {
		var text bytes.Buffer
		if err := goprinter.Fprint(&text, fset, node); err != nil {
			t.Fatal(err)
		}
		return text.String()
	}
	// What each place copies. Only the body holds statements.
	copied := map[string]string{
		"expand: cand.body":               "the helper's body, the one copy of statements",
		"expand: p.Type":                  "the declared type of a parameter, for the temporary of its argument",
		"rewriteSlot: cand.fn.ReturnType": "the declared result, as the annotation of a declaration and as the type of a result temporary",
		"walkCall: cand.fn.ReturnType":    "the declared result, as the type of a result temporary",
		"substituteBindings: expr":        "an integer literal that stands for a parameter",
	}
	seen := map[string]int{}
	var makers []string
	var gate, made gotoken.Pos
	for _, decl := range file.Decls {
		fn, isFunction := decl.(*goast.FuncDecl)
		if !isFunction || fn.Body == nil {
			continue
		}
		name := fn.Name.Name
		// The statements that guard the node the walk stands in, innermost
		// last: a candidate enters the table of candidates only as the
		// result of the judgment.
		var guards []*goast.IfStmt
		var stack []goast.Node
		goast.Inspect(fn.Body, func(node goast.Node) bool {
			if node == nil {
				last := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				if guard, isGuard := last.(*goast.IfStmt); isGuard && len(guards) != 0 && guards[len(guards)-1] == guard {
					guards = guards[:len(guards)-1]
				}
				return true
			}
			stack = append(stack, node)
			switch n := node.(type) {
			case *goast.IfStmt:
				guards = append(guards, n)
			case *goast.CallExpr:
				callee, named := n.Fun.(*goast.Ident)
				if !named {
					break
				}
				switch callee.Name {
				case "cloneExpression", "cloneSyntax", "cloneSyntaxGraph":
					site := name + ": " + render(n.Args[0])
					seen[site]++
					if copied[site] == "" {
						t.Errorf("%s: %s copies syntax at a place the list does not hold: say there what it copies, and that it is no declaration", fset.Position(n.Pos()), site)
					}
				case "inlinableBodyWithScalarLocals":
					if name == "candidate" {
						gate = n.Pos()
					}
				}
			case *goast.CompositeLit:
				if typ, named := n.Type.(*goast.Ident); named && typ.Name == "inlineCandidate" {
					makers = append(makers, name)
					made = n.Pos()
				}
			case *goast.AssignStmt:
				for _, target := range n.Lhs {
					switch lhs := target.(type) {
					case *goast.SelectorExpr:
						if lhs.Sel.Name == "body" {
							t.Errorf("%s: %s assigns the body of a candidate after the judgment of it", fset.Position(n.Pos()), name)
						}
					case *goast.IndexExpr:
						table, isField := lhs.X.(*goast.SelectorExpr)
						if !isField || table.Sel.Name != "candidates" {
							break
						}
						judged := false
						for _, guard := range guards {
							if init, defines := guard.Init.(*goast.AssignStmt); defines && len(init.Rhs) == 1 && strings.HasSuffix(render(init.Rhs[0]), ".candidate(fn)") {
								judged = true
							}
						}
						if !judged {
							t.Errorf("%s: %s enters a candidate that is not the result of candidate(fn) where it stands", fset.Position(n.Pos()), name)
						}
					}
				}
			}
			return true
		})
		if name != "inlinableBodyWithScalarLocals" {
			continue
		}
		// The judgment refuses a declaration with no condition.
		refuses := false
		goast.Inspect(fn.Body, func(node goast.Node) bool {
			clause, isClause := node.(*goast.CaseClause)
			if !isClause {
				return true
			}
			types := map[string]bool{}
			for _, typ := range clause.List {
				types[render(typ)] = true
			}
			if !types["*ast.FunctionStatement"] {
				return true
			}
			for _, family := range []string{"*ast.ADTType", "*ast.FunctionLiteral"} {
				if !types[family] {
					t.Errorf("the case of a declaration of a function does not hold %s: the declarations are refused together", family)
				}
			}
			if len(clause.Body) != 0 && render(clause.Body[0]) == "ok = false" {
				refuses = true
			}
			return true
		})
		if !refuses {
			t.Errorf("inlinableBodyWithScalarLocals has no case that refuses *ast.FunctionStatement before any condition")
		}
	}
	for site, what := range copied {
		if seen[site] == 0 {
			t.Errorf("the list holds %s (%s), and the pass has no such place: take it out of the list", site, what)
		}
	}
	if len(makers) != 1 || makers[0] != "candidate" {
		t.Errorf("a candidate is made in %v, want in candidate alone: the judgment of the body stands there", makers)
	}
	if gate == gotoken.NoPos || made == gotoken.NoPos || gate > made {
		t.Errorf("candidate does not judge the body (inlinableBodyWithScalarLocals) before it makes the candidate")
	}
	if seen["expand: cand.body"] != 1 {
		t.Errorf("expand copies a body %d times, want once", seen["expand: cand.body"])
	}
}

// declaredInAHelper is one thing a helper's body can declare.
type declaredInAHelper struct {
	name string
	// prelude are declarations of the package it needs.
	prelude string
	// lines are the declaration, as statements of a body.
	lines []string
}

var declaredInHelpers = []declaredInAHelper{
	{name: "a function", lines: []string{"g: (v: u32): u32 = v + u32(1)"}},
	{name: "a generic function", lines: []string{"g[T]: (v: T): T = v"}},
	{name: "a generic function with a constraint", prelude: "Shape: type = { v: u32 }\n", lines: []string{"g[T: Shape]: (v: T): u32 = v.v"}},
	{name: "a function with an extensible-record parameter", lines: []string{"g: (v: { r | v: u32 }): u32 = v.v"}},
	{name: "an extern binding", lines: []string{`g: (v: c.Int): c.Int = c.extern("abs")`}},
	{name: "a method", prelude: "Mode: type = On | Off\n", lines: []string{"fn (s: Mode) g(v: u32): u32 = v"}},
	{name: "a type", lines: []string{"Local: type = struct { v: u32 }"}},
	{name: "a function that declares a function", lines: []string{"g: (v: u32): u32 {", "  inner: (w: u32): u32 = w", "  v", "}"}},
}

// placesInAHelper are the places a body can hold a declaration in: each
// takes the declaration's lines and returns the statements of the
// helper's body before its value.
var placesInAHelper = []struct {
	name string
	wrap func(lines []string) []string
}{
	{"a statement of the body", func(lines []string) []string { return lines }},
	{"a block of the body", func(lines []string) []string { return blockOfAHelper("{", lines, "}") }},
	{"the arm of a conditional", func(lines []string) []string { return blockOfAHelper("x == u32(0) ? {", lines, "} | { }") }},
	{"an unsafe block", func(lines []string) []string { return blockOfAHelper("unsafe {", lines, "}") }},
}

func blockOfAHelper(open string, lines []string, end string) []string {
	out := []string{open}
	for _, line := range lines {
		out = append(out, "  "+line)
	}
	return append(out, end)
}

// TestAHelperThatDeclaresAnythingKeepsItsCall writes a helper with each
// kind of declaration in each place of its body, the declaration used by
// nothing, beside the same helper without it. The helper without it is
// expanded into its caller, so the program shows something; the helper
// with it is not, the check a build makes says what the check `oak vet`
// makes says, and the program gives its value in the interpreter on both
// trees.
func TestAHelperThatDeclaresAnythingKeepsItsCall(t *testing.T) {
	program := func(prelude string, statements []string) string {
		var out strings.Builder
		out.WriteString(prelude)
		out.WriteString("f: (x: u32): u32 {\n")
		for _, line := range statements {
			out.WriteString("  " + line + "\n")
		}
		out.WriteString("  x + u32(1)\n}\n\nmain: (): i32 = i32_bits_u32(f(u32(41)))\n")
		return out.String()
	}
	expands := func(t *testing.T, source string) (expanded bool, written, built string) {
		t.Helper()
		comp := func(inlined bool) (*SemanticModel, error) {
			c := New().WithSource("helper.oak", source).WithCodegenChecks()
			c.options.InlineHelpers = inlined
			return c.Check().Get()
		}
		asWritten, err := comp(false)
		written = copiedBodyVerdict(asWritten, err, true)
		asBuilt, err := comp(true)
		built = copiedBodyVerdict(asBuilt, err, true)
		if asWritten == nil || asBuilt == nil {
			return false, written, built
		}
		for _, model := range []*SemanticModel{asWritten, asBuilt} {
			if got := interpretModel(t, model); got != 42 {
				t.Errorf("the interpreter gives %d, and the source gives 42\n%s", got, source)
			}
		}
		_, expanded = decision(asBuilt.Optimizations, OptimizationInlineLeaf, opt.Passed, "main", "inlined f ")
		return expanded, written, built
	}
	if expanded, written, built := expands(t, program("", nil)); !expanded || written != "accepted" || built != "accepted" {
		t.Fatalf("the helper that declares nothing is not expanded into main (%t; `oak vet`: %s; a build: %s): the test shows nothing", expanded, written, built)
	}
	kept := 0
	for _, declared := range declaredInHelpers {
		for _, place := range placesInAHelper {
			t.Run(declared.name+" in "+place.name, func(t *testing.T) {
				source := program(declared.prelude, place.wrap(declared.lines))
				expanded, written, built := expands(t, source)
				if written != built {
					t.Errorf("`oak vet` and a build do not say the same of the program\n  the check as written:  %s\n  with helpers expanded: %s\n%s", written, built, source)
				}
				if expanded {
					t.Errorf("f declares %s in %s and is expanded into main\n%s", declared.name, place.name, source)
				}
				if strings.HasPrefix(written, "accepted") {
					kept++
				}
			})
		}
	}
	if kept == 0 {
		t.Errorf("no program with a declaration in its helper is accepted: the test shows nothing")
	}
	t.Logf("%d of %d helpers with a declaration are accepted, each with its call kept", kept, len(declaredInHelpers)*len(placesInAHelper))
}

// declarationsBelow counts, for each function of the package, the
// declarations its body holds at any depth: functions, the templates and
// the instances the checker placed among them, methods, extern bindings,
// types and function literals.
func declarationsBelow(program *ast.Program) map[string]int {
	counts := map[string]int{}
	for _, stmt := range program.Statements {
		fn, isFunction := stmt.(*ast.FunctionStatement)
		if !isFunction || fn.Name == nil || fn.Body == nil {
			continue
		}
		name := fn.BindingName()
		walkSyntax(reflect.ValueOf(fn.Body), func(node any) bool {
			switch node.(type) {
			case *ast.FunctionStatement, *ast.ADTType, *ast.FunctionLiteral:
				counts[name]++
			}
			return true
		})
	}
	return counts
}

// TestNoExpansionAddsADeclarationToTheCorpus checks every case of the
// regression corpus that the front end accepts, and the program that
// imports the whole library, as `oak vet` does and as a build does, and
// holds each function of the expanded program to the declarations the
// program as written has in it: an expansion that copied a declaration
// would add one to the function it lands in, under whatever name.
func TestNoExpansionAddsADeclarationToTheCorpus(t *testing.T) {
	cases, err := regressions.LoadCases(libraryMarkCorpus)
	if err != nil {
		t.Fatal(err)
	}
	programs, expansions, declaring, declarations := 0, 0, 0, 0
	one := func(name string, comp func() (Compilation, error)) {
		check := func(inlined bool) *SemanticModel {
			c, err := comp()
			if err != nil {
				t.Fatal(err)
			}
			c = c.WithCodegenChecks()
			c.options.InlineHelpers = inlined
			model, err := c.Check().Get()
			if err != nil {
				return nil
			}
			return model
		}
		written := check(false)
		if written == nil {
			return
		}
		built := check(true)
		if built == nil {
			t.Errorf("%s: `oak vet` accepts the program and the check a build makes refuses it", name)
			return
		}
		programs++
		before, after := declarationsBelow(written.Tree.Root), declarationsBelow(built.Tree.Root)
		for _, n := range before {
			declarations += n
		}
		if len(before) != 0 {
			declaring++
		}
		var functions []string
		for fn := range after {
			functions = append(functions, fn)
		}
		sort.Strings(functions)
		for _, fn := range functions {
			if after[fn] != before[fn] {
				t.Errorf("%s: %s holds %d declarations in the program as written and %d with helpers expanded: an expansion copied one", name, ast.SourceSpelling(fn), before[fn], after[fn])
			}
		}
		for _, remark := range built.Optimizations.Remarks {
			if remark.Transform != OptimizationInlineLeaf {
				continue
			}
			var callee string
			var count int
			if _, err := fmt.Sscanf(remark.Message, "inlined %s %d time(s)", &callee, &count); err == nil {
				expansions += count
			}
		}
	}
	for _, c := range cases {
		if !c.Frontend.Accept {
			continue
		}
		one(c.Name, func() (Compilation, error) { return libraryMarkCompilation(c.Path) })
	}
	source, packages := libraryMarkLibrarySource()
	dir := t.TempDir()
	one(fmt.Sprintf("the %d packages of the library", packages), func() (Compilation, error) {
		return New().WithSessionSources(dir, map[string]string{"main.oak": source}).WithImportsBeforeUse(), nil
	})
	if expansions == 0 || declaring == 0 {
		t.Errorf("%d programs with %d expansions, %d of them with a declaration in a body: the test shows nothing", programs, expansions, declaring)
	}
	t.Logf("%d programs of the corpus and the library, %d expansions; %d programs hold %d declarations in bodies, and each function holds as many with helpers expanded", programs, expansions, declaring, declarations)
}
