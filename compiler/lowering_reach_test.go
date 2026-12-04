package compiler

import (
	"fmt"
	"reflect"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/regressions"
	"github.com/SCKelemen/oak/typechecker"
)

// The lowering reaches every body (library request D63).
//
// The lowering turns the checked program into the one a backend is
// handed (lowering.LowerProgram). For a body it writes the annotation of
// a local whose type is inferred, the shape of a bare list literal, the
// saturation of an index wider than 64 bits, the statement form of a
// match that carries statements. It does so where it goes, and it went
// where its two switches had a case. It had none for a function literal,
// so nothing of this was done for a literal's body: `r := q` over an
// `i64` was declared `i32` and cut in every build, where the interpreter
// and both decision procedures of `oak prove` keep the value, and an
// index of 2^64 + 1 read element 1 where the same body in a function
// traps.
//
// This file holds the rule by what the lowering leaves, not by where it
// goes: a place it does not enter is found whatever holds it. Three
// things are read off the lowered program:
//
//   - a declaration without an annotation that the checker typed with a
//     type that has a spelling (typechecker.LoweredDeclarationAnnotation
//     answers for it): the lowering did not write the annotation;
//   - a bare list literal without the shape the checker can spell
//     (typechecker.LoweredListLiteralShape);
//   - a statement of a kind the lowering copies that is still the node
//     the checker saw: the lowering did not come by.
//
// Each is reported with the construct that holds it. What is left on
// purpose is recorded with its reason (loweringLeavesAsWritten), and a
// record nothing meets fails, so the list stays what the tree does.

// loweringLeft is what a lowered program still holds as the checker saw
// it, by the construct that holds it.
type loweringLeft struct {
	declarations map[string]int
	literals     map[string]int
	statements   map[string]int
	examples     map[string]string
	// programs lists, for each construct, the programs that hold
	// something the lowering left there.
	programs map[string]map[string]bool
}

func newLoweringLeft() *loweringLeft {
	return &loweringLeft{declarations: map[string]int{}, literals: map[string]int{}, statements: map[string]int{}, examples: map[string]string{}, programs: map[string]map[string]bool{}}
}

// copiedByTheLowering reports a statement of a kind the lowering always
// writes anew when it reaches one (lowering.lowerStatement): a statement
// of such a kind that is the checker's own node was not reached.
func copiedByTheLowering(node any) bool {
	switch s := node.(type) {
	case *ast.VariableDeclaration:
		return s.Value != nil
	case *ast.ExpressionStatement, *ast.AssignmentStatement, *ast.IndexAssignmentStatement, *ast.IfStatement, *ast.WhileStatement, *ast.UnsafeBlock:
		return true
	}
	return false
}

// bodyHolder names the construct that holds a body, for the nodes that
// are one: the nearest of them above a statement is where the statement
// stands.
func bodyHolder(node any) string {
	switch n := node.(type) {
	case *ast.FunctionLiteral:
		return "a function literal"
	case *ast.DeferStatement:
		return "a defer"
	case *ast.ReturnStatement:
		return "a return"
	case *ast.TryExpression:
		return "a try"
	case *ast.QuantifierExpression:
		return "a quantifier"
	case *ast.FunctionStatement:
		switch {
		case n.ExternSymbol != "":
			return "an extern function"
		case typechecker.DeclaresTemplate(n):
			return "a template"
		case n.Kernel:
			return "a kernel"
		}
		return "a function"
	case *ast.ProtocolDeclaration:
		return "a protocol"
	case *ast.ConcurrentDeclaration:
		return "a concurrent declaration"
	case *ast.ModuleDeclaration:
		return "a module"
	case *ast.InterfaceType:
		return "an interface"
	}
	return ""
}

// walkWithHolders visits every pointer node of a syntax tree with the
// body holders above it, nearest last.
func walkWithHolders(v reflect.Value, holders []string, visit func(node any, holders []string)) {
	switch v.Kind() {
	case reflect.Interface, reflect.Pointer:
		if v.IsNil() {
			return
		}
		if v.Kind() == reflect.Pointer {
			node := v.Interface()
			visit(node, holders)
			if holder := bodyHolder(node); holder != "" {
				holders = append(holders[:len(holders):len(holders)], holder)
			}
		}
		walkWithHolders(v.Elem(), holders, visit)
	case reflect.Struct:
		for i := 0; i < v.NumField(); i++ {
			if v.Type().Field(i).IsExported() {
				walkWithHolders(v.Field(i), holders, visit)
			}
		}
	case reflect.Slice:
		for i := 0; i < v.Len(); i++ {
			walkWithHolders(v.Index(i), holders, visit)
		}
	case reflect.Map:
		iter := v.MapRange()
		for iter.Next() {
			walkWithHolders(iter.Value(), holders, visit)
		}
	}
}

// whatTheLoweringLeft reads a lowered program against the checked one.
func whatTheLoweringLeft(program string, checked, lowered *ast.Program, tc *typechecker.TypeChecker, left *loweringLeft) {
	seen := map[any]bool{}
	walkSyntax(reflect.ValueOf(checked), func(node any) bool {
		if copiedByTheLowering(node) {
			seen[node] = true
		}
		return true
	})
	note := func(count map[string]int, holder, what string) {
		count[holder]++
		if left.examples[holder] == "" {
			left.examples[holder] = program + ": " + what
		}
		if left.programs[holder] == nil {
			left.programs[holder] = map[string]bool{}
		}
		left.programs[holder][program] = true
	}
	walkWithHolders(reflect.ValueOf(lowered), nil, func(node any, holders []string) {
		holder := "the package"
		if len(holders) != 0 {
			holder = holders[len(holders)-1]
		}
		switch n := node.(type) {
		case *ast.VariableDeclaration:
			if n.Type == nil && n.Value != nil {
				if annotation := tc.LoweredDeclarationAnnotation(n); annotation != nil {
					note(left.declarations, holder, fmt.Sprintf("%s is declared without its type %s", n.Name.Value, annotation.String()))
				}
			}
		case *ast.ArrayLiteral:
			if n.Type == nil {
				if shape := tc.LoweredListLiteralShape(n); shape != nil {
					note(left.literals, holder, fmt.Sprintf("a list literal is left without its shape %s", shape.String()))
				}
			}
		}
		if seen[node] {
			note(left.statements, holder, fmt.Sprintf("%T", node))
		}
	})
}

// loweringLeavesAsWritten are the constructs whose bodies the lowering
// leaves as the checker saw them, on purpose, each with why no backend
// is handed what it leaves there.
var loweringLeavesAsWritten = map[string]string{
	"a template": "a generic function declared in a body, which the checker leaves there beside its instances, typed by nothing (typechecker.DeclaresTemplate, docs/spec/20-types.md section 11.2): the lowering lowers the instances, which are the functions of the program, and no lane emits the declaration",
}

func (left *loweringLeft) report(t *testing.T) {
	t.Helper()
	fail := func(kind string, count map[string]int) {
		var holders []string
		for holder := range count {
			holders = append(holders, holder)
		}
		sort.Strings(holders)
		for _, holder := range holders {
			if kind == "statements" && loweringLeavesAsWritten[holder] != "" {
				continue
			}
			t.Errorf("the lowering leaves %d %s in %s as the checker saw them (%s): it enters every body, or loweringLeavesAsWritten says why not this one", count[holder], kind, holder, left.examples[holder])
		}
	}
	fail("declarations without an annotation", left.declarations)
	fail("list literals without a shape", left.literals)
	fail("statements", left.statements)
}

func (left *loweringLeft) String() string {
	line := func(count map[string]int) string {
		var parts []string
		for holder, n := range count {
			parts = append(parts, fmt.Sprintf("%d in %s", n, holder))
		}
		sort.Strings(parts)
		if len(parts) == 0 {
			return "none"
		}
		return strings.Join(parts, ", ")
	}
	return fmt.Sprintf("declarations without an annotation: %s; list literals without a shape: %s; statements left as written: %s",
		line(left.declarations), line(left.literals), line(left.statements))
}

// TestTheLoweringEntersEveryBodyOfTheTree lowers every case of the
// regression corpus the front end accepts, and the program that imports
// the whole library, as a build does.
func TestTheLoweringEntersEveryBodyOfTheTree(t *testing.T) {
	cases, err := regressions.LoadCases(libraryMarkCorpus)
	if err != nil {
		t.Fatal(err)
	}
	left := newLoweringLeft()
	programs, declarations := 0, 0
	lower := func(name string, comp Compilation) bool {
		comp.options.InlineHelpers = true
		lowered, err := comp.Lower().Get()
		if err != nil {
			return false
		}
		walkSyntax(reflect.ValueOf(lowered.Root), func(node any) bool {
			if _, isDeclaration := node.(*ast.VariableDeclaration); isDeclaration {
				declarations++
			}
			return true
		})
		whatTheLoweringLeft(name, lowered.Model.Tree.Root, lowered.Root, lowered.Model.TypeChecker, left)
		return true
	}
	for _, c := range cases {
		if !c.Frontend.Accept {
			continue
		}
		comp, err := libraryMarkCompilation(c.Path)
		if err != nil {
			t.Fatal(err)
		}
		if lower(c.Name, comp) {
			programs++
		}
	}
	source, packages := libraryMarkLibrarySource()
	if !lower("the library", New().WithSessionSources(t.TempDir(), map[string]string{"main.oak": source}).WithImportsBeforeUse()) {
		t.Errorf("the program that imports the %d packages of the library does not lower", packages)
	}
	left.report(t)
	for holder := range loweringLeavesAsWritten {
		if left.statements[holder] == 0 {
			t.Errorf("loweringLeavesAsWritten records %s, and no program of the corpus or the library holds a statement there that the lowering left: take the record out, or add the program", holder)
		}
	}
	t.Logf("%d programs of the corpus and the library, %d declarations: %s", programs, declarations, left)
	for holder, held := range left.programs {
		var names []string
		for name := range held {
			names = append(names, name)
		}
		sort.Strings(names)
		t.Logf("in %s: %s", holder, strings.Join(names, ", "))
	}
}
