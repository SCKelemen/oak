package compiler

import (
	"fmt"
	goast "go/ast"
	goparser "go/parser"
	gotoken "go/token"
	"io/fs"
	"os"
	"path/filepath"
	"reflect"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/internal/nestedrecord"
	"github.com/SCKelemen/oak/token"
)

// A walk is at the value of a record literal's field once (library request
// D109, docs/spec/90-backend.md section 17a).
//
// A record literal declares the value of each field twice, in Fields and
// in FieldOrder, and holds one node for both. A walk by reflection went
// through both: it was at a field's value twice, and at a value nested n
// deep 2^n times. `oak vet` of a ten-line program whose one literal is
// nested 24 deep took 225 seconds, and a walk that counts what it finds
// counted twice: a local that holds a capturing literal and is mentioned
// once, in a field, was read as mentioned twice and the program refused
// (OAK-T0401) where the same call bound to a local first is built.

// nestedLiteralSource is a program whose one record literal is nested
// depth deep in literals of other types, around the local seed.
func nestedLiteralSource(depth int) string {
	var b strings.Builder
	b.WriteString("T0: type = struct { a: i32 }\n")
	for i := 1; i <= depth; i++ {
		fmt.Fprintf(&b, "T%d: type = struct { a: T%d }\n", i, i-1)
	}
	value := "T0{ a: seed }"
	for i := 1; i <= depth; i++ {
		value = fmt.Sprintf("T%d{ a: %s }", i, value)
	}
	fmt.Fprintf(&b, "main: (): i32 {\n  seed: i32 = 42\n  x: T%d = %s\n  x%s\n}\n", depth, value, strings.Repeat(".a", depth+1))
	return b.String()
}

// recordWalks are the walks by reflection of this package that have a
// case for a map. at, where a walk has a callback, is told each node or
// expression the callback is handed.
var recordWalks = []struct {
	name     string
	callback bool
	walk     func(root *ast.Program, at func(node any))
}{
	{"walkSyntax", true, func(root *ast.Program, at func(any)) {
		walkSyntax(reflect.ValueOf(root), func(node any) bool { at(node); return true })
	}},
	{"transformSyntax", true, func(root *ast.Program, at func(any)) {
		_ = transformSyntax(reflect.ValueOf(root), func(e ast.Expression) (ast.Expression, error) { at(e); return e, nil })
	}},
	{"syntaxVisitor.walk", true, func(root *ast.Program, at func(any)) {
		visitor := &syntaxVisitor{expr: func(slot reflect.Value) { at(slot.Interface()) }}
		visitor.walk(reflect.ValueOf(root), false)
	}},
	{"rewriteValue", true, func(root *ast.Program, at func(any)) {
		rewriteExpressions(root, func(e ast.Expression) ast.Expression { at(e); return nil })
	}},
	{"substituteBindings", true, func(root *ast.Program, at func(any)) {
		// placed is told each copy made for a name; the walk is counted by
		// the copies it makes for the one mention of seed in the literal.
		var mention *ast.Identifier
		for _, literal := range recordLiteralsOf(root) {
			if name, isName := literal.Fields["a"].(*ast.Identifier); isName {
				mention = name
			}
		}
		substituteBindings(reflect.ValueOf(root), map[string]ast.Expression{"seed": &ast.IntegerLiteral{Value: 42}}, func(string, ast.Expression) { at(mention) })
	}},
	{"optIRWalk", true, func(root *ast.Program, at func(any)) {
		optIRWalk(reflect.ValueOf(root), func(node any) bool { at(node); return true })
	}},
	{"walkSimulation", true, func(root *ast.Program, at func(any)) {
		_ = walkSimulation(reflect.ValueOf(root), func(node any) error { at(node); return nil })
	}},
	{"syntaxStructs", true, func(root *ast.Program, at func(any)) {
		syntaxStructs(reflect.ValueOf(root), func(v reflect.Value) {
			if v.CanAddr() {
				at(v.Addr().Interface())
			}
		})
	}},
	{"typeSlots", false, func(root *ast.Program, _ func(any)) {
		typeSlots(reflect.ValueOf(root), func(reflect.Value) {})
	}},
	{"visitIndexExpressions", false, func(root *ast.Program, _ func(any)) {
		visitIndexExpressions(root, func(*ast.IndexExpression) {})
	}},
	{"stampGenerated", false, func(root *ast.Program, _ func(any)) {
		stampGenerated(reflect.ValueOf(root), &token.Generated{})
	}},
	{"placeTokens", false, func(root *ast.Program, _ func(any)) {
		placeTokens(reflect.ValueOf(root), token.Token{Line: 1, Column: 1})
	}},
	{"stampSemanticContext", false, func(root *ast.Program, _ func(any)) {
		stampSemanticContext(reflect.ValueOf(root), "a context")
	}},
	{"mutatedTables", false, func(root *ast.Program, _ func(any)) { mutatedTables(root) }},
	{"namesInFunctions", false, func(root *ast.Program, _ func(any)) { namesInFunctions(root) }},
	{"boundNames", false, func(root *ast.Program, _ func(any)) { boundNames(root) }},
	{"typeParameterNames", false, func(root *ast.Program, _ func(any)) { typeParameterNames(root) }},
	{"mentionsIdentifier", false, func(root *ast.Program, _ func(any)) { mentionsIdentifier(root, "no such name") }},
	{"renameIdentifier", false, func(root *ast.Program, _ func(any)) { renameIdentifier(root, "seed", "sown") }},
	{"cloneSyntax", false, func(root *ast.Program, _ func(any)) { cloneSyntax(reflect.ValueOf(root)) }},
	{"nameWalk.expression", true, func(root *ast.Program, at func(any)) {
		// The walk of names is no walk by reflection: it read both views
		// of a literal on purpose, and reads a value both hold once.
		walk := nameWalk{use: func(id *ast.Identifier, _ *nameScope, _ bool) { at(id) }}
		for _, statement := range root.Statements {
			if function, isFunction := statement.(*ast.FunctionStatement); isFunction {
				walk.function(function, nil)
			}
		}
	}},
	{"checkedTypeSpelling", false, func(root *ast.Program, _ func(any)) { checkedTypeSpelling(nil, root) }},
	{"staticAsserts.walk", false, func(root *ast.Program, _ func(any)) {
		claims := &staticAsserts{root: root, reported: map[string]bool{}, bodies: map[*ast.BlockStatement]bool{}}
		claims.walk(reflect.ValueOf(root))
	}},
}

// TestAWalkIsAtARecordFieldOnce holds each walk of the package: its
// callback is handed the value of a field nested seventeen deep once, and
// it ends on a literal nested forty deep.
func TestAWalkIsAtARecordFieldOnce(t *testing.T) {
	for _, w := range recordWalks {
		t.Run(w.name, func(t *testing.T) {
			if w.callback {
				root, innermost := nestedrecord.Program(16)
				handed := 0
				w.walk(root, func(node any) {
					if name, isName := node.(*ast.Identifier); isName && name == innermost {
						handed++
					}
				})
				if handed != 1 {
					t.Fatalf("the walk was at the value of a field nested 17 deep %d times, want once: a walk that goes through both views of a record literal is at a value nested n deep 2^n times", handed)
				}
			}
			root, _ := nestedrecord.Program(40)
			if !nestedrecord.Ends(func() { w.walk(root, func(any) {}) }) {
				t.Fatalf("the walk of a literal nested 41 deep has not ended after %s: it goes through both views of a record literal", nestedrecord.Deadline)
			}
		})
	}
}

// TestALiteralNestedDeepIsCompiled compiles the program as `oak vet` and
// as a build do: every pass on the way is at each value once, or the
// compilation does not end.
func TestALiteralNestedDeepIsCompiled(t *testing.T) {
	for _, mode := range []struct {
		name string
		run  func(Compilation) error
	}{
		{"vet", func(comp Compilation) error {
			comp.codegenChecks = true
			_, err := comp.Check().Get()
			return err
		}},
		{"build", func(comp Compilation) error {
			_, err := comp.EmitC().Get()
			return err
		}},
	} {
		t.Run(mode.name, func(t *testing.T) {
			var err error
			if !nestedrecord.Ends(func() { err = mode.run(New().WithSource("main.oak", nestedLiteralSource(40))) }) {
				t.Fatalf("the compilation of a literal nested 41 deep has not ended after %s: a pass goes through both views of a record literal", nestedrecord.Deadline)
			}
			if err != nil {
				t.Fatalf("the program is refused: %v", err)
			}
		})
	}
}

// walksNotHeldToOneVisit are the functions of the module that walk by
// reflection with a case for a map and one for a struct and do not ask
// where a record literal holds a value twice (ast.MapRepeatsOrder,
// ast.OrderedPlaces, or this package's own walk of a literal), each with
// the reason.
var walksNotHeldToOneVisit = map[string]string{
	"compiler/syntax_walk.go cloneSyntaxGraph":                       "the copier's entry: the copy of a literal is made by cloneSyntaxReferences, which copies a field's value once",
	"compiler/inline.go syntaxHasReferences":                         "reads the types of the tree's nodes, not a tree",
	"compiler/modules.go typeCanReachToken":                          "reads the types of the tree's nodes, not a tree",
	"compiler/modules.go typeCanReachVisitorNode":                    "reads the types of the tree's nodes, not a tree",
	"discipline/walk.go syntaxHasReferences":                         "reads the types of the tree's nodes, not a tree",
	"discipline/walk.go value":                                       "reads a record literal it reaches through a pointer by itself: the values the map holds, once, as they are written (FieldValues)",
	"typechecker/resource_sealed.go checkSealedResourceConstruction": "keeps a table of the nodes it has visited in a function: a value reached a second time is not visited again; it reads a map in the order of its keys",
	"parser/return_paths.go count":                                   "the count that bounds what the lowering of returns may copy: a field counts in both views, as it did when each was copied, so that the conditionals that are joined are the ones that were",
	"parser/return_depth.go enter":                                   "keeps a table of the nodes it has measured: a node reached a second time has the height measured before",
	"prove/prove.go walkValue":                                       "the prover's walk, for its owner: it goes through both views",
	"nativegen/inline.go renameBound":                                "the native lane's, for its owner",
	"nativegen/inline.go substituteBound":                            "the native lane's, for its owner",
	"nativegen/inline.go cloneValue":                                 "the native lane's copier, for its owner: it copies the two views apart",
	"nativegen/liveness.go mentionIdents":                            "the native lane's, for its owner",
	"asm/asmtest/asmtest.go MarkLibraryCalls":                        "a helper of the assembler's tests, for its owner",
}

// walksByReflection reads the source of the module for the functions that
// switch on the kind of a reflected value with a case for a map and one
// for a struct, and reports for each whether its text names the rule.
func walksByReflection(t *testing.T) map[string]bool {
	t.Helper()
	walks := map[string]bool{}
	asks := map[string]bool{}
	fset := gotoken.NewFileSet()
	err := filepath.WalkDir("..", func(path string, entry fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if entry.IsDir() {
			if name := entry.Name(); path != ".." && (strings.HasPrefix(name, ".") || name == "testdata" || name == "vendor" || name == "node_modules") {
				return filepath.SkipDir
			}
			return nil
		}
		if !strings.HasSuffix(path, ".go") || strings.HasSuffix(path, "_test.go") {
			return nil
		}
		text, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		file, err := goparser.ParseFile(fset, path, text, 0)
		if err != nil {
			return nil // not a file of this module's Go (a fixture)
		}
		for _, decl := range file.Decls {
			fn, isFunction := decl.(*goast.FuncDecl)
			if !isFunction || fn.Body == nil {
				continue
			}
			name := filepath.ToSlash(strings.TrimPrefix(path, "../")) + " " + fn.Name.Name
			body := string(text[fset.Position(fn.Pos()).Offset:fset.Position(fn.End()).Offset])
			for _, rule := range []string{"MapRepeatsOrder(", "OrderedPlaces(", "recordLiteralAt(", "recordLiteralType"} {
				asks[name] = asks[name] || strings.Contains(body, rule)
			}
			walksAMap := false
			goast.Inspect(fn.Body, func(node goast.Node) bool {
				sw, isSwitch := node.(*goast.SwitchStmt)
				if !isSwitch {
					return true
				}
				call, isCall := sw.Tag.(*goast.CallExpr)
				if !isCall {
					return true
				}
				if sel, isSelector := call.Fun.(*goast.SelectorExpr); !isSelector || sel.Sel.Name != "Kind" {
					return true
				}
				cases := map[string]bool{}
				for _, clause := range sw.Body.List {
					for _, expr := range clause.(*goast.CaseClause).List {
						if sel, isSelector := expr.(*goast.SelectorExpr); isSelector {
							cases[sel.Sel.Name] = true
						}
					}
				}
				walksAMap = walksAMap || (cases["Map"] && cases["Struct"])
				return true
			})
			if walksAMap {
				walks[name] = false
			}
		}
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	for name := range walks {
		walks[name] = asks[name]
	}
	if len(walks) < 30 {
		t.Fatalf("read %d walks by reflection with a case for a map from the module's source", len(walks))
	}
	return walks
}

// Every walk by reflection that goes through a map and through a struct
// goes through a record literal's two views, and is at a field's value
// twice unless it asks where the literal holds one. So the walks are a
// closed list: each names the rule or is listed with the reason it does
// not. A walk added to the module fails here until it is one or the other.
func TestEveryWalkByReflectionIsAtARecordFieldOnce(t *testing.T) {
	walks := walksByReflection(t)
	var names []string
	for name := range walks {
		names = append(names, name)
	}
	sort.Strings(names)
	for _, name := range names {
		reason, listed := walksNotHeldToOneVisit[name]
		switch {
		case walks[name] && listed:
			t.Errorf("%s asks where a record literal holds a value twice, and is listed as a walk that does not: %s", name, reason)
		case !walks[name] && !listed:
			t.Errorf("%s walks by reflection with a case for a map and one for a struct, and does not ask where a record literal holds a value twice: it is at a field's value twice, and at one nested n deep 2^n times. Ask ast.MapRepeatsOrder (a walk that reads a map in Go's order) or ast.OrderedPlaces (one that reads it in the order of its keys) in the case for a struct, or say in walksNotHeldToOneVisit why not", name)
		}
	}
	for name, reason := range walksNotHeldToOneVisit {
		if _, found := walks[name]; !found {
			t.Errorf("%s is listed (%s), and the module has no such walk", name, reason)
		}
	}
}

// boundLiteralPrograms are a capturing literal bound to a local and
// passed once as an argument (docs/spec/60-effects-allocation.md section
// 11), with the one call in the value of a record literal's field, and the
// same program with the call bound to a local first and with the call as
// an element of an array.
var boundLiteralPrograms = []struct{ name, source string }{
	{"the call in a field", `Slot: type = struct { x: u32, y: u32 }
apply: (g: (u32) -> u32, x: u32): u32 = g(x)
f: (k: u32): u32 {
  g := fn(v: u32): u32 = v + k
  s: Slot = Slot{ x: apply(g, u32(1)), y: u32(0) }
  s.x
}
main: (): i32 = f(u32(41)) == u32(42) ? 42 | 7
`},
	{"the call bound to a local", `Slot: type = struct { x: u32, y: u32 }
apply: (g: (u32) -> u32, x: u32): u32 = g(x)
f: (k: u32): u32 {
  g := fn(v: u32): u32 = v + k
  x: u32 = apply(g, u32(1))
  s: Slot = Slot{ x: x, y: u32(0) }
  s.x
}
main: (): i32 = f(u32(41)) == u32(42) ? 42 | 7
`},
	{"the call in an array", `apply: (g: (u32) -> u32, x: u32): u32 = g(x)
f: (k: u32): u32 {
  g := fn(v: u32): u32 = v + k
  s: [2]u32 = [2]u32{ apply(g, u32(1)), u32(0) }
  s[0]
}
main: (): i32 = f(u32(41)) == u32(42) ? 42 | 7
`},
}

// TestAMentionInARecordFieldIsCountedOnce holds what a walk counted twice:
// the pass that moves a bound capturing literal into the one call that is
// handed it counts the local's mentions, counted the mention in a field
// once for each view of the literal, and left the literal bound, which
// the checker refuses (OAK-T0401). The program is built as its twins are.
func TestAMentionInARecordFieldIsCountedOnce(t *testing.T) {
	skipInShort(t)
	for i, program := range boundLiteralPrograms {
		t.Run(program.name, func(t *testing.T) {
			t.Parallel()
			for read, comp := range recordFieldFormCompilations(t, program.source, nil) {
				checked := comp
				checked.codegenChecks = true
				if _, err := checked.Check().Get(); err != nil {
					t.Errorf("as %s: the check refuses the program: %v", read, err)
					continue
				}
				name := fmt.Sprintf("d109_bound_literal_%d_%s", i, strings.ReplaceAll(strings.TrimPrefix(read, "a "), " ", "_"))
				if _, exit, abnormal := buildAndRunFrom(t, name, comp); abnormal || exit != 42 {
					t.Errorf("as %s: the built program returns %d (abnormal: %v), want 42", read, exit, abnormal)
				}
			}
		})
	}
}

// TestTwoRefusalsOfOneLiteralComeByTheFieldsNames records the order a walk
// is first at the fields of a literal in, which this change keeps: a walk
// that reads a map in the order of its keys is at a literal's fields by
// their names, not as they are written. Two refusals of one literal, here
// a try in each of two fields written b and then a, are therefore said for
// the field a first, which stands second in the source. Whether a walk
// should be at the fields as written is not settled; a change that makes
// it so moves this test with it, and what else it moves is its to show.
func TestTwoRefusalsOfOneLiteralComeByTheFieldsNames(t *testing.T) {
	const source = `import(std)
E: type = | First | Second
Pair: type = struct { b: u32, a: u32 }
first: (): Result[u32, E] = .Err(.First)
second: (): Result[u32, E] = .Err(.Second)
make: (): Result[Pair, E] {
  p: Pair = Pair{ b: try first(), a: try second() }
  .Ok(p)
}
main: (): i32 = make() ? | .Ok(p) => 9 | .Err(e) => (e ? | .First => 42 | .Second => 7)
`
	_, err := New().WithSource("main.oak", source).Check().Get()
	if err == nil {
		t.Fatal("the program is accepted: a try in a field of a record literal propagates from no block (OAK-M0401)")
	}
	text := err.Error()
	b, a := strings.Index(text, " 7:22: "), strings.Index(text, " 7:38: ")
	if b < 0 || a < 0 || strings.Count(text, "OAK-M0401") != 2 {
		t.Fatalf("want two refusals OAK-M0401, at 7:22 and at 7:38:\n%s", text)
	}
	if a > b {
		t.Errorf("the refusal for the field b, written first, is said first: the order of a walk's first visit of a literal's fields has changed from the order of their names\n%s", text)
	}
}
