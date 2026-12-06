package compiler

import (
	"errors"
	"reflect"
	"sync"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/stdlib"
	"github.com/SCKelemen/oak/token"
)

// The uncached traversal is an independent compatibility oracle for the field
// plan. In particular, unexported fields and arrays retain their old behavior.
// Like the walk it is at the value of a record literal's field once, through
// the written order, where the literal's map holds nothing else
// (ast.MapRepeatsOrder): the oracle went through both views when the walk did.
func walkSyntaxUncached(v reflect.Value, visit func(any) bool) {
	switch v.Kind() {
	case reflect.Interface, reflect.Pointer:
		if v.IsNil() {
			return
		}
		if v.Kind() == reflect.Pointer && !visit(v.Interface()) {
			return
		}
		walkSyntaxUncached(v.Elem(), visit)
	case reflect.Struct:
		for i := 0; i < v.NumField(); i++ {
			if v.Type().Field(i).IsExported() && !ast.MapRepeatsOrder(v, i) {
				walkSyntaxUncached(v.Field(i), visit)
			}
		}
	case reflect.Slice:
		for i := 0; i < v.Len(); i++ {
			walkSyntaxUncached(v.Index(i), visit)
		}
	case reflect.Map:
		it := v.MapRange()
		for it.Next() {
			walkSyntaxUncached(it.Value(), visit)
		}
	}
}

type syntaxWalkFixture struct {
	ID     int
	Child  *syntaxWalkFixture
	Any    any
	List   []*syntaxWalkFixture
	hidden *syntaxWalkFixture
	Array  [1]*syntaxWalkFixture
}

func TestWalkSyntaxOrderPruningAndMutation(t *testing.T) {
	leaf := &syntaxWalkFixture{ID: 3}
	child := &syntaxWalkFixture{ID: 2, Child: leaf}
	root := &syntaxWalkFixture{ID: 1, Child: child, Any: leaf, List: []*syntaxWalkFixture{leaf, nil}, hidden: &syntaxWalkFixture{ID: 99}, Array: [1]*syntaxWalkFixture{{ID: 100}}}
	trace := func(walk func(reflect.Value, func(any) bool), prune int) []int {
		var out []int
		walk(reflect.ValueOf(root), func(v any) bool { n := v.(*syntaxWalkFixture); out = append(out, n.ID); return n.ID != prune })
		return out
	}
	for _, prune := range []int{-1, 1, 2, 3} {
		got, want := trace(walkSyntax, prune), trace(walkSyntaxUncached, prune)
		if !reflect.DeepEqual(got, want) {
			t.Fatalf("prune %d: got %v want %v", prune, got, want)
		}
	}
	if got := trace(walkSyntax, -1); !reflect.DeepEqual(got, []int{1, 2, 3, 3, 3}) {
		t.Fatal("order, shared occurrence, or visibility changed", got)
	}
	// Warming the plan must not snapshot values. Replacements remain visible.
	root.Child = &syntaxWalkFixture{ID: 4}
	if got := trace(walkSyntax, -1); !reflect.DeepEqual(got, []int{1, 4, 3, 3}) {
		t.Fatal("stale AST values", got)
	}
	// Visitors may mutate a node before descent, as compiler rewrites do.
	walkSyntax(reflect.ValueOf(root), func(v any) bool {
		if v == root {
			root.Child = leaf
		}
		return true
	})
	if got := trace(walkSyntax, -1); !reflect.DeepEqual(got, []int{1, 3, 3, 3}) {
		t.Fatal("visitor mutation lost", got)
	}
}

func TestWalkSyntaxRealTrees(t *testing.T) {
	for _, name := range []string{"time", "json"} {
		t.Run(name, func(t *testing.T) {
			p := parser.New(layout.New(scanner.New(stdlib.Packages[name])))
			tree := p.ParseProgram()
			if errs := p.Errors(); len(errs) != 0 {
				t.Fatal(errs)
			}
			count := func(walk func(reflect.Value, func(any) bool)) map[any]int {
				out := map[any]int{}
				walk(reflect.ValueOf(tree), func(node any) bool { out[node]++; return true })
				return out
			}
			// A map the walk still goes through is read in Go's order, which is
			// not specified: compare pointer occurrence counts over the actual
			// parsed trees, not the order of the visits.
			if got, want := count(walkSyntax), count(walkSyntaxUncached); !reflect.DeepEqual(got, want) {
				t.Fatal("pointer visits differ from uncached traversal")
			}
		})
	}
}

func TestWalkSyntaxConcurrentPlans(t *testing.T) {
	// This type is not used by the other tests, so concurrent first-use plan
	// publication is exercised too. Each visitor owns its mutable state.
	type cold struct {
		Value  *int
		Hidden struct{ secret *int }
	}
	value := 7
	root := &cold{Value: &value}
	var wg sync.WaitGroup
	for i := 0; i < 16; i++ {
		wg.Go(func() {
			for j := 0; j < 50; j++ {
				visits := 0
				walkSyntax(reflect.ValueOf(root), func(any) bool { visits++; return true })
				if visits != 2 {
					t.Errorf("got %d visits, want 2", visits)
					return
				}
			}
		})
	}
	wg.Wait()
}

func TestCloneTransformAndStampPreserveExactSemantics(t *testing.T) {
	p := parser.New(layout.New(scanner.New(`
Pair: type = struct { left: u32, right: u32 }
f: (a: Pair): u32 {
  x: u32 = a.left + u32(1)
  x + a.right
}
`)))
	orig := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatal(errs)
	}
	cloned := cloneSyntax(reflect.ValueOf(orig)).Interface().(*ast.Program)
	if cloned == orig || cloned.String() != orig.String() {
		t.Fatal("cloneSyntax did not produce an equal independent copy")
	}
	stampSemanticContext(reflect.ValueOf(cloned), "pkg#file.oak")
	var origStamped, cloneUnstamped int
	var checkTokens func(v reflect.Value, want string, mismatches *int)
	checkTokens = func(v reflect.Value, want string, mismatches *int) {
		switch v.Kind() {
		case reflect.Pointer, reflect.Interface:
			if !v.IsNil() {
				checkTokens(v.Elem(), want, mismatches)
			}
		case reflect.Struct:
			if tok, ok := v.Interface().(token.Token); ok {
				if tok.SemanticContext != want {
					*mismatches++
				}
				return
			}
			for i := 0; i < v.NumField(); i++ {
				checkTokens(v.Field(i), want, mismatches)
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				checkTokens(v.Index(i), want, mismatches)
			}
		case reflect.Map:
			iter := v.MapRange()
			for iter.Next() {
				checkTokens(iter.Value(), want, mismatches)
			}
		}
	}
	checkTokens(reflect.ValueOf(orig), "", &origStamped)
	checkTokens(reflect.ValueOf(cloned), "pkg#file.oak", &cloneUnstamped)
	if origStamped != 0 || cloneUnstamped != 0 {
		t.Fatalf("token stamping mismatch: origStamped=%d cloneUnstamped=%d", origStamped, cloneUnstamped)
	}
	if err := transformSyntax(reflect.ValueOf(cloned), func(e ast.Expression) (ast.Expression, error) {
		if id, ok := e.(*ast.Identifier); ok && id.Value == "x" {
			return &ast.Identifier{Token: id.Token, Value: "y"}, nil
		}
		return e, nil
	}); err != nil {
		t.Fatal(err)
	}
	if s := cloned.String(); !containsAll(s, "a.left", "a.right", "y") {
		t.Fatalf("unexpected transformed program:\n%s", s)
	}
}

func containsAll(s string, subs ...string) bool {
	for _, sub := range subs {
		found := false
		for i := 0; i+len(sub) <= len(s); i++ {
			if s[i:i+len(sub)] == sub {
				found = true
				break
			}
		}
		if !found {
			return false
		}
	}
	return true
}

func TestCloneSyntaxIsolatesMutableFieldsAndPreservesCallIdentity(t *testing.T) {
	call := &ast.InvocationExpression{Function: &ast.Identifier{Value: "pick"}, Arguments: []ast.Expression{}}
	record := &ast.RecordLiteral{Fields: map[string]ast.Expression{"value": call},
		FieldOrder: []ast.RecordField{{Name: "value", Value: call}}}
	program := &ast.Program{Statements: []ast.Statement{&ast.ExpressionStatement{Expression: record}},
		LeadingTriviaTokens: []token.Token{{Literal: "// source"}}}

	for _, graph := range []bool{false, true} {
		var copies map[any]reflect.Value
		if graph {
			copies = make(map[any]reflect.Value)
		}
		cloned := cloneSyntaxGraph(reflect.ValueOf(program), copies).Interface().(*ast.Program)
		if !reflect.DeepEqual(cloned, program) {
			t.Fatalf("graph=%t: original and clone differ before mutation", graph)
		}
		r := cloned.Statements[0].(*ast.ExpressionStatement).Expression.(*ast.RecordLiteral)
		first := r.Fields["value"].(*ast.InvocationExpression)
		ordered := r.FieldOrder[0].Value.(*ast.InvocationExpression)
		// The copy holds the field's value once, with a table of copies
		// and without one (record_fields.go): the copy without a table
		// made a node for each of the literal's two views.
		if first == call || first.Function == call.Function || first != ordered {
			t.Fatalf("graph=%t: incorrect identity for a shared call", graph)
		}
		if graph && copies[call].Interface() != first {
			t.Fatal("source call does not map to the checker-visible clone")
		}
		first.Function.(*ast.Identifier).Value = "changed"
		delete(r.Fields, "value")
		r.FieldOrder[0].Name = "changed"
		cloned.LeadingTriviaTokens[0].Literal = "// changed"
		if record.Fields["value"] != call || record.FieldOrder[0].Name != "value" ||
			call.Function.(*ast.Identifier).Value != "pick" || program.LeadingTriviaTokens[0].Literal != "// source" {
			t.Fatalf("graph=%t: clone changed source syntax", graph)
		}
	}
}

func TestTransformSyntaxVisitsReplacementChildrenInMapOrder(t *testing.T) {
	selector := &ast.IndexExpression{
		Dot: true, Left: &ast.Identifier{Value: "receiver"}, Index: &ast.Identifier{Value: "field"},
		Token: token.Token{Literal: "."},
	}
	record := &ast.RecordLiteral{Fields: map[string]ast.Expression{
		"z": &ast.Identifier{Value: "after"}, "a": selector, "b": &ast.Identifier{Value: "stop"},
	}}
	stop := errors.New("visitor stopped")
	var visited []string
	err := transformSyntax(reflect.ValueOf(record), func(expr ast.Expression) (ast.Expression, error) {
		id, ok := expr.(*ast.Identifier)
		if !ok {
			return expr, nil
		}
		visited = append(visited, id.Value)
		switch id.Value {
		case "receiver":
			return &ast.PrefixExpression{Operator: "-", Right: &ast.Identifier{Value: "inserted"}}, nil
		case "stop":
			return nil, stop
		}
		return expr, nil
	})
	if err != stop || !reflect.DeepEqual(visited, []string{"receiver", "inserted", "stop"}) {
		t.Fatalf("visits %v, error %v", visited, err)
	}
	if _, replaced := selector.Left.(*ast.PrefixExpression); !replaced ||
		selector.Index.(*ast.Identifier).Value != "field" || selector.Token.Literal != "." {
		t.Fatalf("incorrect member rewrite: %s", selector)
	}
}

func TestTransformSyntaxRestoresCallbackResult(t *testing.T) {
	t.Run("visitor rebinds slot", func(t *testing.T) {
		child := &ast.Identifier{Value: "child"}
		original := &ast.PrefixExpression{Operator: "-", Right: child}
		var slot ast.Expression = original
		var sawChild bool
		err := transformSyntax(reflect.ValueOf(&slot).Elem(), func(e ast.Expression) (ast.Expression, error) {
			if e == original {
				slot = &ast.Identifier{Value: "intermediate"}
			}
			sawChild = sawChild || e == child
			return e, nil
		})
		if err != nil || slot != original || !sawChild {
			t.Fatalf("slot=%v, saw original child=%t, err=%v", slot, sawChild, err)
		}
	})

	t.Run("typed nil changes type", func(t *testing.T) {
		var slot ast.Expression = (*ast.Identifier)(nil)
		err := transformSyntax(reflect.ValueOf(&slot).Elem(), func(ast.Expression) (ast.Expression, error) {
			return (*ast.Boolean)(nil), nil
		})
		if value, ok := slot.(*ast.Boolean); err != nil || !ok || value != nil {
			t.Fatalf("slot type=%T, err=%v", slot, err)
		}
	})

	t.Run("noncomparable value", func(t *testing.T) {
		type withLabels struct {
			*ast.Identifier
			labels []string
		}
		id := &ast.Identifier{Value: "labelled"}
		var slot ast.Expression = withLabels{id, []string{"first"}}
		err := transformSyntax(reflect.ValueOf(&slot).Elem(), func(ast.Expression) (ast.Expression, error) {
			return withLabels{id, []string{"changed"}}, nil
		})
		if value := slot.(withLabels); err != nil || !reflect.DeepEqual(value.labels, []string{"changed"}) {
			t.Fatalf("labels=%v, err=%v", value.labels, err)
		}
	})
}
