package compiler

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

const returnPositionPrelude = returnTracePrelude + `
Pair: type = struct { left: i32, right: i32 }
Maybe: type = None | Some: i32
OtherMaybe: type = None | Some: i32
Basket: type = struct { first: Maybe, second: i32 }
`

func TestSourceReturnsFromAggregateStoreAndCondition(t *testing.T) {
	cases := []struct {
		name, body   string
		value, trace int
	}{
		{"array exit", `a := [3]i32{mark(1), true ? { return mark(2) } | 0, mark(3)}; a[0]`, 2, 12},
		{"array completion", `a := [3]i32{mark(1), false ? { return mark(2) } | mark(3), mark(4)}; a[0]+a[1]+a[2]`, 8, 134},
		{"record exit", `p: Pair = Pair {right: mark(1), left: true ? { return mark(2) } | mark(3)}; p.left`, 2, 12},
		{"record completion", `p: Pair = Pair {right: mark(1), left: false ? { return mark(2) } | mark(3)}; p.left * 10 + p.right`, 31, 13},
		{"variant payload", `m: Maybe = .Some(true ? { return mark(2) } | mark(3)); m ? .None => 0 | .Some(x) => x`, 2, 2},
		{"subscript exit", `a := [3]i32{5, 6, 7}; a[true ? { return mark(2) } | 0]`, 2, 2},
		{"subscript completion", `a := [3]i32{5, 6, 7}; a[false ? { return mark(2) } | mark(1)]`, 6, 1},
		{"element store index", `a := [3]i32{5, 6, 7}; a[true ? { return mark(2) } | 0] = mark(3); a[0]`, 2, 2},
		{"element store value exit", `a := [3]i32{5, 6, 7}; a[mark(1)] = true ? { return mark(2) } | mark(3); a[1]`, 2, 12},
		{"element store value completion", `a := [3]i32{5, 6, 7}; a[mark(1)] = false ? { return mark(2) } | mark(3); a[1]`, 3, 13},
		{"field store", `p: Pair = Pair {left: 1, right: 5}; p.left = false ? { return mark(2) } | mark(3); p.left`, 3, 3},
		{"nested store", `a: [2]Pair = [2]Pair{Pair {left: 4, right: 5}, Pair {left: 6, right: 7}}; a[mark(1)].left = false ? { return mark(2) } | mark(3); a[1].left`, 3, 13},
		{"while first test", `while (true ? { return mark(2) } | false) { _ = mark(3) }; mark(4)`, 2, 2},
		{"while repeated test", `i: i32 = 0; while (i == 2 ? { return mark(3) } | true) { defer _ = mark(1); i = i + 1 }; mark(4)`, 3, 113},
		{"while false", `while (false ? { return mark(2) } | false) { _ = mark(3) }; mark(4)`, 4, 4},
		{"slice lower exit", `a := [4]i32{4, 5, 6, 7}; v:=a[(true ? { return mark(2) } | 0):]; v[0]`, 2, 2},
		{"slice upper completion", `a := [4]i32{4, 5, 6, 7}; v:=a[mark(1):(false ? { return mark(2) } | 3)]; v[0]`, 5, 1},
		{"slice omitted lower", `a := [4]i32{4, 5, 6, 7}; v:=a[:(false ? { return mark(2) } | 3)]; v[0]`, 4, 0},
		{"store snapshots index", `a := [3]i32{5, 6, 7}; i: i32 = 0; a[i] = false ? { return mark(2) } | { i = 1; mark(3) }; a[0]*10+a[1]`, 36, 3},
		{"array with two completing choices", `a := [3]i32{true ? {false ? { return mark(8) }; mark(1)} | mark(2), false ? {return mark(9)} | mark(3),mark(4)}; a[0]+a[1]+a[2]`, 8, 134},
		{"array with other completing choice", `a := [3]i32{false ? {false ? { return mark(8) }; mark(1)} | mark(2), false ? {return mark(9)} | mark(3),mark(4)}; a[0]+a[1]+a[2]`, 9, 234},
		{"nested while exit and defers", `defer _ = mark(4); while true { defer _ = mark(3); while (true ? {return mark(2)} | false) { _ = mark(9) }; _ = mark(8) }; 1`, 2, 234},
		{"read receiver index snapshot", `a:=[2][2]i32{[2]i32{3,4},[2]i32{5,6}}; i:i32=0; a[i][true ? {i=1; false ? {return mark(9)}; 0} | 1]`, 3, 0},
		{"conditional contextual array", `a:[2]i32 = true ? [1+2, false ? {return 9} | 39] | [0,0]; a[0]+a[1]`, 42, 0},
		{"declared context for untyped array", `a: [2]i32 = [1+2, false ? {return 3} | 39]; a[0]+a[1]`, 42, 0},
		{"nested contextual arrays", `a: [2][2]i32 = [[1+2,false ? {return 9} | 39],[10,11]]; a[0][0]+a[0][1]`, 42, 0},
		{"contextual array addition", `a := [2]i32{1 + 2, false ? { return 3 } | 39}; a[0]+a[1]`, 42, 0},
		{"contextual array variant", `a := [2]Maybe{.Some(mark(1)), false ? {return mark(9)} | .None}; a[0] ? .Some(x) => x | .None => 0`, 1, 1},
		{"contextual record variant", `p := Basket { first: .Some(mark(2)), second: false ? {return mark(9)} | mark(3) }; p.first ? .Some(x) => x | .None => 0`, 2, 23},
		{"multiple exits with cleanup", `defer _ = mark(4); a := [2]i32{false ? {return mark(8)} | mark(1),true ? {defer _ = mark(3); return mark(2)} | mark(9)}; a[0]`, 2, 1234},
		{"while body break", `while (false ? {return mark(2)} | true) { defer _ = mark(3); break }; mark(4)`, 4, 34},
	}
	var defs, main strings.Builder
	defs.WriteString(returnPositionPrelude)
	main.WriteString("main: (): i32 {\n")
	for i, test := range cases {
		body := fmt.Sprintf("run_%d: (): i32 { %s\n}\n", i, test.body)
		check := fmt.Sprintf(" trace = 0\n assert(run_%d() == %d && trace == %d)\n", i, test.value, test.trace)
		t.Run(test.name, func(t *testing.T) {
			source := returnPositionPrelude + body + "main: (): i32 {\n" + check + " 42\n}"
			if got := interpretChecked(t, source); got != 42 {
				t.Fatalf("interpreter returned %d", got)
			}
		})
		defs.WriteString(body)
		main.WriteString(check)
	}
	if t.Failed() {
		return
	}
	source := defs.String() + main.String() + " 42\n}"
	if got := buildAndReturn(t, "return_positions", source); got != 42 {
		t.Fatalf("C returned %d", got)
	}
}

func TestReturnStoreRecheckAndIntermediateBounds(t *testing.T) {
	const source = returnPositionPrelude + `
put: (i: i32, exit: Bool): i32 {
  a := [2]Pair{Pair {left: 4, right: 5}, Pair {left: 6, right: 7}}
  a[i].left = exit ? { return mark(8) } | mark(3)
  a[1].left
}
main: (): i32 = put(1, false)
`
	p := parser.New(layout.New(scanner.New(source)))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatal(errs)
	}
	var first map[*ast.IndexAssignmentStatement]*ast.IndexExpression
	for round := 1; round <= 2; round++ {
		tc := typechecker.New(object.NewEnvironment())
		tc.CheckProgram(program)
		if errs := tc.Errors(); len(errs) != 0 {
			t.Fatalf("check %d: %v", round, errs)
		}
		stores := make(map[*ast.IndexAssignmentStatement]*ast.IndexExpression)
		walkNodes(program, func(node ast.Node) {
			store, ok := node.(*ast.IndexAssignmentStatement)
			if !ok || !store.Target.Dot {
				return
			}
			selection, ok := store.Target.Left.(*ast.IndexExpression)
			if !ok {
				t.Fatalf("check %d field target %T", round, store.Target.Left)
			}
			root, ok := selection.Left.(*ast.Identifier)
			if !ok || root.Value != "a" {
				t.Fatalf("check %d selected place %s", round, selection)
			}
			if _, ok := tc.Env().CheckedExpressionType(selection).(*typechecker.RecordType); !ok {
				t.Fatalf("check %d missing field receiver type", round)
			}
			if _, ok := tc.Env().CheckedExpressionType(root).(*typechecker.ArrayType); !ok {
				t.Fatalf("check %d missing root array type", round)
			}
			stores[store] = selection
		})
		if len(stores) == 0 {
			t.Fatalf("check %d found no field store", round)
		}
		if first == nil {
			first = stores
		} else {
			if len(stores) != len(first) {
				t.Fatal("rechecking changed the number of stores")
			}
			for store, selection := range stores {
				if first[store] != selection {
					t.Fatal("rechecking changed the selected field receiver")
				}
			}
		}
		env := object.NewEnvironment()
		env.SetCheckedTypes(tc)
		evaluator.Eval(program, env)
		eval := func(src string) object.Object {
			p := parser.New(layout.New(scanner.New(src)))
			return evaluator.Eval(p.ParseProgram(), env)
		}
		if got := eval("main()"); got.Inspect() != "3" {
			t.Fatalf("check %d stored result %s", round, got.Inspect())
		}
		result, failed := eval("put(2,true)").(*object.Error)
		if !failed || !strings.Contains(result.Message, "out of bounds") {
			t.Fatalf("check %d missing intermediate bounds failure: %v", round, result)
		}
		// The intermediate subscript must have failed before mark(8).
		if val, _ := env.Get("trace"); val.Inspect() != "3" {
			t.Fatalf("check %d evaluated RHS: trace %s", round, val.Inspect())
		}
	}
	trap := strings.Replace(source, "put(1, false)", "put(2, true)", 1)
	if _, abnormal := buildAndRun(t, "intermediate_bounds", trap); !abnormal {
		t.Fatal("expected the intermediate subscript to fail before the return")
	}
}

// The interpreter admits function literals with inferred parameter and
// result types. Their return must stop the inner call before mark(8), then
// resume the enclosing function at mark(3).
func TestInferredClosureReturnStaysInInnerCall(t *testing.T) {
	const source = returnPositionPrelude + `
run: (): i32 { inner := fn(){ true ? {return i32(2)}; mark(8) }; mark(inner()) + mark(3) }
main: (): i32 { assert(run()==5 && trace==23); 42 }
`
	if got := interpretChecked(t, source); got != 42 {
		t.Fatalf("interpreter result %d", got)
	}
}

func TestReturnArrayResultKeepsElementTypeAndLength(t *testing.T) {
	const src = `
choose: (exit: Bool): [2]i32 {
  [1 + 2, exit ? {return [10, 11]} | 39]
}
main: (): i32 {
  a := choose(false)
  b := choose(true)
  assert(b[0] == 10 && b[1] == 11)
  a[0]+a[1]
}`
	if got := interpretChecked(t, src); got != 42 {
		t.Fatalf("interpreter returned %d", got)
	}
	if got := buildAndReturn(t, "return_array_result", src); got != 42 {
		t.Fatalf("C returned %d", got)
	}
	invalid := strings.Replace(src, "[1 + 2, exit ? {return [10, 11]} | 39]", "[1 + 2, exit ? {return [10, 11]} | 39, 0]", 1)
	_, err := New().WithSource("array_length.oak", invalid).Check().Get()
	if err == nil || !strings.Contains(err.Error(), "has 3 elements, expected 2") {
		t.Fatalf("expected length mismatch, got %v", err)
	}
}
