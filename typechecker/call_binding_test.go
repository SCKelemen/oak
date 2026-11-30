package typechecker

import (
	"reflect"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// The checker records on each call what its callee resolved to
// (ast.CallBinding). The tail lowering reads the record to tell a function's
// own call from a call that only carries the function's name
// (docs/spec/85-discipline.md §2, discipline/callee.go): the name is not
// enough, because a method may be called what a package function is
// (docs/spec/83-modules.md §2) and the parameter of a function literal may be
// called what the function around it is.
func TestCallBindingIsWhatTheCalleeResolvedTo(t *testing.T) {
	const source = `
Counter: type = Low | High

other: (k: u32): u32 = k

apply: (g: ((u32) -> u32) -> u32, f: (u32) -> u32): u32 = g(f)

walk: (f: (u32) -> u32, n: u32): u32 {
  n == u32(0) ? other(n) | n == u32(1) ? f(n) | n == u32(2) ? apply(fn(walk: (u32) -> u32): u32 = walk(u32(3)), f) | walk(f, n - u32(1))
}

fn (c: Counter) other(k: u32): u32 = other(k)
`
	program := parseProgram(source)
	tc := setupTypeChecker(source)
	tc.CheckProgram(program)
	if errs := tc.Errors(); len(errs) != 0 {
		t.Fatalf("the program must check: %v", errs)
	}
	for _, want := range []struct {
		function, callee string
		arguments        int
		binding          ast.CallBinding
		what             string
	}{
		{"walk", "walk", 2, ast.CallSelf, "the function's own call"},
		{"walk", "walk", 1, ast.CallValue, "a call of the literal's parameter, which is named like the function around it"},
		{"walk", "f", 1, ast.CallValue, "a call of a parameter"},
		{"walk", "other", 1, ast.CallPackageBinding, "a call of another package function"},
		{"walk", "apply", 2, ast.CallPackageBinding, "a call of another package function"},
		{"apply", "g", 1, ast.CallValue, "a call of a parameter"},
		{"Counter::other", "other", 1, ast.CallPackageBinding, "a method's call of the package function of its name"},
	} {
		var found []*ast.InvocationExpression
		for _, stmt := range program.Statements {
			fn, isFunction := stmt.(*ast.FunctionStatement)
			if !isFunction || fn.BindingName() != want.function {
				continue
			}
			for _, call := range callsWithin(fn) {
				if callee, named := call.Function.(*ast.Identifier); named && callee.Value == want.callee && len(call.Arguments) == want.arguments {
					found = append(found, call)
				}
			}
		}
		if len(found) != 1 {
			t.Fatalf("%s: want one call of %s with %d arguments, found %d", want.function, want.callee, want.arguments, len(found))
		}
		if got := found[0].CheckedBinding; got != want.binding {
			t.Errorf("%s: %s(...) with %d arguments is %s: binding = %d, want %d", want.function, want.callee, want.arguments, want.what, got, want.binding)
		}
	}
}

// callsWithin lists every call in a function, each once, in tree order.
func callsWithin(fn *ast.FunctionStatement) []*ast.InvocationExpression {
	var calls []*ast.InvocationExpression
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Interface:
			if !v.IsNil() {
				walk(v.Elem())
			}
		case reflect.Pointer:
			if v.IsNil() {
				return
			}
			if call, isCall := v.Interface().(*ast.InvocationExpression); isCall {
				calls = append(calls, call)
			}
			walk(v.Elem())
		case reflect.Struct:
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() {
					walk(v.Field(i))
				}
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		}
	}
	walk(reflect.ValueOf(fn.Body))
	return calls
}
