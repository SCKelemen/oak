package compiler

import (
	"fmt"
	"reflect"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// The call of an instance of a generic function carries the record of what
// the instance is (docs/spec/83-modules.md section 3.4,
// docs/spec/20-types.md section 11.2): a function of the program where the
// template reads nothing of a body, the function's own call inside the
// instance, and a value in scope where the template reads the body it is
// declared in, since the instance is then a function of that body.
//
// The checker respells the callee of such a call to the instance. For a
// function without a constraint it types the call again under the
// instance's name, which makes the record. For a constrained function it
// types the call under the name the program wrote, where the contract is
// checked, and respells the callee afterwards: the record was the one of
// the written name. So the call of an instance of a constrained function
// declared in a body was recorded as a call through a value, and so was
// that instance's call of itself. The stages that ask the record took
// both for calls through a value: a call of itself in tail position was
// no loop (a record OAK-D0102, and a deep recursion that ended the
// program on a signal at --opt 0), a call that only reads an array of the
// package was refused while the array is lent (OAK-B0103), and a view the
// instance returns had no owner (OAK-B0109).
//
// This test holds the record of the constrained function to the record of
// the same function without a constraint, by where the function is
// declared and by what its body reads.
func TestTheCallOfAnInstanceCarriesTheRecordOfTheInstance(t *testing.T) {
	const prelude = "Shape: type = { v: u32 }\nHas: type = struct { v: u32 }\n"
	const (
		ofTheProgram = "a function of the program, recorded as a declaration of the package"
		ofTheBody    = "a function of a body, recorded as a value in scope"
		itsOwn       = "a function of the program, recorded as the function's own call"
	)
	tests := []struct {
		name string
		// inBody declares g in the body of f; the function is written
		// with the type parameter list PARAMS.
		inBody bool
		g      string
		// before stands in the body of f ahead of g.
		before string
		// want is the record of the call of the instance in f, and
		// inside is the record of the instance's call of itself, "" where
		// it makes none.
		want, inside string
	}{
		{"reads nothing, in a body", true, "gPARAMS: (p: T, n: u32): u32 = n + 1", "", ofTheProgram, ""},
		{"reads nothing, at the package", false, "gPARAMS: (p: T, n: u32): u32 = n + 1", "", ofTheProgram, ""},
		{"calls itself, in a body", true, "gPARAMS: (p: T, n: u32): u32 = n == 0 ? 1 | g(p, n - 1)", "", ofTheProgram, itsOwn},
		{"calls itself, at the package", false, "gPARAMS: (p: T, n: u32): u32 = n == 0 ? 1 | g(p, n - 1)", "", ofTheProgram, itsOwn},
		{"reads a local of the body", true, "gPARAMS: (p: T, n: u32): u32 = n + k", "k: u32 = 1", ofTheBody, ""},
		{"reads a parameter of the function around it", true, "gPARAMS: (p: T, n: u32): u32 = n + x - x + 1", "", ofTheBody, ""},
		{"calls a function of the body", true, "gPARAMS: (p: T, n: u32): u32 = h(n)", "h: (a: u32): u32 = a + 1", ofTheBody, ""},
		{"calls the function around it", true, "gPARAMS: (p: T, n: u32): u32 = n == 0 ? 1 | f(0)", "", ofTheBody, ""},
	}
	record := func(source string) (inF, inside string) {
		comp := New().WithFile(t.TempDir()+"/main.oak", source)
		comp.typedObserver = func(root *ast.Program, _ *typechecker.TypeChecker) {
			top := map[string]bool{}
			for _, statement := range root.Statements {
				if fn, isFunction := statement.(*ast.FunctionStatement); isFunction && fn.Name != nil {
					top[fn.Name.Value] = true
				}
			}
			var within func(owner string, node any)
			within = func(owner string, node any) {
				walkSyntax(reflect.ValueOf(node), func(n any) bool {
					if inner, isFunction := n.(*ast.FunctionStatement); isFunction && inner.Name != nil && n != node {
						within(inner.Name.Value, inner)
						return false
					}
					call, isCall := n.(*ast.InvocationExpression)
					if !isCall {
						return true
					}
					callee, named := call.Function.(*ast.Identifier)
					if !named {
						return true
					}
					if _, instance := ast.InstanceNamed(callee.Value); !instance && !strings.HasPrefix(callee.Value, ast.LocalTemplateName(0, "g")) {
						return true
					}
					what := "a function of a body"
					if top[callee.Value] {
						what = "a function of the program"
					}
					switch call.CheckedBinding {
					case ast.CallPackageBinding:
						what += ", recorded as a declaration of the package"
					case ast.CallValue:
						what += ", recorded as a value in scope"
					case ast.CallSelf:
						what += ", recorded as the function's own call"
					default:
						what += fmt.Sprintf(", recorded as %d", call.CheckedBinding)
					}
					if owner == "f" {
						inF = what
					} else {
						inside = what
					}
					return true
				})
			}
			for _, statement := range root.Statements {
				if fn, isFunction := statement.(*ast.FunctionStatement); isFunction && fn.Name != nil {
					within(fn.Name.Value, fn)
				}
			}
		}
		// The record is read off the typed program: a stage behind the
		// checker may refuse the program, and the call has its record all
		// the same.
		_, _ = guarded(func() (*SemanticModel, error) { return comp.Check().Get() })
		return inF, inside
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			var records [2][2]string
			for index, params := range []string{"[T: Shape]", "[T]"} {
				g := strings.Replace(test.g, "PARAMS", params, 1)
				source := prelude
				if test.inBody {
					source += "f: (x: u32): u32 {\n"
					if test.before != "" {
						source += "  " + test.before + "\n"
					}
					source += "  " + g + "\n  g(Has { v: x }, x)\n}\n"
				} else {
					source += g + "\nf: (x: u32): u32 {\n  g(Has { v: x }, x)\n}\n"
				}
				source += "main: (): i32 = f(u32(41)) == u32(42) ? 42 | 1\n"
				records[index][0], records[index][1] = record(source)
				if records[index][0] != test.want || records[index][1] != test.inside {
					t.Errorf("with %s: the call of the instance in f is %q and the instance's call of itself %q, want %q and %q\n%s",
						params, records[index][0], records[index][1], test.want, test.inside, source)
				}
			}
			if records[0] != records[1] {
				t.Errorf("the constrained function's instance is called as %q, and the same function's without a constraint as %q", records[0], records[1])
			}
		})
	}
}
