package evaluator

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// laterLocal declares a function that calls `min` above a local `min` of
// the same body, and calls it once the local is declared.
const laterLocal = `f: (): u32 {
  use: (a: f64, b: f64): f64 = min(a, b)
  min: f64 = 5.0
  use(4.5, 2.0) + min == 7.0 ? u32(1) | u32(2)
}
f()
`

// callInUse returns the call `min(a, b)` of laterLocal's `use`.
func callInUse(t *testing.T, program *ast.Program) *ast.InvocationExpression {
	t.Helper()
	f, isFunction := program.Statements[0].(*ast.FunctionStatement)
	if !isFunction {
		t.Fatalf("the first statement is %T, want the function f", program.Statements[0])
	}
	body, isBlock := f.Body.(*ast.BlockExpression)
	if !isBlock || len(body.Block.Statements) == 0 {
		t.Fatalf("the body of f is %T, want a block", f.Body)
	}
	use, isFunction := body.Block.Statements[0].(*ast.FunctionStatement)
	if !isFunction {
		t.Fatalf("the first statement of f is %T, want the function use", body.Block.Statements[0])
	}
	call, isCall := use.Body.(*ast.InvocationExpression)
	if !isCall {
		t.Fatalf("the body of use is %T, want the call of min", use.Body)
	}
	return call
}

// A floating-point intrinsic steps aside for a binding of its name, and a
// binding takes the name from its declaration to the end of its block
// (docs/spec/10-syntax.md section 3, docs/spec/83-modules.md section 3.4).
// The environment a call runs in also holds what the body declared below
// the function the call stands in, so the interpreter, which asked it,
// took the call in `use` for a call of the local `min`, a value that is
// no function. The checker types the call where it stands and says that
// it is the intrinsic's (ast.CallIntrinsic), and the interpreter takes
// that: `f` gives 1. A call no checker typed is still read by the name.
func TestTheInterpreterTakesTheCheckersReadingOfAnIntrinsicCall(t *testing.T) {
	typed := parser.New(scanner.New(laterLocal)).ParseProgram()
	callInUse(t, typed).CheckedBinding = ast.CallIntrinsic
	if got := Eval(typed, object.NewEnvironment()); got == nil || got.Inspect() != "1" {
		t.Errorf("with the call typed as the intrinsic's, f() is %v, want 1", inspect(got))
	}
	untyped := parser.New(scanner.New(laterLocal)).ParseProgram()
	if binding := callInUse(t, untyped).CheckedBinding; binding != ast.CallUnresolved {
		t.Fatalf("the parser left the binding %v on the call", binding)
	}
	if got := Eval(untyped, object.NewEnvironment()); got == nil || !strings.Contains(got.Inspect(), "not a function") {
		t.Errorf("with the call untyped, f() is %v, and the name finds the local, which is no function", inspect(got))
	}
}

func inspect(value object.Object) string {
	if value == nil {
		return "no value"
	}
	return value.Inspect()
}
