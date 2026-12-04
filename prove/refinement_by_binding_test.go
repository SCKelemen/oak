package prove

import (
	"testing"
)

// A refinement may take the name of a primitive type
// (compiler/e2e_refinement_globals_test.go): a call of the name is the
// refinement's construction, which traps where the predicate fails, and
// an annotation of the name is the primitive. The two readers here take
// each the way the checker does.
const primitiveNamedRefinement = `
u8: type = u32 where value > 5
Above: type = u32 where value > 5

via_u8: (x: u32): u32 = u32(u8(x))
via_above: (x: u32): u32 = u32(Above(x))
via_builtin: (x: u32): u32 = u32(u8_trunc_u32(x))

claim_u8: theorem (x: u32) { x <= 5 || via_u8(x) == x }
claim_above: theorem (x: u32) { x <= 5 || via_above(x) == x }
claim_builtin: theorem (x: u32) { via_builtin(x) <= u32(255) }
byte_param: theorem (x: u8) { x == x }
above_param: theorem (x: Above) { x == x }

main: (): i32 = 0
`

// The Lean projection's totality takes a construction by the checker's
// mark (ast.CallRefinement): `u8(x)` under a refinement of that name traps
// as `Above(x)` does, where the builtin conversion would not.
func TestLeanTotalityTakesARefinementByItsBinding(t *testing.T) {
	model := check(t, primitiveNamedRefinement)
	functions, err := proofFunctions(model.Tree.Root)
	if err != nil {
		t.Fatal(err)
	}
	for name, want := range map[string]string{
		"claim_u8":      "a refinement construction",
		"claim_above":   "a refinement construction",
		"claim_builtin": "",
	} {
		if got := projectionRequiresTotality(functions[name], functions, model); got != want {
			t.Errorf("projectionRequiresTotality(%s) = %q, want %q", name, got, want)
		}
	}
}

// The restatement for the decider retypes a parameter only where the
// checker reads its annotation as a refinement: `x: u8` is a byte, with no
// predicate to assume, and `x: Above` is its base under the predicate.
func TestDeciderTakesAnAnnotationByTheChecker(t *testing.T) {
	model := check(t, primitiveNamedRefinement)
	functions, err := proofFunctions(model.Tree.Root)
	if err != nil {
		t.Fatal(err)
	}
	decls := declarationsOf(model.Tree.Root, model.TypeChecker)
	byteParam := functions["byte_param"]
	stated, _, _, reason := forDecider(model.TypeChecker, byteParam, functions, decls)
	if reason != "" {
		t.Fatalf("byte_param: %s", reason)
	}
	if stated.Parameters[0].Type.String() != "u8" || stated.Body.String() != byteParam.Body.String() {
		t.Errorf("byte_param: restated as (x: %s) %s, want the theorem as written", stated.Parameters[0].Type.String(), stated.Body.String())
	}
	aboveParam := functions["above_param"]
	stated, _, _, reason = forDecider(model.TypeChecker, aboveParam, functions, decls)
	if reason != "" {
		t.Fatalf("above_param: %s", reason)
	}
	if stated.Parameters[0].Type.String() != "u32" || stated.Body.String() == aboveParam.Body.String() {
		t.Errorf("above_param: restated as (x: %s) %s, want x at u32 under Above's predicate", stated.Parameters[0].Type.String(), stated.Body.String())
	}
}
