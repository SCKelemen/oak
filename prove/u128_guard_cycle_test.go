package prove

import (
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
)

// A refinement may take the name of a primitive type
// (compiler/e2e_refinement_globals_test.go), its own base's among them:
// the checker gives the base of `u8: type = byte where value > 5` as u8.
// theoremMentionsU128 followed a guard's base without marking the guard
// visited, so a theorem that names such a refinement before anything of
// u128 overflowed the stack, in every mode of `oak prove`.
func TestU128MentionWalkEndsAtAGuardNamedLikeItsBase(t *testing.T) {
	model := check(t, `
named: theorem (y: u8, x: u128) { x == x }
main: (): i32 = 0
`)
	functions, err := proofFunctions(model.Tree.Root)
	if err != nil {
		t.Fatal(err)
	}
	guards := map[string]asm.Guard{"u8": {
		Base:      &ast.Identifier{Value: "u8"},
		Predicate: &ast.InfixExpression{Left: &ast.Identifier{Value: "value"}, Operator: ">", Right: &ast.IntegerLiteral{Value: 5}},
	}}
	if !theoremMentionsU128(functions["named"], functions, guards, declarationsOf(model.Tree.Root, model.TypeChecker)) {
		t.Error("the walk did not find the u128 parameter past the guard")
	}
}

func TestU128TheoremBesideARefinementNamedLikeItsBase(t *testing.T) {
	model := check(t, `
u8: type = byte where value > 5
f: (y: u8, x: u128): u128 = x
named: theorem (y: u8, x: u128) { x == x }
called: theorem (y: u8, x: u128) { f(y, x) == x }
main: (): i32 = 0
`)
	for _, deferred := range []bool{false, true} {
		results, err := TheoremsWith(model, 0, deferred)
		if err != nil {
			t.Fatalf("deferred=%v: %v", deferred, err)
		}
		if deferred {
			results = ResolvePending(results, nil,
				func(name string) (Result, bool) { return GoDecision(model, name, "") },
				func(name string) (Result, bool) { return GoWitness(model, name) })
		}
		if len(results) != 2 {
			t.Fatalf("deferred=%v: got %d results, want 2", deferred, len(results))
		}
		for _, r := range results {
			if r.Status != Decided {
				t.Errorf("deferred=%v %s: got %s (%s), want decided", deferred, r.Name, r.Status, r.Detail)
			}
		}
	}
}
