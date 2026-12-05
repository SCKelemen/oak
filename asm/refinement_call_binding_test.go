package asm

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// A call the checker bound to the builtin is the builtin's, whatever the
// program declares under its name: beside `u8: type = u16 where value >
// 5`, a `u8(x)` the compiler wrote for a derived check is the
// constructor, with no predicate and no trap. The decider is handed a
// guard for every refinement by its name, and read a call by that name
// as the construction whatever its binding (docs/spec/94-assembler.md
// §9, "A refinement named like a primitive"). The binding decides where
// the call carries one; a call without one is read by its name, as a
// body handed over as text has to be.
func TestRefinementCallGoesByTheCheckersBinding(t *testing.T) {
	predicate, err := parseSignatureWithBody("p: (value: u16) -> Bool = value > 5")
	if err != nil {
		t.Fatal(err)
	}
	guards := map[string]Guard{"u8": {Base: &ast.Identifier{Value: "u16"}, Predicate: predicate.Body}}
	for _, c := range []struct {
		name    string
		binding ast.CallBinding
		// The claim: the call's value is below 256. As the constructor
		// it is, for every x; as the construction it is false at 300
		// and the body traps below 6.
		want DecisionKind
	}{
		{"bound to the builtin", ast.CallIntrinsic, DecisionProven},
		{"bound to the refinement", ast.CallRefinement, DecisionRefuted},
		{"without a binding", ast.CallUnresolved, DecisionRefuted},
	} {
		t.Run(c.name, func(t *testing.T) {
			theorem, err := parseSignatureWithBody("small: (x: u16) -> Bool = u16(u8(x)) < 256")
			if err != nil {
				t.Fatal(err)
			}
			marked := 0
			walkASTNodes(theorem.Body, func(n ast.Node) {
				if call, isCall := n.(*ast.InvocationExpression); isCall {
					if ident, isIdent := call.Function.(*ast.Identifier); isIdent && ident.Value == "u8" {
						call.CheckedBinding = c.binding
						marked++
					}
				}
			})
			if marked != 1 {
				t.Fatalf("%d calls of u8 in the body", marked)
			}
			decision := DecideTheoremWith(theorem, nil, guards, Declarations{})
			if decision.Kind != c.want {
				t.Errorf("the decision is %v (%s), want %v", decision.Kind, decision.Message, c.want)
			}
			if c.binding == ast.CallIntrinsic && strings.Contains(decision.Message, "trap") {
				t.Errorf("the builtin's call has a trap: %s", decision.Message)
			}
		})
	}
}
