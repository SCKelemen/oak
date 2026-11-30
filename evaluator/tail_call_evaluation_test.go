package evaluator_test

import (
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/object"
)

// A tail call runs in the evaluation of the scope it was written in
// (object.Evaluation): the callee's scope takes the place of the caller's
// and reports to the same memory observer and the same record of operation
// NaNs. Here the function the prover applies reaches, through two thousand
// tail calls, the scope in which an operation yields a NaN and the call
// that reads its bits. An evaluation dropped on the way would leave that
// scope untracked: the NaN would be an ordinary float, nothing would be
// counted, and the prover would rest the case on the interpreter's choice
// of NaN (docs/spec/125-verification.md section 3).
func TestTailCallKeepsItsEvaluation(t *testing.T) {
	model, err := compiler.New().WithSource("chain.oak", `
read: (x: f32): u32 = u32_bits_f32(x)
down: (z: f32, n: u32): u32 = n == u32(0) ? read(z / z) | hand(z, n - u32(1))
hand: (y: f32, k: u32): u32 = down(y, k)
main: (): i32 = 0
`).Check().Get()
	if err != nil {
		t.Fatalf("check: %v", err)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if failed, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
		t.Fatalf("load: %s", failed.Message)
	}
	fn, found := env.Get("down")
	if !found {
		t.Fatal("down did not load")
	}
	nans := &object.NaNs{}
	result := evaluator.ApplyTrackingNaNs(fn, []object.Object{&object.Float{Value: 0, Bits: 32}, &object.Integer{Value: 1000}}, nans)
	if failed, isErr := result.(*object.Error); isErr {
		t.Fatalf("down: %s", failed.Message)
	}
	if nans.Yielded() != 1 {
		t.Errorf("the division at the end of the chain yielded %d NaNs into the record, want 1", nans.Yielded())
	}
	if nans.Observed() != 1 {
		t.Errorf("reading the NaN's bits at the end of the chain counted %d observations, want 1", nans.Observed())
	}
}
