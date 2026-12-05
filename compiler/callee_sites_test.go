package compiler

import (
	"testing"

	"github.com/SCKelemen/oak/internal/calleesites"
)

// What a call is a call of is read in one place (callee.go, library request
// D76) by the stages of this package that run behind the type checker: the
// claims, the lengths a compiled lane cannot hold, the effect analysis, the
// kernel analysis and the optimizer's rewrite of an integer's zero. They ask
// the checker's binding of a call, and the callee's spelling only for a call
// that carries none. This test reads those files and builds nothing
// (internal/calleesites). The passes that run before the checker read the
// syntax, which is all there is then, and are not held to it.
//
// calleeDeciders are the functions that say what a call is, each from
// what the checker wrote on the call.
var calleeDeciders = []string{"checkedBuiltin", "effectCallee"}

// calleeNamedReads records every other function that reads the callee of a
// call as a name: how many places, and what they do with the name. None of
// them decides what a call is by its spelling.
var calleeNamedReads = map[string]calleesites.Record{
	"collectBodyFacts":     {Sites: 1, What: "the identifier of a callee, for the body's own scope of function values and for callsBuiltin, which reads the binding"},
	"reportKernelBuiltins": {Sites: 1, What: "the name of a builtin of a kernel body, where the checker bound the call to the builtin"},
	"integerConstant":      {Sites: 1, What: "the name of a conversion of a literal zero, where the checker bound the call to the builtin"},
}

func TestTheStagesBehindTheCheckerReadTheCalleeAsItBoundIt(t *testing.T) {
	sites, err := calleesites.ReadDir(".", "callee.go", "effects.go", "kernels.go", "static_assert.go", "array_lengths.go", "canonical_integer.go")
	if err != nil {
		t.Fatal(err)
	}
	for _, problem := range sites.Hold(calleeDeciders, calleeNamedReads) {
		t.Error(problem)
	}
}
