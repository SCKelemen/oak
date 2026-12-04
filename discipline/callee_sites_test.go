package discipline

import (
	"testing"

	"github.com/SCKelemen/oak/internal/calleesites"
)

// What a call is a call of is read in one place (callee.go, library request
// D76): the analyses of this package ask the type checker's binding of a
// call, and the callee's spelling only for a call that carries none. This
// test reads the package's source and builds nothing
// (internal/calleesites).
//
// calleeDeciders are the functions of callee.go that say what a call is,
// each from what the checker wrote on the call.
var calleeDeciders = []string{"declaredCallee", "builtinCallee", "valueCallee"}

// calleeNamedReads records every other function that reads the callee of a
// call as a name: how many places, and what they do with the name. None of
// them decides what a call is by its spelling.
var calleeNamedReads = map[string]calleesites.Record{
	"untypedBuiltin":                {Sites: 1, What: "the name of a call that carries no binding (untyped), for a tree no checker typed"},
	"bodyHasLoopOrIndirectCall":     {Sites: 1, What: "a switch on the kind of the callee: a name, a dotted callee, anything else; what a name is, valueCallee says"},
	"callGraph.collectValueTargets": {Sites: 1, What: "a case that does nothing: a call of a name takes no function as a value"},
	"callGraph.recordInvocation":    {Sites: 1, What: "the name of a callee the checker bound neither to a builtin nor to a refinement, looked up in the body's scope for a function the body declares and among the functions of the package"},
}

func TestTheCalleeIsReadAsTheCheckerBoundIt(t *testing.T) {
	sites, err := calleesites.ReadDir(".")
	if err != nil {
		t.Fatal(err)
	}
	for _, problem := range sites.Hold(calleeDeciders, calleeNamedReads) {
		t.Error(problem)
	}
}
