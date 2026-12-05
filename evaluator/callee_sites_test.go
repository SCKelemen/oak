package evaluator

import (
	"testing"

	"github.com/SCKelemen/oak/internal/calleesites"
)

// What a call is a call of is read in one place (callee.go, library request
// D76): the interpreter asks the type checker's binding of a call, and the
// callee's spelling with the scope the call runs in only for a call that
// carries none. This test reads the package's source and builds nothing
// (internal/calleesites).
//
// calleeDeciders are the functions of callee.go that say what a call is,
// each from what the checker wrote on the call.
var calleeDeciders = []string{"builtinCallee"}

// calleeNamedReads records every other function that reads the callee of a
// call as a name: how many places, and what they do with the name. None of
// them decides what a call is by its spelling.
var calleeNamedReads = map[string]calleesites.Record{
	"eval": {Sites: 3, What: "the name of a refinement the checker bound the call to; and the name of a builtin the checker bound the call to, for the table of builtins and for the two assertions that print their operands"},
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
