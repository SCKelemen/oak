package lowering

import (
	"testing"

	"github.com/SCKelemen/oak/internal/calleesites"
)

// What a call is a call of is read from the type checker's binding
// (library request D76): the lowering reads the callee of a call in one
// function, for the bounds of `subslice` and for a callee that is a form
// of a compiler-known library (libraryCallee). This test reads the
// package's source and builds nothing (internal/calleesites).
//
// calleeDeciders are the functions that say what a call is, each from
// what the checker wrote on the call.
var calleeDeciders = []string{"lowerInvocationExpression"}

// calleeNamedReads records every other function that reads the callee of a
// call as a name: how many places, and what they do with the name. None of
// them decides what a call is by its spelling.
var calleeNamedReads = map[string]calleesites.Record{}

func TestTheCalleeIsReadAsTheCheckerBoundIt(t *testing.T) {
	sites, err := calleesites.ReadDir(".")
	if err != nil {
		t.Fatal(err)
	}
	for _, problem := range sites.Hold(calleeDeciders, calleeNamedReads) {
		t.Error(problem)
	}
}
