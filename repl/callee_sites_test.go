package repl

import (
	"testing"

	"github.com/SCKelemen/oak/internal/calleesites"
)

// What a call is a call of is read in one place (builtinCallee, library
// request D76): the statements of `:lean` ask the type checker's binding of
// a call for a builtin's conversion. This test reads the package's source
// and builds nothing (internal/calleesites).
//
// calleeDeciders are the functions that say what a call is, each from
// what the checker wrote on the call.
var calleeDeciders = []string{"builtinCallee"}

// calleeNamedReads records every other function that reads the callee of a
// call as a name: how many places, and what they do with the name. None of
// them decides what a call is by its spelling.
var calleeNamedReads = map[string]calleesites.Record{
	"writeOperatorLaws": {Sites: 1, What: "the name of the function a declared law gives as its identity element, a call without arguments, for the definitions to extract"},
	"leanElement":       {Sites: 1, What: "the same name, spelled for the statement"},
	"translator.call":   {Sites: 1, What: "the name of the function of the program a call is stated as, once builtinCallee has said the call is no builtin's"},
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
