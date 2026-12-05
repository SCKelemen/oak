package borrowchecker

import (
	"testing"

	"github.com/SCKelemen/oak/internal/calleesites"
)

// What a call is a call of is read in one place (callee.go, library request
// D76): the borrow checker asks the type checker's binding of a call, and
// the callee's spelling only for a call that carries none. This test reads
// the package's source and builds nothing (internal/calleesites).
//
// calleeDeciders are the functions of callee.go that say what a call is,
// each from what the checker wrote on the call.
var calleeDeciders = []string{"builtinCallee"}

// calleeNamedReads records every other function that reads the callee of a
// call as a name: how many places, and what they do with the name. None of
// them decides what a call is by its spelling.
var calleeNamedReads = map[string]calleesites.Record{
	"namedCallee": {Sites: 1, What: "whether the callee is a name at all: nothing of such a callee is evaluated"},
	"BorrowChecker.checkInvocationExpression": {Sites: 2, What: "a switch that checks a callee which is no name as the expression it is; and the name of a callee looked up among the functions whose result is literal text, where isDirectDeclaredCall says the call is of that function"},
	"custodyTransitionOperand":                {Sites: 1, What: "the name of a callee whose declared type is read in the environment, and for a call the checker bound to a value the type recorded where the call stands"},
	"BorrowChecker.recordFrameBorrow":         {Sites: 1, What: "the name of a callee the checker bound to a declaration, for its signature"},
	"BorrowChecker.collectGlobalAccesses":     {Sites: 1, What: "the name of a callee by the checker's binding: a value in scope, the construction of a refinement, or an edge to a function of the program"},
	"BorrowChecker.checkCallGlobalAccesses":   {Sites: 2, What: "the name of a callee for the summary of the function it names, and of a refinement the checker bound the call to"},
	"BorrowChecker.predicateReaches":          {Sites: 1, What: "the name of a refinement a predicate constructs, by the checker's binding"},
	"BorrowChecker.isDirectDeclaredCall":      {Sites: 1, What: "the name of a callee, a declared function unless the checker bound the call to a value"},
	"temporaryType":                           {Sites: 1, What: "the name of the function a call without a recorded type names: one the rewrite of an operator wrote, which carries the binding of that function"},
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
