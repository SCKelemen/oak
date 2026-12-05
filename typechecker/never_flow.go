package typechecker

import "github.com/SCKelemen/oak/ast"

// A value of type never where a value is expected.
//
// `never` has no values, and `never <= T` flows in every expected position
// "because no runtime value is produced" (docs/spec/20-types.md sections 2
// and 3): a call of a function that does not return is an argument, a
// field, an element, a payload, a result, an arm, the value of a binding.
// The checker accepts each, and a lane that writes the program has to
// write something where the value would stand. The C backend wrote the
// expression itself, as a value of a carrier type that C converts to a
// scalar and to nothing else: a call of `stop: (): never` where a record,
// a sum, an array or a view is expected stopped in the C compiler, on a
// program `oak vet` accepts, and so did a binding of such a value in a
// program that names `never` nowhere.
//
// A lane cannot tell from the expression what its position expects, and
// the checker knows it where it accepts the flow: it is the expected type
// the expression was checked against. The checker records it there, in
// the one place every expression is checked (checkExpressionContext), and
// a lane reads it by the expression (NeverFlow), as it reads the type of
// an expression: by the node, and by its position where a pass after the
// check has made the node again (ast.ExpressionToken; the lowering keeps
// each node's token, and an instance of a generic function has its own,
// stamped with the instance's name).
//
// Three positions hold a value and hand the expression no expected type,
// or not the one the position has in the end. Each records the flow where
// its own check ends: the arm of a match that no position types, with the
// type the other arms give the match (noteNeverFlowInto, from the match);
// the argument of a method, which is checked alone; and the argument of a
// generic function, with its parameter's type under what the whole call
// binds (noteNeverArgument).

// noteNeverFlow records that an expression whose type is never was checked
// against an expected type that is another: its position holds a value of
// that type, which is never made.
func (tc *TypeChecker) noteNeverFlow(expr ast.Expression, result Type, expectedType []Type) {
	if expr == nil || len(expectedType) == 0 {
		return
	}
	if _, never := result.(*NeverType); !never {
		return
	}
	into := expectedType[0]
	switch into.(type) {
	case nil, *NeverType:
		return
	}
	if info := tc.env.borrowMetadata(); info != nil {
		if info.neverFlows == nil {
			info.neverFlows = make(map[ast.Expression]Type)
		}
		info.neverFlows[expr] = into
	}
	if tok, positioned := ast.ExpressionToken(expr); positioned {
		if tc.neverFlows == nil {
			tc.neverFlows = make(map[tokenKey]Type)
		}
		tc.neverFlows[positionKey(tok)] = into
	}
}

// noteNeverFlowInto records the flow of an expression of type never into
// a type that no expected type gave it: the arm of a match that no
// position types, where the other arms give the match its type (`x := c ?
// stop() | p`, the scrutinee of a match, the left side of a field access).
// The arm was checked alone, so what stands inside it was checked against
// nothing: the value of a block that is the arm, and the arms of a match
// that is, are where the value would stand as well, and are recorded with
// it.
func (tc *TypeChecker) noteNeverFlowInto(expr ast.Expression, into Type) {
	never := &NeverType{}
	tc.noteNeverFlow(expr, never, []Type{into})
	switch e := expr.(type) {
	case *ast.BlockExpression:
		if tail := e.Result(); tail != nil && tc.checkedNever(tail) {
			tc.noteNeverFlowInto(tail, into)
		}
	case *ast.MatchExpression:
		for _, arm := range e.Arms {
			if arm != nil && arm.Body != nil && tc.checkedNever(arm.Body) {
				tc.noteNeverFlowInto(arm.Body, into)
			}
		}
	}
}

// noteNeverArgument records the flow of an argument of type never into
// the type of its parameter, where the argument was not checked against
// that type as it is now known: the argument of a method, which is
// checked alone, and the argument of a generic function, whose parameter
// is known once the whole call has bound the function's type parameters.
func (tc *TypeChecker) noteNeverArgument(arg ast.Expression, argType, parameter Type) {
	if _, never := argType.(*NeverType); never && parameter != nil {
		tc.noteNeverFlowInto(arg, parameter)
	}
}

// checkedNever reports whether the checker gave an expression the type
// never.
func (tc *TypeChecker) checkedNever(expr ast.Expression) bool {
	_, never := tc.env.CheckedExpressionType(expr).(*NeverType)
	return never
}

// NeverFlow reports whether an expression of type never stands where a
// value of another type is expected, and that type: as the checker holds
// it, and as the type syntax of an annotation, the spelling an inferred
// local of the type is given (declarationAnnotation). The annotation is
// nil for a type that has no spelling.
func (tc *TypeChecker) NeverFlow(expr ast.Expression) (into Type, annotation ast.Expression, flows bool) {
	if tc == nil || expr == nil {
		return nil, nil, false
	}
	tok, positioned := ast.ExpressionToken(expr)
	if info := tc.env.borrowMetadata(); info != nil {
		into = info.neverFlows[expr]
	}
	if into == nil && positioned {
		into = tc.neverFlows[positionKey(tok)]
	}
	if into == nil {
		return nil, nil, false
	}
	return into, declarationAnnotation(into, tok), true
}
