package typechecker

import (
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/internal/stats"
)

// callChecks counts the calls type checked (checkInvocationExpression), a
// call that is checked twice counted twice: what holds the check of a
// line of calls to the length of the line. It is one of the process's
// counters (internal/stats).
var callChecks = &stats.CallChecks

// The receiver of a uniform call is checked once (docs/spec/10-syntax.md
// section 13).
//
// `recv.name(args)` is resolved by the type of its receiver, so the
// receiver is checked first; the call is then rewritten into
// `name(recv, args)` and checked as the ordinary call it is
// (checkDotCall), which checks its arguments, the receiver among them. A
// receiver that is itself a call was checked a second time there, and its
// own receiver with it: `x.f().f().f()`, a line of n calls, checked the
// first call n times and each call after it once fewer, and 5,000 calls
// in a row took half a minute.
//
// The second check of a receiver that is a call finds what the first
// found. A call is typed by its callee and its arguments and not by the
// position it stands in: the type the position expects is not handed to
// the check of a call (checkExpressionContext), the receiver's own
// arguments were checked against its callee's parameters the first time,
// and nothing is checked between the two. So the type is kept, and the
// rewritten call takes it for its first argument instead of asking again.
// Every other receiver is checked again as before: a literal, a
// conditional or a block is typed by what the parameter expects, which
// the first check did not know.

// checkedReceiver is a receiver that was checked and the type it has.
type checkedReceiver struct {
	node ast.Expression
	typ  Type
}

// checkedReceiver holds a receiver's type for the call it becomes the
// first argument of: where the receiver is a call, and its type is whole.
// A type with a variable in it is not held, since each check of an
// expression has variables of its own.
func (tc *TypeChecker) checkedReceiver(node ast.Expression, typ Type) checkedReceiver {
	if _, isCall := node.(*ast.InvocationExpression); !isCall || typ == nil {
		return checkedReceiver{}
	}
	if walkTypeVariables(typ, func(*TypeVar) bool { return true }) {
		return checkedReceiver{}
	}
	return checkedReceiver{node: node, typ: typ}
}

// receiverType gives the type held for an argument that is the receiver
// just checked, once. The watch on what a node is checked against
// (expected_types.go) is told of the position the argument stands in, as
// the check of the argument would have told it.
func (tc *TypeChecker) receiverType(arg ast.Expression, expected Type) (Type, bool) {
	held := tc.receiver
	if held.node == nil || held.node != arg {
		return nil, false
	}
	tc.receiver = checkedReceiver{}
	if tc.watchedExpected != nil {
		if expected != nil {
			expected = tc.declaredRecords(expected)
		}
		tc.noteExpectedType(arg, expected)
	}
	return held.typ, true
}
