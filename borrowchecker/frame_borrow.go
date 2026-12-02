package borrowchecker

import (
	"fmt"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// A tail call can be given its caller's frame: the C backend turns a self
// tail call into the next turn of a loop and a tail call between the members
// of a trampoline group into a state switch (docs/spec/85-discipline.md §2).
// A borrow passed to an ordinary call is valid for the call because the
// caller's frame outlives the callee (docs/spec/50-borrowing.md §5). A call
// that takes the frame over has no such caller: a view or span of a local
// would point at storage the next step reuses for its own locals. So the
// checker records, on every call of a named function it checks, whether an
// argument borrows the frame, and the lowering keeps such a call a call.

// recordFrameBorrow notes on a call whether one of its arguments carries a
// borrow of the calling function's own storage. It runs after the arguments
// are checked and while the temporaries that hold their loans are live, so
// the answer comes from the loans the checker tracks, by owner:
//
//   - a local of this function, a parameter it received by value, or the
//     unnamed array behind a literal is storage of this frame;
//   - the synthetic owner of a view, span, string or region parameter is the
//     caller's storage, which outlives this frame;
//   - a top-level owner and the text of a literal are static.
//
// An argument that can carry a borrow and whose source the checker cannot
// trace counts as a borrow of the frame.
func (bc *BorrowChecker) recordFrameBorrow(call *ast.InvocationExpression, env *typechecker.TypeEnvironment) {
	callee, named := call.Function.(*ast.Identifier)
	if !named || call.CheckedBinding == ast.CallIntrinsic || call.CheckedBinding == ast.CallRefinement {
		return // no declared function is called: nothing gives this call a frame
	}
	signature := functionType(callee.Value, env)
	borrows := false
	for i, arg := range call.Arguments {
		var parameter typechecker.Type
		if signature != nil && i < len(signature.Parameters) {
			parameter = signature.Parameters[i]
		}
		if bc.argumentBorrowsFrame(call, i, arg, parameter, env) {
			borrows = true
			break
		}
	}
	// A call the checker reaches twice keeps the stronger answer.
	if borrows {
		call.FrameBorrow = ast.FrameBorrowLocal
	} else if call.FrameBorrow != ast.FrameBorrowLocal {
		call.FrameBorrow = ast.FrameBorrowNone
	}
}

func (bc *BorrowChecker) argumentBorrowsFrame(call *ast.InvocationExpression, index int, arg ast.Expression, parameter typechecker.Type, env *typechecker.TypeEnvironment) bool {
	checked := env.CheckedExpressionType(arg)
	if checked == nil && parameter == nil {
		// Nothing says what the argument is: a literal carries no borrow,
		// anything else might.
		return !plainLiteral(arg)
	}
	if scalarType(checked) && (parameter == nil || scalarType(parameter)) {
		return false
	}
	if !env.ContainsBorrowStorage(checked) && !env.ContainsBorrowStorage(parameter) {
		return false
	}
	if info, held := bc.activeBorrows[argumentLoan(call, index)]; held {
		// A view, span or slice written in the argument position: the
		// temporary that holds its loan for the call names its owners.
		return bc.anyInFrame(info.originOwners())
	}
	return bc.valueBorrowsFrame(arg, env)
}

// valueBorrowsFrame traces a value that can carry a borrow to the owners it
// borrows. Literal text is static, and a value built in place (a record, a
// variant, either arm of a conditional, the result of a block) carries what
// its parts do; everything else is the checker's provenance of a returned
// value (provenanceOwners), which fails closed.
func (bc *BorrowChecker) valueBorrowsFrame(expr ast.Expression, env *typechecker.TypeEnvironment) bool {
	switch e := expr.(type) {
	case nil:
		return false
	case *ast.StringLiteral:
		return false
	case *ast.RecordLiteral:
		for _, field := range e.FieldOrder {
			if fieldType := env.CheckedExpressionType(field.Value); fieldType != nil && !env.ContainsBorrowStorage(fieldType) {
				continue
			}
			if bc.valueBorrowsFrame(field.Value, env) {
				return true
			}
		}
		return false
	case *ast.VariantExpression:
		if e.Payload == nil {
			return false
		}
		if payloadType := env.CheckedExpressionType(e.Payload); payloadType != nil && !env.ContainsBorrowStorage(payloadType) {
			return false
		}
		return bc.valueBorrowsFrame(e.Payload, env)
	case *ast.BlockExpression:
		return bc.valueBorrowsFrame(e.Result(), env)
	case *ast.MatchExpression:
		for _, arm := range e.Arms {
			if arm != nil && bc.valueBorrowsFrame(arm.Body, env) {
				return true
			}
		}
		return false
	case *ast.InvocationExpression:
		if callee, named := e.Function.(*ast.Identifier); named && bc.staticStringFunctions[callee.Value] && bc.localFunction(callee.Value) == nil {
			return false // a function of the package whose result is literal text
		}
	}
	owners, traced := bc.provenanceOwners(expr, env)
	return !traced || bc.anyInFrame(owners)
}

func (bc *BorrowChecker) anyInFrame(owners map[string]bool) bool {
	for owner := range owners {
		if !bc.outlivesFrame(owner) {
			return true
		}
	}
	return false
}

// outlivesFrame reports an owner whose storage is not in the frame of the
// function being checked: the caller's (behind a parameter that is itself a
// borrow), a top-level owner, or literal text. Every other owner is taken to
// be the frame's: a local, a parameter passed by value, the array behind a
// literal, and any synthetic owner not named here.
func (bc *BorrowChecker) outlivesFrame(owner string) bool {
	if strings.HasPrefix(owner, parameterOwnerPrefix) || strings.HasPrefix(owner, "$literal") {
		return true
	}
	// A top-level owner, unless a binding of this function hides the name:
	// a local may be called what another package's top-level array is.
	return bc.globalOwners[owner] && !bc.isLocalBinding(owner)
}

// argumentLoan names the temporary that holds the loan of a borrow written
// directly as an argument, for the extent of the call.
func argumentLoan(call *ast.InvocationExpression, index int) string {
	return fmt.Sprintf(argumentLoanPrefix+"%d:%p", index, call)
}

const argumentLoanPrefix = "$argument:"

// argumentLoanPosition reads the position of the argument out of the name
// argumentLoan made, counted from 1 as a message counts arguments.
func argumentLoanPosition(name string) (int, bool) {
	rest, isArgument := strings.CutPrefix(name, argumentLoanPrefix)
	if !isArgument {
		return 0, false
	}
	index, _, _ := strings.Cut(rest, ":")
	position, err := strconv.Atoi(index)
	return position + 1, err == nil
}

// scalarType is the common case decided without a walk of the type.
func scalarType(typ typechecker.Type) bool {
	switch typ.(type) {
	case *typechecker.PrimitiveType, *typechecker.BoolType:
		return true
	}
	return false
}

func plainLiteral(expr ast.Expression) bool {
	switch expr.(type) {
	case *ast.IntegerLiteral, *ast.FloatLiteral, *ast.Boolean, *ast.StringLiteral:
		return true
	}
	return false
}
