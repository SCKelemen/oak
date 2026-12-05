package compiler

import (
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// booleanIdentities is the pass that removes redundant built-in Bool
// operators after generic specialization. Each identity keeps one operand
// of the operator and removes the operator and a literal: this first
// increment never deletes a call, a trap, a borrow, an effect or a protocol
// obligation merely because short-circuit control would keep it from
// executing. Whether the operand may stand where the operator stood is
// the question every rewrite after the check asks (keepsItsType).
var booleanIdentities = canonicalPass{
	transform: OptimizationCanonicalBool,
	identity:  booleanIdentity,
	subject:   "boolean expression(s)",
	facts: []string{
		"operands have checked Bool types",
		"each non-literal operand is retained exactly once",
	},
}

// booleanIdentity returns the operand a Boolean identity keeps and the
// rule's name, or nil where expression is none.
func booleanIdentity(tc *typechecker.TypeChecker, expression ast.Expression) (ast.Expression, string) {
	switch value := expression.(type) {
	case *ast.PrefixExpression:
		if value.Operator != "!" || value.Right == nil {
			return nil, ""
		}
		if inner, ok := value.Right.(*ast.PrefixExpression); ok && inner.Operator == "!" && inner.Right != nil {
			return inner.Right, "double-not"
		}
	case *ast.InfixExpression:
		// A user-defined operator has the spelling of an infix expression but
		// the semantics of its declared function. Only built-in Bool operators
		// participate in these canonical laws.
		if _, custom := tc.OperatorCallee(value.Token); custom {
			return nil, ""
		}
		left, leftLiteral := value.Left.(*ast.Boolean)
		right, rightLiteral := value.Right.(*ast.Boolean)
		switch value.Operator {
		case "&&":
			if leftLiteral && left.Value {
				return value.Right, "and-identity"
			}
			if rightLiteral && right.Value {
				return value.Left, "and-identity"
			}
		case "||":
			if leftLiteral && !left.Value {
				return value.Right, "or-identity"
			}
			if rightLiteral && !right.Value {
				return value.Left, "or-identity"
			}
		case "==", "!=":
			if rightLiteral {
				return canonicalBooleanComparison(value.Operator, value.Left, right.Value)
			}
			if leftLiteral {
				return canonicalBooleanComparison(value.Operator, value.Right, left.Value)
			}
		}
	}
	return nil, ""
}

// canonicalBooleanComparison rewrites operand == literal and operand !=
// literal only where the checked operand itself is the result. Negative
// literal forms would need a new ! node; they wait for OptIR value metadata.
func canonicalBooleanComparison(operator string, operand ast.Expression, literal bool) (ast.Expression, string) {
	identity := operator == "==" && literal || operator == "!=" && !literal
	if identity {
		return operand, "compare-bool"
	}
	return nil, ""
}
