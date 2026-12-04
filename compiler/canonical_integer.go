package compiler

import (
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// integerIdentities is the pass that removes fixed-width identity
// operators after generic specialization. Each identity keeps the operand
// beside the zero or the one; identities that would erase or duplicate
// that operand are deliberately outside this transform. Whether the
// operand may stand where the operator stood is the question every
// rewrite after the check asks (keepsItsType): it may not where its type
// is not the operator's (a narrower operand beside a wider zero, an `int`
// beside `i32(0)`, a refined operand, which the operator reads at its
// base), or where it has that type from the operand the rewrite removes
// or from the operator's own position (a literal, a conditional).
var integerIdentities = canonicalPass{
	transform: OptimizationCanonicalInteger,
	identity:  integerIdentity,
	subject:   "fixed-width integer expression(s)",
	facts: []string{
		"operator and retained operand have the same checked fixed-width integer type",
		"the non-literal operand is retained exactly once",
	},
}

// integerIdentity returns the operand an integer identity keeps and the
// rule's name, or nil where expression is none.
func integerIdentity(tc *typechecker.TypeChecker, expression ast.Expression) (ast.Expression, string) {
	infix, ok := expression.(*ast.InfixExpression)
	if !ok || infix.Left == nil || infix.Right == nil {
		return nil, ""
	}
	if _, custom := tc.OperatorCallee(infix.Token); custom {
		return nil, ""
	}
	if !fixedWidthInteger(tc, infix) {
		return nil, ""
	}
	leftZero := integerConstant(tc, infix.Left, 0)
	rightZero := integerConstant(tc, infix.Right, 0)
	leftOne := integerConstant(tc, infix.Left, 1)
	rightOne := integerConstant(tc, infix.Right, 1)
	switch infix.Operator {
	case "+":
		if rightZero {
			return infix.Left, "add-zero"
		}
		if leftZero {
			return infix.Right, "add-zero"
		}
	case "-":
		if rightZero {
			return infix.Left, "sub-zero"
		}
	case "*":
		if rightOne {
			return infix.Left, "mul-one"
		}
		if leftOne {
			return infix.Right, "mul-one"
		}
	case "/":
		if rightOne {
			return infix.Left, "div-one"
		}
	case "|":
		if rightZero {
			return infix.Left, "or-zero"
		}
		if leftZero {
			return infix.Right, "or-zero"
		}
	case "^":
		if rightZero {
			return infix.Left, "xor-zero"
		}
		if leftZero {
			return infix.Right, "xor-zero"
		}
	case "<<", ">>":
		if rightZero {
			return infix.Left, "shift-zero"
		}
	}
	return nil, ""
}

// fixedWidthInteger reports an operator the checker recorded at a machine
// integer type: a float sum has the form of an identity and is none
// (`x + 0.0` is not x for a negative zero), and so has the sum of two
// strings.
func fixedWidthInteger(tc *typechecker.TypeChecker, infix *ast.InfixExpression) bool {
	if name, ok := tc.ArithmeticType(infix.Token); ok {
		return len(name) > 1 && (name[0] == 'i' || name[0] == 'u')
	}
	typ, _ := tc.ExpressionTypeAt(infix.Token)
	primitive, ok := typ.(*typechecker.PrimitiveType)
	return ok && tc.FixedWidthName(primitive.Name) != ""
}

// integerConstant reports the literal want, bare or inside the
// constructor of a machine integer type.
//
// The constructor is the builtin conversion where the checker resolved
// the call to it (ast.CallIntrinsic), and not wherever the callee is
// spelled like a type. A program may name a refinement like a builtin
// type, `u8: type = u16 where value > 5`, and `u8(0)` is then the checked
// construction of the refinement, which traps outside its predicate
// (docs/spec/20-types.md section 12). The pass knew the constructor by its
// spelling and removed `x + u8(0)` with its trap: the built program gave
// the value of `x` on every lane where the program without the rewrite
// stops, and where `oak prove --solver go` says that the body traps.
func integerConstant(tc *typechecker.TypeChecker, expression ast.Expression, want int64) bool {
	switch value := expression.(type) {
	case *ast.IntegerLiteral:
		return value.Value == want
	case *ast.InvocationExpression:
		name, named := value.Function.(*ast.Identifier)
		if !named || value.CheckedBinding != ast.CallIntrinsic || tc.FixedWidthName(name.Value) == "" || len(value.Arguments) != 1 {
			return false
		}
		literal, ok := value.Arguments[0].(*ast.IntegerLiteral)
		return ok && literal.Value == want
	}
	return false
}
