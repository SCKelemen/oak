package compiler

import (
	"fmt"
	"reflect"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/opt"
	"github.com/SCKelemen/oak/typechecker"
)

const canonicalIntegerRounds = 8

type canonicalIntegerPass struct {
	tc       *typechecker.TypeChecker
	function string
	changed  int
	summary  map[string]*canonicalBooleanSummary
}

// canonicalizeIntegers removes fixed-width identity operators after generic
// specialization. Every replacement is the already-checked non-literal
// operand itself; identities that would erase or duplicate that operand are
// deliberately outside this transform, and so is one whose kept operand has
// its type from the operand the rewrite would remove (ownsItsType).
func canonicalizeIntegers(program *ast.Program, tc *typechecker.TypeChecker) []OptimizationDecision {
	if program == nil || tc == nil {
		return nil
	}
	pass := &canonicalIntegerPass{tc: tc, summary: map[string]*canonicalBooleanSummary{}}
	visitor := &syntaxVisitor{expr: pass.visit, lowered: true}
	for _, statement := range program.Statements {
		pass.function = "<package>"
		if function, ok := statement.(*ast.FunctionStatement); ok && function.Name != nil {
			pass.function = function.Name.Value
		}
		stmtVal := reflect.ValueOf(statement)
		for round := 0; round < canonicalIntegerRounds; round++ {
			before := pass.changed
			visitor.walk(stmtVal, false)
			if pass.changed == before {
				break
			}
		}
	}
	return pass.decisions()
}

func (pass *canonicalIntegerPass) visit(slot reflect.Value) {
	expression, ok := slot.Interface().(ast.Expression)
	if !ok || expression == nil {
		return
	}
	replacement, rule := pass.rewrite(expression)
	if replacement == nil || replacement == expression {
		return
	}
	slot.Set(reflect.ValueOf(ast.Expression(replacement)))
	pass.changed++
	summary := pass.summary[pass.function]
	if summary == nil {
		summary = &canonicalBooleanSummary{rules: map[string]int{}}
		pass.summary[pass.function] = summary
	}
	summary.count++
	summary.rules[rule]++
}

func (pass *canonicalIntegerPass) rewrite(expression ast.Expression) (ast.Expression, string) {
	infix, ok := expression.(*ast.InfixExpression)
	if !ok || infix.Left == nil || infix.Right == nil {
		return nil, ""
	}
	if _, custom := pass.tc.OperatorCallee(infix.Token); custom {
		return nil, ""
	}
	resultType, fixedWidth := pass.fixedWidthInteger(infix)
	if !fixedWidth {
		return nil, ""
	}
	leftZero := pass.integerConstant(infix.Left, 0)
	rightZero := pass.integerConstant(infix.Right, 0)
	leftOne := pass.integerConstant(infix.Left, 1)
	rightOne := pass.integerConstant(infix.Right, 1)
	switch infix.Operator {
	case "+":
		if rightZero {
			return pass.existingOperand(resultType, infix.Left, "add-zero")
		}
		if leftZero {
			return pass.existingOperand(resultType, infix.Right, "add-zero")
		}
	case "-":
		if rightZero {
			return pass.existingOperand(resultType, infix.Left, "sub-zero")
		}
	case "*":
		if rightOne {
			return pass.existingOperand(resultType, infix.Left, "mul-one")
		}
		if leftOne {
			return pass.existingOperand(resultType, infix.Right, "mul-one")
		}
	case "/":
		if rightOne {
			return pass.existingOperand(resultType, infix.Left, "div-one")
		}
	case "|":
		if rightZero {
			return pass.existingOperand(resultType, infix.Left, "or-zero")
		}
		if leftZero {
			return pass.existingOperand(resultType, infix.Right, "or-zero")
		}
	case "^":
		if rightZero {
			return pass.existingOperand(resultType, infix.Left, "xor-zero")
		}
		if leftZero {
			return pass.existingOperand(resultType, infix.Right, "xor-zero")
		}
	case "<<", ">>":
		if rightZero {
			return pass.existingOperand(resultType, infix.Left, "shift-zero")
		}
	}
	return nil, ""
}

func (pass *canonicalIntegerPass) fixedWidthInteger(infix *ast.InfixExpression) (string, bool) {
	if name, ok := pass.tc.ArithmeticType(infix.Token); ok {
		return name, len(name) > 1 && (name[0] == 'i' || name[0] == 'u')
	}
	typ, ok := pass.tc.ExpressionTypeAt(infix.Token)
	primitive, ok := typ.(*typechecker.PrimitiveType)
	if !ok {
		return "", false
	}
	name := pass.tc.FixedWidthName(primitive.Name)
	return name, name != ""
}

func (pass *canonicalIntegerPass) existingOperand(resultType string, operand ast.Expression, rule string) (ast.Expression, string) {
	if !ownsItsType(operand) {
		return nil, ""
	}
	tok, positioned := ast.ExpressionToken(operand)
	if !positioned {
		return nil, ""
	}
	typ, checked := pass.tc.ExpressionTypeAt(tok)
	primitive, integer := typ.(*typechecker.PrimitiveType)
	if !checked || !integer || pass.tc.FixedWidthName(primitive.Name) != resultType {
		return nil, ""
	}
	return operand, rule
}

func (pass *canonicalIntegerPass) integerConstant(expression ast.Expression, want int64) bool {
	switch value := expression.(type) {
	case *ast.IntegerLiteral:
		return value.Value == want
	case *ast.InvocationExpression:
		name, named := value.Function.(*ast.Identifier)
		if !named || pass.tc.FixedWidthName(name.Value) == "" || len(value.Arguments) != 1 {
			return false
		}
		literal, ok := value.Arguments[0].(*ast.IntegerLiteral)
		return ok && literal.Value == want
	}
	return false
}

func (pass *canonicalIntegerPass) decisions() []OptimizationDecision {
	names := make([]string, 0, len(pass.summary))
	for name := range pass.summary {
		names = append(names, name)
	}
	sort.Strings(names)
	out := make([]OptimizationDecision, 0, len(names))
	for _, name := range names {
		summary := pass.summary[name]
		rules := make([]string, 0, len(summary.rules))
		for rule, count := range summary.rules {
			rules = append(rules, fmt.Sprintf("%s=%d", rule, count))
		}
		sort.Strings(rules)
		out = append(out, OptimizationDecision{
			Kind:      opt.Passed,
			Transform: OptimizationCanonicalInteger,
			Function:  name,
			Message:   fmt.Sprintf("canonicalized %d fixed-width integer expression(s): %s; post-specialization program re-typechecked", summary.count, strings.Join(rules, ", ")),
			Facts: []string{
				"operator and retained operand have the same checked fixed-width integer type",
				"the non-literal operand is retained exactly once",
			},
		})
	}
	return out
}

// ownsItsType reports whether an integer expression has its type whatever
// stands beside it: a name, a call (a constructor and a conversion are
// calls), an element or a field, and what is built from those.
//
// The other expressions take their type from their context
// (docs/spec/25-type-inference.md section 3a): a literal, a sign or a
// complement over one, an operator between literals, and a conditional or
// a block whose values are such. Beside the zero or the one of an identity
// that context is the zero or the one: in `u64(0) + 4294967295` the
// literal is a u64 because `u64(0)` is, and in `-(0 + 1)` beside a u8 the
// sum is what makes the minus an operator on a u8 and not the sign of a
// literal. The rewrite kept such an operand and removed what typed it. The
// tree was then no longer the program the check had read, and the check of
// the rewritten tree read another: `-1` beside a u8 and `^4294967294` with
// no type were refused, `y := u64(0) + 5` made `y` an int, a literal past
// the range of int was held to that range, and the native lane's verifier
// refused a conditional of such literals. Where a build got through, the
// programs written for this computed what they say on every lane
// (docs/notes/library-language-requests-2026-11.md, D53). Such an
// identity is left as the program wrote it.
//
// This is a guard on the identities and no rule for rewrites: that a
// rewrite keeps the checked type of what it leaves is not asked of any
// other pass here.
func ownsItsType(expression ast.Expression) bool {
	_, owns := operandTyping(expression)
	return owns
}

// operandTyping answers two questions of an integer expression in one
// walk: whether it is built from literals alone, as the checker asks it of
// an operand (typechecker.IsLiteralOnlyExpression), and whether it owns
// its type.
func operandTyping(expression ast.Expression) (literalOnly, owns bool) {
	switch e := expression.(type) {
	case *ast.IntegerLiteral, *ast.FloatLiteral:
		return true, false
	case *ast.Identifier, *ast.InvocationExpression, *ast.IndexExpression:
		return false, true
	case *ast.PrefixExpression:
		literalOnly, owns = operandTyping(e.Right)
		return literalOnly && (e.Operator == "-" || e.Operator == "+"), owns
	case *ast.InfixExpression:
		switch e.Operator {
		case "+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>":
		default:
			return false, false
		}
		leftLiteral, leftOwns := operandTyping(e.Left)
		rightLiteral, rightOwns := operandTyping(e.Right)
		// The checker reads the left operand first, and the right one
		// first where the left is built from literals alone and the right
		// is not: the operand it reads first types the other.
		if leftLiteral && !rightLiteral {
			return false, rightOwns
		}
		return leftLiteral && rightLiteral, leftOwns
	case *ast.MatchExpression:
		if len(e.Arms) == 0 {
			return false, false
		}
		for _, arm := range e.Arms {
			if arm == nil {
				return false, false
			}
			if _, armOwns := operandTyping(arm.Body); !armOwns {
				return false, false
			}
		}
		return false, true
	case *ast.BlockExpression:
		_, owns = operandTyping(e.Result())
		return false, owns
	}
	return false, false
}
