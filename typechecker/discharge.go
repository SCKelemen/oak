package typechecker

import (
	"math"

	"github.com/SCKelemen/oak/ast"
)

// Static discharge of a refinement's construction (docs/spec/20-types.md
// section 12, "Static discharge"). A construction `Name(e)` is emitted
// without its guard when the facts in scope prove the predicate of e —
// never by assumption, only by a law the extent facts already carry
// (Oak.Extents) or by evaluation. The predicate is read by shape:
//
//   - a constant argument: value starts at the base width, and each operation uses its checked width;
//   - an argument already of a refinement with the same predicate;
//   - `a && b`: both discharged; `a || b`: the left is proven, or the
//     right is proven and evaluating the left always finishes;
//   - `value < K`, `value <= K` (either order): the argument is proven
//     below the bound by the index laws;
//   - `value >= K`, `value > K` (either order): a live literal lower
//     bound on the binding, or a constant;
//   - `value % K == 0` with K a power of two: the argument's low bits are
//     zero by construction — a product or mask with a multiple of K, a
//     shift by at least log2 K, a sum, difference, or bitwise combination
//     of such terms, or a conversion of one. Wrapping arithmetic keeps a
//     power-of-two divisor's low bits, which is why K must be one.
//
// Anything else keeps its guard: a check that stays is a runtime check,
// never a silent assumption.

// dischargePredicate decides whether the live facts prove
// predicate[value := arg].
func (tc *TypeChecker) dischargePredicate(predicate, arg ast.Expression, argType Type, base string) bool {
	if constant, isConst := constantIndex(arg); isConst {
		if holds, ok := tc.foldPredicate(predicate, constant, base); ok {
			return holds
		}
	}
	if prim, isPrim := argType.(*PrimitiveType); isPrim && prim.Refinement != "" {
		if info, ok := tc.refinements[prim.Refinement]; ok && info.base.Name == base && info.predicate.String() == predicate.String() {
			return true
		}
	}
	infix, isInfix := predicate.(*ast.InfixExpression)
	if !isInfix {
		return false
	}
	switch infix.Operator {
	case "&&":
		return tc.dischargePredicate(infix.Left, arg, argType, base) && tc.dischargePredicate(infix.Right, arg, argType, base)
	case "||":
		return tc.dischargePredicate(infix.Left, arg, argType, base) ||
			(tc.dischargePredicate(infix.Right, arg, argType, base) && tc.predicateAlwaysDefined(infix.Left))
	}
	if bound, ok := upperBoundOf(infix); ok {
		return tc.provenBelow(arg, bound)
	}
	if bound, ok := lowerBoundOf(infix); ok {
		return tc.provenAtLeast(arg, bound, isSignedName(base))
	}
	if k, ok := divisibilityOf(infix); ok {
		return tc.provenDivisible(arg, k)
	}
	return false
}

// predicateAlwaysDefined recognizes pure scalar expressions that return a
// value for every input. In particular, a known true right disjunct cannot
// stand in for a left operand which might trap before reaching it.
func (tc *TypeChecker) predicateAlwaysDefined(expr ast.Expression) bool {
	switch e := expr.(type) {
	case *ast.IntegerLiteral, *ast.Boolean:
		return true
	case *ast.Identifier:
		return e.Value == "value"
	case *ast.InvocationExpression:
		fn, ok := e.Function.(*ast.Identifier)
		if !ok || len(e.Arguments) != 1 {
			return false
		}
		_, integerCast := tc.predicateWidth(fn.Value)
		return integerCast && tc.predicateAlwaysDefined(e.Arguments[0])
	case *ast.PrefixExpression:
		return (e.Operator == "-" || e.Operator == "^" || e.Operator == "!") && tc.predicateAlwaysDefined(e.Right)
	case *ast.InfixExpression:
		switch e.Operator {
		case "+", "-", "*", "&", "|", "^", "<", "<=", ">", ">=", "==", "!=", "&&", "||":
		case "/", "%":
			divisor, known := constantIndex(e.Right)
			if !known || divisor == 0 {
				return false
			}
		case "<<", ">>":
			count, known := constantIndex(e.Right)
			width, checked := tc.ShiftWidth(e.Token)
			if !known || !checked || count < 0 || count >= int64(width) {
				return false
			}
		default:
			return false
		}
		return tc.predicateAlwaysDefined(e.Left) && tc.predicateAlwaysDefined(e.Right)
	}
	return false
}

// upperBoundOf reads `value < K`, `value <= K`, `K > value`, `K >= value`
// with a literal K as the exclusive bound.
func upperBoundOf(infix *ast.InfixExpression) (int64, bool) {
	if isValue(infix.Left) {
		k, isConst := constantIndex(infix.Right)
		if !isConst || k < 0 {
			return 0, false
		}
		switch infix.Operator {
		case "<":
			return k, true
		case "<=":
			if k < math.MaxInt64 {
				return k + 1, true
			}
		}
	}
	if isValue(infix.Right) {
		k, isConst := constantIndex(infix.Left)
		if !isConst || k < 0 {
			return 0, false
		}
		switch infix.Operator {
		case ">":
			return k, true
		case ">=":
			if k < math.MaxInt64 {
				return k + 1, true
			}
		}
	}
	return 0, false
}

// lowerBoundOf reads `value >= K`, `value > K`, `K <= value`, `K < value`
// with a literal K as the inclusive bound.
func lowerBoundOf(infix *ast.InfixExpression) (int64, bool) {
	if isValue(infix.Left) {
		k, isConst := constantIndex(infix.Right)
		if !isConst {
			return 0, false
		}
		switch infix.Operator {
		case ">=":
			return k, true
		case ">":
			if k < math.MaxInt64 {
				return k + 1, true
			}
		}
	}
	if isValue(infix.Right) {
		k, isConst := constantIndex(infix.Left)
		if !isConst {
			return 0, false
		}
		switch infix.Operator {
		case "<=":
			return k, true
		case "<":
			if k < math.MaxInt64 {
				return k + 1, true
			}
		}
	}
	return 0, false
}

// divisibilityOf reads `value % K == 0` (or `0 == value % K`) with a
// literal K > 0.
func divisibilityOf(infix *ast.InfixExpression) (int64, bool) {
	if infix.Operator != "==" {
		return 0, false
	}
	remainder := func(expr ast.Expression) (int64, bool) {
		inner, isInfix := expr.(*ast.InfixExpression)
		if !isInfix || inner.Operator != "%" || !isValue(inner.Left) {
			return 0, false
		}
		k, isConst := constantIndex(inner.Right)
		if !isConst || k <= 0 {
			return 0, false
		}
		return k, true
	}
	if zero, isConst := constantIndex(infix.Right); isConst && zero == 0 {
		if k, ok := remainder(infix.Left); ok {
			return k, true
		}
	}
	if zero, isConst := constantIndex(infix.Left); isConst && zero == 0 {
		if k, ok := remainder(infix.Right); ok {
			return k, true
		}
	}
	return 0, false
}

func isValue(expr ast.Expression) bool {
	ident, isIdent := expr.(*ast.Identifier)
	return isIdent && ident.Value == "value"
}

func isSignedName(name string) bool {
	return len(name) > 0 && name[0] == 'i'
}

// provenAtLeast decides whether the live facts prove arg >= bound: a
// constant, a local binding with a literal lower bound in scope, or, for
// an unsigned base, a bound at or below zero.
func (tc *TypeChecker) provenAtLeast(arg ast.Expression, bound int64, signed bool) bool {
	if bound <= 0 && !signed {
		return true
	}
	if constant, isConst := constantIndex(arg); isConst {
		return constant >= bound
	}
	binding, isPath := pathOf(arg)
	if !isPath || !tc.localBinding(binding) {
		return false
	}
	for _, fact := range tc.extentFacts {
		if !fact.dead && fact.kind == factLowerLit && fact.other == binding && fact.bound >= bound {
			return true
		}
	}
	return false
}

// provenDivisible decides whether arg's low bits are zero modulo k, a
// power of two, by the shape of the expression.
func (tc *TypeChecker) provenDivisible(arg ast.Expression, k int64) bool {
	if k <= 0 || k&(k-1) != 0 {
		return false
	}
	if constant, isConst := constantIndex(arg); isConst {
		return constant%k == 0
	}
	multipleOf := func(expr ast.Expression) bool {
		c, isConst := constantIndex(expr)
		return isConst && c%k == 0
	}
	switch e := arg.(type) {
	case *ast.InfixExpression:
		switch e.Operator {
		case "*", "&":
			return multipleOf(e.Left) || multipleOf(e.Right) || tc.provenDivisible(e.Left, k) || tc.provenDivisible(e.Right, k)
		case "<<":
			shift, isConst := constantIndex(e.Right)
			if isConst && shift >= 0 && shift < 63 && (int64(1)<<uint(shift))%k == 0 {
				return true
			}
			return tc.provenDivisible(e.Left, k)
		case "+", "-", "|", "^":
			return tc.provenDivisible(e.Left, k) && tc.provenDivisible(e.Right, k)
		}
	case *ast.InvocationExpression:
		// A conversion keeps the low bits, whichever way it goes.
		if fn, isIdent := e.Function.(*ast.Identifier); isIdent && len(e.Arguments) == 1 {
			if _, isConversion := conversionPrimitives[fn.Value]; isConversion && !IsFloatName(fn.Value) {
				return tc.provenDivisible(e.Arguments[0], k)
			}
		}
	}
	return false
}

// foldPredicate evaluates a checked predicate at a constant value of its
// base type. Each operation uses its own checked width, including operations
// nested inside a widening conversion. Unknown shapes keep their guard.
func (tc *TypeChecker) foldPredicate(predicate ast.Expression, value int64, base string) (holds bool, ok bool) {
	width, known := tc.predicateWidth(base)
	info := tc.env.borrowMetadata()
	if !known || info == nil {
		return false, false
	}
	f := folder{checker: tc, types: info.expressions, value: width.normalize(uint64(value))}
	return f.boolean(predicate)
}

type folder struct {
	checker *TypeChecker
	types   map[ast.Expression]Type
	value   uint64
}

type predicateWidth struct {
	bits   uint
	signed bool
}

func (tc *TypeChecker) predicateWidth(name string) (predicateWidth, bool) {
	bits := tc.getTypeWidth(name)
	return predicateWidth{bits: uint(bits), signed: tc.isSignedType(name)}, bits > 0 && bits <= 64
}

func (f *folder) widthOf(expr ast.Expression) (predicateWidth, bool) {
	prim, ok := f.types[expr].(*PrimitiveType)
	if !ok {
		return predicateWidth{}, false
	}
	return f.checker.predicateWidth(prim.Name)
}

// Normalize to a mathematical integer represented in one host word. Signed
// results are sign-extended so a subsequent widening preserves their value.
func (w predicateWidth) normalize(bits uint64) uint64 {
	shift := 64 - w.bits
	if w.signed {
		return uint64(int64(bits<<shift) >> shift)
	}
	return bits << shift >> shift
}

func (w predicateWidth) less(a, b uint64) bool {
	if w.signed {
		return int64(a) < int64(b)
	}
	return a < b
}

func (f *folder) integer(expr ast.Expression) (uint64, bool) {
	switch e := expr.(type) {
	case *ast.IntegerLiteral:
		return uint64(e.Value), true
	case *ast.Identifier:
		if e.Value == "value" {
			return f.value, true
		}
	case *ast.InvocationExpression:
		// A checked integer constructor is a representable literal or a
		// value-preserving widening, including unsigned to a wider signed type.
		fn, isIdent := e.Function.(*ast.Identifier)
		if !isIdent || len(e.Arguments) != 1 {
			return 0, false
		}
		if _, ok := f.checker.predicateWidth(fn.Value); !ok {
			return 0, false
		}
		return f.integer(e.Arguments[0])
	case *ast.PrefixExpression:
		width, known := f.widthOf(e)
		if !known || e.Operator != "-" {
			return 0, false
		}
		v, ok := f.integer(e.Right)
		return width.normalize(-v), ok
	case *ast.InfixExpression:
		width, known := f.widthOf(e)
		if !known {
			return 0, false
		}
		a, okA := f.integer(e.Left)
		b, okB := f.integer(e.Right)
		if !okA || !okB {
			return 0, false
		}
		switch e.Operator {
		case "+":
			return width.normalize(a + b), true
		case "-":
			return width.normalize(a - b), true
		case "*":
			return width.normalize(a * b), true
		case "&":
			return a & b, true
		case "|":
			return a | b, true
		case "^":
			return a ^ b, true
		case "/", "%":
			if b == 0 {
				return 0, false
			}
			if width.signed {
				if e.Operator == "/" {
					return width.normalize(uint64(int64(a) / int64(b))), true
				}
				return uint64(int64(a) % int64(b)), true
			}
			if e.Operator == "/" {
				return a / b, true
			}
			return a % b, true
		case "<<", ">>":
			// The checker admits shifts on same-width unsigned operands.
			if b >= uint64(width.bits) {
				return 0, false
			}
			if e.Operator == "<<" {
				return width.normalize(a << b), true
			}
			return a >> b, true
		}
	}
	return 0, false
}

func (f *folder) boolean(expr ast.Expression) (bool, bool) {
	switch e := expr.(type) {
	case *ast.Boolean:
		return e.Value, true
	case *ast.PrefixExpression:
		if e.Operator != "!" {
			return false, false
		}
		v, ok := f.boolean(e.Right)
		return !v, ok
	case *ast.InfixExpression:
		switch e.Operator {
		case "&&", "||":
			a, ok := f.boolean(e.Left)
			if !ok {
				return false, false
			}
			if e.Operator == "&&" && !a || e.Operator == "||" && a {
				return a, true
			}
			return f.boolean(e.Right)
		case "<", "<=", ">", ">=", "==", "!=":
			width, numeric := f.widthOf(e.Left)
			if !numeric {
				if e.Operator != "==" && e.Operator != "!=" {
					return false, false
				}
				p, okP := f.boolean(e.Left)
				q, okQ := f.boolean(e.Right)
				if !okP || !okQ {
					return false, false
				}
				return (p == q) == (e.Operator == "=="), true
			}
			a, okA := f.integer(e.Left)
			b, okB := f.integer(e.Right)
			if !okA || !okB {
				return false, false
			}
			switch e.Operator {
			case "<":
				return width.less(a, b), true
			case "<=":
				return !width.less(b, a), true
			case ">":
				return width.less(b, a), true
			case ">=":
				return !width.less(a, b), true
			case "==":
				return a == b, true
			default:
				return a != b, true
			}
		}
	}
	return false, false
}
