package asm

import (
	"errors"
	"fmt"
	"maps"
	"math/bits"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

var ErrScalarFragment = errors.New("outside the checked scalar fragment")

// read reconstructs a value and its reachable traps from the checked source
// expression. It bypasses lowerTheorem, word-level rewriting and the solver's
// term table. Each partial operation records the path on which it is evaluated.
func (s scalarReader) read(fn *ast.FunctionStatement) (loweredTheorem, error) {
	if s.tc == nil || fn == nil || !fn.Theorem || fn.Name == nil || fn.Body == nil || fn.Receiver != nil || len(fn.TypeParams) != 0 {
		return loweredTheorem{}, fmt.Errorf("%w: expected a checked scalar theorem", ErrScalarFragment)
	}
	widths := map[string]int{}
	var names []string
	for _, p := range fn.Parameters {
		w := s.width(p.Type.String())
		if w == 0 {
			return loweredTheorem{}, fmt.Errorf("%w: parameter type %s", ErrScalarFragment, p.Type)
		}
		names = append(names, p.Name.Value)
		widths[p.Name.Value] = w
	}
	var traps []*term
	s.widths, s.traps = widths, &traps
	claim, err := s.expr(fn.Body)
	if err != nil {
		return loweredTheorem{}, err
	}
	if claim.width != 1 {
		return loweredTheorem{}, fmt.Errorf("%w: expected a Boolean claim", ErrScalarFragment)
	}
	return loweredTheorem{claim: claim, traps: traps, names: names, widths: widths}, nil
}

// ScalarSourceCNF exports the independent source obligation for direct proof.
func ScalarSourceCNF(fn *ast.FunctionStatement, tc *typechecker.TypeChecker) (CNF, error) {
	return (scalarReader{tc: tc}).sourceCNF(fn)
}

// UnsignedScalarSourceCNF reconstructs the narrower source fragment used by
// version 1 and 2 protocol induction evidence. Its admission decisions bind
// which extra obligations those certificates contain.
func UnsignedScalarSourceCNF(fn *ast.FunctionStatement, tc *typechecker.TypeChecker) (CNF, error) {
	return (scalarReader{tc: tc, legacyUnsigned: true}).sourceCNF(fn)
}

// ScalarInductionCNF reconstructs the source fragment admitted by a protocol
// evidence version. Expanding it can add obligations to the same protocol.
func ScalarInductionCNF(fn *ast.FunctionStatement, tc *typechecker.TypeChecker, version int) (CNF, error) {
	if version < 3 {
		return UnsignedScalarSourceCNF(fn, tc)
	}
	return (scalarReader{tc: tc, evidenceVersion: version}).sourceCNF(fn)
}

func (s scalarReader) sourceCNF(fn *ast.FunctionStatement) (CNF, error) {
	source, err := s.read(fn)
	if err != nil {
		return CNF{}, err
	}
	cnf, reason, ok := exportTermCNF(fn.Name.Value, source.names, source.widths, source.claim, source.traps)
	if !ok {
		return CNF{}, fmt.Errorf("source obligation: %s", reason)
	}
	return cnf, nil
}

// CheckedScalarTranslation exports the equivalence obligation directly from
// checked source and production roots. Only that obligation needs clauses.
func CheckedScalarTranslation(fn *ast.FunctionStatement, tc *typechecker.TypeChecker, produced CNF) (CNF, error) {
	return CheckedScalarTranslationForVersion(fn, tc, produced, 0)
}

// CheckedScalarTranslationForVersion reconstructs the division rules used
// when the scalar certificate was issued.
func CheckedScalarTranslationForVersion(fn *ast.FunctionStatement, tc *typechecker.TypeChecker, produced CNF, version int) (CNF, error) {
	source, err := (scalarReader{tc: tc, evidenceVersion: version}).read(fn)
	if err != nil {
		return CNF{}, err
	}
	return scalarTranslationCNF(fn.Name.Value, source, produced)
}

func scalarWidth(name string) int {
	switch name {
	case "Bool":
		return 1
	case "u8", "i8":
		return 8
	case "u16", "i16":
		return 16
	case "u32", "i32":
		return 32
	case "u64", "i64":
		return 64
	}
	return 0
}

func (s scalarReader) width(name string) int {
	if s.legacyUnsigned && signedScalar(name) {
		return 0
	}
	return scalarWidth(name)
}

func signedScalar(name string) bool { return scalarWidth(name) > 1 && name[0] == 'i' }

func (s scalarReader) typeName(expr ast.Expression) string {
	if typ := s.tc.Env().CheckedExpressionType(expr); typ != nil {
		return typ.String()
	}
	return ""
}

// A wide OR with zero pads the already evaluated narrow result. Construct
// the node directly so the ordinary lowerer's cast and algebraic folds are
// outside the source reconstruction.
func scalarWiden(x *term, width int) *term {
	if x.width == width {
		return x
	}
	return &term{kind: termBinary, op: "or", width: width, left: x, right: constTerm(0, width)}
}

type scalarReader struct {
	legacyUnsigned  bool
	evidenceVersion int // zero selects the current source fragment
	tc              *typechecker.TypeChecker
	locals          map[string]*term
	widths          map[string]int
	path            *term    // nil at unconditional entry
	traps           *[]*term // shared across lexical scopes and both arms
}

// Blast with no declared inputs and room only for the terminal node.
// An input or a symbolic bit makes the divisor ineligible. expr has
// already recorded the traps incurred in computing it on its source path.
func (s scalarReader) divisor(t *term) (uint64, bool) {
	if t.kind == termConst {
		return t.value, true
	}
	if !evidenceAtLeast(s.evidenceVersion, 8) || t.kind == termParam {
		return 0, false
	}
	bl := &blaster{bdd: newBDD(1)}
	word := bl.blast(t)
	if len(word) != t.width || bl.exceeded() {
		return 0, false
	}
	var value uint64
	for i, edge := range word {
		if edge != bddFalse && edge != bddTrue {
			return 0, false
		}
		value |= uint64(edge) << i
	}
	return value, true
}

// A signed negative word widens by complementing at the source width,
// zero-extending, and complementing at the destination width. This reads the
// sign of the already evaluated operand and preserves wrapping inside it.
func (s scalarReader) extend(x *term, expr ast.Expression, width int) *term {
	low := scalarWiden(x, width)
	if x.width == width || !signedScalar(s.typeName(expr)) {
		return low
	}
	complement := func(v *term) *term {
		return &term{kind: termBinary, op: "xor", width: v.width, left: v, right: constTerm(mask(v.width), v.width)}
	}
	negative := complement(scalarWiden(complement(x), width))
	return &term{kind: termIte, width: width, cond: scalarNegative(x), left: negative, right: low}
}

func scalarNegative(x *term) *term {
	return &term{kind: termCmp, op: "hs", width: 1, left: x, right: constTerm(uint64(1)<<(x.width-1), x.width)}
}

// Conditional two's-complement negation also produces the unsigned
// magnitude of the signed minimum at its original width.
func scalarNegateIf(x, negate *term) *term {
	minus := &term{kind: termBinary, op: "sub", width: x.width, left: constTerm(0, x.width), right: x}
	return &term{kind: termIte, width: x.width, cond: negate, left: minus, right: x}
}

func scalarBit(op string, a, b *term) *term {
	return &term{kind: termBinary, op: op, width: 1, left: a, right: b}
}

func scalarNot(bit *term) *term { return scalarBit("xor", bit, constTerm(1, 1)) }

func (s scalarReader) under(condition *term) scalarReader {
	if s.path != nil {
		condition = scalarBit("and", s.path, condition)
	}
	s.path = condition
	return s
}

func (s scalarReader) trapIf(condition *term) {
	*s.traps = append(*s.traps, s.under(condition).path)
}

func (s scalarReader) expr(expr ast.Expression) (*term, error) {
	name := s.typeName(expr)
	w := s.width(name)
	switch e := expr.(type) {
	case *ast.BlockExpression:
		return s.block(e)
	case *ast.MatchExpression:
		return s.conditional(e, w)
	case *ast.Identifier:
		if t := s.locals[e.Value]; t != nil && t.width == w {
			return t, nil
		}
		if w != 0 && s.widths[e.Value] == w {
			return paramTerm(e.Value, w), nil
		}
	case *ast.IntegerLiteral:
		if w > 1 && e.Magnitude() <= mask(w) {
			return constTerm(e.Magnitude(), w), nil
		}
	case *ast.Boolean:
		if e.Value {
			return constTerm(1, 1), nil
		}
		return constTerm(0, 1), nil
	case *ast.InvocationExpression:
		if len(e.Arguments) == 2 {
			return s.arithmetic(e, name, w)
		}
		return s.conversion(e, name, w)
	case *ast.PrefixExpression:
		if !s.legacyUnsigned && e.Operator == "-" && w > 1 {
			// In -128 : i8 the positive magnitude has no i8 value on its
			// own. Oak checks the negated literal as one expression.
			if lit, ok := e.Right.(*ast.IntegerLiteral); ok {
				limit := mask(w)
				if signedScalar(name) {
					limit = uint64(1) << (w - 1)
				}
				if lit.Magnitude() <= limit {
					return constTerm(-lit.Magnitude(), w), nil
				}
			}
			x, err := s.expr(e.Right)
			if err != nil {
				return nil, err
			}
			if x.width == w {
				return &term{kind: termBinary, op: "sub", width: w, left: constTerm(0, w), right: x}, nil
			}
		}
		if e.Operator == "!" && w == 1 {
			x, err := s.expr(e.Right)
			if err != nil {
				return nil, err
			}
			if x.width == 1 {
				return scalarNot(x), nil
			}
		}
	case *ast.InfixExpression:
		return s.infix(e, w)
	}
	return nil, fmt.Errorf("%w: %s", ErrScalarFragment, expr)
}

func (s scalarReader) arithmetic(call *ast.InvocationExpression, target string, w int) (*term, error) {
	id, ok := call.Function.(*ast.Identifier)
	if !ok || call.CheckedBinding != ast.CallIntrinsic || s.legacyUnsigned || w <= 1 {
		return nil, fmt.Errorf("%w: %s", ErrScalarFragment, call)
	}
	prim, mode, op, ok := typechecker.ArithmeticParts(id.Value)
	if !ok || prim != target || (mode != "saturating" && mode != "trapping") {
		return nil, fmt.Errorf("%w: %s", ErrScalarFragment, call)
	}
	if op != "add" && op != "sub" && !(op == "mul" && w <= 32) {
		return nil, fmt.Errorf("%w: %s", ErrScalarFragment, call)
	}
	var operands [2]*term
	for i, arg := range call.Arguments {
		if s.typeName(arg) != target {
			return nil, fmt.Errorf("%w: operand of %s", ErrScalarFragment, call)
		}
		x, err := s.expr(arg)
		if err != nil {
			return nil, err
		}
		operands[i] = x
	}
	a, b := operands[0], operands[1]
	if op == "mul" {
		return s.product(call, mode, a, b), nil
	}
	// Without overflow, adding a negative operand decreases a and
	// subtracting one increases it. At a wrap the order reverses.
	result := &term{kind: termBinary, op: op, width: w, left: a, right: b}
	left, right := result, a
	if op == "sub" {
		left, right = a, result
	}
	compare := "lo"
	negative := constTerm(0, 1)
	low, high := constTerm(0, w), constTerm(mask(w), w)
	if signedScalar(prim) {
		compare = "lt"
		negative = scalarNegative(b)
		low, high = constTerm(uint64(1)<<(w-1), w), constTerm(mask(w-1), w)
	}
	less := &term{kind: termCmp, op: compare, width: 1, left: left, right: right}
	overflow := scalarBit("xor", negative, less)
	if mode == "trapping" {
		s.trapIf(overflow)
		return result, nil
	}
	// A negative addend sends an overflow down. Subtraction reverses it.
	down := negative
	if op == "sub" {
		down = scalarNot(negative)
	}
	bound := &term{kind: termIte, width: w, cond: down, left: low, right: high}
	return &term{kind: termIte, width: w, cond: overflow, left: bound, right: result}, nil
}

// The product is exact at double width. Compare it to the mathematical
// bounds before projecting the low bits to the declared result width.
func (s scalarReader) product(call *ast.InvocationExpression, mode string, a, b *term) *term {
	w := a.width
	wide := 2 * w
	product := &term{kind: termBinary, op: "mul", width: wide,
		left: s.extend(a, call.Arguments[0], wide), right: s.extend(b, call.Arguments[1], wide)}
	low := &term{kind: termBinary, op: "and", width: w, left: product, right: constTerm(mask(w), w)}
	limit := mask(w)
	aboveOp := "hi"
	var below *term
	if signedScalar(s.typeName(call)) {
		limit, aboveOp = mask(w-1), "gt"
		below = &term{kind: termCmp, op: "lt", width: 1, left: product, right: constTerm(-(limit + 1), wide)}
	}
	above := &term{kind: termCmp, op: aboveOp, width: 1, left: product, right: constTerm(limit, wide)}
	if mode == "trapping" {
		s.trapIf(above)
		if below != nil {
			s.trapIf(below)
		}
		return low
	}
	result := &term{kind: termIte, width: w, cond: above, left: constTerm(limit, w), right: low}
	if below != nil {
		result = &term{kind: termIte, width: w, cond: below, left: constTerm(limit+1, w), right: result}
	}
	return result
}

func (s scalarReader) conversion(call *ast.InvocationExpression, target string, width int) (*term, error) {
	id, named := call.Function.(*ast.Identifier)
	if !named || call.CheckedBinding != ast.CallIntrinsic || len(call.Arguments) != 1 || width <= 1 {
		return nil, fmt.Errorf("%w: %s", ErrScalarFragment, call)
	}
	arg := call.Arguments[0]
	source := s.typeName(arg)
	op := "widen"
	if id.Value == target {
		// The constructor checks an untyped literal directly at its destination.
		if lit, ok := arg.(*ast.IntegerLiteral); ok && lit.Magnitude() <= mask(width) {
			return constTerm(lit.Magnitude(), width), nil
		}
	} else {
		dst, operation, src, ok := typechecker.ConversionParts(id.Value)
		if s.legacyUnsigned || !ok || dst != target || src != source || s.width(source) <= 1 {
			return nil, fmt.Errorf("%w: %s", ErrScalarFragment, call)
		}
		op = operation
	}
	x, err := s.expr(arg)
	if err != nil {
		return nil, err
	}
	sameSign := signedScalar(source) == signedScalar(target)
	if x.width > 1 {
		switch op {
		case "widen":
			if x.width <= width && (sameSign || signedScalar(target) && x.width < width) {
				return s.extend(x, arg, width), nil
			}
		case "bits":
			if x.width == width && !sameSign {
				return x, nil
			}
		case "trunc", "saturating":
			if x.width > width && sameSign {
				low := &term{kind: termBinary, op: "and", width: width, left: x, right: constTerm(mask(width), width)}
				if op == "trunc" {
					return low, nil
				}
				return s.saturate(x, low, arg), nil
			}
		}
	}
	return nil, fmt.Errorf("%w: %s", ErrScalarFragment, call)
}

// A value fits exactly when extending its low bits recovers the input.
// On overflow the input's original sign selects the destination bound.
func (s scalarReader) saturate(x, low *term, arg ast.Expression) *term {
	w := low.width
	fits := &term{kind: termCmp, op: "eq", width: 1, left: s.extend(low, arg, x.width), right: x}
	bound := constTerm(mask(w), w)
	if signedScalar(s.typeName(arg)) {
		minimum, maximum := constTerm(uint64(1)<<(w-1), w), constTerm(mask(w-1), w)
		bound = &term{kind: termIte, width: w, cond: scalarNegative(x), left: minimum, right: maximum}
	}
	return &term{kind: termIte, width: w, cond: fits, left: low, right: bound}
}

func (s scalarReader) block(e *ast.BlockExpression) (*term, error) {
	if e.Block == nil || len(e.Block.Statements) == 0 || e.Block.Order != "" || e.Block.DeferredFrom != 0 {
		return nil, fmt.Errorf("%w: unsupported scalar block", ErrScalarFragment)
	}
	s.locals = maps.Clone(s.locals)
	if s.locals == nil {
		s.locals = map[string]*term{}
	}
	last := len(e.Block.Statements) - 1
	for _, stmt := range e.Block.Statements[:last] {
		if st, ok := stmt.(*ast.ExpressionStatement); ok {
			call, ok := st.Expression.(*ast.InvocationExpression)
			if !ok || call.CheckedBinding != ast.CallIntrinsic || len(call.Arguments) != 1 {
				return nil, fmt.Errorf("%w: expected a checked assertion", ErrScalarFragment)
			}
			id, ok := call.Function.(*ast.Identifier)
			if !ok || id.Value != "assert" {
				return nil, fmt.Errorf("%w: expected a checked assertion", ErrScalarFragment)
			}
			condition, err := s.expr(call.Arguments[0])
			if err != nil {
				return nil, err
			}
			if condition.width != 1 {
				return nil, fmt.Errorf("%w: expected a Boolean assertion", ErrScalarFragment)
			}
			s.trapIf(scalarNot(condition))
			continue
		}
		d, ok := stmt.(*ast.VariableDeclaration)
		if !ok || d.Name == nil || d.Type == nil || d.Value == nil || d.Measured != nil || d.Section != "" || d.Threadgroup || s.widths[d.Name.Value] != 0 || s.locals[d.Name.Value] != nil {
			return nil, fmt.Errorf("%w: expected a fresh initialized scalar local", ErrScalarFragment)
		}
		x, err := s.expr(d.Value)
		if err != nil {
			return nil, err
		}
		dw := s.width(d.Type.String())
		if dw < x.width || (dw == 1) != (x.width == 1) {
			return nil, fmt.Errorf("%w: unsupported local conversion", ErrScalarFragment)
		}
		s.locals[d.Name.Value] = s.extend(x, d.Value, dw)
	}
	if tail, ok := e.Block.Statements[last].(*ast.ExpressionStatement); ok && !tail.Discard {
		return s.expr(tail.Expression)
	}
	return nil, fmt.Errorf("%w: expected a scalar block result", ErrScalarFragment)
}

func (s scalarReader) division(e *ast.InfixExpression, w int, a, b *term) (*term, error) {
	if s.legacyUnsigned || w != max(a.width, b.width) || min(a.width, b.width) <= 1 {
		return nil, fmt.Errorf("%w: %s", ErrScalarFragment, e)
	}
	signed := signedScalar(s.typeName(e))
	if signed && evidenceAtLeast(s.evidenceVersion, 9) {
		b = s.extend(b, e.Right, w)
	}
	divisor, fixed := s.divisor(b)
	if !fixed || (!signed && divisor != 0 && bits.OnesCount64(divisor) != 1) {
		if signed || w != 8 || !evidenceAtLeast(s.evidenceVersion, 10) {
			return nil, fmt.Errorf("%w: %s", ErrScalarFragment, e)
		}
		if !fixed {
			s.trapIf(&term{kind: termCmp, op: "eq", width: 1, left: b, right: constTerm(0, 8)})
		}
		return scalarByteDivision(a, b, e.Operator == "%"), nil
	}
	if divisor == 0 {
		// The value is unobservable on the path that reaches this trap.
		s.trapIf(constTerm(1, 1))
		return constTerm(0, w), nil
	}
	if signed && !evidenceAtLeast(s.evidenceVersion, 9) {
		return nil, fmt.Errorf("%w: %s", ErrScalarFragment, e)
	}
	var negateResult *term
	if signed {
		a = s.extend(a, e.Left, w)
		negative := scalarNegative(a)
		a = scalarNegateIf(a, negative)
		negateResult = negative
		if divisor>>(w-1) != 0 {
			divisor = -divisor & mask(w)
			if e.Operator == "/" {
				negateResult = scalarNot(negative)
			}
		}
	}
	if bits.OnesCount64(divisor) != 1 {
		return nil, fmt.Errorf("%w: %s", ErrScalarFragment, e)
	}
	count := constTerm(uint64(bits.TrailingZeros64(divisor)), w)
	quotient := &term{kind: termBinary, op: "shr", width: w, left: a, right: count}
	result := quotient
	if e.Operator == "%" {
		// Recover the remainder of the magnitudes, before applying
		// the dividend's sign. All operations stay at the source width.
		multiple := &term{kind: termBinary, op: "shl", width: w, left: quotient, right: count}
		result = &term{kind: termBinary, op: "sub", width: w, left: a, right: multiple}
	}
	if signed {
		result = scalarNegateIf(result, negateResult)
	}
	return result, nil
}

// Test each shifted divisor against the remaining dividend. Comparing
// d <= r >> k before subtracting ensures that d << k fits in the byte.
func scalarByteDivision(x, d *term, remainder bool) *term {
	r, q := x, constTerm(0, 8)
	for k := 7; k >= 0; k-- {
		count := constTerm(uint64(k), 8)
		high := &term{kind: termBinary, op: "shr", width: 8, left: r, right: count}
		fits := &term{kind: termCmp, op: "ls", width: 1, left: d, right: high}
		multiple := &term{kind: termBinary, op: "shl", width: 8, left: d, right: count}
		left := &term{kind: termBinary, op: "sub", width: 8, left: r, right: multiple}
		r = &term{kind: termIte, width: 8, cond: fits, left: left, right: r}
		if !remainder {
			bit := &term{kind: termIte, width: 8, cond: fits, left: constTerm(1<<k, 8), right: constTerm(0, 8)}
			q = &term{kind: termBinary, op: "or", width: 8, left: q, right: bit}
		}
	}
	if remainder {
		return r
	}
	return q
}

func (s scalarReader) infix(e *ast.InfixExpression, w int) (*term, error) {
	if _, overloaded := s.tc.OperatorCallee(e.Token); overloaded {
		return nil, fmt.Errorf("%w: %s", ErrScalarFragment, e)
	}
	a, err := s.expr(e.Left)
	if err != nil {
		return nil, err
	}
	right := s
	switch e.Operator {
	case "&&":
		right = s.under(a)
	case "||":
		right = s.under(scalarNot(a))
	}
	b, err := right.expr(e.Right)
	if err != nil {
		return nil, err
	}
	width := max(a.width, b.width)
	if e.Operator == "/" || e.Operator == "%" {
		return s.division(e, w, a, b)
	}
	if e.Operator == "*" && s.legacyUnsigned {
		return nil, fmt.Errorf("%w: %s", ErrScalarFragment, e)
	}
	if op := map[string]string{"+": "add", "-": "sub", "*": "mul", "&": "and", "|": "or", "^": "xor"}[e.Operator]; op != "" && min(a.width, b.width) > 1 && w == width {
		// Unsigned child words already zero-extend in the term operation.
		if signedScalar(s.typeName(e)) {
			a, b = s.extend(a, e.Left, w), s.extend(b, e.Right, w)
		}
		return &term{kind: termBinary, op: op, width: w, left: a, right: b}, nil
	}
	if (e.Operator == "<<" || e.Operator == ">>") && w > 1 && a.width == w && b.width == w {
		if b.kind != termConst || b.value >= uint64(w) {
			s.trapIf(&term{kind: termCmp, op: "hs", width: 1, left: b, right: constTerm(uint64(w), w)})
		}
		op := "shl"
		if e.Operator == ">>" {
			op = "shr"
		}
		return &term{kind: termBinary, op: op, width: w, left: a, right: b}, nil
	}
	if w != 1 {
		return nil, fmt.Errorf("%w: %s", ErrScalarFragment, e)
	}
	if (e.Operator == "&&" || e.Operator == "||") && width == 1 {
		op := "and"
		if e.Operator == "||" {
			op = "or"
		}
		return &term{kind: termBinary, op: op, width: 1, left: a, right: b}, nil
	}
	op := map[string]string{"==": "eq", "!=": "ne", "<": "lo", "<=": "ls", ">": "hi", ">=": "hs"}[e.Operator]
	if signedScalar(s.typeName(e.Left)) {
		switch e.Operator {
		case "<":
			op = "lt"
		case "<=":
			op = "le"
		case ">":
			op = "gt"
		case ">=":
			op = "ge"
		}
	}
	if op != "" && (a.width == b.width || min(a.width, b.width) > 1) {
		return &term{kind: termCmp, op: op, width: 1, left: s.extend(a, e.Left, width), right: s.extend(b, e.Right, width)}, nil
	}
	return nil, fmt.Errorf("%w: %s", ErrScalarFragment, e)
}

// Read the arms in source order. A trailing wildcard takes the other Bool.
func (s scalarReader) conditional(e *ast.MatchExpression, w int) (*term, error) {
	if len(e.Arms) != 2 || w == 0 {
		return nil, fmt.Errorf("%w: expected a two-arm scalar conditional", ErrScalarFragment)
	}
	first, ok := e.Arms[0].Pattern.(*ast.LiteralPattern)
	if !ok {
		return nil, fmt.Errorf("%w: expected a Boolean literal pattern", ErrScalarFragment)
	}
	lit, ok := first.Value.(*ast.Boolean)
	if !ok {
		return nil, fmt.Errorf("%w: expected a Boolean literal pattern", ErrScalarFragment)
	}
	switch p := e.Arms[1].Pattern.(type) {
	case *ast.LiteralPattern:
		other, ok := p.Value.(*ast.Boolean)
		if !ok || other.Value == lit.Value {
			return nil, fmt.Errorf("%w: expected complementary Boolean arms", ErrScalarFragment)
		}
	case *ast.WildcardPattern:
	default:
		return nil, fmt.Errorf("%w: expected a Boolean or wildcard arm", ErrScalarFragment)
	}
	selector, err := s.expr(e.Scrutinee)
	if err != nil {
		return nil, err
	}
	if selector.width != 1 {
		return nil, fmt.Errorf("%w: expected a Boolean selector", ErrScalarFragment)
	}
	if !lit.Value {
		selector = scalarNot(selector)
	}
	a, err := s.under(selector).expr(e.Arms[0].Body)
	if err != nil {
		return nil, err
	}
	b, err := s.under(scalarNot(selector)).expr(e.Arms[1].Body)
	if err != nil {
		return nil, err
	}
	if a.width > w || b.width > w || (a.width == 1) != (w == 1) || (b.width == 1) != (w == 1) {
		return nil, fmt.Errorf("%w: unsupported conditional conversion", ErrScalarFragment)
	}
	return &term{kind: termIte, width: w, cond: selector, left: s.extend(a, e.Arms[0].Body, w), right: s.extend(b, e.Arms[1].Body, w)}, nil
}

// ScalarTranslationCNF checks the claim and definedness at every input.
// Both sides must trap on exactly the same inputs. Where both return,
// their Boolean results must agree. The value under a trap is unobservable.
func ScalarTranslationCNF(fn *ast.FunctionStatement, source, produced CNF) (CNF, error) {
	if fn == nil || fn.Name == nil {
		return CNF{}, fmt.Errorf("missing scalar theorem")
	}
	widths := make(map[string]int, len(fn.Parameters))
	for _, p := range fn.Parameters {
		widths[p.Name.Value] = scalarWidth(p.Type.String())
	}
	roots := loweredTheorem{claim: source.claim, traps: source.traps, names: source.Names, widths: widths}
	return scalarTranslationCNF(fn.Name.Value, roots, produced)
}

func scalarTranslationCNF(name string, source loweredTheorem, produced CNF) (CNF, error) {
	if source.claim == nil || produced.claim == nil {
		return CNF{}, fmt.Errorf("missing scalar obligation roots")
	}
	equivalent := &term{kind: termCmp, op: "eq", width: 1, left: source.claim, right: produced.claim}
	for _, trap := range produced.traps {
		equivalent = scalarBit("and", equivalent, scalarNot(trap))
	}
	if len(source.traps) != 0 {
		anyTrap := func(traps []*term) *term {
			root := constTerm(0, 1)
			for _, trap := range traps {
				root = scalarBit("or", root, trap)
			}
			return root
		}
		equivalent = &term{kind: termIte, width: 1, cond: anyTrap(source.traps), left: anyTrap(produced.traps), right: equivalent}
	}
	cnf, reason, ok := exportTermCNF(name+" translation", source.names, source.widths, equivalent, nil)
	if !ok {
		return CNF{}, fmt.Errorf("translation check: %s", reason)
	}
	return cnf, nil
}
