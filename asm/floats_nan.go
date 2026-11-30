package asm

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/ast"
)

// The NaN an operation yields, in a theorem (docs/spec/20-types.md section
// 11.3.3; docs/spec/125-verification.md section 3). An operation's result
// is a NaN exactly where IEEE 754 says, and which NaN is the
// implementation's, evaluation by evaluation: its sign and payload are
// unconstrained, and it is signaling only if an operand is. A theorem is a
// claim about every conforming lane, so its lowering gives every
// application of an operation a NaN of its own — a fresh parameter with
// the exponent forced and the fraction nonzero, the quiet bit forced
// unless an operand is a signaling NaN — wherever the operation's value is
// a NaN: where it folded to one over known operands, and under the
// operation term's own NaN test otherwise. The parameter is quantified with
// the theorem's own, so a claim is decided only when it holds for every
// NaN the rule allows. Two applications have two parameters: `f(x)` and
// `f(x)` written twice are not equal by congruence where they may be NaN,
// and a value bound once is one term and equal to itself.
//
// A counterexample is the other half. One assignment of the fresh
// parameters is one lane's choice, so an assignment that makes the claim
// false refutes it only when the claim is false there for every choice
// (triEvaluator): otherwise the claim is neither decided nor refuted.
//
// The assembler verifier does not use this: it compares a unit with its
// body, both applying the same operation terms, up to the NaN
// (floatCanonicalNaN), and a machine's own NaN is one the rule allows.

// someNaNs is a theorem lowering's record of the NaNs it minted: the
// signaling condition of each, by the term that stands for the NaN.
type someNaNs struct {
	count int
	sig   map[*term]*term
}

// freshNaNPrefix names the parameters that stand for an operation's NaN
// (and the choice min_num and max_num make beside a signaling NaN). `@` is
// not an identifier character, so no program parameter has the prefix.
const freshNaNPrefix = "nan@"

// freshNaNParam reports a parameter the theorem lowering minted for the
// NaN an operation yields: a leaf of the blast, quantified like any
// parameter, never part of a counterexample.
func freshNaNParam(name string) bool { return strings.HasPrefix(name, freshNaNPrefix) }

// mintNaNParam is a fresh parameter of the width.
func (lo *oakLowering) mintNaNParam(width int) *term {
	lo.nans.count++
	name := fmt.Sprintf("%s%d", freshNaNPrefix, lo.nans.count)
	lo.fresh[name] = width
	return paramTerm(name, width)
}

// floatIsSNaN: a NaN whose quiet bit is clear.
func floatIsSNaN(x *term, w int) *term {
	_, _, _, mantissa := floatMasks(w)
	quiet := (mantissa + 1) >> 1
	return andBit(floatIsNaN(x, w), isBits(binaryTerm("and", x, constTerm(quiet, w)), constTerm(0, w)))
}

// someNaN is the NaN one application yields over the float operands: any
// pattern with the exponent all ones and a nonzero fraction, quiet unless
// an operand is a signaling NaN.
func (lo *oakLowering) someNaN(w int, operands ...*term) *term {
	_, _, exponent, mantissa := floatMasks(w)
	sig := constTerm(0, 1)
	for _, operand := range operands {
		if signaling := floatIsSNaN(operand, operand.width); signaling.kind != termConst || signaling.value&1 != 0 {
			if sig.kind == termConst && sig.value&1 == 0 {
				sig = signaling
			} else {
				sig = orBit(sig, signaling)
			}
		}
	}
	base := binaryTerm("or", lo.mintNaNParam(w), constTerm(exponent, w))
	quiet := binaryTerm("or", base, constTerm((mantissa+1)>>1, w))
	empty := isBits(binaryTerm("and", base, constTerm(mantissa, w)), constTerm(0, w))
	some := iteTerm(sig, iteTerm(empty, quiet, base), quiet)
	lo.nans.sig[some] = sig
	return some
}

// floatOp is an operation of the Oak body: the operation term, and in a
// theorem its NaN replaced by this application's own.
func (lo *oakLowering) floatOp(op string, w int, args ...*term) *term {
	r := floatTerm(op, w, args...)
	if lo.nans == nil {
		return r
	}
	switch op {
	case "fadd", "fsub", "fmul", "fdiv", "fsqrt", "fma", "fcvt":
	default:
		// A conversion from an integer is never a NaN, and one to an
		// integer is not a float.
		return r
	}
	if r.kind == termConst {
		if !isNaNBits(r.value, w) {
			return r
		}
		return lo.someNaN(w, args...)
	}
	return iteTerm(floatIsNaN(r, w), lo.someNaN(w, args...), r)
}

// floatMinMax is min or max of the Oak body: the bit-level order on
// numbers, and on a NaN operand the verifier's operation term or, in a
// theorem, this application's own NaN.
func (lo *oakLowering) floatMinMax(name string, a, b *term, w int) *term {
	if lo.nans == nil {
		return floatMinMax(name, a, b, w)
	}
	nan := orBit(floatIsNaN(a, w), floatIsNaN(b, w))
	ordered := floatOrdered(name, a, b, w)
	if nan.kind == termConst && nan.value&1 == 0 {
		return ordered
	}
	return iteTerm(nan, lo.someNaN(w, a, b), ordered)
}

// floatMinMaxNum is min_num or max_num of the Oak body. In a theorem
// (docs/spec/20-types.md section 11.3.5): numbers by the order; two NaNs
// some NaN; a quiet NaN beside a number the number; a signaling NaN beside
// a number the number or some NaN, the lane's choice — a fresh bit.
func (lo *oakLowering) floatMinMaxNum(name string, a, b *term, w int) *term {
	if lo.nans == nil {
		return floatMinMaxNum(name, a, b, w)
	}
	aNaN, bNaN := floatIsNaN(a, w), floatIsNaN(b, w)
	nan := orBit(aNaN, bNaN)
	ordered := floatOrdered(name, a, b, w)
	if nan.kind == termConst && nan.value&1 == 0 {
		return ordered
	}
	some := lo.someNaN(w, a, b)
	number := iteTerm(aNaN, b, a)
	signaling := orBit(floatIsSNaN(a, w), floatIsSNaN(b, w))
	one := iteTerm(andBit(signaling, lo.mintNaNParam(1)), some, number)
	return iteTerm(nan, iteTerm(andBit(aNaN, bNaN), some, one), ordered)
}

// --- a claim under every NaN ---------------------------------------------

// triValue is what is known of a term's value at an assignment of the
// theorem's parameters, whatever the fresh NaN parameters are: the bits
// in known have the value in value, and nonzero, when not zero, is a mask
// under which the value has a set bit.
type triValue struct {
	value, known, nonzero uint64
}

// set is a mask under which the value certainly has a bit set, or zero.
func (v triValue) set() uint64 { return v.nonzero | v.known&v.value }

// triEvaluator evaluates terms at one assignment with the fresh NaN
// parameters unknown. A subterm no fresh parameter reaches is its concrete
// value. A NaN the lowering minted is known by its registration: the
// exponent, the quiet bit unless an operand may be signaling, and a
// nonzero fraction — so a test of NaN-ness is known and a read of the
// sign or the payload is not.
type triEvaluator struct {
	env       map[string]uint64
	nans      *someNaNs
	dependent map[*term]bool
	memo      map[*term]triValue
	concrete  mapMemo
}

// nanDependence marks the terms a fresh NaN parameter reaches.
func nanDependence(roots []*term) map[*term]bool {
	dependent := map[*term]bool{}
	seen := map[*term]bool{}
	var walk func(t *term) bool
	walk = func(t *term) bool {
		if t == nil {
			return false
		}
		if seen[t] {
			return dependent[t]
		}
		seen[t] = true
		reached := t.kind == termParam && freshNaNParam(t.name)
		for _, operand := range []*term{t.left, t.right, t.cond} {
			if walk(operand) {
				reached = true
			}
		}
		for _, arg := range t.args {
			if walk(arg) {
				reached = true
			}
		}
		if reached {
			dependent[t] = true
		}
		return reached
	}
	for _, root := range roots {
		walk(root)
	}
	return dependent
}

func triAdapt(v triValue, from, to int) triValue {
	m := mask(to)
	if from < to {
		v.known |= m &^ mask(from)
	} else if from > to {
		v.value &= m
		v.known &= m
		if v.nonzero&^m != 0 {
			v.nonzero = 0
		}
	}
	return v
}

func (ev *triEvaluator) eval(t *term) triValue {
	m := mask(t.width)
	if !ev.dependent[t] {
		return triValue{value: ev.concrete.eval(t, ev.env) & m, known: m}
	}
	if v, seen := ev.memo[t]; seen {
		return v
	}
	v := ev.evalUncached(t)
	v.value &= v.known
	ev.memo[t] = v
	return v
}

func (ev *triEvaluator) evalUncached(t *term) triValue {
	m := mask(t.width)
	if sig, minted := ev.nans.sig[t]; minted {
		_, _, exponent, mantissa := floatMasks(t.width)
		v := triValue{value: exponent, known: exponent, nonzero: mantissa}
		if s := ev.eval(sig); s.known&1 == 1 && s.value&1 == 0 {
			quiet := (mantissa + 1) >> 1
			v.value |= quiet
			v.known |= quiet
		}
		return v
	}
	switch t.kind {
	case termParam:
		return triValue{} // a fresh NaN parameter
	case termIte:
		c := ev.eval(t.cond)
		switch {
		case c.set() != 0:
			return triAdapt(ev.eval(t.left), t.left.width, t.width)
		case c.known == mask(t.cond.width):
			return triAdapt(ev.eval(t.right), t.right.width, t.width)
		}
		l := triAdapt(ev.eval(t.left), t.left.width, t.width)
		r := triAdapt(ev.eval(t.right), t.right.width, t.width)
		// The second arm is taken where the condition fails: when the
		// condition tests the arm itself for zero under a mask, the arm has
		// a bit set under it. This is the shape of a NaN whose quiet bit is
		// not forced (someNaN), read from the terms rather than from the
		// lowering's record, so a rewrite of the theorem (asm/wordlevel.go
		// simplifyLowered), which builds new terms, loses nothing.
		if under := zeroTestMask(t.cond, t.right) & m; under != 0 {
			r.nonzero |= under
		}
		v := triValue{known: l.known & r.known &^ (l.value ^ r.value)}
		v.value = l.value & v.known
		if l.set() != 0 && r.set() != 0 {
			// Each arm's own narrowest mask: a NaN's fraction, not the
			// exponent bits it is also known to have set — and of an arm
			// known only by its set bits, those inside the other's mask.
			narrow := func(a, other triValue) uint64 {
				if a.nonzero != 0 {
					return a.nonzero
				}
				ones := a.known & a.value
				if other.nonzero != 0 && ones&other.nonzero != 0 {
					return ones & other.nonzero
				}
				return ones
			}
			v.nonzero = narrow(l, r) | narrow(r, l)
		}
		return v
	case termCmp:
		w := t.left.width
		l := ev.eval(t.left)
		r := triAdapt(ev.eval(t.right), t.right.width, w)
		wm := mask(w)
		if l.known == wm && r.known == wm {
			if conditionHolds(t.op, l.value, r.value, w) {
				return triValue{value: 1, known: m}
			}
			return triValue{known: m}
		}
		if t.op == "eq" || t.op == "ne" {
			unequal := l.known&r.known&(l.value^r.value) != 0 ||
				(r.known == wm && l.nonzero != 0 && r.value&l.nonzero == 0) ||
				(l.known == wm && r.nonzero != 0 && l.value&r.nonzero == 0)
			if unequal {
				if t.op == "ne" {
					return triValue{value: 1, known: m}
				}
				return triValue{known: m}
			}
		}
		return triValue{known: m &^ 1}
	case termBinary:
		l := triAdapt(ev.eval(t.left), t.left.width, t.width)
		r := triAdapt(ev.eval(t.right), t.right.width, t.width)
		if l.known == m && r.known == m {
			return triValue{value: evalBinary(t.op, l.value, r.value, t.width) & m, known: m}
		}
		switch t.op {
		case "and":
			v := triValue{known: (l.known & r.known) | (l.known &^ l.value) | (r.known &^ r.value)}
			v.value = l.value & r.value & v.known
			switch {
			case r.known == m && l.nonzero != 0 && l.nonzero&^r.value == 0:
				v.nonzero = l.nonzero
			case l.known == m && r.nonzero != 0 && r.nonzero&^l.value == 0:
				v.nonzero = r.nonzero
			}
			return v
		case "or":
			v := triValue{known: (l.known & r.known) | (l.known & l.value) | (r.known & r.value), nonzero: l.nonzero | r.nonzero}
			v.value = (l.value | r.value) & v.known
			return v
		case "xor":
			v := triValue{known: l.known & r.known}
			v.value = (l.value ^ r.value) & v.known
			return v
		case "shl", "shr":
			if r.known != m {
				return triValue{}
			}
			n := uint(r.value % uint64(t.width))
			if t.op == "shl" {
				return triValue{value: (l.value << n) & m, known: ((l.known << n) | mask(int(n))) & m}
			}
			return triValue{value: l.value >> n, known: (l.known >> n) | (m &^ (m >> n))}
		}
		return triValue{}
	case termFloat:
		values := make([]uint64, 0, 3)
		widths := make([]int, 0, 3)
		all := true
		nanOperand := false
		for _, arg := range []*term{t.left, t.right, t.cond} {
			if arg == nil {
				continue
			}
			v := ev.eval(arg)
			values = append(values, v.value)
			widths = append(widths, arg.width)
			if v.known != mask(arg.width) {
				all = false
			}
			if arg.width == 32 || arg.width == 64 {
				_, _, exponent, mantissa := floatMasks(arg.width)
				fraction := v.known&v.value&mantissa != 0 || (v.nonzero != 0 && v.nonzero&^mantissa == 0)
				if v.known&v.value&exponent == exponent && fraction {
					nanOperand = true
				}
			}
		}
		if all {
			return triValue{value: floatEval(t.op, t.width, values, widths) & m, known: m}
		}
		switch t.op {
		case "fadd", "fsub", "fmul", "fdiv", "fsqrt", "fma", "fnan", "fcvt":
			// IEEE 754: a NaN operand makes the result a NaN, whichever.
			if nanOperand {
				_, _, exponent, mantissa := floatMasks(t.width)
				return triValue{value: exponent, known: exponent, nonzero: mantissa}
			}
		}
		return triValue{}
	}
	return triValue{}
}

// zeroTestMask is the mask M when cond is the test `(x and M) == 0` of the
// very term x, and zero otherwise.
func zeroTestMask(cond, x *term) uint64 {
	if cond == nil || x == nil || cond.kind != termCmp || cond.op != "eq" || cond.left == nil || cond.right == nil {
		return 0
	}
	if cond.right.kind != termConst || cond.right.value != 0 {
		return 0
	}
	and := cond.left
	if and.kind != termBinary || and.op != "and" || and.left == nil || and.right == nil || and.width != x.width {
		return 0
	}
	switch {
	case and.left == x && and.right.kind == termConst:
		return and.right.value & mask(x.width)
	case and.right == x && and.left.kind == termConst:
		return and.left.value & mask(x.width)
	}
	return 0
}

// settled reports the value of a 1-bit root at the assignment when it is
// the same for every NaN the operations may yield there.
func (nans *someNaNs) settled(root *term, dependent map[*term]bool, env map[string]uint64) (value uint64, known bool) {
	ev := &triEvaluator{env: env, nans: nans, dependent: dependent, memo: map[*term]triValue{}, concrete: mapMemo{}}
	v := ev.eval(root)
	return v.value & 1, v.known&1 == 1
}

// --- the exhaustive rung ---------------------------------------------------

// Cases is a theorem lowered for the exhaustive rung (prove/prove.go): the
// claim and its trap obligations, evaluated case by case with the NaN of
// every operation left open. An interpreter's evaluation of a case rests
// on that interpreter's NaN; this is the case under every NaN the rule
// allows.
type Cases struct {
	lowered   *loweredTheorem
	evaluator *termEvaluator
}

// CaseVerdict is a case's answer.
type CaseVerdict int

const (
	// CaseHolds: the claim is true whichever NaN an operation yields.
	CaseHolds CaseVerdict = iota
	// CaseFails: the claim is false whichever NaN an operation yields.
	CaseFails
	// CaseTraps: a trap obligation fires whichever NaN an operation yields.
	CaseTraps
	// CaseDepends: the claim, or a trap, depends on which NaN.
	CaseDepends
)

// LowerCases lowers the theorem as the bit-level decider does; false when
// the body is outside its subset.
func LowerCases(sig *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, guards map[string]Guard, decls Declarations) (*Cases, bool) {
	lowered, refusal := lowerTheorem(sig, functions, guards, decls)
	if refusal != nil || theoremHasGeneralApplication(lowered.claim, lowered.traps) {
		return nil, false
	}
	return &Cases{lowered: lowered, evaluator: newTermEvaluator(append([]*term{lowered.claim}, lowered.traps...)...)}, true
}

// SomeNaN reports whether the claim or a trap reads the NaN of an
// operation: when it does not, no evaluation of the theorem depends on
// which NaN an operation yields.
func (c *Cases) SomeNaN() bool { return len(c.lowered.dependent) > 0 }

// Parameters are the names a case assigns.
func (c *Cases) Parameters() []string { return c.lowered.programNames() }

// At is the verdict at one assignment of the parameters.
func (c *Cases) At(env map[string]uint64) CaseVerdict {
	depends := false
	for _, trap := range c.lowered.traps {
		fires, known := c.lowered.settled(trap, env, c.evaluator.evaluate(trap, env))
		switch {
		case !known:
			depends = true
		case fires != 0:
			return CaseTraps
		}
	}
	holds, known := c.lowered.settled(c.lowered.claim, env, c.evaluator.evaluate(c.lowered.claim, env))
	switch {
	case depends || !known:
		return CaseDepends
	case holds == 1:
		return CaseHolds
	}
	return CaseFails
}
