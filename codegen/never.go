package codegen

import (
	"fmt"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// A value of type never where a value is expected (docs/spec/20-types.md
// sections 2 and 3, docs/spec/90-backend.md section 5d).
//
// `never <= T` flows in every expected position "because no runtime value
// is produced": a call of `stop: (): never` is an argument, a field, an
// element, a payload, a result, an arm, the value of a binding. C has no
// such expression. The backend wrote the expression where the value would
// stand, as a value of the carrier `oak_never` (an unsigned byte), which C
// converts to a scalar and to nothing else:
//
//	f: (k: u32): Pair = k > 100 ? stop() | Pair { a: k, b: 0 }
//
// was `( k > 100 ) ? oak_stop() : ((oak_Pair){ ... })`, and every build of
// a program `oak vet` accepts stopped in the C compiler. A match on a sum
// type whose value is never has no C expression at all, and the temporary
// that holds one had no type to be declared with: the build stopped on "no
// statement position".
//
// What the position holds is the checker's to say, and it records it where
// it accepts the flow (typechecker/never_flow.go). An expression of type
// never that stands where a value of T is expected is written as
//
//	( (void)( e ), __builtin_trap(), (T){0} )
//
// the expression, for what it does before it fails to return; the trap of
// a failed runtime check (docs/spec/115-tooling.md: SIGTRAP on arm64, exit
// status 133; SIGILL on x86-64, 132), the one that stands after an
// exhaustive match, so that code which cannot be reached is a fail-stop
// and not undefined behavior should anything reach it; and the zero of T,
// which gives the C expression the type its position needs and is never
// read. A position that expects `()` holds no value (section 5b), and the
// expression stands there as it is.

// neverTrap is what the emitted C carries after an expression that does
// not return: the trap of the language's own checks (a division by zero,
// an index out of bounds, the fall through an exhaustive match), which
// the backend writes without a helper and without a message, since no
// position of the program fails there.
const neverTrap = "__builtin_trap() /* unreachable: a value of type never */"

// neverFlow reports whether expr is an expression of type never standing
// where a value of another type is expected, and that type as type syntax.
// A position that expects `()` holds no value and is no such position. A
// type the backend has no spelling for is refused, with the expression.
func (cg *CodeGenerator) neverFlow(expr ast.Expression, tc *typechecker.TypeChecker) (ast.Expression, bool) {
	if tc == nil || expr == nil {
		return nil, false
	}
	// The type the checker gave this node, and for a node that a pass
	// after the check has made again, the type recorded at its position:
	// a node the checker read is never judged by what stands at its
	// position, since two nodes that a pass wrote can share one.
	var checked typechecker.Type
	if env := tc.Env(); env != nil {
		checked = env.CheckedExpressionType(expr)
	}
	if checked == nil {
		checked = cg.checkedType(expr, tc)
	}
	if _, never := checked.(*typechecker.NeverType); !never {
		return nil, false
	}
	into, annotation, flows := tc.NeverFlow(expr)
	if !flows {
		return nil, false
	}
	if _, unit := into.(*typechecker.UnitType); unit {
		return nil, false
	}
	if annotation == nil {
		at := tokenOf(expr)
		cg.globalErrors = append(cg.globalErrors, fmt.Errorf("codegen: %d:%d: %s does not return, and it stands where a value of type %s is expected: the C backend has no spelling for that type, and so no value to write where the expression's would be; bind the value the position needs to a local of a declared type first", at.Line, at.Column, expr.String(), into))
		return nil, false
	}
	return annotation, true
}

// emitNeverFlow writes an expression of type never that stands where a
// value of another type is expected, and reports whether expr was one.
// Inside the form the expression is written as it is, by the emitter that
// called this: neverAsWritten says which expression that is.
func (cg *CodeGenerator) emitNeverFlow(expr ast.Expression, tc *typechecker.TypeChecker) bool {
	if cg.neverAsWritten != nil && cg.neverAsWritten == expr {
		cg.neverAsWritten = nil
		return false
	}
	into, flows := cg.neverFlow(expr, tc)
	if !flows {
		return false
	}
	cg.output.WriteString("( (void)( ")
	cg.neverAsWritten = expr
	cg.emitExpressionFragment(expr, tc)
	cg.neverAsWritten = nil
	cg.output.WriteString(" ), " + neverTrap + ", (" + cg.cTypeNameOf(into) + "){0} )")
	return true
}

// cTypeNameOf is the C type name of a type written as type syntax: for a
// function value the pointer type without a declarator's name.
func (cg *CodeGenerator) cTypeNameOf(spelled ast.Expression) string {
	if signature, isFunction := spelled.(*ast.FunctionTypeExpression); isFunction {
		return cg.cFunctionPointer(signature, "")
	}
	return cg.parseTypeExpression(spelled)
}

// neverCarrier is the C type of a binding or a temporary whose own type
// is never and that no position types: the carrier, written once before
// the first function when the emitted C names it (emitNeverCarrier).
func (cg *CodeGenerator) neverCarrier() string {
	cg.neverCarrierNamed = true
	return "oak_never"
}

// storesNothing reports whether an assignment to the local named target
// has nothing to store: the local's own type is never, so it is declared
// as the carrier, and the value is of another type. That is the value of
// an arm the match rules out, in a match that no position types
// (docs/spec/35-pattern-analysis.md section 7.1): the arm is written as
// any other, for what it does, and its value is dropped, where a record
// assigned to the carrier stopped the C compiler.
func (cg *CodeGenerator) storesNothing(target string, value ast.Expression, tc *typechecker.TypeChecker) bool {
	if !cg.localTypes[target].never {
		return false
	}
	_, never := cg.checkedType(value, tc).(*typechecker.NeverType)
	return !never
}

// neverCarrierTypedef declares the carrier.
const neverCarrierTypedef = "typedef u8 oak_never; /* uninhabited Oak bottom carrier */\n"
