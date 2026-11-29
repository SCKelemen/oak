package evaluator

import (
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/semir"
)

// atomicCarrier resolves the type expression `Atomic[T]` to its carrier: T's
// width in bits and whether T is signed. The carriers are the fixed-width
// integers of docs/spec/65-machine-memory.md section 1, spelled as the C
// backend reads them (codegen/memory.go, atomicTypeCarrier).
func atomicCarrier(expr ast.Expression) (bits uint, signed bool, ok bool) {
	index, ok := expr.(*ast.IndexExpression)
	if !ok || index == nil {
		return 0, false, false
	}
	base, ok := index.Left.(*ast.Identifier)
	if !ok || base.Value != "Atomic" {
		return 0, false, false
	}
	carrier, ok := index.Index.(*ast.Identifier)
	if !ok || !semir.AtomicCarrierAllowed(carrier.Value) {
		return 0, false, false
	}
	bits, ok = primitiveWidthBits(carrier.Value)
	return bits, carrier.Value[0] == 'i', ok
}

func isAtomicTypeExpression(expr ast.Expression) bool {
	_, _, ok := atomicCarrier(expr)
	return ok
}

// newAtomicCell creates the zero-initialized cell that a declaration of type
// `Atomic[T]` names (isAtomicTypeExpression holds of typeExpr). The cell's
// carrier is its static type at creation: the T of the declaration's own
// type expression — a named cell's annotation, an array's element type, a
// record field's declared type — which is where the C backend takes
// `_Atomic(T)` from. A cell is storage identity, never copied or converted
// (docs/spec/65-machine-memory.md section 1), so the carrier it is created
// with is the carrier of every operation that later reaches it by storage
// path, and the cell itself folds every value it is given into that carrier
// (object.AtomicCell).
func newAtomicCell(typeExpr ast.Expression) *object.AtomicCell {
	bits, signed, _ := atomicCarrier(typeExpr)
	return object.NewAtomicCell(bits, signed)
}

func evalAtomicInteger(name string, expr ast.Expression, env *object.Environment) (*object.Integer, object.Object) {
	value := Eval(expr, env)
	if isAbrupt(value) {
		return nil, value
	}
	integer, ok := value.(*object.Integer)
	if !ok {
		return nil, newError("%s value must be an integer", name)
	}
	return integer, nil
}

// evalAtomicInvocation evaluates Oak's atomic value semantics. Go's sync/atomic
// implementation is stronger than several Oak order variants, so this is a
// reference for storage identity and sequential return values, not the
// weak-memory oracle. Native generated-code tests validate C11 order lowering.
//
// The values are the carrier's: the cell folds what it is given into its
// carrier (object.AtomicCell), so a fetch-add wraps at the carrier width and
// every loaded or returned value is a carrier value, as in the compiled
// program (docs/spec/65-machine-memory.md sections 4 and 8).
func evalAtomicInvocation(name string, args []ast.Expression, env *object.Environment) (object.Object, bool) {
	spec, recognized := semir.LookupAtomicBuiltin(name)
	if !recognized {
		return nil, false
	}
	if len(args) != int(spec.Arity) {
		return newError("%s expects %d arguments, got %d", name, spec.Arity, len(args)), true
	}
	if spec.Kind == semir.AtomicBuiltinFence {
		return NULL, true
	}
	// The cell argument is a storage path: a named cell, a record field,
	// or an element of an atomic array. Evaluating the path yields the
	// shared AtomicCell object (records/arrays hold cell references, so
	// path access is identity, never a copy).
	var stored object.Object
	if ident, isIdent := args[0].(*ast.Identifier); isIdent {
		bound, found := env.Get(ident.Value)
		if !found {
			return newError("atomic cell not found: %s", ident.Value), true
		}
		stored = bound
	} else {
		stored = Eval(args[0], env)
		if isAbrupt(stored) {
			return stored, true
		}
	}
	cell, ok := stored.(*object.AtomicCell)
	if !ok || cell == nil {
		return newError("%s first argument must be an Atomic[T] cell (storage path)", name), true
	}

	switch spec.Kind {
	case semir.AtomicBuiltinLoad:
		return &object.Integer{Value: cell.Load()}, true

	case semir.AtomicBuiltinStore, semir.AtomicBuiltinFetchAdd, semir.AtomicBuiltinExchange,
		semir.AtomicBuiltinFetchSub, semir.AtomicBuiltinFetchAnd, semir.AtomicBuiltinFetchOr, semir.AtomicBuiltinFetchXor:
		integer, errObj := evalAtomicInteger(name, args[1], env)
		if errObj != nil {
			return errObj, true
		}
		if spec.Kind == semir.AtomicBuiltinStore {
			cell.Store(integer.Value)
			return NULL, true
		}
		if spec.Kind == semir.AtomicBuiltinExchange {
			return &object.Integer{Value: cell.Exchange(integer.Value)}, true
		}
		// The fetch family: the prior value, and the cell replaced by
		// `prior op value` in the carrier's width.
		operand := integer.Value
		switch spec.Kind {
		case semir.AtomicBuiltinFetchSub:
			return &object.Integer{Value: cell.FetchUpdate(func(prior int64) int64 { return prior - operand })}, true
		case semir.AtomicBuiltinFetchAnd:
			return &object.Integer{Value: cell.FetchUpdate(func(prior int64) int64 { return prior & operand })}, true
		case semir.AtomicBuiltinFetchOr:
			return &object.Integer{Value: cell.FetchUpdate(func(prior int64) int64 { return prior | operand })}, true
		case semir.AtomicBuiltinFetchXor:
			return &object.Integer{Value: cell.FetchUpdate(func(prior int64) int64 { return prior ^ operand })}, true
		}
		return &object.Integer{Value: cell.FetchAdd(operand)}, true

	case semir.AtomicBuiltinCompareExchange:
		expected, errObj := evalAtomicInteger(name+" expected", args[1], env)
		if errObj != nil {
			return errObj, true
		}
		desired, errObj := evalAtomicInteger(name+" desired", args[2], env)
		if errObj != nil {
			return errObj, true
		}

		// Strong CAS: success is observed == expected, compared as carrier
		// values. On failure the Oak result is the observed cell value,
		// mirroring C11's updated expected.
		// The evaluator is exercised sequentially; concurrent weak-memory
		// behavior belongs to generated C/ISA tests rather than Go's model.
		return &object.Integer{Value: cell.CompareExchange(expected.Value, desired.Value)}, true

	default:
		return newError("unsupported atomic builtin: %s", name), true
	}
}
