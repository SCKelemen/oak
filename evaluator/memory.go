package evaluator

import (
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/semir"
	"github.com/SCKelemen/oak/token"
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
//
// A thread under a systematic concurrency checker reports each operation to
// its MemoryObserver: before it (the scheduling point, after the operands
// are evaluated) and after it, with whether it wrote and the value.
func evalAtomicInvocation(name string, args []ast.Expression, env *object.Environment, pos token.Token) (object.Object, bool) {
	spec, recognized := semir.LookupAtomicBuiltin(name)
	if !recognized {
		return nil, false
	}
	if len(args) != int(spec.Arity) {
		return newError("%s expects %d arguments, got %d", name, spec.Arity, len(args)), true
	}
	observer := memoryObserver(env)
	if spec.Kind == semir.AtomicBuiltinFence {
		if observer != nil {
			observer.BeforeAtomic(nil, spec, pos)
			observer.AfterAtomic(nil, spec, false, 0, pos)
		}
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
		// The name is read here, as lookupCached reads one.
		stored = readBound(bound)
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
	if observer == nil {
		return applyAtomic(name, spec, cell, args, env, nil, pos)
	}
	return applyAtomic(name, spec, cell, args, env, observer, pos)
}

// applyAtomic performs one atomic operation on cell. With an observer, the
// operands are evaluated first, then BeforeAtomic schedules the operation,
// and AfterAtomic reports it once it has happened.
func applyAtomic(name string, spec semir.AtomicBuiltinSpec, cell *object.AtomicCell, args []ast.Expression, env *object.Environment, observer MemoryObserver, pos token.Token) (object.Object, bool) {
	before := func() {
		if observer != nil {
			observer.BeforeAtomic(cell, spec, pos)
		}
	}
	after := func(wrote bool, value int64) {
		if observer != nil {
			observer.AfterAtomic(cell, spec, wrote, value, pos)
		}
	}
	switch spec.Kind {
	case semir.AtomicBuiltinLoad:
		before()
		loaded := cell.Load()
		if observer != nil {
			if value, override := observer.LoadValue(cell, spec, pos); override {
				loaded = value
			}
		}
		after(false, loaded)
		return &object.Integer{Value: loaded}, true

	case semir.AtomicBuiltinStore, semir.AtomicBuiltinFetchAdd, semir.AtomicBuiltinExchange,
		semir.AtomicBuiltinFetchSub, semir.AtomicBuiltinFetchAnd, semir.AtomicBuiltinFetchOr, semir.AtomicBuiltinFetchXor:
		integer, errObj := evalAtomicInteger(name, args[1], env)
		if errObj != nil {
			return errObj, true
		}
		before()
		if spec.Kind == semir.AtomicBuiltinStore {
			cell.Store(integer.Value)
			after(true, cell.Load())
			return NULL, true
		}
		var prior int64
		switch spec.Kind {
		case semir.AtomicBuiltinExchange:
			prior = cell.Exchange(integer.Value)
		// The fetch family: the prior value, and the cell replaced by
		// `prior op value` in the carrier's width.
		case semir.AtomicBuiltinFetchSub:
			operand := integer.Value
			prior = cell.FetchUpdate(func(prior int64) int64 { return prior - operand })
		case semir.AtomicBuiltinFetchAnd:
			operand := integer.Value
			prior = cell.FetchUpdate(func(prior int64) int64 { return prior & operand })
		case semir.AtomicBuiltinFetchOr:
			operand := integer.Value
			prior = cell.FetchUpdate(func(prior int64) int64 { return prior | operand })
		case semir.AtomicBuiltinFetchXor:
			operand := integer.Value
			prior = cell.FetchUpdate(func(prior int64) int64 { return prior ^ operand })
		default:
			prior = cell.FetchAdd(integer.Value)
		}
		after(true, prior)
		return &object.Integer{Value: prior}, true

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
		// mirroring C11's updated expected. A compare-exchange reads the
		// cell's latest store, failed or not: an observer's weak-memory
		// choices are made for loads (MemoryObserver.LoadValue).
		before()
		observed := cell.CompareExchange(expected.Value, desired.Value)
		after(observed == cell.Carrier(expected.Value), observed)
		return &object.Integer{Value: observed}, true

	default:
		return newError("unsupported atomic builtin: %s", name), true
	}
}
