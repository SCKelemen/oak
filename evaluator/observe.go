package evaluator

import (
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/semir"
	"github.com/SCKelemen/oak/token"
)

// MemoryObserver receives the shared-memory operations of one thread of an
// Oak program run under a systematic concurrency checker (package
// modelcheck; docs/notes/sanitizers-2026-11.md, "Systematic concurrency
// checker"). The evaluator stays sequential: the checker runs each thread
// body on its own goroutine and lets exactly one of them proceed at a
// time, deciding at every atomic operation which thread runs next.
type MemoryObserver interface {
	// BeforeAtomic is called before an atomic operation on cell (nil for
	// a fence) and may block: it is the checker's scheduling point.
	BeforeAtomic(cell *object.AtomicCell, spec semir.AtomicBuiltinSpec, pos token.Token)
	// LoadValue is called for an atomic load after BeforeAtomic, before the
	// cell is read: with override true, the load returns value instead of
	// the cell's latest store, which a weak-memory explorer chooses among
	// the stores the thread may still see.
	LoadValue(cell *object.AtomicCell, spec semir.AtomicBuiltinSpec, pos token.Token) (value int64, override bool)
	// AfterAtomic reports the operation's effect: whether it wrote the
	// cell (a compare-exchange writes only when it succeeds) and the
	// value it read or wrote.
	AfterAtomic(cell *object.AtomicCell, spec semir.AtomicBuiltinSpec, wrote bool, value int64, pos token.Token)
	// Element reports a plain read or write of element index of array.
	Element(array *object.Array, index int, write bool, pos token.Token)
	// Field reports a plain read or write of a record's field.
	Field(record *object.Record, field string, write bool, pos token.Token)
	// Global reports a plain read or write of a scalar that a root scope
	// binds, a package global: the scope and the name are its location.
	Global(scope *object.Environment, name string, write bool, pos token.Token)
}

// ObserveMemory opens a scope inside env whose evaluation reports its
// memory operations to observer: the scope itself, the scopes opened inside
// it and the calls made from them, whatever closure the callee came from.
// A checker evaluates a thread's entry call in it. Evaluation anywhere else
// is not observed, and an observed access costs one field read: the
// observer travels with the scope, not with the goroutine.
func ObserveMemory(env *object.Environment, observer MemoryObserver) *object.Environment {
	scope := object.NewEnclosedEnvironment(env)
	scope.SetObserver(observer)
	return scope
}

// observeGlobal reports to the scope's observer a plain read or write of
// name, valued value, when a root scope binds it to a scalar: a package
// global. Locals are a thread's own, and an aggregate's elements and fields
// are reported where they are indexed.
func observeGlobal(env *object.Environment, name string, value object.Object, write bool, pos token.Token) {
	if env.Observer() == nil {
		return
	}
	switch value.(type) {
	case *object.Integer, *object.U128, *object.Float, object.SomeNaN, *object.Boolean:
	default:
		return
	}
	observer := memoryObserver(env)
	if observer == nil {
		return
	}
	if scope := env.ScopeOf(name); scope.IsRoot() {
		observer.Global(scope, name, write, pos)
	}
}

func memoryObserver(env *object.Environment) MemoryObserver {
	if env == nil {
		return nil
	}
	observer, _ := env.Observer().(MemoryObserver)
	return observer
}
