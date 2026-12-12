package object

import (
	"bytes"
	"fmt"
	"github.com/SCKelemen/oak/token"
	"maps"
	"math"
	"math/big"
	"slices"
	"strconv"
	"sync"
	"sync/atomic"

	"github.com/SCKelemen/oak/ast"
)

type Integer struct {
	Value int64
}

func (i *Integer) Inspect() string {
	return fmt.Sprintf("%d", i.Value)
}
func (i *Integer) Kind() ObjectKind { return INTEGER }
func (i *Integer) Type() ObjectType { return INTEGER_OBJ }

// UnsignedDecimal spells an Integer that carries a value of an unsigned
// type of the given width. An Integer is 64 bits without a type, and
// Inspect reads them signed: a u64 of 2^63 or more is a negative number
// there. Whoever knows the type from the checker spells the value here: a
// session where it prints a value, and assert_eq where it names one.
//
// The width of a u128 that an Integer carries is 64: such a value is a u64
// that widened, or a literal under 2^64, and its bits are the low half
// (evaluator/u128.go). One of 2^64 or more is a U128, which spells itself.
func UnsignedDecimal(carrier int64, bits int) string {
	if bits <= 0 || bits >= 64 {
		return strconv.FormatUint(uint64(carrier), 10)
	}
	return strconv.FormatUint(uint64(carrier)&(1<<bits-1), 10)
}

// UnsignedWidth is the width UnsignedDecimal reads an Integer of the
// fixed-width unsigned type at, and 0 for every other name.
func UnsignedWidth(name string) int {
	switch name {
	case "u8":
		return 8
	case "u16":
		return 16
	case "u32":
		return 32
	case "u64", "u128":
		return 64
	}
	return 0
}

// U128 is a value of the 128-bit unsigned integer type (docs/spec/20-types.md
// section 11): the two 64-bit halves of its bit pattern. It is a distinct
// object from Integer so that a path not taught the width fails on the
// type rather than reading a truncated Value.
type U128 struct {
	Hi, Lo uint64
}

func (u *U128) Inspect() string    { return u.Big().String() }
func (u *U128) Kind() ObjectKind   { return WIDE }
func (u *U128) Type() ObjectType   { return U128_OBJ }
func (u *U128) IsZero() bool       { return u.Hi == 0 && u.Lo == 0 }
func (u *U128) Equal(o *U128) bool { return u.Hi == o.Hi && u.Lo == o.Lo }

// Less is the unsigned ordering of two 128-bit values.
func (u *U128) Less(o *U128) bool { return u.Hi < o.Hi || (u.Hi == o.Hi && u.Lo < o.Lo) }

// Big is the mathematical value in [0, 2^128).
func (u *U128) Big() *big.Int {
	v := new(big.Int).SetUint64(u.Hi)
	v.Lsh(v, 64)
	return v.Or(v, new(big.Int).SetUint64(u.Lo))
}

var u128Mask = new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 128), big.NewInt(1))

// U128FromBig folds a mathematical value into the width: the low 128 bits
// of its two's-complement pattern, which is the wrapping the operators
// specify.
func U128FromBig(v *big.Int) *U128 {
	w := new(big.Int).And(v, u128Mask)
	lo := new(big.Int).And(w, new(big.Int).SetUint64(^uint64(0))).Uint64()
	hi := new(big.Int).Rsh(w, 64).Uint64()
	return &U128{Hi: hi, Lo: lo}
}

type Boolean struct {
	Value bool
}

func (b *Boolean) Kind() ObjectKind { return BOOLEAN }
func (b *Boolean) Type() ObjectType { return BOOLEAN_OBJ }
func (b *Boolean) Inspect() string {
	return fmt.Sprintf("%t", b.Value)
}

type Null struct{}

func (n *Null) Kind() ObjectKind { return NULL }
func (n *Null) Type() ObjectType { return NULL_OBJ }
func (n *Null) Inspect() string  { return "null" }

type String struct {
	Value string
}

func (s *String) Kind() ObjectKind { return STRING }
func (s *String) Type() ObjectType { return STRING_OBJ }
func (s *String) Inspect() string  { return s.Value }

type Function struct {
	Parameters []*ast.Identifier
	Body       *ast.BlockStatement
	Env        *Environment
	// Variadic marks a Go-style trailing parameter: calls bundle the
	// trailing arguments into an Array bound to the last parameter name.
	Variadic bool
	// Dispatch carries the declaration's processor-feature realizations
	// (docs/spec/93-simd.md section 6); the interpreter selects one when
	// its feature set names the slot's feature, else runs Body.
	Dispatch []*ast.DispatchSlot
	// Abstract marks a definition-less declaration (an asm unit's, or an
	// extern's): the interpreter has no body to run for it.
	Abstract bool
}

func (f *Function) Kind() ObjectKind { return FUNCTION }
func (f *Function) Type() ObjectType { return FUNCTION_OBJ }
func (f *Function) Inspect() string {
	return "fn(...) { ... }"
}

// BuiltinFunction is a function signature for built-in functions
// FieldAccessor is the runtime form of .field and captures no environment.
type FieldAccessor struct{ Field string }

func (f *FieldAccessor) Kind() ObjectKind { return FUNCTION }
func (f *FieldAccessor) Type() ObjectType { return FUNCTION_OBJ }
func (f *FieldAccessor) Inspect() string  { return "." + f.Field }

type BuiltinFunction func(args ...Object) Object

// Builtin represents a built-in function
type Builtin struct {
	Fn BuiltinFunction
}

func (b *Builtin) Kind() ObjectKind { return FUNCTION }
func (b *Builtin) Type() ObjectType { return FUNCTION_OBJ }
func (b *Builtin) Inspect() string  { return "builtin function" }

type ADTValue struct {
	TypeName string
	Variant  string
	Value    Object // optional payload
}

func (a *ADTValue) Kind() ObjectKind { return ADT }
func (a *ADTValue) Type() ObjectType { return ADT_OBJ }
func (a *ADTValue) Inspect() string {
	if a.Value != nil {
		return a.TypeName + "." + a.Variant + "(" + a.Value.Inspect() + ")"
	}
	return a.TypeName + "." + a.Variant
}

type ReturnValue struct {
	Value Object
}

func (rv *ReturnValue) Type() ObjectType { return RETURN_VALUE_OBJ }
func (rv *ReturnValue) Inspect() string  { return rv.Value.Inspect() }
func (rv *ReturnValue) Kind() ObjectKind { return RETURN_VALUE }

// BreakSignal is the control-flow value a `break` statement evaluates to:
// blocks return it upward until the enclosing while consumes it.
type BreakSignal struct{}

func (b *BreakSignal) Type() ObjectType { return BREAK_OBJ }
func (b *BreakSignal) Inspect() string  { return "break" }
func (b *BreakSignal) Kind() ObjectKind { return BREAK }

type Error struct {
	Message string
}

func (e *Error) Type() ObjectType { return ERROR_OBJ }
func (e *Error) Inspect() string  { return "ERROR: " + e.Message }
func (e *Error) Kind() ObjectKind { return ERROR }

// Record: { field1: value1, field2: value2, ... }
type Record struct {
	Fields map[string]Object
	// Order is the declared field order, when the record was built from a
	// declaration or a literal that has one: the order a scalar view of
	// the record reads its fields in (view_as).
	Order []string
}

func (r *Record) Type() ObjectType { return RECORD_OBJ }
func (r *Record) Kind() ObjectKind { return RECORD }

// Inspect prints the fields in name order. Fields is a Go map, whose
// iteration order changes from one call to the next, and this text is what
// a counterexample row of `oak prove` and the REPL show: the same record
// prints the same way on every run, and equal records print alike.
func (r *Record) Inspect() string {
	var out bytes.Buffer
	out.WriteRune('{')
	for i, field := range slices.Sorted(maps.Keys(r.Fields)) {
		if i > 0 {
			out.WriteString(", ")
		}
		out.WriteString(field)
		out.WriteString(": ")
		out.WriteString(r.Fields[field].Inspect())
	}
	out.WriteRune('}')
	return out.String()
}

// Array: [elem1, elem2, ...]
type Array struct {
	Elements []Object
}

// View is a borrowed window over an Array's storage (docs/spec/50-borrowing.md):
// Start and Len select the elements, Writable distinguishes a span ([*]T)
// from a read-only view ([]T). Element access goes through the array, so
// writes through a span are visible to the owner — the interpreter's
// counterpart of the backend's {base, len} pair.
type View struct {
	Array    *Array
	Start    int
	Len      int
	Writable bool
}

func (v *View) Type() ObjectType { return VIEW_OBJ }
func (v *View) Kind() ObjectKind { return ARRAY }
func (v *View) Inspect() string {
	kind := "view"
	if v.Writable {
		kind = "span"
	}
	return kind + "[" + strconv.Itoa(v.Start) + ":" + strconv.Itoa(v.Start+v.Len) + "]"
}

func (a *Array) Type() ObjectType { return ARRAY_OBJ }
func (a *Array) Kind() ObjectKind { return ARRAY }
func (a *Array) Inspect() string {
	var out bytes.Buffer
	out.WriteRune('[')
	for i, elem := range a.Elements {
		if i > 0 {
			out.WriteString(", ")
		}
		out.WriteString(elem.Inspect())
	}
	out.WriteRune(']')
	return out.String()
}

// Vector is a portable SIMD value (docs/spec/93-simd.md): 16 bytes of lane
// storage interpreted per Kind ("U8x16", "U16x8", "U32x4", "U64x2"), lanes
// in index order, each lane little-endian within its bytes.
type Vector struct {
	VectorKind string
	Bytes      [16]byte
}

func (v *Vector) Type() ObjectType { return VECTOR_OBJ }
func (v *Vector) Kind() ObjectKind { return VECTOR }
func (v *Vector) Inspect() string {
	var out bytes.Buffer
	out.WriteString("simd.")
	out.WriteString(v.VectorKind)
	out.WriteRune('(')
	for i, b := range v.Bytes {
		if i > 0 {
			out.WriteRune(' ')
		}
		fmt.Fprintf(&out, "%02x", b)
	}
	out.WriteRune(')')
	return out.String()
}

type ADTType struct {
	Name       string
	TypeParams []string
	Variants   []*ADTVariantDef
}

type ADTVariantDef struct {
	Name    string
	Payload string // semantic payload type spelling
	// PayloadType is the payload's type expression as declared. The zero
	// value of a sum, and of an instance of a generic one, is built from
	// it (evaluator/zero.go): a spelling names only a payload that is one
	// identifier.
	PayloadType   ast.Expression
	Literal       Object   // optional literal tag
	ResultName    string   // enclosing ADT name for an explicit indexed result
	ResultIndices []string // constructor result indices in source order
	// Excluded is the declaration's own statement that no value of the
	// type is this variant (ast.ADTVariant.Excluded): the declaration of
	// an instance of an indexed sum type, handed to a checker that
	// validates a rewritten program.
	Excluded bool
}

// A binding is one name in a scope.
type binding struct {
	name  string
	value Object
}

// inlineBindings is how many bindings a scope holds in its own frame before
// spilling to a map: a block, a match arm or a call body rarely declares
// more, so the common scope is one allocation with no map at all.
const inlineBindings = 8

// spillBindings is the largest spill a scope searches linearly before it
// moves every spilled binding into a map.
const spillBindings = 32

type Environment struct {
	// The first bindings live in the frame itself; the rest, if any, in
	// store. A name is in exactly one of the two.
	inline [inlineBindings]binding
	bound  int
	// spill holds the bindings past the inline frame, searched linearly
	// while there are at most spillBindings of them; store takes over
	// beyond that (the root scope with a whole prelude of names).
	spill []binding
	store map[string]Object
	// captured is set once a function value closes over this scope or a
	// scope inside it; an uncaptured scope returns to the pool when its
	// body ends (ReleaseEnvironment).
	captured bool
	adtTypes map[string]*ADTType
	// recordDecls retains record type declarations' field structure
	// (name/order/type expressions) for zero-value construction of
	// storage-identity records in the interpreter.
	recordDecls     map[string]*ast.RecordLiteral
	refinementBases map[string]ast.Expression
	recordTemplates map[string]recordTemplate
	outer           *Environment
	// arithmeticWidths, when set, reports the checker's recorded fixed-width
	// result type of an arithmetic or negation token, so the interpreter
	// wraps exactly as compiled code does. Inherited through enclosures.
	arithmeticWidths  func(token.Token) (string, bool)
	variantResolution func(*ast.VariantExpression) (string, string, bool)
	scalarViewLayout  func(*ast.InvocationExpression) ([]string, int64)
	// observer, when set, receives the memory operations evaluated in this
	// scope (evaluator.MemoryObserver). Inherited through enclosures, and
	// passed from a caller to its callee rather than taken from the
	// callee's closure: what a call observes depends on who calls it.
	observer any
	// nans, when set, is the record of the evaluation this scope belongs to
	// of the NaNs its operations yield (NaNs). Inherited through enclosures
	// and passed from a caller to its callee, like observer: an evaluation
	// is its entry call and everything that call reaches.
	nans *NaNs
	// derived, when set, names the package globals whose value was
	// computed from which NaN an operation yielded (MarkDerivedGlobal).
	// The root holds it and every scope opened under the root shares it,
	// whatever evaluation the scope belongs to.
	derived *derivedGlobals
	// installed, when set, holds the checker's answers that are read
	// through the chain (checkerAnswers). Only the scope the checker was
	// installed on holds it: LayoutValue, ListLiteralBorrow,
	// RefinementInstanceBase and SealedTypeUnderlying read through the
	// chain, so opening a scope copies nothing.
	installed *checkerAnswers
	// control, when set, is what a session holds over the evaluation in
	// the scope and inside it (Control). Only the scope it was installed on
	// holds it, as with installed.
	control *Control
}

// checkerAnswers are the answers of the installed checker that an
// evaluation reads through the scope chain rather than from its own scope
// (Environment.installed). They share one field of a scope, so a scope is
// no larger for a query added here.
type checkerAnswers struct {
	// layoutValues reports the number the compiler's layout model gave the
	// size_of/align_of/offset_of query recorded at a callee token
	// (docs/spec/40-records.md section 6b).
	layoutValues func(token.Token) (uint32, bool)
	// literalBorrows reports a list literal that the checker typed as a
	// view or a span of its own storage and left without a shape
	// (docs/spec/10-syntax.md section 2c).
	literalBorrows func(*ast.ArrayLiteral) (writable, borrowed bool)
	// refinementBases reports the base type of the instance the checker
	// recorded for an application of a generic refinement to literal
	// arguments, `Under[41]` (docs/spec/20-types.md section 12.1). The
	// checker names its instances and declares them where it finds them;
	// an evaluation that needs one asks for it here and spells no name.
	refinementBases func(ast.Expression) (base string, recorded bool)
	// sealedTypes reports the type that the fresh type of a sealed import
	// seals, by the names of the elaborated program
	// (docs/spec/83-modules.md section 6.3). The fresh type has no
	// declaration an evaluation is told, so the zero value of storage of
	// it is made from the declaration this names.
	sealedTypes func(fresh string) (underlying string, sealed bool)
}

// Control is what a session holds over the evaluation under a scope
// (docs/spec/115-tooling.md section 1, "The session"). The evaluation can
// be asked to stop: a loop asks before each iteration, a call before each
// body it runs and a quantifier before each assignment. And the calls in
// progress are bounded, because the interpreter runs a call on its own
// stack: a recursion without an end would otherwise end the process when
// that stack is spent. A call in tail position runs in place of the body
// that made it and takes no stack (docs/spec/85-discipline.md section 2),
// so it is not counted: the bound is on the calls that have not returned
// and were not made in tail position.
//
// One goroutine evaluates under a controlled scope at a time; Interrupt
// may be called from any.
type Control struct {
	stop atomic.Bool
	// MaxDepth bounds the calls in progress, tail calls apart; 0 is no
	// bound.
	MaxDepth int
	depth    int
}

// Interrupt asks the evaluation in progress to stop.
func (c *Control) Interrupt() { c.stop.Store(true) }

// Interrupted reports whether the evaluation has been asked to stop. A nil
// Control never is.
func (c *Control) Interrupted() bool { return c != nil && c.stop.Load() }

// Begin starts a new evaluation: nothing has asked it to stop, and no call
// is in progress.
func (c *Control) Begin() {
	c.stop.Store(false)
	c.depth = 0
}

// Enter records a call about to run, one that was not made in tail
// position, and reports whether the bound admits it; an admitted call is
// ended with Leave, once it and the tail calls that ran in its place have
// returned.
func (c *Control) Enter() bool {
	if c.MaxDepth != 0 && c.depth >= c.MaxDepth {
		return false
	}
	c.depth++
	return true
}

// Leave records that an admitted call has returned.
func (c *Control) Leave() { c.depth-- }

func NewEnvironment() *Environment {
	// A root is never pooled, so it is captured from the start: the mark
	// then stops at it, and goroutines evaluating in scopes under one root
	// never write to it (prove.TheoremsWith runs theorems in parallel).
	return &Environment{adtTypes: make(map[string]*ADTType), captured: true}
}

// NewEnclosedEnvironment opens a scope inside outer. It allocates only the
// binding store: ADT types are looked up through the chain (GetADTType),
// so nothing is copied — a block, a call or a match arm costs one small
// map, not a copy of every declared type. This is what the prover's
// exhaustive enumeration and the REPL pay per evaluated scope
// (docs/notes/formal-methods-performance-2026-09.md, item 5).
func NewEnclosedEnvironment(outer *Environment) *Environment {
	env := envPool.Get().(*Environment)
	env.outer = outer
	if outer != nil {
		env.arithmeticWidths = outer.arithmeticWidths
		env.variantResolution = outer.variantResolution
		env.scalarViewLayout = outer.scalarViewLayout
		env.observer = outer.observer
		env.nans = outer.nans
		env.derived = outer.derived
	}
	return env
}

// ScopeOf returns the scope that binds name, searching outward from e, or
// nil when none does.
func (e *Environment) ScopeOf(name string) *Environment {
	for scope := e; scope != nil; scope = scope.outer {
		if _, bound := scope.lookup(name); bound {
			return scope
		}
		if scope.store != nil {
			if _, spilled := scope.store[name]; spilled {
				return scope
			}
		}
	}
	return nil
}

// IsRoot reports whether the scope encloses no other: a program's or a
// package's top level.
func (e *Environment) IsRoot() bool { return e != nil && e.outer == nil }

// Observer returns the scope's memory observer, or nil.
func (e *Environment) Observer() any {
	if e == nil {
		return nil
	}
	return e.observer
}

// SetObserver makes observer receive the memory operations evaluated in the
// scope, in the scopes opened inside it and in the calls made from them.
func (e *Environment) SetObserver(observer any) { e.observer = observer }

// Evaluation is what a scope carries of the evaluation it belongs to, and
// what a caller hands its callee: the memory observer and the record of
// the NaNs the evaluation's operations yield. The zero value is an
// evaluation nobody observes, the interpreter's ordinary run.
type Evaluation struct {
	Observer any
	NaNs     *NaNs
}

// Evaluation returns what the scope carries of its evaluation.
func (e *Environment) Evaluation() Evaluation {
	if e == nil {
		return Evaluation{}
	}
	return Evaluation{Observer: e.observer, NaNs: e.nans}
}

// SetEvaluation makes the scope, the scopes opened inside it and the calls
// made from them part of evaluation.
func (e *Environment) SetEvaluation(evaluation Evaluation) {
	e.observer, e.nans = evaluation.Observer, evaluation.NaNs
}

// derivedGlobals is the set of package globals derived from an operation's
// NaN. It is written while the package loads, on one goroutine, and only
// read afterwards.
type derivedGlobals struct{ names map[string]bool }

// TrackDerivedGlobals gives a root scope its set of derived globals, empty.
// It is called before anything is evaluated in the root, so that every
// scope opened under it shares the set.
func (e *Environment) TrackDerivedGlobals() {
	e.derived = &derivedGlobals{names: map[string]bool{}}
}

// MarkDerivedGlobal records that the package global name holds a value
// computed from which NaN an operation yielded: its initializer's
// evaluation observed one, or read a global that is derived. Such a value
// is an ordinary integer, Bool, or aggregate — the bits of a NaN, a
// comparison of them — so nothing in it says that it is the interpreter's
// choice; the name does. An evaluation that tracks NaNs counts a read of
// the global as an observation, in the reader's record. For the loading
// goroutine only, on a scope that tracks (TrackDerivedGlobals).
func (e *Environment) MarkDerivedGlobal(name string) {
	e.derived.names[name] = true
}

// AnyDerivedGlobal reports whether the scope's package marked a global.
func (e *Environment) AnyDerivedGlobal() bool {
	return e != nil && e.derived != nil && len(e.derived.names) != 0
}

// DerivedGlobal reports whether name, read in this scope, is a package
// global marked by MarkDerivedGlobal. A local of the same spelling is not.
func (e *Environment) DerivedGlobal(name string) bool {
	if e == nil || e.derived == nil || !e.derived.names[name] {
		return false
	}
	return e.ScopeOf(name).IsRoot()
}

// NaNs returns the scope's record of operation NaNs, or nil: nil is the
// ordinary run, in which an operation's NaN is a Float like any other.
func (e *Environment) NaNs() *NaNs {
	if e == nil {
		return nil
	}
	return e.nans
}

// SetControl installs a session's Control over the scope.
func (e *Environment) SetControl(control *Control) { e.control = control }

// Control returns the Control of the nearest scope that holds one, or nil.
func (e *Environment) Control() *Control {
	for scope := e; scope != nil; scope = scope.outer {
		if scope.control != nil {
			return scope.control
		}
	}
	return nil
}

// envPool holds scopes whose bodies have ended uncaptured, so a block, a
// call or a match arm reuses a frame instead of allocating one.
var envPool = sync.Pool{New: func() any { return &Environment{} }}

// ReleaseEnvironment returns a scope opened by NewEnclosedEnvironment to
// the pool once its body has ended, unless a function value captured it
// (or a scope inside it), in which case the closure keeps it. A root
// environment is never released. Every field is cleared so the pool holds
// no values.
func ReleaseEnvironment(env *Environment) {
	if env == nil || env.outer == nil || env.captured {
		return
	}
	for i := 0; i < env.bound; i++ {
		env.inline[i] = binding{}
	}
	for i := range env.spill {
		env.spill[i] = binding{}
	}
	// The spill's capacity is kept: a scope that spilled once is likely a
	// function body that will spill again.
	spill := env.spill[:0]
	*env = Environment{spill: spill}
	envPool.Put(env)
}

// MarkCaptured records that a function value closes over this scope: it
// and every scope it can reach stay out of the pool.
func (e *Environment) MarkCaptured() {
	for scope := e; scope != nil && !scope.captured; scope = scope.outer {
		scope.captured = true
	}
}

// Locate finds name and says where: hops scopes out, in inline slot slot
// (slot is -1 when the binding spilled to the map). The interpreter caches
// (hops, slot) on the identifier and rechecks it with At.
func (e *Environment) Locate(name string) (value Object, hops, slot int, ok bool) {
	for scope := e; scope != nil; scope = scope.outer {
		for i := 0; i < scope.bound; i++ {
			if scope.inline[i].name == name {
				return scope.inline[i].value, hops, i, true
			}
		}
		for i := range scope.spill {
			if scope.spill[i].name == name {
				return scope.spill[i].value, hops, -1, true
			}
		}
		if scope.store != nil {
			if obj, spilled := scope.store[name]; spilled {
				return obj, hops, -1, true
			}
		}
		hops++
	}
	return nil, 0, 0, false
}

// At reads the binding of name at a cached location, or reports false
// when the scopes have changed shape since the location was cached.
func (e *Environment) At(hops, slot int, name string) (Object, bool) {
	scope := e
	for ; hops > 0 && scope != nil; hops-- {
		scope = scope.outer
	}
	if scope == nil || slot >= scope.bound || scope.inline[slot].name != name {
		return nil, false
	}
	return scope.inline[slot].value, true
}

// AssignAt updates the binding of name at a cached location, or reports
// false when the location no longer holds the name.
func (e *Environment) AssignAt(hops, slot int, name string, val Object) bool {
	scope := e
	for ; hops > 0 && scope != nil; hops-- {
		scope = scope.outer
	}
	if scope == nil || slot >= scope.bound || scope.inline[slot].name != name {
		return false
	}
	scope.inline[slot].value = val
	return true
}

// lookup finds a binding in this scope alone.
func (e *Environment) lookup(name string) (Object, bool) {
	for i := 0; i < e.bound; i++ {
		if e.inline[i].name == name {
			return e.inline[i].value, true
		}
	}
	for i := range e.spill {
		if e.spill[i].name == name {
			return e.spill[i].value, true
		}
	}
	if e.store != nil {
		obj, ok := e.store[name]
		return obj, ok
	}
	return nil, false
}

func (e *Environment) Get(name string) (Object, bool) {
	for scope := e; scope != nil; scope = scope.outer {
		if obj, ok := scope.lookup(name); ok {
			return obj, true
		}
	}
	return nil, false
}

// Set binds name in this scope, replacing an existing binding of the name.
func (e *Environment) Set(name string, val Object) Object {
	for i := 0; i < e.bound; i++ {
		if e.inline[i].name == name {
			e.inline[i].value = val
			return val
		}
	}
	for i := range e.spill {
		if e.spill[i].name == name {
			e.spill[i].value = val
			return val
		}
	}
	if e.store != nil {
		if _, spilled := e.store[name]; spilled {
			e.store[name] = val
			return val
		}
	}
	if e.bound < inlineBindings {
		e.inline[e.bound] = binding{name: name, value: val}
		e.bound++
		return val
	}
	if e.store == nil && len(e.spill) < spillBindings {
		e.spill = append(e.spill, binding{name: name, value: val})
		return val
	}
	if e.store == nil {
		e.store = make(map[string]Object, 2*spillBindings)
		for _, b := range e.spill {
			e.store[b.name] = b.value
		}
		e.spill = nil
	}
	e.store[name] = val
	return val
}

// Assign updates an existing binding in the scope that declares it, so an
// assignment inside a nested block (a match arm, a loop body) reaches the
// outer variable instead of shadowing it. Reports false when no scope
// holds the name.
func (e *Environment) Assign(name string, val Object) bool {
	for scope := e; scope != nil; scope = scope.outer {
		if _, ok := scope.lookup(name); ok {
			scope.Set(name, val)
			return true
		}
	}
	return false
}

// SetRecordTemplate retains a generic record declaration (Idx[P]) with its
// type-parameter names, for zero-value construction of instantiations.
func (e *Environment) SetRecordTemplate(name string, params []string, decl *ast.RecordLiteral) {
	if e.recordTemplates == nil {
		e.recordTemplates = make(map[string]recordTemplate)
	}
	e.recordTemplates[name] = recordTemplate{params: params, decl: decl}
}

// GetRecordTemplate returns a generic record declaration and its
// type-parameter names.
func (e *Environment) GetRecordTemplate(name string) ([]string, *ast.RecordLiteral, bool) {
	template, ok := e.recordTemplates[name]
	if !ok && e.outer != nil {
		return e.outer.GetRecordTemplate(name)
	}
	if !ok {
		return nil, nil, false
	}
	return template.params, template.decl, true
}

type recordTemplate struct {
	params []string
	decl   *ast.RecordLiteral
}

func (e *Environment) GetADTType(name string) (*ADTType, bool) {
	for scope := e; scope != nil; scope = scope.outer {
		if scope.adtTypes == nil {
			continue
		}
		if adt, ok := scope.adtTypes[name]; ok {
			return adt, true
		}
	}
	return nil, false
}

func (e *Environment) SetADTType(name string, adt *ADTType) {
	if e.adtTypes == nil {
		e.adtTypes = make(map[string]*ADTType)
	}
	e.adtTypes[name] = adt
	adtGeneration.Add(1)
}

// adtGeneration counts type declarations: the interpreter caches "this
// name was not a type" on an identifier together with the generation it
// checked, and a declaration anywhere invalidates every such cache.
var adtGeneration atomic.Uint32

// ADTGeneration is the current type-declaration generation.
func ADTGeneration() uint32 { return adtGeneration.Load() }

// TypesOnlyAtRoot reports whether every type visible from this scope is
// declared in the root: then whether a name is a type does not depend on
// which scope asks, and the answer can be cached per identifier.
func (e *Environment) TypesOnlyAtRoot() bool {
	for scope := e; scope != nil; scope = scope.outer {
		if scope.adtTypes != nil && scope.outer != nil {
			return false
		}
	}
	return true
}

// SetRefinementBase retains a refinement declaration's base type, so a
// zero value of the refined type is the base's zero (evaluator/zero.go).
func (e *Environment) SetRefinementBase(name string, base ast.Expression) {
	if e.refinementBases == nil {
		e.refinementBases = make(map[string]ast.Expression)
	}
	e.refinementBases[name] = base
}

// GetRefinementBase resolves a refinement's base type through the scope
// chain.
func (e *Environment) GetRefinementBase(name string) (ast.Expression, bool) {
	base, ok := e.refinementBases[name]
	if !ok && e.outer != nil {
		return e.outer.GetRefinementBase(name)
	}
	return base, ok
}

// RefinementConstructor looks in the scope that declared the refinement.
// A parameter may shadow its name as a value; a checked construction still
// refers to the declared predicate.
func (e *Environment) RefinementConstructor(name string) (*Function, bool) {
	for env := e; env != nil; env = env.outer {
		if _, declared := env.refinementBases[name]; declared {
			value, _ := env.Get(name)
			fn, ok := value.(*Function)
			return fn, ok
		}
	}
	return nil, false
}

// SetRecordDecl retains a record declaration's field structure.
func (e *Environment) SetRecordDecl(name string, decl *ast.RecordLiteral) {
	if e.recordDecls == nil {
		e.recordDecls = make(map[string]*ast.RecordLiteral)
	}
	e.recordDecls[name] = decl
}

// GetRecordDecl resolves a record declaration through the scope chain.
func (e *Environment) GetRecordDecl(name string) (*ast.RecordLiteral, bool) {
	decl, ok := e.recordDecls[name]
	if !ok && e.outer != nil {
		return e.outer.GetRecordDecl(name)
	}
	return decl, ok
}

// GetAllADTTypes is every ADT type visible from this scope. The root
// environment returns its own table (the type checker is built on the
// root and records declarations into it); an enclosed scope returns a
// merged copy over the chain, inner declarations shadowing outer ones.
func (e *Environment) GetAllADTTypes() map[string]*ADTType {
	if e.outer == nil {
		return e.adtTypes
	}
	merged := make(map[string]*ADTType)
	for scope := e; scope != nil; scope = scope.outer {
		for name, adt := range scope.adtTypes {
			if _, shadowed := merged[name]; !shadowed {
				merged[name] = adt
			}
		}
	}
	return merged
}

func (e *Environment) GetOuter() *Environment {
	return e.outer
}

type ObjectKind int

type Object interface {
	Type() ObjectType
	Inspect() string
}

type ObjectType string

const (
	INTEGER_OBJ      = "INTEGER"
	U128_OBJ         = "U128"
	FLOAT_OBJ        = "FLOAT"
	BOOLEAN_OBJ      = "BOOLEAN"
	STRING_OBJ       = "STRING"
	NULL_OBJ         = "NULL"
	RETURN_VALUE_OBJ = "RETURN_VALUE"
	BREAK_OBJ        = "BREAK"
	ERROR_OBJ        = "ERROR"
	FUNCTION_OBJ     = "FUNCTION"
	ADT_OBJ          = "ADT"
	RECORD_OBJ       = "RECORD"
	ARRAY_OBJ        = "ARRAY"
	VIEW_OBJ         = "VIEW"
	VECTOR_OBJ       = "VECTOR"
)

const (
	ILLEGAL ObjectKind = iota
	INTEGER
	BOOLEAN
	STRING
	NULL
	FUNCTION
	ADT
	VARIANT
	ERROR
	RETURN_VALUE
	BREAK
	RECORD
	ARRAY
	VECTOR
	FLOAT
	WIDE
)

var types = [...]string{
	ILLEGAL:      "ILLEGAL",
	INTEGER:      "INTEGER",
	BOOLEAN:      "BOOLEAN",
	STRING:       "STRING",
	NULL:         "NULL",
	FUNCTION:     "FUNCTION",
	ADT:          "ADT",
	VARIANT:      "VARIANT",
	ERROR:        "ERROR",
	RETURN_VALUE: "RETURN_VALUE",
	RECORD:       "RECORD",
	ARRAY:        "ARRAY",
	VECTOR:       "VECTOR",
	FLOAT:        "FLOAT",
	WIDE:         "U128",
}

func (kind ObjectKind) String() string {
	s := ""
	if 0 <= kind && kind < ObjectKind(len(types)) {
		s = types[kind]
	}
	if s == "" {
		s = "object(" + strconv.Itoa(int(kind)) + ")"
	}
	return s
}

// SetArithmeticWidths installs the checker's width oracle (typically
// TypeChecker.ArithmeticType) so evaluation wraps fixed-width arithmetic
// like the compiled backend. Without one the interpreter computes on
// untyped 64-bit integers.
//
// A caller that has the checker installs all of it with SetCheckedTypes.
// The widths alone leave the interpreter without the sum type the checker
// resolved a shorthand constructor to, and it then refuses a variant name
// that two sum types have (docs/spec/30-adts-patterns.md section 2).
func (e *Environment) SetArithmeticWidths(oracle func(token.Token) (string, bool)) {
	e.arithmeticWidths = oracle
}

// SetCheckedTypes installs the source checker's arithmetic and constructor
// decisions, and the layout numbers recorded with it. Enclosed scopes carry
// these read-only queries into calls.
func (e *Environment) SetCheckedTypes(checker interface {
	ArithmeticType(token.Token) (string, bool)
	VariantResolution(*ast.VariantExpression) (string, bool)
}) {
	e.arithmeticWidths = checker.ArithmeticType
	e.scalarViewLayout = nil
	if records, ok := checker.(interface {
		ScalarViewLayout(*ast.InvocationExpression) ([]string, int64)
	}); ok {
		e.scalarViewLayout = records.ScalarViewLayout
	}
	if generics, ok := checker.(interface {
		VariantNames(*ast.VariantExpression) (string, string, bool)
	}); ok {
		e.variantResolution = generics.VariantNames
	} else {
		e.variantResolution = func(expr *ast.VariantExpression) (string, string, bool) {
			name, ok := checker.VariantResolution(expr)
			return name, "", ok
		}
	}
	// A checker whose layout queries the compiler's layout model has
	// answered carries the answers too (typechecker.LayoutValue), and one
	// that types list literals says which of those it left without a shape
	// are views or spans of their own storage
	// (typechecker.ListLiteralBorrow).
	e.installed = nil
	var answers checkerAnswers
	if layouts, ok := checker.(interface {
		LayoutValue(token.Token) (uint32, bool)
	}); ok {
		answers.layoutValues = layouts.LayoutValue
	}
	if literals, ok := checker.(interface {
		ListLiteralBorrow(*ast.ArrayLiteral) (writable, borrowed bool)
	}); ok {
		answers.literalBorrows = literals.ListLiteralBorrow
	}
	// A checker that specializes generic refinements says which instance
	// an application names and what that instance refines
	// (typechecker.RefinementApplicationName, typechecker.Refinement).
	if refinements, ok := checker.(interface {
		RefinementApplicationName(ast.Expression) (string, bool)
		Refinement(string) (string, ast.Expression, bool)
	}); ok {
		answers.refinementBases = func(application ast.Expression) (string, bool) {
			instance, recorded := refinements.RefinementApplicationName(application)
			if !recorded {
				return "", false
			}
			base, _, declared := refinements.Refinement(instance)
			return base, declared
		}
	}
	// A checker of a program with sealed imports says which type each
	// fresh type seals (typechecker.SealedTypeUnderlying).
	if seals, ok := checker.(interface {
		SealedTypeUnderlying(string) (string, bool)
	}); ok {
		answers.sealedTypes = seals.SealedTypeUnderlying
	}
	if answers.layoutValues != nil || answers.literalBorrows != nil || answers.refinementBases != nil || answers.sealedTypes != nil {
		e.installed = &answers
	}
}

// LayoutValue reports the layout model's answer to the query recorded at
// tok, if a checker is installed in this environment or an enclosing one
// and the model placed the queried type.
func (e *Environment) LayoutValue(tok token.Token) (uint32, bool) {
	for env := e; env != nil; env = env.outer {
		if env.installed != nil && env.installed.layoutValues != nil {
			return env.installed.layoutValues(tok)
		}
	}
	return 0, false
}

// ListLiteralBorrow reports whether the checker typed a list literal that
// carries no shape as a view or a span of its own storage, and whether it
// is the span, which is writable (docs/spec/10-syntax.md section 2c). It
// reports neither when no checker is installed in this environment or an
// enclosing one.
func (e *Environment) ListLiteralBorrow(literal *ast.ArrayLiteral) (writable, borrowed bool) {
	for env := e; env != nil; env = env.outer {
		if env.installed != nil && env.installed.literalBorrows != nil {
			return env.installed.literalBorrows(literal)
		}
	}
	return false, false
}

// RefinementInstanceBase reports the base type of the instance the checker
// recorded for an application of a generic refinement to literal
// arguments (`Under[41]` under `Under[N: u8]: type = u64 where value !=
// N` has the base u64), if a checker is installed in this environment or
// an enclosing one. It reports false for any other expression, and for an
// application the checker made no instance of.
func (e *Environment) RefinementInstanceBase(application ast.Expression) (base string, recorded bool) {
	for env := e; env != nil; env = env.outer {
		if env.installed != nil && env.installed.refinementBases != nil {
			return env.installed.refinementBases(application)
		}
	}
	return "", false
}

// SealedTypeUnderlying reports the type that the fresh type of a sealed
// import seals (`h.Key` under `h: { Key: type } = import(...)` seals the
// package's `Key`), by the names of the elaborated program, if a checker
// is installed in this environment or an enclosing one. It reports false
// for any other name (docs/spec/83-modules.md section 6.3).
func (e *Environment) SealedTypeUnderlying(fresh string) (underlying string, sealed bool) {
	for env := e; env != nil; env = env.outer {
		if env.installed != nil && env.installed.sealedTypes != nil {
			return env.installed.sealedTypes(fresh)
		}
	}
	return "", false
}

// ScalarViewLayout returns the checked field order and scalars per record.
func (e *Environment) ScalarViewLayout(call *ast.InvocationExpression) ([]string, int64) {
	if e.scalarViewLayout == nil {
		return nil, 0
	}
	return e.scalarViewLayout(call)
}

func (e *Environment) VariantResolution(expr *ast.VariantExpression) (string, bool) {
	if e.variantResolution == nil {
		return "", false
	}
	symbol, declaration, ok := e.variantResolution(expr)
	if ok && declaration != "" {
		if _, concrete := e.GetADTType(symbol); !concrete {
			return declaration, true
		}
	}
	return symbol, ok
}

// ArithmeticWidth reports the recorded fixed-width type of a token, if an
// oracle is installed in this environment or an enclosing one.
func (e *Environment) ArithmeticWidth(tok token.Token) (string, bool) {
	for env := e; env != nil; env = env.outer {
		if env.arithmeticWidths != nil {
			return env.arithmeticWidths(tok)
		}
	}
	return "", false
}

// Float is a floating-point value of one width (docs/spec/20-types.md
// section 11.3): Bits is 32 or 64, and Value holds the exactly representable
// number of that width (an f32 value is stored widened, which is exact).
//
// An f32 NaN is stored as the binary64 NaN with the same sign and quiet bit
// and the 23-bit fraction at the top of the binary64 fraction
// (Float32FromBits), so a signaling NaN stays signaling: the machine's own
// float32-to-float64 conversion is an IEEE operation and quiets it.
// Float32Bits is the inverse. Code that only copies or reinterprets an f32
// goes through that pair, never through a Go float32 conversion.
type Float struct {
	Value float64
	Bits  int
	// Format names a storage kind ("f16" or "bf16" when Bits is 16, "f8e4m3"
	// or "f8e5m2" when Bits is 8); Value then holds the exactly representable
	// widened number.
	Format string
}

// Float32FromBits widens a binary32 bit pattern to the float64 a Float of
// 32 bits holds. Numbers widen exactly; a NaN keeps its sign, its quiet bit,
// and its payload.
func Float32FromBits(bits uint32) float64 {
	if bits&0x7F800000 == 0x7F800000 && bits&0x007FFFFF != 0 {
		return math.Float64frombits(uint64(bits>>31)<<63 | 0x7FF0000000000000 | uint64(bits&0x007FFFFF)<<29)
	}
	return float64(math.Float32frombits(bits))
}

// Float32Bits is the binary32 bit pattern of the float64 a Float of 32 bits
// holds: the inverse of Float32FromBits. A NaN whose payload lies wholly
// below the binary32 fraction (never one Float32FromBits made) becomes the
// quiet NaN of its sign, as the conversion would make it.
func Float32Bits(value float64) uint32 {
	if value != value {
		bits := math.Float64bits(value)
		fraction := uint32(bits>>29) & 0x007FFFFF
		if fraction == 0 {
			fraction = 0x00400000
		}
		return uint32(bits>>63)<<31 | 0x7F800000 | fraction
	}
	return math.Float32bits(float32(value))
}

// NaNs is one evaluation's record of the NaNs its operations yielded
// (docs/spec/20-types.md section 11.3.3: the NaN result of an operation is
// some NaN, its sign, quiet bit, and payload the implementation's). Under
// a record, an operation's NaN result is a SomeNaN rather than a Float, and
// the record counts every use of one that could tell which NaN it is. An
// evaluation whose count stayed at zero computed a result that is the
// language's for every NaN its operations may yield; any other rests on
// this interpreter's choice (prove/prove.go, the exhaustive rung).
//
// The count is atomic because a SomeNaN names its record and can outlive
// the evaluation in shared storage; the record itself belongs to the one
// goroutine that evaluates under it.
type NaNs struct {
	observed atomic.Uint64
	yielded  atomic.Uint64
	// global is the first derived package global read since TakeGlobal.
	global atomic.Pointer[string]
}

// ObserveGlobal counts the read of a package global derived from which
// NaN an operation yielded (Environment.MarkDerivedGlobal) and remembers
// the first such name for the reader's report.
func (n *NaNs) ObserveGlobal(name string) {
	n.global.CompareAndSwap(nil, &name)
	n.observed.Add(1)
}

// TakeGlobal returns the first derived global read since the last call,
// or "", and forgets it.
func (n *NaNs) TakeGlobal() string {
	if name := n.global.Swap(nil); name != nil {
		return *name
	}
	return ""
}

// Yielded is the number of NaNs the record's operations have yielded.
func (n *NaNs) Yielded() uint64 { return n.yielded.Load() }

// Observed is the number of observations so far.
func (n *NaNs) Observed() uint64 { return n.observed.Load() }

// Observe counts one observation: a use whose outcome depends on which NaN
// an operation yielded, or on a choice the language leaves beside a NaN.
func (n *NaNs) Observe() {
	if n != nil {
		n.observed.Add(1)
	}
}

// Some is the result of an operation: f itself when it is a number or the
// record is nil, and otherwise the NaN held as a SomeNaN of this record.
func (n *NaNs) Some(f *Float) Object {
	if n == nil || f.Value == f.Value {
		return f
	}
	n.yielded.Add(1)
	return SomeNaN{choice: f, nans: n}
}

// SomeNaN is the NaN an operation yielded, in an evaluation that tracks
// them (NaNs): a float value known to be a NaN and nothing else. It is
// deliberately not a *Float, and the pattern this interpreter chose is not
// reachable except through Observe, which counts. So the default for code
// that meets one is the safe one:
//
//   - code that asks for a *Float does not get one, and takes whatever path
//     it has for a value that is not a float (an error, in the evaluator);
//   - Inspect is "NaN", the text of every NaN;
//   - comparing two by Go identity, or hashing one, panics (the type is
//     not comparable), where a silent answer would be the interpreter's
//     and not the language's. The prover's enumeration recovers the panic
//     as an observation.
//
// Only the operations whose result is the same for every NaN take the
// pattern without counting, through Carried: they are the allowlist of
// evaluator/nan_observation.go, each checked by execution over a spread
// of NaNs (TestNaNAllowlistIsNaNIndependent).
type SomeNaN struct {
	choice *Float
	nans   *NaNs
	// Not comparable: an identity comparison must not answer.
	_ [0]func()
}

func (n SomeNaN) Kind() ObjectKind { return FLOAT }
func (n SomeNaN) Type() ObjectType { return FLOAT_OBJ }

// Inspect is the text of a NaN, which Float.Inspect prints for every NaN
// alike: no sign, no payload.
func (n SomeNaN) Inspect() string { return "NaN" }

// Observe is the pattern this interpreter chose for the NaN, counted as an
// observation: everything that reads the value's bits goes through it.
// The count is the NaN's own record's, and also in's when the reader runs
// in another evaluation (a package global's initializer yielded the NaN,
// and a later evaluation reads it); in may be nil.
func (n SomeNaN) Observe(in *NaNs) *Float {
	n.nans.Observe()
	if in != n.nans {
		in.Observe()
	}
	return n.choice
}

// Carried is the interpreter's choice without a count. It is for the
// allowlisted operations only (evaluator/nan_observation.go), whose result
// does not depend on which NaN this is, and which hand a NaN result back
// to Record().Some.
func (n SomeNaN) Carried() *Float { return n.choice }

// Record is the record the NaN belongs to.
func (n SomeNaN) Record() *NaNs { return n.nans }

// Bits is the value's width (32 or 64, or a storage format's 16 or 8),
// which is its type's and not the NaN's.
func (n SomeNaN) Bits() int { return n.choice.Bits }

func (f *Float) Kind() ObjectKind { return FLOAT }
func (f *Float) Type() ObjectType { return FLOAT_OBJ }
func (f *Float) Inspect() string {
	bits := f.Bits
	if bits != 32 {
		bits = 64
	}
	return strconv.FormatFloat(f.Value, 'g', -1, bits)
}
