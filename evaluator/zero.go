package evaluator

import (
	"maps"
	"slices"
	"strings"
	"sync"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/typechecker"
)

// isRecordObject reports a record value.
func isRecordObject(obj object.Object) bool {
	_, ok := obj.(*object.Record)
	return ok
}

// copyValue realizes Oak's value semantics for aggregates: records and
// owned arrays copy on declaration, assignment, and argument passing
// (the backend copies structs and arrays by value); views and spans alias
// by design and atomic cells are storage identities, so both pass through.
func copyValue(obj object.Object) object.Object {
	switch v := obj.(type) {
	case *object.Record:
		fields := make(map[string]object.Object, len(v.Fields))
		for name, value := range v.Fields {
			fields[name] = copyValue(value)
		}
		return &object.Record{Fields: fields, Order: v.Order}
	case *object.ADTValue:
		// Tags are immutable. Copy any owned storage carried by the tag.
		if payload := copyValue(v.Value); isCopy(payload, v.Value) {
			clone := *v
			clone.Value = payload
			return &clone
		}
	case *object.Array:
		elements := make([]object.Object, len(v.Elements))
		for i, element := range v.Elements {
			elements[i] = copyValue(element)
		}
		return &object.Array{Elements: elements}
	}
	return obj
}

// isCopy reports whether copyValue made copied rather than returned the
// original: a scalar is its own copy. An operation's NaN is a scalar, and
// is not comparable by identity (object.SomeNaN).
func isCopy(copied, original object.Object) bool {
	if _, some := copied.(object.SomeNaN); some {
		return false
	}
	return copied != original
}

// flattenApplication decodes Name[A][B] into (Name, [A, B]).
func flattenApplication(expr ast.Expression) (string, []ast.Expression, bool) {
	switch e := expr.(type) {
	case *ast.Identifier:
		return e.Value, nil, e.Value != ""
	case *ast.IndexExpression:
		if e.Dot {
			return "", nil, false
		}
		name, args, ok := flattenApplication(e.Left)
		if !ok {
			return "", nil, false
		}
		return name, append(args, e.Index), true
	}
	return "", nil, false
}

// ZeroValueLeaves is the largest zero value the interpreter builds, counted
// in leaves (docs/spec/125-verification.md section 4.3): 2^24. A leaf is one
// scalar the value holds: an integer, a float, a Bool, an atomic cell, and
// the tag of a sum. A vector of the simd library is one leaf, and so is
// the window of a view or of a span, which is empty and holds no element.
// An array has its length times the leaves of an element (an element with
// no leaf counts for one: it is still a value that is made), a record the
// leaves of its fields, and a sum its tag and the leaves of the payload
// its zero value carries, the first variant's.
//
// The interpreter makes the zero value of a type whole, element by element,
// and nothing else it allocates is sized by a type: an array literal has
// the elements the source wrote, and a copy has the elements of a value
// that exists. A type is not bounded that way. `oak prove` on a program
// with a global of 2^60 bytes held 15.9 GB after 49 seconds and did not
// finish, and the REPL did the same at the first expression typed after
// such a declaration. Past the bound nothing is allocated: a local's
// declaration is the error that says so, and a global is a name that
// holds it (evalVariableDeclaration).
//
// The number is sixteen times the largest value any program of this
// repository makes (two buffers of 2^20 bytes, benchmarks/http). At the
// bound one zero value costs the interpreter 0.4 GB and 0.13 seconds
// (measured 2026-11-30, darwin/arm64).
const ZeroValueLeaves = 1 << 24

// zeroLeaves counts the leaves of the zero value of a type without
// building it, by the cases of zeroValue. The count stops growing one past
// ZeroValueLeaves, which is all a caller asks of it, so no product
// overflows. It reports false for a type zeroValue has no value for.
func zeroLeaves(typeExpr ast.Expression, env *object.Environment) (uint64, bool) {
	sum := func(parts ...uint64) uint64 {
		total := uint64(0)
		for _, part := range parts {
			total += part
			if total > ZeroValueLeaves {
				return ZeroValueLeaves + 1
			}
		}
		return total
	}
	fields := func(decl *ast.RecordLiteral, bindings map[string]ast.Expression) (uint64, bool) {
		total := uint64(0)
		for _, field := range decl.FieldOrder {
			fieldType := field.Value
			if bindings != nil {
				substituted, ok := typechecker.SubstituteTypeAST(fieldType, bindings)
				if !ok {
					return 0, false
				}
				fieldType = substituted
			}
			leaves, known := zeroLeaves(fieldType, env)
			if !known {
				return 0, false
			}
			total = sum(total, leaves)
		}
		return total, true
	}
	switch t := typeExpr.(type) {
	case *ast.Identifier:
		switch t.Value {
		case "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "int", "uint", "ptr", "uptr", "byte", "rune",
			"u128", "f32", "f64", "f16", "bf16", "f8e4m3", "f8e5m2", "()", "Bool":
			return 1, true
		}
		if _, library := libraryZero(t.Value); library {
			return 1, true
		}
		if base, ok := env.GetRefinementBase(t.Value); ok {
			return zeroLeaves(base, env)
		}
		if decl, ok := env.GetRecordDecl(t.Value); ok {
			return fields(decl, nil)
		}
		if adt, ok := env.GetADTType(t.Value); ok && len(adt.Variants) > 0 && len(adt.TypeParams) == 0 {
			first := adt.Variants[0]
			if composed, isComposition := first.Literal.(*composition); isComposition {
				return zeroLeaves(composed.operands, env)
			}
			if payloadType := variantPayloadType(first); payloadType != nil {
				leaves, known := zeroLeaves(payloadType, env)
				if !known {
					return 0, false
				}
				return sum(1, leaves), true
			}
			return 1, true
		}
		if sealed, ok := env.SealedTypeUnderlying(t.Value); ok {
			return zeroLeaves(&ast.Identifier{Value: sealed}, env)
		}
	case *ast.RecordLiteral:
		return fields(t, nil)
	case *ast.InfixExpression:
		if t.Operator != "&" {
			return 0, false
		}
		left, known := zeroLeaves(t.Left, env)
		if !known {
			return 0, false
		}
		right, known := zeroLeaves(t.Right, env)
		if !known {
			return 0, false
		}
		return sum(left, right), true
	case *ast.IndexExpression:
		if isAtomicTypeExpression(t) {
			return 1, true
		}
		if _, borrowed := borrowTypeExpression(t); borrowed {
			return 1, true
		}
		if base, recorded := refinementInstanceBase(t, env); recorded {
			return zeroLeaves(&ast.Identifier{Value: base}, env)
		}
		if name, args, ok := flattenApplication(t); ok {
			if params, decl, isTemplate := env.GetRecordTemplate(name); isTemplate && len(params) == len(args) {
				bindings := make(map[string]ast.Expression, len(params))
				for i, param := range params {
					bindings[param] = args[i]
				}
				return fields(decl, bindings)
			}
			if adt, isSum := env.GetADTType(name); isSum && len(adt.Variants) > 0 && len(adt.TypeParams) > 0 && len(adt.TypeParams) == len(args) {
				if _, isRecord := env.GetRecordDecl(name); !isRecord {
					first := adt.Variants[0]
					payloadType := variantPayloadType(first)
					if payloadType == nil {
						return 1, true
					}
					substituted, ok := typechecker.SubstituteTypeAST(payloadType, firstVariantBindings(adt, first, args))
					if !ok {
						return 0, false
					}
					leaves, known := zeroLeaves(substituted, env)
					if !known {
						return 0, false
					}
					return sum(1, leaves), true
				}
			}
		}
		count, fixed := zeroArrayLength(t, env)
		if !fixed {
			return 0, false
		}
		element, known := zeroLeaves(t.Left, env)
		if !known {
			return 0, false
		}
		// An element with no leaf (a record with no fields) is made all
		// the same, once for each index.
		element = max(1, element)
		if count > ZeroValueLeaves/element {
			return ZeroValueLeaves + 1, true
		}
		return count * element, true
	}
	return 0, false
}

// zeroArrayLength is the length an owned array type writes: a literal, of
// the full u64 range, or a const-arithmetic length ([M*N]T inside a generic
// body), which evaluates under the const parameters bound as integers in
// the environment. It reports false for a length that is neither, or is
// negative.
func zeroArrayLength(t *ast.IndexExpression, env *object.Environment) (uint64, bool) {
	if length, isFixed := t.Index.(*ast.IntegerLiteral); isFixed {
		if length.Wide {
			return length.Magnitude(), true
		}
		if length.Value < 0 {
			return 0, false
		}
		return uint64(length.Value), true
	}
	if evaluated, isInt := Eval(t.Index, env).(*object.Integer); isInt && evaluated.Value >= 0 {
		return uint64(evaluated.Value), true
	}
	return 0, false
}

// zeroValueTooLarge is the error of a value-less declaration whose zero
// value has more leaves than the interpreter builds, or nil.
func zeroValueTooLarge(typeExpr ast.Expression, env *object.Environment) *object.Error {
	if leaves, known := zeroLeaves(typeExpr, env); !known || leaves <= ZeroValueLeaves {
		return nil
	}
	return newError("the zero value of %s has more than %d scalar elements, and the interpreter builds no value that large (docs/spec/125-verification.md section 4.3)", ast.SourceSpelling(typeExpr.String()), uint64(ZeroValueLeaves))
}

// zeroValue is the interpreter's zero for a value-less typed declaration
// (`regs: [4]u64`), mirroring the backend's zero-initialized storage
// (docs/spec/10-syntax.md section 2): integers are 0, Bool is false, owned
// arrays are N zero elements, declared records zero every field by its own
// type, a sum starts at its first variant, an atomic cell is a new cell
// holding zero, a view or a span is the empty window, and a vector of the
// simd library has every lane zero.
//
// This is the one routine for zero-initialized storage, with or without
// atomic cells: a record that holds a cell is built field by field like any
// other record, so its other fields have the zero of their own types, and
// every cell is its own object, so a storage path resolves to one identity
// (docs/spec/65-machine-memory.md section 1).
//
// It is also the only place storage declared without a value gets one
// (evalVariableDeclaration). A type it has no zero value for has none in
// the interpreter: it reports false, the declaration is an error, and no
// name is bound to a value that stands for the missing one. The unit
// value did once: a wildcard arm matched it, `==` compared it and a
// condition read it as false, so a theorem about such storage was decided
// of a value no compiled lane holds
// (docs/spec/125-verification.md section 4.4). An aggregate has a zero
// value only when every part of it has one, and a sum only when the
// payload of its first variant has one, however the payload is written.
//
// why, when not nil, is told what the walk could not find (noZero).
func zeroValue(typeExpr ast.Expression, env *object.Environment, why *noZero) (object.Object, bool) {
	fields := func(decl *ast.RecordLiteral, bindings map[string]ast.Expression, ordered bool) (object.Object, bool) {
		record := &object.Record{Fields: map[string]object.Object{}}
		for _, field := range decl.FieldOrder {
			fieldType := field.Value
			if bindings != nil {
				substituted, ok := typechecker.SubstituteTypeAST(fieldType, bindings)
				if !ok {
					return nil, false
				}
				fieldType = substituted
			}
			if ordered {
				record.Order = append(record.Order, field.Name)
			}
			value, known := zeroValue(fieldType, env, why)
			if !known {
				return nil, false
			}
			record.Fields[field.Name] = value
		}
		return record, true
	}
	switch t := typeExpr.(type) {
	case *ast.Identifier:
		if zero, builtin := builtinZero(t.Value); builtin {
			return zero, true
		}
		// A type of a compiler-known library: `c.Int32`, `simd.F32x4`.
		if zero, library := libraryZero(t.Value); library {
			return zero, true
		}
		// A refined type's zero is its base's zero (the checker admits the
		// declaration only when the predicate holds at zero).
		if base, ok := env.GetRefinementBase(t.Value); ok {
			return zeroValue(base, env, why)
		}
		if decl, ok := env.GetRecordDecl(t.Value); ok {
			return fields(decl, nil, true)
		}
		// A sum type's zero is its first variant, with a zero payload: tag
		// zero, which is what the backend's zero-initialized storage reads
		// (docs/spec/30-adts-patterns.md). A declared record holding a
		// protocol's state (its NameMonitor) starts there.
		if adt, ok := env.GetADTType(t.Value); ok && len(adt.Variants) > 0 && len(adt.TypeParams) == 0 {
			first := adt.Variants[0]
			// A record type declared as a composition is the record of
			// its operands' fields, and no sum at all.
			if composed, isComposition := first.Literal.(*composition); isComposition {
				return zeroValue(composed.operands, env, why)
			}
			value := &object.ADTValue{TypeName: t.Value, Variant: first.Name}
			if payloadType := variantPayloadType(first); payloadType != nil {
				payload, known := zeroValue(payloadType, env, why)
				if !known {
					return nil, false
				}
				value.Value = payload
			}
			return value, true
		}
		// The fresh type of a sealed import, `h.Key`
		// (docs/spec/83-modules.md section 6.3), has no declaration: a
		// compiled lane writes it as another name of the record or the
		// sum it seals, and its zeroed storage is that type's. The
		// checker says which type that is, and the value is the one the
		// package's own functions are handed: the interpreter crosses
		// the sealed boundary as an identity.
		if sealed, ok := env.SealedTypeUnderlying(t.Value); ok {
			return zeroValue(&ast.Identifier{Value: sealed}, env, why)
		}
		why.note(t.Value, env)
	case *ast.RecordLiteral:
		// A record type written where the storage is declared,
		// `x: { a: u8, b: u8 }`: a compiled lane has no layout for one
		// (docs/spec/20-types.md section 3.2), and the interpreter carries
		// it as the record of its fields.
		return fields(t, nil, true)
	case *ast.InfixExpression:
		// The operands of a composition, `Narrow & { z: u32 }`: a value
		// of the type is a record of the fields of both, in the order
		// written, which is what a literal of the type makes. What a
		// compiled lane would lay out for one is not settled
		// (docs/spec/20-types.md section 3.2); the interpreter holds the
		// record.
		if t.Operator != "&" {
			return nil, false
		}
		left, known := zeroValue(t.Left, env, why)
		if !known {
			return nil, false
		}
		right, known := zeroValue(t.Right, env, why)
		if !known {
			return nil, false
		}
		first, isRecord := left.(*object.Record)
		second, alsoRecord := right.(*object.Record)
		if !isRecord || !alsoRecord {
			return nil, false
		}
		// An operand's own order where it has one (an instance of a
		// generic record keeps none), and its names in order otherwise.
		names := second.Order
		if len(names) != len(second.Fields) {
			names = slices.Sorted(maps.Keys(second.Fields))
		}
		for _, name := range names {
			if _, held := first.Fields[name]; !held {
				first.Fields[name] = second.Fields[name]
				first.Order = append(first.Order, name)
			}
		}
		return first, true
	case *ast.IndexExpression:
		// An atomic cell: `Atomic[T]` as a record field's type or an array's
		// element type (a named cell is declared in evalVariableDeclaration).
		if isAtomicTypeExpression(t) {
			return newAtomicCell(t), true
		}
		// A view or a span borrows storage it does not own, and zeroed
		// storage borrows none: the window is empty and its length is 0,
		// which is what a compiled lane reads from the zeroed pair of a
		// base and a length (docs/spec/50-borrowing.md).
		if writable, borrowed := borrowTypeExpression(t); borrowed {
			return &object.View{Array: &object.Array{Elements: []object.Object{}}, Writable: writable}, true
		}
		// An application of a generic refinement, `Under[41]`: the checker
		// declares one instance for each list of arguments and names it,
		// and the zero is the zero of what that instance refines. A field
		// `slot: Under[M]` of a generic record reaches here with its
		// argument substituted, an application the checker never saw
		// written; it is asked which instance that is, and no name is
		// spelled here (object.Environment.RefinementInstanceBase).
		if base, recorded := refinementInstanceBase(t, env); recorded {
			return zeroValue(&ast.Identifier{Value: base}, env, why)
		}
		// A generic record instantiation (Idx[Thread], Ring[u8, 4]) zeroes the
		// template's fields under the argument bindings; the template
		// registry disambiguates it from an owned array [4]Thread, which
		// shares the syntactic shape.
		if name, args, ok := flattenApplication(t); ok {
			if params, decl, isTemplate := env.GetRecordTemplate(name); isTemplate && len(params) == len(args) {
				bindings := make(map[string]ast.Expression, len(params))
				for i, param := range params {
					bindings[param] = args[i]
				}
				return fields(decl, bindings, false)
			}
			// A generic sum instantiation (Option[u32]) starts, like any sum,
			// at its first variant with a zero payload
			// (docs/spec/30-adts-patterns.md section 2); a payload that is a
			// type parameter has the zero of its argument. The parameter
			// count disambiguates it from an owned array [4]Option[u32].
			if adt, isSum := env.GetADTType(name); isSum && len(adt.Variants) > 0 && len(adt.TypeParams) > 0 && len(adt.TypeParams) == len(args) {
				if _, isRecord := env.GetRecordDecl(name); !isRecord {
					first := adt.Variants[0]
					value := &object.ADTValue{TypeName: name, Variant: first.Name}
					if payloadType := variantPayloadType(first); payloadType != nil {
						// The payload is a type expression over the
						// parameters: Wrap: Box[T] at T := u8 has the zero
						// of Box[u8], at any depth (the substitution the
						// checker and the backends instantiate with).
						substituted, ok := typechecker.SubstituteTypeAST(payloadType, firstVariantBindings(adt, first, args))
						if !ok {
							return nil, false
						}
						payload, known := zeroValue(substituted, env, why)
						if !known {
							return nil, false
						}
						value.Value = payload
					}
					return value, true
				}
			}
		}
		// The elements are built one by one, so the caller asks first
		// that there are not too many (zeroValueTooLarge). A length past
		// the bound has no value here even when no one asked.
		count, fixed := zeroArrayLength(t, env)
		if !fixed {
			why.noteApplication(t, env)
			return nil, false
		}
		if count > ZeroValueLeaves {
			return nil, false
		}
		elements := make([]object.Object, count)
		for i := range elements {
			element, known := zeroValue(t.Left, env, why)
			if !known {
				return nil, false
			}
			elements[i] = element
		}
		return &object.Array{Elements: elements}, true
	}
	return nil, false
}

// composition is what the one variant of a record type declared as a
// composition holds in place of a literal tag: the operands as the
// declaration wrote them (evalADTType). No value is of this kind.
type composition struct {
	operands *ast.InfixExpression
}

func (c *composition) Type() object.ObjectType { return "COMPOSITION" }
func (c *composition) Inspect() string         { return ast.SourceSpelling(c.operands.String()) }

// deferredZero is what a global declared without a value is bound to
// while the environment has not been told its type: the checker resolves
// a package's types before it checks an initializer, so a program may
// declare storage above the type it is of, and a load that evaluates a
// package's statements one at a time, in the file's order, reaches the
// storage first (docs/spec/125-verification.md section 4.4). The zero
// value does not depend on when it is made, so it is made at the first
// read of the name, by which time the type has been declared, and every
// read after it is given the same object: lookupCached, which every
// evaluated identifier goes through, asks value. A store to the name
// replaces the wait as it replaces any value.
//
// The wait is never a value: no operation is handed one. A name read
// while its type is still not declared (by an initializer that stands
// between the two) is the error that says so, each time.
//
// Theorems are decided on several goroutines over one environment
// (prove.TheoremsWith), so the first read is under a lock, and the
// environment's own bindings are not written by a read.
type deferredZero struct {
	typ   ast.Expression
	scope *object.Environment
	mu    sync.Mutex
	zero  object.Object
}

func (d *deferredZero) Type() object.ObjectType { return "DEFERRED_ZERO" }
func (d *deferredZero) Inspect() string {
	return "the zero value of " + ast.SourceSpelling(d.typ.String()) + ", not made yet"
}

// value is the zero value of the storage, made once, or the error of
// storage whose type is still not declared or has no zero value.
func (d *deferredZero) value() object.Object {
	d.mu.Lock()
	defer d.mu.Unlock()
	if d.zero != nil {
		return d.zero
	}
	if tooLarge := zeroValueTooLarge(d.typ, d.scope); tooLarge != nil {
		return tooLarge
	}
	var why noZero
	zero, known := zeroValue(d.typ, d.scope, &why)
	if !known {
		return why.problem(d.typ)
	}
	d.zero = zero
	return zero
}

// readBound is what a read of a name gives for what the name is bound to:
// the value, and for a global that waits for its type, its zero value.
func readBound(bound object.Object) object.Object {
	if waiting, deferred := bound.(*deferredZero); deferred {
		return waiting.value()
	}
	return bound
}

// noZero is what zeroValue could not find for a type it has no zero value
// for, so that the error of the declaration says which of two things
// happened (problem).
type noZero struct {
	// undeclared is the first type the walk met by a name the environment
	// has not been told. The interpreter learns a type where its
	// declaration is evaluated, and a load that evaluates a package's
	// statements one at a time, in the file's order, reaches storage
	// declared above its type before the type: the checker, which
	// resolves a package's types before it checks an initializer, accepted
	// the program, so the name is a type declared below
	// (docs/spec/125-verification.md section 4.4). Empty when every name
	// was known, and the type has no zero value in the interpreter.
	undeclared string
}

// note records name as a type the environment has not been told, unless
// one is recorded already. A builtin type's name and a name of a
// compiler-known library (`c.Ptr`) need no declaration, so neither is ever
// one that comes later.
func (why *noZero) note(name string, env *object.Environment) {
	if why == nil || why.undeclared != "" || name == "" {
		return
	}
	if strings.Contains(name, ".") || typechecker.BuiltinTypeName(name) || typeDeclared(name, env) {
		return
	}
	why.undeclared = name
}

// noteApplication records the head of a type application, `Box[u8]`,
// whose declaration the environment has not been told. Only the form the
// program wrote tells an application from an array type, which is read as
// an array wherever the head is no generic declaration.
func (why *noZero) noteApplication(t *ast.IndexExpression, env *object.Environment) {
	if why == nil || t.TypeForm != ast.IndexGenericType {
		return
	}
	if name, _, ok := flattenApplication(t); ok {
		why.note(name, env)
	}
}

// problem is the error of storage declared at typeExpr without a value,
// where zeroValue has no zero value for the type.
func (why *noZero) problem(typeExpr ast.Expression) *object.Error {
	spelled := ast.SourceSpelling(typeExpr.String())
	if why != nil && why.undeclared != "" {
		return newError("storage of type %s is declared above the declaration of %s, and the interpreter evaluates a package's statements in order (docs/spec/125-verification.md section 4.4)", spelled, ast.SourceSpelling(why.undeclared))
	}
	return newError("storage of type %s is declared without a value, and the interpreter has no zero value for %s (docs/spec/125-verification.md section 4.4)", spelled, spelled)
}

// typeDeclared reports whether the environment has been told a type of
// the name: a refinement, a record, a sum, or a generic one of either.
func typeDeclared(name string, env *object.Environment) bool {
	if _, refinement := env.GetRefinementBase(name); refinement {
		return true
	}
	if _, record := env.GetRecordDecl(name); record {
		return true
	}
	if _, _, template := env.GetRecordTemplate(name); template {
		return true
	}
	_, declared := env.GetADTType(name)
	return declared
}

// refinementInstanceBase asks the checker for the base of the instance an
// application of a generic refinement names. An array type, which the
// program writes with its length first, is no application and is not
// asked about: the zero value of a local array is made wherever a body
// declares one.
func refinementInstanceBase(t *ast.IndexExpression, env *object.Environment) (string, bool) {
	if t.TypeForm == ast.IndexArrayType {
		return "", false
	}
	return env.RefinementInstanceBase(t)
}

// borrowTypeExpression recognizes the type of a view, `[]T`, and of a
// span, `[*]T`. The parser writes either as an array type whose length is
// a marker, the empty name for a view and `*` for a span, and the checker
// reads the marker the same way (typechecker.parseTypeExpression).
func borrowTypeExpression(t *ast.IndexExpression) (writable, borrowed bool) {
	marker, isName := t.Index.(*ast.Identifier)
	if !isName || t.Dot || t.Left == nil {
		return false, false
	}
	switch marker.Value {
	case "":
		return false, true
	case "*":
		return true, true
	}
	return false, false
}

// builtinZero is the zero value of a builtin type that has one, by its
// name: an integer, a float of each format, Bool, and the unit type,
// whose one value is its zero.
func builtinZero(name string) (object.Object, bool) {
	switch name {
	case "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "int", "uint", "ptr", "uptr", "byte", "rune":
		return &object.Integer{Value: 0}, true
	case "u128":
		return &object.U128{}, true
	case "f32":
		return &object.Float{Value: 0, Bits: 32}, true
	case "f64":
		return &object.Float{Value: 0, Bits: 64}, true
	case "f16", "bf16":
		return &object.Float{Value: 0, Bits: 16, Format: name}, true
	case "f8e4m3", "f8e5m2":
		return &object.Float{Value: 0, Bits: 8, Format: name}, true
	case "()":
		return NULL, true
	case "Bool":
		return FALSE, true
	}
	return nil, false
}

// libraryZero is the zero value of a type of a compiler-known library,
// which a program writes as one dotted name (`c.Int32`, `simd.F32x4`), in
// the form the interpreter gives the values of that type. The members are
// the checker's: its catalog of the vectors and its table of the c types
// (typechecker.SimdShapes, typechecker.ScalableTypeNames,
// typechecker.CTypeOperands).
//
// A vector of the simd library is sixteen bytes under its kind, the
// member's name (docs/spec/93-simd.md section 1.1), and so are the active
// extent and the scalable vectors of section 4: zeroed, every lane is
// zero and the extent is no lane.
//
// A value of the c library is the Oak value it was converted from: the
// conversion `c.Int32(n)` is its operand (evalLibraryCall,
// docs/spec/92-ffi.md section 2.2). So the zero of a member that converts
// from an Oak type is the zero of that type. The members that convert
// from nothing are zeroed as their C type is: `c.Long` and `c.ULong` are
// the integer 0, `c.Bool` is false, and `c.Ptr` and `c.String` are the
// null pointer, held as the integer 0. That null is the one foreign
// pointer the interpreter holds. Nothing reads it: no conversion takes a
// `c.Ptr` to an Oak value or back, there is no arithmetic and no order on
// one, so a program can copy it and compare it with another, which is the
// same null. A pointer made any other way is still an error here,
// `c.null()` among them (section 4).
func libraryZero(name string) (object.Object, bool) {
	library, member, qualified := strings.Cut(name, ".")
	if !qualified {
		return nil, false
	}
	switch library {
	case "simd":
		if simdTypeMember(member) {
			return &object.Vector{VectorKind: member}, true
		}
	case "c":
		operand, isType := cTypeOperands[member]
		if !isType {
			return nil, false
		}
		if operand != "" {
			return builtinZero(operand)
		}
		spelling, _ := typechecker.CTypeSpelling(member)
		switch {
		case strings.HasSuffix(spelling, "*"):
			return &object.Integer{Value: 0}, true
		case spelling == "_Bool":
			return FALSE, true
		case spelling == "long", spelling == "unsigned long":
			return &object.Integer{Value: 0}, true
		}
	}
	return nil, false
}

// cTypeOperands is the checker's table of the c library's types: each
// member with the Oak primitive it converts from, or the empty name.
var cTypeOperands = typechecker.CTypeOperands()

// simdTypeMember reports a type of the simd library by its member name,
// from the checker's catalog of them (typechecker.SimdShapes,
// typechecker.ScalableTypeNames). The interpreter names the kind of a
// vector value by the same name (simdLayouts, scalableLayouts,
// activeCount).
func simdTypeMember(member string) bool {
	for _, shape := range typechecker.SimdShapes {
		if shape.TypeName == member {
			return true
		}
	}
	for _, name := range typechecker.ScalableTypeNames {
		if name == member {
			return true
		}
	}
	return false
}

// firstVariantBindings binds the parameters of a generic sum for the
// payload of its first variant in the instance at args: each parameter to
// the argument at the place where the variant's result names it
// (typechecker.ResultArgumentPlaces), which is its own place for a
// variant without a result. The zero value of `r: Rel[u32, P]`, where the
// first variant is `Swap: A => Rel[B, A]`, holds the zero of a P: the
// type the checker gives the binder of an arm
// (docs/spec/30-adts-patterns.md section 9). Bound in the declaration's
// order it held the zero of a u32, a value that is not of the payload's
// type, and a theorem about it was decided of that value.
func firstVariantBindings(adt *object.ADTType, first *object.ADTVariantDef, args []ast.Expression) map[string]ast.Expression {
	bindings := make(map[string]ast.Expression, len(adt.TypeParams))
	places := typechecker.ResultArgumentPlaces(adt.TypeParams, first.ResultIndices)
	for i, param := range adt.TypeParams {
		place := i
		if places != nil {
			place = places[i]
		}
		bindings[param] = args[place]
	}
	return bindings
}

// variantPayloadType is the type expression of a variant's payload: the
// one its declaration wrote, or the name a definition built without one
// carries. A payload that is not one identifier (Wrap: Box[T], W:
// Opt[Bool]) has no spelling to read back, so its zero used to be left out.
func variantPayloadType(variant *object.ADTVariantDef) ast.Expression {
	if variant.PayloadType != nil {
		return variant.PayloadType
	}
	if variant.Payload != "" {
		return &ast.Identifier{Value: variant.Payload}
	}
	return nil
}

// zeroObjectValue returns the zero value matching the runtime shape of obj,
// used by volatile_zero over writable spans in the interpreter.
func zeroObjectValue(obj object.Object) object.Object {
	switch v := obj.(type) {
	case *object.Integer:
		return &object.Integer{Value: 0}
	case *object.U128:
		return &object.U128{}
	case *object.Float:
		return &object.Float{Value: 0, Bits: v.Bits, Format: v.Format}
	case object.SomeNaN:
		// Zero whichever NaN it was (nan_observation.go, useZero).
		f := v.Carried()
		return &object.Float{Value: 0, Bits: f.Bits, Format: f.Format}
	case *object.Boolean:
		return FALSE
	case *object.Array:
		elements := make([]object.Object, len(v.Elements))
		for i, element := range v.Elements {
			elements[i] = zeroObjectValue(element)
		}
		return &object.Array{Elements: elements}
	case *object.Record:
		fields := make(map[string]object.Object, len(v.Fields))
		for name, field := range v.Fields {
			fields[name] = zeroObjectValue(field)
		}
		return &object.Record{Fields: fields, Order: v.Order}
	default:
		return obj
	}
}
