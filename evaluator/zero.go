package evaluator

import (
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
// the tag of a sum. An array has its length times the leaves of an element
// (an element with no leaf counts for one: it is still a value that is
// made), a record the leaves of its fields, and a sum its tag and the
// leaves of the payload its zero value carries, the first variant's.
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
	switch t := typeExpr.(type) {
	case *ast.Identifier:
		switch t.Value {
		case "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "int", "uint", "ptr", "uptr", "byte", "rune",
			"u128", "f32", "f64", "f16", "bf16", "f8e4m3", "f8e5m2", "()", "Bool":
			return 1, true
		}
		if base, ok := env.GetRefinementBase(t.Value); ok {
			return zeroLeaves(base, env)
		}
		if decl, ok := env.GetRecordDecl(t.Value); ok {
			total := uint64(0)
			for _, field := range decl.FieldOrder {
				leaves, known := zeroLeaves(field.Value, env)
				if !known {
					return 0, false
				}
				total = sum(total, leaves)
			}
			return total, true
		}
		if adt, ok := env.GetADTType(t.Value); ok && len(adt.Variants) > 0 && len(adt.TypeParams) == 0 {
			first := adt.Variants[0]
			if payloadType := variantPayloadType(first); payloadType != nil {
				leaves, known := zeroLeaves(payloadType, env)
				if !known && first.Payload != "" {
					return 0, false
				}
				return sum(1, leaves), true
			}
			return 1, true
		}
	case *ast.IndexExpression:
		if isAtomicTypeExpression(t) {
			return 1, true
		}
		if name, args, ok := flattenApplication(t); ok {
			if params, decl, isTemplate := env.GetRecordTemplate(name); isTemplate && len(params) == len(args) {
				bindings := make(map[string]ast.Expression, len(params))
				for i, param := range params {
					bindings[param] = args[i]
				}
				total := uint64(0)
				for _, field := range decl.FieldOrder {
					substituted, ok := typechecker.SubstituteTypeAST(field.Value, bindings)
					if !ok {
						return 0, false
					}
					leaves, known := zeroLeaves(substituted, env)
					if !known {
						return 0, false
					}
					total = sum(total, leaves)
				}
				return total, true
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
					if !known && first.Payload != "" {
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
// type, a sum starts at its first variant, and an atomic cell is a new cell
// holding zero. Unknown shapes report no value (the caller keeps the
// declaration unbound rather than inventing one).
//
// This is the one routine for zero-initialized storage, with or without
// atomic cells: a record that holds a cell is built field by field like any
// other record, so its other fields have the zero of their own types, and
// every cell is its own object, so a storage path resolves to one identity
// (docs/spec/65-machine-memory.md section 1).
func zeroValue(typeExpr ast.Expression, env *object.Environment) (object.Object, bool) {
	switch t := typeExpr.(type) {
	case *ast.Identifier:
		switch t.Value {
		case "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "int", "uint", "ptr", "uptr", "byte", "rune":
			return &object.Integer{Value: 0}, true
		case "u128":
			return &object.U128{}, true
		case "f32":
			return &object.Float{Value: 0, Bits: 32}, true
		case "f64":
			return &object.Float{Value: 0, Bits: 64}, true
		case "f16", "bf16":
			return &object.Float{Value: 0, Bits: 16, Format: t.Value}, true
		case "f8e4m3", "f8e5m2":
			return &object.Float{Value: 0, Bits: 8, Format: t.Value}, true
		case "()":
			return NULL, true
		case "Bool":
			return FALSE, true
		}
		// A refined type's zero is its base's zero (the checker admits the
		// declaration only when the predicate holds at zero).
		if base, ok := env.GetRefinementBase(t.Value); ok {
			return zeroValue(base, env)
		}
		if decl, ok := env.GetRecordDecl(t.Value); ok {
			record := &object.Record{Fields: map[string]object.Object{}}
			for _, field := range decl.FieldOrder {
				record.Order = append(record.Order, field.Name)
				value, known := zeroValue(field.Value, env)
				if !known {
					return nil, false
				}
				record.Fields[field.Name] = value
			}
			return record, true
		}
		// A sum type's zero is its first variant, with a zero payload: tag
		// zero, which is what the backend's zero-initialized storage reads
		// (docs/spec/30-adts-patterns.md). A declared record holding a
		// protocol's state (its NameMonitor) starts there.
		if adt, ok := env.GetADTType(t.Value); ok && len(adt.Variants) > 0 && len(adt.TypeParams) == 0 {
			first := adt.Variants[0]
			value := &object.ADTValue{TypeName: t.Value, Variant: first.Name}
			if payloadType := variantPayloadType(first); payloadType != nil {
				payload, known := zeroValue(payloadType, env)
				if !known && first.Payload != "" {
					return nil, false
				}
				value.Value = payload
			}
			return value, true
		}
	case *ast.IndexExpression:
		// An atomic cell: `Atomic[T]` as a record field's type or an array's
		// element type (a named cell is declared in evalVariableDeclaration).
		if isAtomicTypeExpression(t) {
			return newAtomicCell(t), true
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
				record := &object.Record{Fields: map[string]object.Object{}}
				for _, field := range decl.FieldOrder {
					substituted, ok := typechecker.SubstituteTypeAST(field.Value, bindings)
					if !ok {
						return nil, false
					}
					value, known := zeroValue(substituted, env)
					if !known {
						return nil, false
					}
					record.Fields[field.Name] = value
				}
				return record, true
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
						payload, known := zeroValue(substituted, env)
						if !known && first.Payload != "" {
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
		if !fixed || count > ZeroValueLeaves {
			return nil, false
		}
		elements := make([]object.Object, count)
		for i := range elements {
			element, known := zeroValue(t.Left, env)
			if !known {
				return nil, false
			}
			elements[i] = element
		}
		return &object.Array{Elements: elements}, true
	}
	return nil, false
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
