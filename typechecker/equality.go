package typechecker

import (
	"fmt"
	"sort"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// Equality (docs/spec/30-adts-patterns.md §14, docs/spec/40-records.md §16).
// `==` and `!=` are defined on the operand types §14.1 lists and on no
// other. Machine integers and floats are compared by the operator itself
// (checkInfixExpression); every other operand type comes here.
//
// Sum-type and record values compare structurally: the variant tags, then
// the payloads; the fields in declaration order. The checker admits the
// comparison when every part has an equality of its own — machine integers,
// `Bool`, `f32`/`f64` (IEEE, so NaN differs from itself), strings, nested
// named sum types and records, owned arrays of integers or `Bool` — and
// records the aggregate's name at the operator so the C backend emits that
// type's equality function; the interpreter compares the same way. An owned
// array of integers or `Bool` compares element by element, and the checker
// records its type at the operator for the same reason.
//
// Everything else that the C compiler refused, or that the specification
// refuses, is refused here (`OAK-T0601`) rather than compared by identity
// or by bits: views and spans, anonymous record shapes, storage floats,
// generic instantiations, arrays of anything else, unit operands, vectors,
// foreign function pointers. Two operand types are left as they were,
// compared by the backend's own operator, until the specification decides
// them: function values and register handles (operandEqualityReason).

// CodeEqualityUndefined reports `==`/`!=` on a type without an equality.
const CodeEqualityUndefined = "OAK-T0601"

// EqualityVariant is one variant of a sum type as the backend's equality
// function sees it: the name and the payload type, nil when there is none.
type EqualityVariant struct {
	Name    string
	Payload Type
}

// checkAggregateEquality admits or refuses `==`/`!=` at operands of type
// typ, which is neither a machine integer nor a float, and records what the
// backend calls a function for: the named aggregate, the string, or the
// owned array.
func (tc *TypeChecker) checkAggregateEquality(expr *ast.InfixExpression, typ Type) bool {
	if reason := tc.operandEqualityReason(typ); reason != "" {
		tc.addTypeDiagnostic(expr, CodeEqualityUndefined,
			fmt.Sprintf("operator %s is not defined on %s: %s", expr.Operator, tc.equalitySpelling(typ), reason))
		return false
	}
	if array, isArray := typ.(*ArrayType); isArray {
		if tc.equalityArrays == nil {
			tc.equalityArrays = map[tokenKey]*ArrayType{}
		}
		tc.equalityArrays[positionKey(expr.Token)] = array
		return true
	}
	if name, isAggregate := aggregateName(typ); isAggregate {
		if tc.equalityTypes == nil {
			tc.equalityTypes = map[tokenKey]string{}
		}
		tc.equalityTypes[positionKey(expr.Token)] = name
	}
	return true
}

// EqualityType reports the named aggregate an `==`/`!=` at tok compares.
func (tc *TypeChecker) EqualityType(tok token.Token) (string, bool) {
	name, ok := tc.equalityTypes[positionKey(tok)]
	return name, ok
}

// EqualityArray reports the owned array type an `==`/`!=` at tok compares
// element by element.
func (tc *TypeChecker) EqualityArray(tok token.Token) (*ArrayType, bool) {
	array, ok := tc.equalityArrays[positionKey(tok)]
	return array, ok
}

// EqualityArrays lists the owned array types the program compares with
// `==`/`!=` directly, one of each, ordered by spelling, so the backend
// places each equality function at file scope ahead of the bodies that
// call it. An array a sum type or record holds needs no entry: its
// function is emitted with the aggregate's.
func (tc *TypeChecker) EqualityArrays() []*ArrayType {
	bySpelling := map[string]*ArrayType{}
	for _, array := range tc.equalityArrays {
		bySpelling[array.String()] = array
	}
	spellings := make([]string, 0, len(bySpelling))
	for spelling := range bySpelling {
		spellings = append(spellings, spelling)
	}
	sort.Strings(spellings)
	arrays := make([]*ArrayType, 0, len(spellings))
	for _, spelling := range spellings {
		arrays = append(arrays, bySpelling[spelling])
	}
	return arrays
}

func aggregateName(typ Type) (string, bool) {
	switch t := typ.(type) {
	case *ADTType:
		return t.Name, true
	case *NarrowedADTVariantType:
		return t.ADTName, true
	case *RecordType:
		if t.Name != "" {
			return t.Name, true
		}
	case *StringType:
		// Strings compare by their bytes (docs/spec/70-strings.md): one
		// helper, named like an aggregate's.
		return "string", true
	}
	return "", false
}

// operandEqualityReason is equalityReason for the operands of an `==` or
// `!=` themselves. Some kinds differ from a payload or a field. A unit
// operand has one value, so there is nothing to compare, where a unit
// payload simply takes no part. A `c.*` value is a C scalar or pointer and
// compares as C compares it (docs/spec/92-ffi.md §2.1 withholds arithmetic
// and ordering, not equality), though it is not among the payload and
// field types. An open type is checked at its instantiation. An operand of
// type `never` yields no value (docs/spec/20-types.md §2), so the
// comparison is never made.
//
// A function value and a register handle (docs/spec/96-aarch64-mmio.md)
// are admitted because they were before this decision existed, and they
// build and run: the backends compare the two values with their own
// operator, and the interpreter compares function values by identity.
// Neither is a rule of the language. docs/spec/30-adts-patterns.md §14.1
// records both as undecided, so this function does not decide them either
// way.
func (tc *TypeChecker) operandEqualityReason(typ Type) string {
	switch typ.(type) {
	case *UnitType:
		return "() has one value, so there is nothing to compare"
	case *CType, *TypeVar, *NeverType:
		return ""
	case *FunctionType, *MmioRegisterType:
		return ""
	}
	return tc.equalityReason(typ, map[string]bool{})
}

// equalitySpelling spells a type in an equality diagnostic: an instance of
// a record template as its application, Box[u8], where the type itself
// prints its symbol, Box_u8.
func (tc *TypeChecker) equalitySpelling(typ Type) string {
	if record, isRecord := typ.(*RecordType); isRecord && record.Name != "" {
		if inst, isInstance := tc.recordInstantiationArgs[record.Name]; isInstance {
			return (&GenericType{Name: inst.Template, TypeArgs: inst.Args}).String()
		}
	}
	return typ.String()
}

// genericEqualityReason is why an instantiation of a generic sum type or
// record has no equality (docs/spec/30-adts-patterns.md §14).
func genericEqualityReason(spelling string) string {
	return fmt.Sprintf("%s is a generic instantiation; equality is defined on concrete sum types and records", spelling)
}

// equalityReason is empty when typ has an equality as a payload, a field
// or an operand, else why it has none.
func (tc *TypeChecker) equalityReason(typ Type, visiting map[string]bool) string {
	switch t := typ.(type) {
	case *BoolType, *UnitType, *StringType:
		return ""
	case *PrimitiveType:
		if IsStorageFloatName(t.Name) {
			return fmt.Sprintf("%s is a storage format; widen it before comparing", t.Name)
		}
		return ""
	case *NarrowedADTVariantType:
		if len(t.TypeArgs) != 0 {
			return genericEqualityReason((&GenericType{Name: t.ADTName, TypeArgs: t.TypeArgs}).String())
		}
		return tc.equalityReason(&ADTType{Name: t.ADTName}, visiting)
	case *GenericType:
		return genericEqualityReason(t.String())
	case *ADTType:
		if visiting[t.Name] {
			return ""
		}
		visiting[t.Name] = true
		variants, ok := tc.ADTVariants(t.Name)
		if !ok {
			return fmt.Sprintf("%s is generic or unknown; equality is defined on concrete sum types", t.Name)
		}
		for _, variant := range variants {
			if variant.Payload == nil {
				continue
			}
			if reason := tc.equalityReason(variant.Payload, visiting); reason != "" {
				return fmt.Sprintf("variant %s: %s", variant.Name, reason)
			}
		}
		return ""
	case *RecordType:
		if t.Name == "" {
			return "an anonymous record shape has no equality; declare it as a struct"
		}
		if _, isInstance := tc.recordInstantiationArgs[t.Name]; isInstance {
			return genericEqualityReason(tc.equalitySpelling(t))
		}
		if visiting[t.Name] {
			return ""
		}
		visiting[t.Name] = true
		order, fields, ok := tc.RecordFields(t.Name)
		if !ok {
			return fmt.Sprintf("%s is not a declared record", t.Name)
		}
		for _, field := range order {
			if reason := tc.equalityReason(fields[field], visiting); reason != "" {
				return fmt.Sprintf("field %s: %s", field, reason)
			}
		}
		return ""
	case *ArrayType:
		if t.IsSlice || t.IsSpan {
			return "a view or span is a borrow, with no equality of its own; compare the elements"
		}
		switch e := t.ElementType.(type) {
		case *BoolType:
			return ""
		case *PrimitiveType:
			if IsFloatName(e.Name) {
				return "arrays of floats have no equality; compare the elements"
			}
			if IsStorageFloatName(e.Name) {
				return fmt.Sprintf("%s is a storage format; widen the elements before comparing them", e.Name)
			}
			return ""
		}
		return "arrays compare element by element only over integers and Bool"
	case *FunctionType:
		return "a function value has no equality as a field or a payload"
	case *FieldAccessorType:
		return "a field accessor is a value only where a function type selects its record; bind it to one first"
	case *CFnType:
		// docs/spec/92-ffi.md §2.10.1: a foreign function pointer is not an
		// Oak function value and cannot be compared.
		return "a foreign function pointer cannot be compared"
	}
	return fmt.Sprintf("%s has no equality", typ.String())
}

// ADTVariants lists a concrete sum type's variants with their payload
// types, for the backend's equality function.
func (tc *TypeChecker) ADTVariants(name string) ([]EqualityVariant, bool) {
	adt, ok := tc.adtTypes[name]
	if !ok || len(adt.TypeParams) != 0 {
		return nil, false
	}
	var out []EqualityVariant
	for _, variant := range adt.Variants {
		item := EqualityVariant{Name: variant.Name}
		if variant.Payload != "" {
			item.Payload = tc.variantPayloadType(&ADTType{Name: name}, variant)
			if item.Payload == nil {
				return nil, false
			}
		}
		out = append(out, item)
	}
	return out, true
}

// ADTVariantsOf lists the variants of a concrete sum type, or of one concrete
// instantiation of a generic sum type, with payload types substituted.
// indexed reports a constructor with an indexed (GADT) result, whose
// representation the caller must not invent. Constructor literals are
// metadata, never discriminants (docs/spec/30-adts-patterns.md sections 10
// and 11), so they do not affect the answer.
func (tc *TypeChecker) ADTVariantsOf(typ Type) (name string, variants []EqualityVariant, indexed bool, ok bool) {
	adtName, _, args, isADT := adtInstantiation(typ)
	if !isADT {
		return "", nil, false, false
	}
	adt, exists := tc.adtTypes[adtName]
	if !exists || len(adt.TypeParams) != len(args) {
		return "", nil, false, false
	}
	parent := typ
	if narrowed, isNarrowed := typ.(*NarrowedADTVariantType); isNarrowed {
		parent = &GenericType{Name: narrowed.ADTName, TypeArgs: narrowed.TypeArgs}
		if len(narrowed.TypeArgs) == 0 {
			parent = &ADTType{Name: narrowed.ADTName}
		}
	}
	for _, variant := range adt.Variants {
		item := EqualityVariant{Name: variant.Name}
		// An ordinary constructor returns the ADT applied to its own type
		// parameters; anything else is an indexed (GADT) result.
		own := variant.ResultName == adtName && len(variant.ResultIndices) == len(adt.TypeParams)
		for i := 0; own && i < len(variant.ResultIndices); i++ {
			own = variant.ResultIndices[i] == adt.TypeParams[i]
		}
		if !own {
			indexed = true
		}
		if variant.Payload != "" {
			item.Payload = tc.variantPayloadType(parent, variant)
			if item.Payload == nil {
				return "", nil, false, false
			}
		}
		variants = append(variants, item)
	}
	return adtName, variants, indexed, true
}

// RecordFields lists a declared record's fields in declaration order, for
// the backend's equality function.
func (tc *TypeChecker) RecordFields(name string) ([]string, map[string]Type, bool) {
	scheme, ok := tc.env.Get(name)
	if !ok || scheme == nil {
		return nil, nil, false
	}
	record, isRecord := scheme.Type.(*RecordType)
	if !isRecord || len(record.Order) != len(record.Fields) {
		return nil, nil, false
	}
	return record.Order, record.Fields, true
}

// HasNaturalStructLayout reports whether a named struct uses declaration order
// and natural alignment throughout its own fields.
func (tc *TypeChecker) HasNaturalStructLayout(name string) bool {
	shape, ok := tc.recordDeclaration(name)
	if !ok || shape.Layout != nil || shape.Token.TokenKind != token.STRUCT {
		return false
	}
	for _, field := range shape.FieldOrder {
		if field.Align != 0 {
			return false
		}
	}
	return true
}

// ScalarViewLayout gives the interpreter the checked physical field order
// and the u32 extent multiplier for this view_as call.
func (tc *TypeChecker) ScalarViewLayout(call *ast.InvocationExpression) ([]string, int64) {
	cast, ok := tc.ReinterpretationAt(call.Token)
	if !ok || len(call.Arguments) != 1 {
		return nil, 0
	}
	view, ok := tc.env.CheckedExpressionType(call.Arguments[0]).(*ArrayType)
	if !ok || !view.IsSlice {
		return nil, 0
	}
	record, ok := view.ElementType.(*RecordType)
	if !ok {
		return nil, 0
	}
	return record.Order, cast.Factor
}

// EqualityTypes lists the named aggregates whose equality functions the
// program needs: every type an `==`/`!=` compares, closed under the
// aggregates nested in their payloads and fields.
func (tc *TypeChecker) EqualityTypes() map[string]bool {
	needed := map[string]bool{}
	var visit func(typ Type)
	visit = func(typ Type) {
		switch t := typ.(type) {
		case *StringType:
			needed["string"] = true
		case *NarrowedADTVariantType:
			visit(&ADTType{Name: t.ADTName})
		case *ADTType:
			if needed[t.Name] {
				return
			}
			needed[t.Name] = true
			if variants, ok := tc.ADTVariants(t.Name); ok {
				for _, variant := range variants {
					if variant.Payload != nil {
						visit(variant.Payload)
					}
				}
			}
		case *RecordType:
			if t.Name == "" || needed[t.Name] {
				return
			}
			needed[t.Name] = true
			if order, fields, ok := tc.RecordFields(t.Name); ok {
				for _, field := range order {
					visit(fields[field])
				}
			}
		}
	}
	for _, name := range tc.equalityTypes {
		if name == "string" {
			needed[name] = true
		} else if _, isADT := tc.adtTypes[name]; isADT {
			visit(&ADTType{Name: name})
		} else {
			visit(&RecordType{Name: name})
		}
	}
	return needed
}
