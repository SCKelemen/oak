package repl

import (
	"maps"
	"slices"
	"strings"

	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/typechecker"
)

// display renders an evaluated value as a session prints it. The
// interpreter keeps an integer as 64 bits without its type, so the bits of
// an unsigned value above its signed range read as a negative number: a
// `u64` of all ones printed `-1`. The checked type says how the bits are
// read, at the top of a value and inside it, for an array's elements, a
// record's fields and a variant's payload. Everything else is spelled as the
// interpreter spells it: a float in the shortest digits that parse back to
// it, which is what the compiled program's `float_format` writes
// (stdlib/float.oak).
func display(val object.Object, typ typechecker.Type, checker *typechecker.TypeChecker, intSize, ptrSize int) string {
	d := displayer{checker: checker, intSize: intSize, ptrSize: ptrSize}
	return d.value(val, typ)
}

type displayer struct {
	checker          *typechecker.TypeChecker
	intSize, ptrSize int
}

func (d displayer) value(val object.Object, typ typechecker.Type) string {
	switch v := val.(type) {
	case *object.Integer:
		if bits := d.unsignedBits(typ); bits != 0 {
			return object.UnsignedDecimal(v.Value, bits)
		}
	case *object.Array:
		array, isArray := typ.(*typechecker.ArrayType)
		if !isArray || array.ElementType == nil {
			break
		}
		elements := make([]string, len(v.Elements))
		for i, element := range v.Elements {
			elements[i] = d.value(element, array.ElementType)
		}
		return "[" + strings.Join(elements, ", ") + "]"
	case *object.Record:
		fields := d.recordFields(typ)
		if fields == nil {
			break
		}
		// The interpreter's spelling of a record: its fields by name.
		parts := make([]string, 0, len(v.Fields))
		for _, name := range slices.Sorted(maps.Keys(v.Fields)) {
			parts = append(parts, name+": "+d.value(v.Fields[name], fields[name]))
		}
		return "{" + strings.Join(parts, ", ") + "}"
	case *object.ADTValue:
		if v.Value == nil || d.checker == nil {
			break
		}
		_, variants, _, known := d.checker.ADTVariantsOf(typ)
		if !known {
			break
		}
		for _, variant := range variants {
			if variant.Name == v.Variant && variant.Payload != nil {
				return v.TypeName + "." + v.Variant + "(" + d.value(v.Value, variant.Payload) + ")"
			}
		}
	}
	return val.Inspect()
}

// unsignedBits is the width of an unsigned integer type, and 0 for any
// other type. The machine-sized names have the session's data model
// (docs/spec/90-backend.md section 2a), and a foreign integer the width of
// the C type it names under that model (docs/spec/92-ffi.md section 2.4).
func (d displayer) unsignedBits(typ typechecker.Type) int {
	switch t := typ.(type) {
	case *typechecker.PrimitiveType:
		switch t.Name {
		case "u8", "byte":
			return 8
		case "u16":
			return 16
		case "u32", "rune":
			return 32
		case "u64":
			return 64
		case "u128":
			// A u128 that is still an Integer: a u64 that widened, whose
			// 64 bits are the value (object.UnsignedDecimal).
			return 64
		case "uint":
			return d.intSize
		case "uptr":
			return d.ptrSize
		}
	case *typechecker.CType:
		switch t.Name {
		case "UInt8", "Char":
			return 8
		case "UInt16":
			return 16
		case "UInt32", "UInt":
			return 32
		case "UInt64":
			return 64
		case "ULong", "Size":
			return d.ptrSize
		}
	}
	return 0
}

// recordFields is the type of each field of a record type, or nil for a
// type that is not one.
func (d displayer) recordFields(typ typechecker.Type) map[string]typechecker.Type {
	if record, isRecord := typ.(*typechecker.RecordType); isRecord {
		return record.Fields
	}
	return nil
}
