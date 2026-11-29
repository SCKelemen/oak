package prove

import (
	"fmt"
	"math"

	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/typechecker"
)

// A finite domain is sized before any product is materialized. Membership
// checks for a refinement are shared during sequential preparation of the
// theorems in one checked program. Workers read the resulting values. The bound on the final number of cases remains with the caller.
type finiteDomains struct {
	tc      *typechecker.TypeChecker
	env     *object.Environment
	refined map[string][]object.Object
	sizes   map[string]int64 // -1 while visiting a named aggregate
}

func newFiniteDomains(tc *typechecker.TypeChecker, env *object.Environment) *finiteDomains {
	return &finiteDomains{tc: tc, env: env, refined: make(map[string][]object.Object), sizes: make(map[string]int64)}
}

func (d *finiteDomains) size(typ typechecker.Type) (size int64, reason string) {
	// A recursive product or sum is outside this enumerator.
	var name string
	switch t := typ.(type) {
	case *typechecker.RecordType:
		name = t.Name
	case *typechecker.ADTType:
		name = t.Name
	}
	if name != "" {
		if count, known := d.sizes[name]; known {
			if count < 0 {
				return 0, fmt.Sprintf("%s is recursive", name)
			}
			return count, ""
		}
		d.sizes[name] = -1
		defer func() {
			if reason == "" {
				d.sizes[name] = size
			} else {
				delete(d.sizes, name)
			}
		}()
	}
	switch t := typ.(type) {
	case *typechecker.BoolType:
		return 2, ""
	case *typechecker.PrimitiveType:
		var base int64
		switch t.Name {
		case "u8", "i8":
			base = 256
		case "u16", "i16":
			base = 65536
		default:
			return 0, fmt.Sprintf("%s is not a finite scalar, enum, or record type", typ.String())
		}
		if t.Refinement == "" {
			return base, ""
		}
		values, reason := d.values(typ)
		if reason != "" {
			return 0, reason
		}
		return int64(len(values)), ""
	case *typechecker.ADTType:
		variants, ok := d.tc.ADTVariants(t.Name)
		if !ok {
			return 0, fmt.Sprintf("%s is generic or unknown", t.Name)
		}
		var total int64
		for _, variant := range variants {
			if variant.Payload != nil {
				if _, isUnit := variant.Payload.(*typechecker.UnitType); !isUnit {
					n, reason := d.size(variant.Payload)
					if reason != "" {
						return 0, fmt.Sprintf("%s.%s: payload: %s", t.Name, variant.Name, reason)
					}
					if total > math.MaxInt64-n {
						return 0, "the domain exceeds the representable case count"
					}
					total += n
					continue
				}
			}
			if total == math.MaxInt64 {
				return 0, "the domain exceeds the representable case count"
			}
			total++
		}
		return total, ""
	case *typechecker.RecordType:
		if t.Name == "" {
			return 0, "an anonymous record shape is not enumerated"
		}
		order, fields, ok := d.tc.RecordFields(t.Name)
		if !ok {
			return 0, fmt.Sprintf("%s is not a declared record", t.Name)
		}
		total := int64(1)
		var incomplete string
		for _, field := range order {
			n, detail := d.size(fields[field])
			if detail == "" && n == 0 {
				return 0, ""
			}
			if incomplete != "" {
				continue
			}
			switch {
			case detail != "":
				incomplete = fmt.Sprintf("field %s: %s", field, detail)
			case total > math.MaxInt64/n:
				incomplete = "the domain exceeds the representable case count"
			default:
				total *= n
			}
		}
		if incomplete != "" {
			return 0, incomplete
		}
		return total, ""
	}
	return 0, fmt.Sprintf("%s is not a finite scalar, enum, or record type", typ.String())
}

// domain is the finite set of values a parameter type ranges over.
type domain struct {
	name   string
	values []object.Object
}

func (d *finiteDomains) values(typ typechecker.Type) ([]object.Object, string) {
	switch t := typ.(type) {
	case *typechecker.BoolType:
		return []object.Object{evaluator.Bool(false), evaluator.Bool(true)}, ""
	case *typechecker.PrimitiveType:
		var low, high int64
		switch t.Name {
		case "u8":
			high = 255
		case "i8":
			low, high = -128, 127
		case "u16":
			high = 65535
		case "i16":
			low, high = -32768, 32767
		default:
			return nil, fmt.Sprintf("%s is not a finite scalar, enum, or record type", typ.String())
		}
		if t.Refinement == "" {
			return integers(low, high), ""
		}
		if values, ok := d.refined[t.Refinement]; ok {
			return values, ""
		}
		_, predicate, found := d.tc.Refinement(t.Refinement)
		if !found {
			return nil, fmt.Sprintf("refinement %s is unknown", t.Refinement)
		}
		scope := object.NewEnclosedEnvironment(d.env)
		defer object.ReleaseEnvironment(scope)
		var values []object.Object
		for n := low; n <= high; n++ {
			v := &object.Integer{Value: n}
			scope.Set("value", v)
			switch result := evaluator.Eval(predicate, scope).(type) {
			case *object.Boolean:
				if result.Value {
					values = append(values, v)
				}
			case *object.Error:
				return nil, fmt.Sprintf("refinement %s at %d: %s", t.Refinement, n, result.Message)
			default:
				return nil, fmt.Sprintf("refinement %s at %d did not return Bool", t.Refinement, n)
			}
		}
		d.refined[t.Refinement] = values
		return values, ""
	case *typechecker.ADTType:
		variants, ok := d.tc.ADTVariants(t.Name)
		if !ok {
			return nil, fmt.Sprintf("%s is generic or unknown", t.Name)
		}
		// Every variant, and for a variant with a payload every payload
		// value: a protocol's steps with their scalar payloads enumerate.
		var values []object.Object
		for _, variant := range variants {
			if variant.Payload != nil {
				if _, isUnit := variant.Payload.(*typechecker.UnitType); !isUnit {
					payloads, reason := d.values(variant.Payload)
					if reason != "" {
						return nil, fmt.Sprintf("%s.%s: payload: %s", t.Name, variant.Name, reason)
					}
					for _, payload := range payloads {
						values = append(values, &object.ADTValue{TypeName: t.Name, Variant: variant.Name, Value: payload})
					}
					continue
				}
			}
			values = append(values, &object.ADTValue{TypeName: t.Name, Variant: variant.Name})
		}
		return values, ""
	case *typechecker.RecordType:
		if t.Name == "" {
			return nil, "an anonymous record shape is not enumerated"
		}
		order, fields, ok := d.tc.RecordFields(t.Name)
		if !ok {
			return nil, fmt.Sprintf("%s is not a declared record", t.Name)
		}
		size, reason := d.size(typ)
		if reason != "" || size == 0 {
			return nil, reason
		}
		// The product of the field domains, one record per tuple.
		values := []object.Object{&object.Record{Fields: map[string]object.Object{}}}
		for _, field := range order {
			fieldValues, reason := d.values(fields[field])
			if reason != "" {
				return nil, fmt.Sprintf("field %s: %s", field, reason)
			}
			var next []object.Object
			for _, partial := range values {
				for _, value := range fieldValues {
					record := &object.Record{Fields: map[string]object.Object{}}
					for k, v := range partial.(*object.Record).Fields {
						record.Fields[k] = v
					}
					record.Fields[field] = value
					next = append(next, record)
				}
			}
			values = next
		}
		return values, ""
	}
	return nil, fmt.Sprintf("%s is not a finite scalar, enum, or record type", typ.String())
}

func integers(low, high int64) []object.Object {
	values := make([]object.Object, 0, high-low+1)
	for v := low; v <= high; v++ {
		values = append(values, &object.Integer{Value: v})
	}
	return values
}
