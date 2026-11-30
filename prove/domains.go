package prove

import (
	"fmt"
	"math"

	"github.com/SCKelemen/oak/ast"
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
	if typ == nil {
		return 0, "the finite domain type does not resolve"
	}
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
	case *typechecker.UnitType:
		return 1, ""
	case *typechecker.BoolType:
		return 2, ""
	case *typechecker.PrimitiveType:
		low, high, ok := enumerableInteger(t.Name)
		if !ok {
			return 0, fmt.Sprintf("%s is not a finite scalar, enum, or record type", typ.String())
		}
		if t.Refinement == "" {
			return high - low + 1, ""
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
			n := int64(1)
			if variant.Payload != nil {
				var detail string
				n, detail = d.size(variant.Payload)
				if detail != "" {
					return 0, fmt.Sprintf("%s.%s: payload: %s", t.Name, variant.Name, detail)
				}
			}
			if total > math.MaxInt64-n {
				return 0, "the domain exceeds the representable case count"
			}
			total += n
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

// admits evaluates a refinement predicate in scope, whose evaluation counts
// in nans the uses that read which NaN an operation yielded. Code with no
// rule for an operation's NaN stops by its representation (object.SomeNaN:
// an identity comparison, an unchecked assertion to a Float); that is
// counted as an observation, as the exhaustive rung counts it
// (applyTracked), and any other panic is not swallowed: the one
// definition of such a stop is evaluator.GuardSomeNaN.
func admits(predicate ast.Expression, scope *object.Environment, nans *object.NaNs) object.Object {
	result, _ := evaluator.GuardSomeNaN(nans, func() object.Object {
		return evaluator.Eval(predicate, scope)
	})
	return result
}

// domain is the finite set of values a parameter type ranges over.
type domain struct {
	name   string
	values []object.Object
}

func (d *finiteDomains) values(typ typechecker.Type) ([]object.Object, string) {
	switch t := typ.(type) {
	case *typechecker.UnitType:
		return []object.Object{evaluator.NULL}, ""
	case *typechecker.BoolType:
		return []object.Object{evaluator.Bool(false), evaluator.Bool(true)}, ""
	case *typechecker.PrimitiveType:
		low, high, ok := enumerableInteger(t.Name)
		if !ok {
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
		// Membership is decided by the interpreter, whose NaN for an
		// operation is one choice of the many the language allows
		// (docs/spec/20-types.md section 11.3.3). The predicate runs under
		// a record of its own (evaluator/nan_observation.go), and one that
		// reads which NaN an operation yielded has no single set of
		// members: the domain is not enumerated, and the theorem is left
		// to a rung that models every NaN.
		scope := object.NewEnclosedEnvironment(d.env)
		defer object.ReleaseEnvironment(scope)
		nans := &object.NaNs{}
		scope.SetEvaluation(object.Evaluation{NaNs: nans})
		var values []object.Object
		for n := low; n <= high; n++ {
			v := &object.Integer{Value: n}
			scope.Set("value", v)
			result := admits(predicate, scope, nans)
			if nans.Observed() != 0 {
				return nil, fmt.Sprintf("refinement %s at %d reads which NaN an operation yields: its sign, quiet bit, and payload are the implementation's (docs/spec/20-types.md section 11.3.3)", t.Refinement, n)
			}
			switch result := result.(type) {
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
			if variant.Payload == nil {
				values = append(values, &object.ADTValue{TypeName: t.Name, Variant: variant.Name})
				continue
			}
			payloads, reason := d.values(variant.Payload)
			if reason != "" {
				return nil, fmt.Sprintf("%s.%s: payload: %s", t.Name, variant.Name, reason)
			}
			for _, payload := range payloads {
				values = append(values, &object.ADTValue{TypeName: t.Name, Variant: variant.Name, Value: payload})
			}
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
		// The last field varies fastest. Each rank produces one complete
		// record with the same physical field order as a source value.
		// Oak.SolverDomain.record_rank proves each quotient and remainder
		// is in range and that they uniquely reconstruct the original rank.
		domains := make([][]object.Object, len(order))
		for i, field := range order {
			values, detail := d.values(fields[field])
			if detail != "" {
				return nil, fmt.Sprintf("field %s: %s", field, detail)
			}
			domains[i] = values
		}
		values := make([]object.Object, size)
		for rank := range values {
			record := &object.Record{Fields: make(map[string]object.Object, len(order)), Order: order}
			remaining := rank
			for i := len(order) - 1; i >= 0; i-- {
				domain := domains[i]
				record.Fields[order[i]] = domain[remaining%len(domain)]
				remaining /= len(domain)
			}
			values[rank] = record
		}
		return values, ""
	}
	return nil, fmt.Sprintf("%s is not a finite scalar, enum, or record type", typ.String())
}

// valueAt decodes one action in the same source order used by values.
// Only scalar refinements need a membership table. A product uses space
// proportional to its fields even if its cardinality is in the billions.
func (d *finiteDomains) valueAt(typ typechecker.Type, rank int64) (object.Object, string) {
	size, why := d.size(typ)
	if why != "" {
		return nil, why
	}
	if rank < 0 || rank >= size {
		return nil, fmt.Sprintf("rank %d outside domain of size %d", rank, size)
	}
	switch t := typ.(type) {
	case *typechecker.UnitType:
		return evaluator.NULL, ""
	case *typechecker.BoolType:
		return evaluator.Bool(rank == 1), ""
	case *typechecker.PrimitiveType:
		if t.Refinement != "" {
			// size populated and checked this exact membership table.
			return d.refined[t.Refinement][rank], ""
		}
		low, _, _ := enumerableInteger(t.Name)
		return &object.Integer{Value: low + rank}, ""
	case *typechecker.ADTType:
		variants, _ := d.tc.ADTVariants(t.Name)
		for _, variant := range variants {
			n := int64(1)
			if variant.Payload != nil {
				n, _ = d.size(variant.Payload)
			}
			if rank < n {
				v := &object.ADTValue{TypeName: t.Name, Variant: variant.Name}
				if variant.Payload != nil {
					v.Value, why = d.valueAt(variant.Payload, rank)
				}
				return v, why
			}
			rank -= n
		}
	case *typechecker.RecordType:
		order, fields, _ := d.tc.RecordFields(t.Name)
		v := &object.Record{Fields: make(map[string]object.Object, len(order)), Order: order}
		for i := len(order) - 1; i >= 0; i-- {
			field := order[i]
			// The checked product is positive, so every factor is positive.
			n, _ := d.size(fields[field])
			v.Fields[field], why = d.valueAt(fields[field], rank%n)
			if why != "" {
				return nil, why
			}
			rank /= n
		}
		return v, ""
	}
	return nil, fmt.Sprintf("no value at rank %d for %s", rank, typ)
}

func enumerableInteger(name string) (int64, int64, bool) {
	switch name {
	case "u8":
		return 0, math.MaxUint8, true
	case "i8":
		return math.MinInt8, math.MaxInt8, true
	case "u16":
		return 0, math.MaxUint16, true
	case "i16":
		return math.MinInt16, math.MaxInt16, true
	}
	return 0, 0, false
}

func integers(low, high int64) []object.Object {
	values := make([]object.Object, 0, high-low+1)
	for v := low; v <= high; v++ {
		values = append(values, &object.Integer{Value: v})
	}
	return values
}
