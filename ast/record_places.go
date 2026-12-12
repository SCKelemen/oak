package ast

import (
	"iter"
	"reflect"
)

// A walk is at the value of a record literal's field once
// (docs/spec/90-backend.md section 17a).
//
// A walk by reflection goes through the fields of a node as the node
// declares them. A record literal declares the value of each of its fields
// twice, in Fields and in FieldOrder, and the tree holds one node for both
// (SplitFields). A walk that goes through both is at a field's value
// twice, at a value nested in it four times, and at one nested n deep 2^n
// times: the time of every such walk doubled with each level of nesting,
// and a walk that counts what it finds counted it twice.
//
// The two functions of this file are what such a walk asks at field i of
// a struct v it has reached, so that it is at each value once. Which one
// depends on how the walk reads a map:
//
//   - In the order of the keys, which is the same from run to run. The
//     walk is first at a literal's fields by their names, and what it does
//     in that order stays as it is: it goes through the map as before, and
//     OrderedPlaces gives it the written order without the values the map
//     holds.
//   - In Go's own order, which is another from run to run. Nothing that is
//     the same from run to run can rest on that visit; the one through the
//     written order is the one that is. MapRepeatsOrder tells the walk that
//     the map holds nothing the order does not, and the walk leaves the map
//     out.
//
// Either way a literal whose two views do not hold one node for a field,
// or that has a field in one view alone, is walked as it was: through
// both, so that nothing a view holds is left out.

var (
	recordLiteralReflectType = reflect.TypeOf(RecordLiteral{})
	recordFieldReflectType   = reflect.TypeOf(RecordField{})

	recordFieldsIndex = fieldIndex(recordLiteralReflectType, "Fields")
	recordOrderIndex  = fieldIndex(recordLiteralReflectType, "FieldOrder")
	recordValueIndex  = fieldIndex(recordFieldReflectType, "Value")
)

func fieldIndex(typ reflect.Type, name string) int {
	field, found := typ.FieldByName(name)
	if !found || len(field.Index) != 1 {
		panic("ast: " + typ.Name() + " has no field " + name)
	}
	return field.Index[0]
}

// MapRepeatsOrder reports whether field i of the struct v is the map of a
// record literal that holds nothing the literal's written order does not:
// each field of the map stands in the order, once, as the same node. A walk
// that goes on through the order is then at every value of the literal
// there, and need not go through the map.
//
// It is false for a literal built with the map alone, for one that has a
// field only in the map, for one whose order repeats a name, and for one
// that holds two nodes for a field.
func MapRepeatsOrder(v reflect.Value, i int) bool {
	if i != recordFieldsIndex || v.Type() != recordLiteralReflectType {
		return false
	}
	fields, order, read := recordViews(v)
	if !read || len(fields) == 0 || len(order) < len(fields) {
		return false
	}
	held := 0
	for j := range order {
		mapped, has := fields[order[j].Name]
		if !has {
			continue
		}
		if !sameNode(mapped, order[j].Value) {
			return false
		}
		held++
	}
	// As many entries of the order as the map has fields, each the map's
	// node: they are the map's fields unless the order names one twice.
	return held == len(fields) && !repeatsName(order)
}

// OrderedPlaces returns, where field i of the struct v is the written
// order of a record literal, the places of that order a walk goes through
// when it goes through the literal's map as well: every field of each
// entry in turn, but the value the map holds as the same node, which the
// walk is at there. The second result is false where v is no record
// literal or i is not its order.
func OrderedPlaces(v reflect.Value, i int) (iter.Seq[reflect.Value], bool) {
	if i != recordOrderIndex || v.Type() != recordLiteralReflectType {
		return nil, false
	}
	return func(yield func(reflect.Value) bool) {
		fields, order, read := recordViews(v)
		entries := v.Field(recordOrderIndex)
		for j := 0; j < entries.Len(); j++ {
			entry := entries.Index(j)
			once := false
			if read {
				mapped, has := fields[order[j].Name]
				once = has && sameNode(mapped, order[j].Value)
			}
			for k := 0; k < entry.NumField(); k++ {
				if once && k == recordValueIndex {
					continue
				}
				if !yield(entry.Field(k)) {
					return
				}
			}
		}
	}, true
}

// HeldOnce reports whether the value of the i-th field in written order is
// the node the map holds under the field's name: a reader that has been at
// the map's values has been at this one.
func (rl *RecordLiteral) HeldOnce(i int) bool {
	mapped, has := rl.Fields[rl.FieldOrder[i].Name]
	return has && sameNode(mapped, rl.FieldOrder[i].Value)
}

// recordViews reads the two views of the record literal v as they are,
// without copying either.
func recordViews(v reflect.Value) (map[string]Expression, []RecordField, bool) {
	fields, order := v.Field(recordFieldsIndex), v.Field(recordOrderIndex)
	if !fields.CanInterface() || !order.CanInterface() {
		return nil, nil, false
	}
	return fields.Interface().(map[string]Expression), order.Interface().([]RecordField), true
}

// sameNode reports whether two expressions are one node: the same pointer
// of the same type. A node held by value is never the same as another, and
// comparing two of them is not always defined.
func sameNode(a, b Expression) bool {
	if a == nil || b == nil {
		return a == nil && b == nil
	}
	x, y := reflect.ValueOf(a), reflect.ValueOf(b)
	return x.Kind() == reflect.Pointer && y.Kind() == reflect.Pointer && x.Type() == y.Type() && x.Pointer() == y.Pointer()
}

// repeatsName reports whether the written order names a field twice. The
// parser makes no such literal (AddField); one built by hand may be one.
func repeatsName(order []RecordField) bool {
	if len(order) <= 16 {
		for i := 1; i < len(order); i++ {
			for j := 0; j < i; j++ {
				if order[i].Name == order[j].Name {
					return true
				}
			}
		}
		return false
	}
	seen := make(map[string]struct{}, len(order))
	for i := range order {
		if _, twice := seen[order[i].Name]; twice {
			return true
		}
		seen[order[i].Name] = struct{}{}
	}
	return false
}
