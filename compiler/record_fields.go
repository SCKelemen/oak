package compiler

import (
	"reflect"

	"github.com/SCKelemen/oak/ast"
)

// A field of a record literal is one node (docs/spec/90-backend.md section
// 17a).
//
// A record literal holds the value of each field in two views: FieldOrder,
// the fields as they were written, and Fields, the map a lookup by name
// reads. The parser gives both the node it parsed. The checker types the
// node the map holds, the lowering builds the literal a backend is handed
// from it, and the interpreter evaluates it (ast.RecordLiteral.FieldValues);
// the borrow checker, the analyses behind the checker and most walks that
// know the literal's shape read the node the order holds. So the two are
// one node, or a stage reads syntax that another one changed or that the
// checker never saw.
//
// Two things made them two. A copy of the tree copied each view by itself.
// And a walk that puts another value in a place visited the map's place and
// the order's place apart, and made a replacement for each. This file is
// what the copier and those walks share: a copy's two views are given one
// copy of a field's value, and a replacement is made once, in the map's
// place, and stands in both.
//
// The rule is held where each stage hands the tree on
// (compiler/record_fields_test.go, compiler/stages.go).

var (
	recordLiteralType = reflect.TypeOf(ast.RecordLiteral{})
	recordFieldType   = reflect.TypeOf(ast.RecordField{})
)

// recordFieldsIndex and recordOrderIndex are the two views among the fields
// of ast.RecordLiteral, and recordValueIndex a field's value among those of
// ast.RecordField. A walk goes through the fields of a node in the order
// the node declares them, so it is through the map before it comes to the
// order, which is what the walks of this file rest on.
var recordFieldsIndex, recordOrderIndex, recordValueIndex = func() (fields, order, value int) {
	byName := func(typ reflect.Type, name string) int {
		field, found := typ.FieldByName(name)
		if !found || len(field.Index) != 1 {
			panic("compiler: ast." + typ.Name() + " has no field " + name)
		}
		return field.Index[0]
	}
	fields, order = byName(recordLiteralType, "Fields"), byName(recordLiteralType, "FieldOrder")
	if fields > order {
		panic("compiler: ast.RecordLiteral declares FieldOrder before Fields")
	}
	return fields, order, byName(recordFieldType, "Value")
}()

// recordLiteralAt returns the record literal a walk has reached as a
// struct, when the struct is one and can be written through.
func recordLiteralAt(v reflect.Value) (*ast.RecordLiteral, bool) {
	if v.Type() != recordLiteralType || !v.CanAddr() {
		return nil, false
	}
	return v.Addr().Interface().(*ast.RecordLiteral), true
}

// cloneRecordFields gives a record literal that is a shallow copy of its
// source copies of the source's fields, with one node for a field's value
// in both views of the copy: the copy of the node the map holds where the
// map has the field, which is the one the checker reads, and of the
// ordered node where it has not. A field that only the map holds is copied
// on its own.
func cloneRecordFields(literal *ast.RecordLiteral, copies map[any]reflect.Value) {
	fields, order := literal.Fields, literal.FieldOrder
	if fields != nil {
		literal.Fields = make(map[string]ast.Expression, len(fields))
	}
	if order != nil {
		literal.FieldOrder = make([]ast.RecordField, len(order))
	}
	for i, field := range order {
		mapped, shared := fields[field.Name]
		if _, taken := literal.Fields[field.Name]; taken {
			// A name the order repeats: the map's node went to the first.
			shared = false
		}
		if shared {
			field.Value = mapped
		}
		cloneSyntaxReferences(reflect.ValueOf(&field).Elem(), copies)
		literal.FieldOrder[i] = field
		if shared {
			literal.Fields[field.Name] = field.Value
		}
	}
	for name, value := range fields {
		if _, held := literal.Fields[name]; !held {
			cloneSyntaxReferences(reflect.ValueOf(&value).Elem(), copies)
			literal.Fields[name] = value
		}
	}
}

// replacedInTheMap makes the ordered place of a field hold the node the
// map holds, where the map has the field and holds another node than the
// order. The walk that calls it has been through the map: it put another
// value there, or the literal came to it with two nodes for the field, as
// a copy made outside this package may leave one. Either way the node the
// map holds is the field's, since the checker reads it, and it has been
// walked. It reports whether it did, and the walk then leaves the ordered
// place alone: the value that stood there is no longer the field's. So a
// literal leaves each of these walks with one node for every field its
// map has.
func replacedInTheMap(literal *ast.RecordLiteral, field *ast.RecordField) bool {
	mapped, held := literal.Fields[field.Name]
	if !held || mapped == field.Value {
		return false
	}
	field.Value = mapped
	return true
}

// orderedInTheMap makes the map hold the node the order holds, for each
// field both have: for a walk that reaches the fields in their written
// order alone and has put another value there.
func orderedInTheMap(literal *ast.RecordLiteral) {
	for _, field := range literal.FieldOrder {
		if _, held := literal.Fields[field.Name]; held {
			literal.Fields[field.Name] = field.Value
		}
	}
}

// transformRecordLiteral is transformSyntax over the fields of a record
// literal: the map first, as the fields of any node are walked, and then
// the fields in their written order. Where the walk of the map put another
// value in a field's place, the ordered place takes that value and is not
// handed to visit: the callback ran a second time on the node that had
// been replaced, and the second replacement was what the ordered view
// held. A field that is not replaced is walked through both views, as it
// was.
func transformRecordLiteral(literal *ast.RecordLiteral, v reflect.Value, visit func(ast.Expression) (ast.Expression, error)) error {
	for _, i := range syntaxFields(recordLiteralType) {
		if i != recordOrderIndex {
			if err := transformSyntax(v.Field(i), visit); err != nil {
				return err
			}
			continue
		}
		for j := range literal.FieldOrder {
			field := &literal.FieldOrder[j]
			entry := reflect.ValueOf(field).Elem()
			replaced := replacedInTheMap(literal, field)
			for _, k := range syntaxFields(recordFieldType) {
				if replaced && k == recordValueIndex {
					continue
				}
				if err := transformSyntax(entry.Field(k), visit); err != nil {
					return err
				}
			}
			// A value that only the second walk replaced gives way to the
			// node the map holds, which is the one that was walked first.
			replacedInTheMap(literal, field)
		}
	}
	return nil
}

// walkRecordLiteral is syntaxVisitor.walk over the fields of a record
// literal, in the same way: a place the walk of the map changed is taken
// over by the ordered view and not offered to expr again.
func (sv *syntaxVisitor) walkRecordLiteral(literal *ast.RecordLiteral, v reflect.Value, label bool) {
	for _, vf := range visitorFields(recordLiteralType) {
		if vf.index != recordOrderIndex {
			sv.walk(v.Field(vf.index), label || vf.alwaysLabel)
			continue
		}
		for j := range literal.FieldOrder {
			field := &literal.FieldOrder[j]
			entry := reflect.ValueOf(field).Elem()
			replaced := replacedInTheMap(literal, field)
			for _, ef := range visitorFields(recordFieldType) {
				if replaced && ef.index == recordValueIndex {
					continue
				}
				sv.walk(entry.Field(ef.index), label || ef.alwaysLabel)
			}
			replacedInTheMap(literal, field)
		}
	}
}

// rewriteRecordLiteral is rewriteValue over the fields of a record
// literal, in the same way.
func rewriteRecordLiteral(literal *ast.RecordLiteral, v reflect.Value, f func(ast.Expression) ast.Expression) {
	for i := 0; i < v.NumField(); i++ {
		if !v.Field(i).CanSet() {
			continue
		}
		if i != recordOrderIndex {
			rewriteValue(v.Field(i), f)
			continue
		}
		for j := range literal.FieldOrder {
			field := &literal.FieldOrder[j]
			entry := reflect.ValueOf(field).Elem()
			replaced := replacedInTheMap(literal, field)
			for k := 0; k < entry.NumField(); k++ {
				if !entry.Field(k).CanSet() || (replaced && k == recordValueIndex) {
					continue
				}
				rewriteValue(entry.Field(k), f)
			}
			replacedInTheMap(literal, field)
		}
	}
}
