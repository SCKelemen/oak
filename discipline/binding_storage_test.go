package discipline

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// StorageOfBinding reads the annotation a binding carries into the backend
// (docs/spec/90-backend.md section 6a): `()` and an anonymous record shape
// have no storage, nor has an array, view or span of either. A type
// application over `()` is not an array of it.
func TestStorageOfBinding(t *testing.T) {
	unit := &ast.Identifier{Value: "()"}
	shape := &ast.RecordLiteral{Fields: map[string]ast.Expression{"a": &ast.Identifier{Value: "u8"}}}
	array := func(element ast.Expression) ast.Expression {
		return &ast.IndexExpression{TypeForm: ast.IndexArrayType, Left: element, Index: &ast.IntegerLiteral{Value: 2}}
	}
	view := func(element ast.Expression) ast.Expression {
		return &ast.IndexExpression{TypeForm: ast.IndexArrayType, Left: element, Index: &ast.Identifier{Value: ""}}
	}
	span := func(element ast.Expression) ast.Expression {
		return &ast.IndexExpression{TypeForm: ast.IndexArrayType, Left: element, Index: &ast.Identifier{Value: "*"}}
	}
	for _, tc := range []struct {
		name       string
		annotation ast.Expression
		value      ast.Expression
		want       BindingStorage
	}{
		{"unit", unit, nil, UnitBinding},
		{"array of unit", array(unit), nil, UnitBinding},
		{"view of arrays of unit", view(array(unit)), nil, UnitBinding},
		{"span of unit", span(unit), nil, UnitBinding},
		{"shape", shape, nil, ShapeBinding},
		{"array of shapes", array(shape), nil, ShapeBinding},
		{"untyped literal without an annotation", nil, &ast.RecordLiteral{}, ShapeBinding},
		{"typed literal without an annotation", nil, &ast.RecordLiteral{TypeName: &ast.Identifier{Value: "P"}}, StoredBinding},
		{"literal typed by its context", nil, &ast.RecordLiteral{CheckedTypeName: "P"}, StoredBinding},
		{"untyped literal under a named annotation", &ast.Identifier{Value: "P"}, &ast.RecordLiteral{}, StoredBinding},
		{"scalar", &ast.Identifier{Value: "u8"}, nil, StoredBinding},
		{"array of scalars", array(&ast.Identifier{Value: "u8"}), nil, StoredBinding},
		{"type application over unit", &ast.IndexExpression{TypeForm: ast.IndexGenericType, Left: &ast.Identifier{Value: "Option"}, Index: unit}, nil, StoredBinding},
		{"function returning unit", &ast.FunctionTypeExpression{Return: unit}, nil, StoredBinding},
		{"integer literal without an annotation", nil, &ast.IntegerLiteral{Value: 5}, StoredBinding},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if got := StorageOfBinding(tc.annotation, tc.value); got != tc.want {
				t.Fatalf("StorageOfBinding = %d, want %d", got, tc.want)
			}
		})
	}
}
