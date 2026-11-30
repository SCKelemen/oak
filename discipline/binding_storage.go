package discipline

import "github.com/SCKelemen/oak/ast"

// BindingStorage is what the C backend has to declare a binding with.
type BindingStorage int

const (
	// StoredBinding has a type the backend declares.
	StoredBinding BindingStorage = iota
	// UnitBinding has type `()`, or is an array of it: unit has one value
	// and no storage, and C has no object of type void.
	UnitBinding
	// ShapeBinding is bound to an anonymous record shape, or to an array of
	// one: no representation is selected for a shape without a struct
	// declaration (docs/spec/40-records.md section 4).
	ShapeBinding
)

// StorageOfBinding decides whether the C backend has a type to declare a
// binding with, from the annotation the binding carries into the backend
// and from its initializer (docs/spec/90-backend.md section 6a). The
// annotation is the one the source wrote or, for an unannotated binding,
// the one the lowering writes from the checked type
// (typechecker.LoweredDeclarationAnnotation).
//
// The compiler reports a binding without storage before any backend runs
// (compiler/binding_lowering.go), with this procedure, so the report and
// the backend's own guard cannot disagree.
func StorageOfBinding(annotation, value ast.Expression) BindingStorage {
	element := annotation
	for {
		array, isIndex := element.(*ast.IndexExpression)
		if !isIndex {
			break
		}
		// [N]T, []T and [*]T; a type application is not an array.
		if _, sized := array.Index.(*ast.IntegerLiteral); !sized {
			if marker, isMarker := array.Index.(*ast.Identifier); !isMarker || (marker.Value != "" && marker.Value != "*") {
				break
			}
		}
		element = array.Left
	}
	switch e := element.(type) {
	case *ast.Identifier:
		if e.Value == "()" {
			return UnitBinding
		}
	case *ast.RecordLiteral:
		return ShapeBinding
	}
	// A shape the lowering could not spell leaves its literal unannotated.
	if literal, isLiteral := value.(*ast.RecordLiteral); annotation == nil && isLiteral && literal.TypeName == nil && literal.CheckedTypeName == "" {
		return ShapeBinding
	}
	return StoredBinding
}
