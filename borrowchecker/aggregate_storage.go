package borrowchecker

import (
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// Aggregate storage needs field-sensitive provenance and destination lifetimes.
// Until those are represented, reject writes that would hide borrowed access.
// Ordinary view/span bindings continue through the existing borrow machinery.
func (bc *BorrowChecker) checkAggregateStorage(value ast.Expression, env *typechecker.TypeEnvironment, element bool) {
	typ := env.CheckedExpressionType(value)
	bc.checkAggregateType(value, typ, env, element)
}

// aggregateCarriesBorrows reports whether a value of the type holds a view
// or span that the direct borrow machinery does not follow: anything with
// borrowed storage except, outside an element position, a string or a view
// or span of borrow-free elements.
func aggregateCarriesBorrows(typ typechecker.Type, env *typechecker.TypeEnvironment, element bool) bool {
	if !element {
		if _, ok := typ.(*typechecker.StringType); ok {
			return false
		}
		if array, ok := typ.(*typechecker.ArrayType); ok && (array.IsSlice || array.IsSpan) {
			if !env.ContainsBorrowStorage(array.ElementType) {
				return false
			}
		}
	}
	return env.ContainsBorrowStorage(typ)
}

func (bc *BorrowChecker) checkAggregateType(origin ast.Node, typ typechecker.Type, env *typechecker.TypeEnvironment, element bool) {
	if !aggregateCarriesBorrows(typ, env, element) {
		return
	}
	d := bc.reportBorrow(origin, CodeBorrowEscape, "cannot store borrowed access in an aggregate without a proven destination lifetime")
	d.AddNote("copying a record, array, or ADT does not copy the storage referenced by its views or spans")
	d.AddHelp("keep the borrow in a direct view/span binding, or store owned data or offsets into caller-owned storage")
}

// A fieldInit evaluates a field in source order. A direct descriptor gets
// its destination path during evaluation. Copying a tracked record also
// reproduces each of its read-only field descriptors at the new path.
type fieldInit struct {
	path, source string
	value        ast.Expression
	field        bool
}

// Resolve the entire initializer before changing loan state. On success
// execute it once. A later field then sees exactly the loans established by
// the preceding fields, including across nested record literals.
func (bc *BorrowChecker) bindAggregateBorrows(name string, declared typechecker.Type, value ast.Expression, env *typechecker.TypeEnvironment) bool {
	if _, record := declared.(*typechecker.RecordType); !record || !env.ContainsBorrowStorage(declared) {
		return false
	}
	var steps []fieldInit
	if !bc.collectFieldInits(&steps, name, declared, value, false, env) {
		return false
	}
	for _, step := range steps {
		switch {
		case step.source != "":
			loan := bc.activeBorrows[step.source]
			bc.createSubsliceWithRegion(step.source, step.path, loan.region, step.value)
		case step.field && step.path == "":
			bc.checkRecordField(step.value, env)
		default:
			bc.checkExpression(step.value, env, step.path)
		}
	}
	return true
}

func (bc *BorrowChecker) collectFieldInits(steps *[]fieldInit, path string, typ typechecker.Type, value ast.Expression, field bool, env *typechecker.TypeEnvironment) bool {
	switch t := typ.(type) {
	case *typechecker.ArrayType:
		if !t.IsSlice && !t.IsSpan {
			return false
		}
		switch e := value.(type) {
		case *ast.InvocationExpression:
			callee, ok := e.Function.(*ast.Identifier)
			if !ok || (callee.Value != "view" && callee.Value != "span") ||
				len(e.Arguments) != 1 || bc.extractOwnerName(e.Arguments[0]) == "" {
				return false
			}
		case *ast.Identifier:
			loan, ok := bc.activeBorrows[e.Value]
			if !ok || loan.kind != BorrowView {
				return false
			}
		default:
			return false
		}
		*steps = append(*steps, fieldInit{path: path, value: value})
		return true
	case *typechecker.RecordType:
		switch e := value.(type) {
		case *ast.RecordLiteral:
			if len(e.FieldOrder) != len(e.Fields) {
				return false
			}
			for _, f := range e.FieldOrder {
				ft := t.Fields[f.Name]
				if ft == nil {
					return false
				}
				if env.ContainsBorrowStorage(ft) {
					if !bc.collectFieldInits(steps, path+"."+f.Name, ft, f.Value, true, env) {
						return false
					}
				} else {
					*steps = append(*steps, fieldInit{value: f.Value, field: true})
				}
			}
			return true
		case *ast.Identifier:
			names := bc.aggregateBorrowNames(e.Value)
			if len(names) == 0 {
				return false
			}
			*steps = append(*steps, fieldInit{value: e, field: field})
			for _, source := range names {
				if bc.activeBorrows[source].kind != BorrowView {
					return false
				}
				*steps = append(*steps, fieldInit{path: path + source[len(e.Value):], source: source, value: e})
			}
			return true
		}
	}
	return false
}

// A Buffer binding used as a record field transfers custody. Its source
// must be free to move at that point in the initializer.
func (bc *BorrowChecker) checkRecordField(value ast.Expression, env *typechecker.TypeEnvironment) {
	if ident, ok := value.(*ast.Identifier); ok && bc.bufferOwners[ident.Value] && bc.quantifierScalars[ident.Value] == 0 {
		bc.consumeBuffer(ident.Value, value, "move into a record")
		return
	}
	bc.checkExpression(value, env)
}

// wholeOwnerRegion is the region of a whole owned array, when its static
// length is known.
func (bc *BorrowChecker) wholeOwnerRegion(owner string, env *typechecker.TypeEnvironment) *Region {
	if scheme, ok := env.Get(owner); ok {
		if arrType, ok := scheme.Type.(*typechecker.ArrayType); ok && arrType.Length >= 0 {
			return &Region{Offset: 0, Length: arrType.Length}
		}
	}
	return nil
}
