package typechecker

import "reflect"

// latticeAtomIdentical is the equality decision required by the free
// distributive lattice's opaque atoms.  It is deliberately narrower than
// Type.Equals: several Equals implementations also answer compatibility
// questions (a narrowed ADT case against its parent, or a concrete struct
// against a semantic record shape), and compatibility is not an equivalence
// relation.  Using it as Lean's DecidableEq premise can therefore destroy
// transitivity of IsSubtype.
//
// Every Type implementation in this package is handled below without
// reflection.  A future implementation fails closed to object identity via
// reflect until its semantic identity is added explicitly; two separately
// allocated unknown values can never be collapsed into one lattice atom by
// accident.
func latticeAtomIdentical(left, right Type) bool {
	if left == nil || right == nil {
		return left == nil && right == nil
	}

	switch left := left.(type) {
	case *PrimitiveType:
		right, ok := right.(*PrimitiveType)
		if !ok {
			return false
		}
		if left == right {
			return true
		}
		if left == nil || right == nil {
			return false
		}
		return normalizePrimitiveName(left.Name) == normalizePrimitiveName(right.Name) &&
			left.Refinement == right.Refinement
	case *StringType:
		right, ok := right.(*StringType)
		if !ok {
			return false
		}
		if left == right {
			return true
		}
		if left == nil || right == nil {
			return false
		}
		return left.encoding() == right.encoding()
	case *BoolType:
		right, ok := right.(*BoolType)
		return ok && (left == right || (left != nil && right != nil))
	case *UnitType:
		right, ok := right.(*UnitType)
		return ok && (left == right || (left != nil && right != nil))
	case *NeverType:
		right, ok := right.(*NeverType)
		return ok && (left == right || (left != nil && right != nil))
	case *AnyType:
		right, ok := right.(*AnyType)
		return ok && (left == right || (left != nil && right != nil))
	case *ADTType:
		right, ok := right.(*ADTType)
		if !ok {
			return false
		}
		if left == right {
			return true
		}
		if left == nil || right == nil {
			return false
		}
		return left.Name == right.Name
	case *NarrowedADTVariantType:
		right, ok := right.(*NarrowedADTVariantType)
		if !ok {
			return false
		}
		if left == right {
			return true
		}
		if left == nil || right == nil {
			return false
		}
		return left.ADTName == right.ADTName && left.VariantName == right.VariantName &&
			latticeTypeListsIdentical(left.TypeArgs, right.TypeArgs, false)
	case *RecordType:
		right, ok := right.(*RecordType)
		if !ok {
			return false
		}
		if left == right {
			return true
		}
		if left == nil || right == nil {
			return false
		}
		return latticeRecordsIdentical(left, right)
	case *InterfaceType:
		// Interfaces are nominal. Methods are declaration metadata once the
		// interface name has resolved.
		right, ok := right.(*InterfaceType)
		if !ok {
			return false
		}
		if left == right {
			return true
		}
		if left == nil || right == nil {
			return false
		}
		return left.Name == right.Name
	case *UnionType:
		right, ok := right.(*UnionType)
		if !ok {
			return false
		}
		if left == right {
			return true
		}
		if left == nil || right == nil {
			return false
		}
		return latticeTypeListsIdentical(left.Types, right.Types, true)
	case *IntersectionType:
		right, ok := right.(*IntersectionType)
		if !ok {
			return false
		}
		if left == right {
			return true
		}
		if left == nil || right == nil {
			return false
		}
		return latticeTypeListsIdentical(left.Types, right.Types, true)
	case *FieldAccessorType:
		right, ok := right.(*FieldAccessorType)
		if !ok {
			return false
		}
		if left == right {
			return true
		}
		if left == nil || right == nil {
			return false
		}
		return left.Field == right.Field
	case *FunctionType:
		right, ok := right.(*FunctionType)
		if !ok {
			return false
		}
		if left == right {
			return true
		}
		if left == nil || right == nil {
			return false
		}
		return left.Variadic == right.Variadic &&
			latticeTypeListsIdentical(left.Parameters, right.Parameters, false) &&
			latticeAtomIdentical(left.ReturnType, right.ReturnType)
	case *ArrayType:
		right, ok := right.(*ArrayType)
		if !ok {
			return false
		}
		if left == right {
			return true
		}
		if left == nil || right == nil {
			return false
		}
		return left.Length == right.Length && left.IsSlice == right.IsSlice &&
			left.IsSpan == right.IsSpan && left.Align == right.Align &&
			latticeAtomIdentical(left.ElementType, right.ElementType)
	case *GenericType:
		right, ok := right.(*GenericType)
		if !ok {
			return false
		}
		if left == right {
			return true
		}
		if left == nil || right == nil {
			return false
		}
		return left.Name == right.Name &&
			latticeTypeListsIdentical(left.TypeArgs, right.TypeArgs, false)
	case *TypeVar:
		right, ok := right.(*TypeVar)
		return ok && left == right
	case *constraintSetType:
		right, ok := right.(*constraintSetType)
		if !ok {
			return false
		}
		if left == right {
			return true
		}
		if left == nil || right == nil {
			return false
		}
		if len(left.Requirements) != len(right.Requirements) {
			return false
		}
		for i := range left.Requirements {
			if left.Requirements[i] != right.Requirements[i] {
				return false
			}
		}
		return true
	case *CType:
		right, ok := right.(*CType)
		if !ok {
			return false
		}
		if left == right {
			return true
		}
		if left == nil || right == nil {
			return false
		}
		return left.Name == right.Name
	case *SimdType:
		right, ok := right.(*SimdType)
		if !ok {
			return false
		}
		if left == right {
			return true
		}
		if left == nil || right == nil {
			return false
		}
		return left.Name == right.Name
	case *MmioRegisterType:
		right, ok := right.(*MmioRegisterType)
		if !ok {
			return false
		}
		if left == right {
			return true
		}
		if left == nil || right == nil {
			return false
		}
		return left.Width == right.Width && left.Access == right.Access
	case *BufferType:
		right, ok := right.(*BufferType)
		if !ok {
			return false
		}
		if left == right {
			return true
		}
		if left == nil || right == nil {
			return false
		}
		return left.custody() == right.custody() &&
			latticeAtomIdentical(left.Element, right.Element)
	case *AtomicType:
		right, ok := right.(*AtomicType)
		if !ok {
			return false
		}
		if left == right {
			return true
		}
		if left == nil || right == nil {
			return false
		}
		return latticeAtomIdentical(left.Element, right.Element)
	case *CFnType:
		right, ok := right.(*CFnType)
		if !ok {
			return false
		}
		if left == right {
			return true
		}
		if left == nil || right == nil {
			return false
		}
		return latticeTypeListsIdentical(left.Parameters, right.Parameters, false) &&
			latticeAtomIdentical(left.ReturnType, right.ReturnType)
	case *ConstIntType:
		right, ok := right.(*ConstIntType)
		if !ok {
			return false
		}
		if left == right {
			return true
		}
		if left == nil || right == nil {
			return false
		}
		return left.Equals(right)
	}

	leftValue := reflect.ValueOf(left)
	rightValue := reflect.ValueOf(right)
	if leftValue.Type() != rightValue.Type() {
		return false
	}
	if leftValue.Kind() == reflect.Ptr && (leftValue.IsNil() || rightValue.IsNil()) {
		return leftValue.IsNil() && rightValue.IsNil()
	}
	return leftValue.Kind() == reflect.Ptr && leftValue.Pointer() == rightValue.Pointer()
}

func latticeRecordsIdentical(left, right *RecordType) bool {
	leftNominal := left.Struct && left.Name != ""
	rightNominal := right.Struct && right.Name != ""
	if leftNominal || rightNominal {
		return leftNominal && rightNominal && left.Name == right.Name
	}
	if left.Open != right.Open || len(left.Fields) != len(right.Fields) {
		return false
	}
	for name, leftType := range left.Fields {
		rightType, ok := right.Fields[name]
		if !ok || !latticeAtomIdentical(leftType, rightType) {
			return false
		}
	}
	return true
}

func latticeTypeListsIdentical(left, right []Type, unordered bool) bool {
	if len(left) != len(right) {
		return false
	}
	if !unordered {
		for i := range left {
			if !latticeAtomIdentical(left[i], right[i]) {
				return false
			}
		}
		return true
	}

	used := make([]bool, len(right))
	for _, leftType := range left {
		matched := false
		for i, rightType := range right {
			if !used[i] && latticeAtomIdentical(leftType, rightType) {
				used[i] = true
				matched = true
				break
			}
		}
		if !matched {
			return false
		}
	}
	return true
}
