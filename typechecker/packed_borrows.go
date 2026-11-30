package typechecker

// Borrows of storage inside a packed record (docs/spec/50-borrowing.md
// section 2a; docs/spec/40-records.md section 6a).
//
// A view or span is a pointer to its element type and a length, and every
// backend reads and writes an element through it as an aligned access: the
// emitted C dereferences a `u64 *`, which is undefined behavior at an address
// that is not a multiple of eight, in the function that took the borrow and
// in every function the view is passed to. A view's type does not say where
// its storage came from, so no later access can tell an unaligned base from
// an aligned one. The place to keep one out of a program is the borrow.
//
// Storage is aligned for its type everywhere except inside a packed record,
// which places its fields back to back: a binding sits at its type's
// alignment, a natural record places each field at that field's alignment,
// an owned array places its elements at multiples of their size, and the base
// of a view or span is aligned for its elements because every borrow is held
// to this rule. So the only borrows that need a look are those whose place
// goes through a packed record. The checker records each of them here with
// the path from that record down to the borrowed array, and the layout model
// decides them once checking is done (compiler/packed_borrows.go): the
// offsets and sizes are the model's numbers, as for the layout builtins
// (layout_builtins.go).

import (
	"slices"
	"sort"

	"github.com/SCKelemen/oak/ast"
)

// PackedBorrow is one borrow of an owned array whose place goes through a
// packed record.
type PackedBorrow struct {
	// Place is the borrowed array as the program wrote it: the operand of
	// `&` in view(&place) and span(&place), the sliced array in
	// place[low:high].
	Place ast.Expression
	// Form is how the borrow was taken: "view", "span" or "slice".
	Form string
	// Array is the type of the borrowed array.
	Array *ArrayType
	// Path leads from the outermost packed record the place goes through
	// down to the borrowed array. Its first step selects a field of that
	// record.
	Path []PackedBorrowStep
}

// PackedBorrowStep is one step of a place at or below a packed record: a
// field of a record, or an element of an owned array.
type PackedBorrowStep struct {
	// Record and Field name a field selection: the record type, under the
	// name its layout is known by (a declared record, or an instantiation
	// of a template), and the field.
	Record, Field string
	// Elements is the length of the owned array an index step selects an
	// element of. It is zero for a field step.
	Elements int64
}

// notePackedBorrow records the borrow of the owned array at place when the
// place goes through a packed record. A record is only ever added: a place
// checked again says the same thing, and two places that share a position
// (code a lowering generated from one token) are both kept.
func (tc *TypeChecker) notePackedBorrow(form string, place ast.Expression, array *ArrayType) {
	tok, positioned := ast.ExpressionToken(place)
	if !positioned {
		return
	}
	// The steps of the place from the borrowed array outward. The walk ends
	// at storage that is aligned for its type: a binding, or an element of
	// a view or span.
	var steps []PackedBorrowStep
	outermost := -1
	for cursor := place; ; {
		access, isAccess := cursor.(*ast.IndexExpression)
		if !isAccess {
			break
		}
		step, isStep := tc.packedBorrowStep(access)
		if !isStep {
			break
		}
		steps = append(steps, step)
		if step.Elements == 0 {
			if shape, declared := tc.recordDeclaration(step.Record); declared && shape.Layout != nil && shape.Layout.Packed {
				outermost = len(steps) - 1
			}
		}
		cursor = access.Left
	}
	if outermost < 0 {
		return
	}
	path := make([]PackedBorrowStep, 0, outermost+1)
	for i := outermost; i >= 0; i-- {
		path = append(path, steps[i])
	}
	key := positionKey(tok)
	for _, recorded := range tc.packedBorrows[key] {
		if recorded.Form == form && slices.Equal(recorded.Path, path) {
			return
		}
	}
	if tc.packedBorrows == nil {
		tc.packedBorrows = make(map[tokenKey][]PackedBorrow)
	}
	tc.packedBorrows[key] = append(tc.packedBorrows[key], PackedBorrow{Place: place, Form: form, Array: array, Path: path})
}

// packedBorrowStep reads one access of a checked place as a step: a field
// of a record, or an element of an owned array. Anything else ends the
// place: an element of a view or span begins at that borrow's base.
func (tc *TypeChecker) packedBorrowStep(access *ast.IndexExpression) (PackedBorrowStep, bool) {
	switch owner := tc.checkedPlaceType(access.Left).(type) {
	case *RecordType:
		field, isField := access.Index.(*ast.Identifier)
		if !access.Dot || !isField {
			return PackedBorrowStep{}, false
		}
		return PackedBorrowStep{Record: owner.Name, Field: field.Value}, true
	case *ArrayType:
		if access.Dot || owner.IsSlice || owner.IsSpan || owner.Length <= 0 {
			return PackedBorrowStep{}, false
		}
		return PackedBorrowStep{Elements: owner.Length}, true
	}
	return PackedBorrowStep{}, false
}

// checkedPlaceType is the type the checker gave a part of a place it has
// just checked: by node where the scope keeps borrow metadata, else by
// position.
func (tc *TypeChecker) checkedPlaceType(expr ast.Expression) Type {
	if typ := tc.env.CheckedExpressionType(expr); typ != nil {
		return typ
	}
	if tok, positioned := ast.ExpressionToken(expr); positioned {
		return tc.expressionTypes[positionKey(tok)]
	}
	return nil
}

// PackedBorrows lists the recorded borrows in source order, for the layout
// model to decide (compiler/packed_borrows.go).
func (tc *TypeChecker) PackedBorrows() []PackedBorrow {
	if tc == nil || len(tc.packedBorrows) == 0 {
		return nil
	}
	keys := make([]tokenKey, 0, len(tc.packedBorrows))
	for key := range tc.packedBorrows {
		keys = append(keys, key)
	}
	sort.Slice(keys, func(i, j int) bool { return tokenKeyLess(keys[i], keys[j]) })
	var borrows []PackedBorrow
	for _, key := range keys {
		borrows = append(borrows, tc.packedBorrows[key]...)
	}
	return borrows
}
