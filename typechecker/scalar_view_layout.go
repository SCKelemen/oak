package typechecker

import "github.com/SCKelemen/oak/semir"

// scalarViewPadding is the size of record, a record whose fields are count
// scalars of one type, under its declared layout (docs/spec/40-records.md
// section 6a), and how many of those bytes are not bytes of the scalars.
// A scalar view is the record's storage read as contiguous scalars
// (docs/spec/50-borrowing.md section 8d), which holds only when the record
// is its scalars and nothing else: `struct(align: 16) { a: u8 }` is sixteen
// bytes, and a view_as[u8] of three of them read one field and two bytes
// of padding. Fields of one scalar type are contiguous in the natural
// layout, so only a declared alignment, of the record or of a field, pads.
// The padding is zero when the placement is dense, or is one the backend
// refuses.
func (tc *TypeChecker) scalarViewPadding(record *RecordType, scalar string, count int64) (size, padding uint32) {
	element, placed := semir.FieldRepresentationOf("", scalar)
	declaration := tc.recordDecls[record.Name]
	if !placed || declaration == nil || len(declaration.FieldOrder) != len(record.Fields) {
		return 0, 0
	}
	const maxSize = uint64(^uint32(0))
	if count < 0 || uint64(count) > maxSize/uint64(element.Size) {
		return 0, 0
	}
	scalars := uint64(count) * uint64(element.Size)
	spec := semir.RecordLayoutSpec{}
	if declaration.Layout != nil {
		spec.Packed = declaration.Layout.Packed
		spec.Align = declaration.Layout.Align
	}
	fields := make([]semir.RecordFieldRepresentation, 0, len(declaration.FieldOrder))
	for _, field := range declaration.FieldOrder {
		length := uint64(1)
		if array, isArray := record.Fields[field.Name].(*ArrayType); isArray {
			length = uint64(array.Length)
		}
		placement := semir.RecordFieldRepresentation{Name: field.Name, Size: uint32(length * uint64(element.Size)), Alignment: element.Alignment}
		if field.Align > placement.Alignment {
			placement.Alignment = field.Align
		}
		fields = append(fields, placement)
	}
	layout, err := semir.RecordLayoutWithSpec(fields, spec)
	if err != nil || uint64(layout.Size) <= scalars {
		return 0, 0
	}
	return layout.Size, layout.Size - uint32(scalars)
}
