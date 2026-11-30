package compiler

// Borrows of storage inside a packed record (docs/spec/50-borrowing.md
// section 2a; docs/spec/40-records.md section 6a).
//
// A view or span is a pointer to its element type, and the emitted C reads
// and writes an element through it as an aligned access, here and in every
// function the view is passed to. A packed record places its fields back to
// back, so an owned array in one can begin at any offset: `words: [4]u64`
// after a `u8` is at offset 1, and `span(&p.words)` was a `u64 *` to an odd
// address. Dereferencing it is undefined behavior in C, a fault on a target
// that requires alignment, and a license for aligned vector moves on one
// that does not.
//
// The type of a view does not record where its storage came from, so a
// callee cannot be told to read such a view byte by byte, and making every
// access through every view unaligned would cost each program for a borrow
// almost none takes. The borrow is refused instead, where it is taken, unless
// the layout model shows the array aligned for its elements: the record's
// declared alignment and the array's offset are both multiples of the
// element's alignment. The diagnostic names what to write: copy the field
// into a local, or declare the record without packed.
//
// The checker records each borrow whose place goes through a packed record
// (typechecker/packed_borrows.go); this file decides them with the layout
// model of compiler/layout_queries.go, the numbers the C backend emits and
// the C compiler ratifies.

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/typechecker"
)

// CodePackedBorrow reports a view or span taken over an owned array inside a
// packed record that the record's layout does not align for the array's
// elements.
const CodePackedBorrow = "OAK-R0304"

// packedPlacement is what the layout model knows of a borrowed array inside
// a packed record.
type packedPlacement struct {
	// record is the outermost packed record the place goes through, field
	// its field the place selects, offset that field's offset, and
	// recordAlignment the record's own alignment.
	record          string
	field           string
	offset          uint32
	recordAlignment uint32
	// guaranteed is the largest power of two every address of the array is
	// a multiple of, and required the alignment of its elements.
	guaranteed uint32
	required   uint32
}

// checkPackedBorrows decides every borrow the checker recorded and returns
// one diagnostic for each that is not aligned for its elements.
func checkPackedBorrows(root *ast.Program, tc *typechecker.TypeChecker) []*diagnostic.Diagnostic {
	if root == nil || tc == nil {
		return nil
	}
	borrows := tc.PackedBorrows()
	if len(borrows) == 0 {
		return nil
	}
	model := newLayoutModel(root, tc)
	var diagnostics []*diagnostic.Diagnostic
	// A helper inlined into its callers states its borrow once per copy.
	reported := map[string]bool{}
	for _, borrow := range borrows {
		placement, err := model.packedPlacement(borrow.Path)
		if err == nil && placement.guaranteed >= placement.required {
			continue
		}
		diag := packedBorrowDiagnostic(tc, borrow, placement, err)
		key := fmt.Sprintf("%s\x00%s\x00%d:%d\x00%s", diag.Package, diag.File, diag.Range.Start.Line, diag.Range.Start.Character, diag.Title)
		if reported[key] {
			continue
		}
		reported[key] = true
		diagnostics = append(diagnostics, diag)
	}
	return diagnostics
}

// packedPlacement follows a recorded path from its packed record down to
// the borrowed array. The record is aligned as its type says wherever it
// lies, since nothing above it on the place is packed. Below it every step
// can only lose alignment: a field adds its offset, and an element of an
// owned array adds a multiple of the element's size.
func (m *layoutModel) packedPlacement(path []typechecker.PackedBorrowStep) (packedPlacement, error) {
	if len(path) == 0 || path[0].Elements != 0 {
		return packedPlacement{}, fmt.Errorf("the place names no field of a packed record")
	}
	outer, err := m.named(path[0].Record)
	if err != nil {
		return packedPlacement{}, err
	}
	placement := packedPlacement{record: path[0].Record, field: path[0].Field, recordAlignment: outer.Alignment, guaranteed: outer.Alignment}
	// size is the size of the storage the steps so far select; fieldType is
	// the declared type of the last field selected.
	size := outer.Size
	var fieldType ast.Expression
	for i, step := range path {
		if step.Elements != 0 {
			if step.Elements < 0 || step.Elements > int64(size) || size%uint32(step.Elements) != 0 {
				return placement, fmt.Errorf("an array of %d elements does not divide its %d bytes", step.Elements, size)
			}
			size /= uint32(step.Elements)
			placement.guaranteed = min(placement.guaranteed, alignmentOfOffset(size))
			continue
		}
		layout, err := m.named(step.Record)
		if err != nil {
			return placement, err
		}
		declaration, declared := m.records[step.Record]
		if !declared {
			return placement, fmt.Errorf("%s is not a declared record of this program", m.spelling(step.Record))
		}
		found := false
		for _, field := range layout.Fields {
			if field.Name != step.Field {
				continue
			}
			found = true
			if i == 0 {
				placement.offset = field.Offset
			}
			placement.guaranteed = min(placement.guaranteed, alignmentOfOffset(field.Offset))
			size = field.Size
		}
		fieldType = nil
		for _, field := range declaration.FieldOrder {
			if field.Name == step.Field {
				fieldType = field.Value
			}
		}
		if !found || fieldType == nil {
			return placement, fmt.Errorf("%s has no field %s", m.spelling(step.Record), step.Field)
		}
	}
	// The borrowed array is the last field selected, or an element of it
	// where that field is an array of arrays: either way its elements have
	// the alignment the model gives the field's type.
	element, err := m.member(fieldType)
	if err != nil {
		return placement, err
	}
	placement.required = element.Alignment
	return placement, nil
}

// alignmentOfOffset is the largest power of two that divides offset: what an
// address stays a multiple of once offset is added to it. Zero takes nothing
// away.
func alignmentOfOffset(offset uint32) uint32 {
	if offset == 0 {
		return 1 << 31
	}
	return offset & -offset
}

// packedBorrowDiagnostic words one refused borrow: what was borrowed, the
// alignment the record leaves it and the alignment its elements need, and
// the two ways to write the program. The record, the array and its element
// are spelled as the source writes them (docs/spec/15-diagnostics.md
// section 4): an instance of a generic record is the application Wire[u32],
// where the path the checker recorded names it by its symbol.
func packedBorrowDiagnostic(tc *typechecker.TypeChecker, borrow typechecker.PackedBorrow, placement packedPlacement, placing error) *diagnostic.Diagnostic {
	place := placeSpelling(borrow.Place)
	kind := "view"
	if borrow.Form == "span" {
		kind = "span"
	}
	array, element := "the array's type", "its"
	if borrow.Array != nil && borrow.Array.ElementType != nil {
		array, element = tc.SourceSpelling(borrow.Array), "its "+tc.SourceSpelling(borrow.Array.ElementType)
	}
	record := placement.record
	if record == "" && len(borrow.Path) != 0 {
		record = borrow.Path[0].Record
	}
	record = tc.SourceSpellingOfName(record)
	var title string
	if placing != nil {
		title = fmt.Sprintf("cannot take a %s of %s: it is inside the packed record %s, and the layout model cannot show it aligned for its elements: %v", kind, place, record, placing)
	} else {
		title = fmt.Sprintf("cannot take a %s of %s: the packed record %s aligns it to %s, and %s elements need %d-byte alignment", kind, place, record, byteCount(placement.guaranteed), element, placement.required)
	}
	diag := diagnostic.NewDiagnosticFromNodeWithCode(borrow.Place, "compiler", CodePackedBorrow, title)
	if diag.Package == "" && strings.HasPrefix(diag.File, "inline:") {
		// A copy of the borrow in an inlined helper carries a context of
		// its own (compiler/inline.go), which is not a file: the borrow
		// was written where its line and column say.
		diag.File = ""
	}
	if placing == nil {
		diag.AddNote(fmt.Sprintf("%s places its fields back to back: %s is at offset %d, and %s itself is aligned to %s (docs/spec/40-records.md section 6a)", record, placement.field, placement.offset, record, byteCount(placement.recordAlignment)))
	}
	diag.AddNote("a view or span is a pointer to its elements, and every access through it is an aligned one, here and in each function it is passed to (docs/spec/50-borrowing.md section 2a)")
	if borrow.Form == "span" {
		diag.AddHelp(fmt.Sprintf("copy the field into a local, take the span of the local and assign it back (`local: %s = %s`, then `%s = local`); or declare %s without packed", array, place, place, record))
	} else {
		diag.AddHelp(fmt.Sprintf("copy the field into a local and borrow the local (`local: %s = %s`); or declare %s without packed", array, place, record))
	}
	return diag
}

// byteCount spells an alignment in bytes.
func byteCount(alignment uint32) string {
	if alignment == 1 {
		return "1 byte"
	}
	return fmt.Sprintf("%d bytes", alignment)
}

// placeSpelling writes a place the way source does: names, fields and
// subscripts, without the parentheses of the syntax tree's own rendering.
func placeSpelling(expr ast.Expression) string {
	switch e := expr.(type) {
	case *ast.Identifier:
		return e.Value
	case *ast.IndexExpression:
		if e.Dot {
			if field, isField := e.Index.(*ast.Identifier); isField {
				return placeSpelling(e.Left) + "." + field.Value
			}
		} else if e.Index != nil {
			return placeSpelling(e.Left) + "[" + placeSpelling(e.Index) + "]"
		}
	}
	if expr == nil {
		return ""
	}
	return expr.String()
}
