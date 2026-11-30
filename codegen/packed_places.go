package codegen

import (
	"fmt"

	"github.com/SCKelemen/oak/ast"
)

// Storage inside a packed record (docs/spec/40-records.md section 6a) need
// not lie at a multiple of its type's alignment: `words: [4]u64` after a
// `u8` begins at offset 1. An access spelled through the record
// (`p.words.v[i]`) is defined, because the C compiler knows the struct is
// packed and reads the member at any address. A plain pointer to that
// storage is not: the pointer's type promises the alignment of the type it
// points to, and an access through it at an odd address is undefined
// behavior in C.
//
// A view or span is such a pointer, which is why a borrow of an unaligned
// array in a packed record is refused before this backend runs
// (compiler/packed_borrows.go; docs/spec/50-borrowing.md section 2a). The
// one pointer the emitter makes on its own is the captured place of a
// sequenced store (capturePlace): the address of the destination, held
// while the later operands run. When the destination is inside a packed
// record that pointer's target is the destination's type at alignment 1,
// so the store through it is as defined as the store spelled through the
// record.

// placeInPackedRecord reports whether a place selects storage inside a
// packed record: a field of one, or anything reached through such a field.
// The classification is the emitter's own (localContainerOf), the one its
// accesses are spelled from.
func (cg *CodeGenerator) placeInPackedRecord(place ast.Expression) bool {
	for {
		switch e := place.(type) {
		case *ast.InvocationExpression:
			if !isCoreIndex(e) {
				return false
			}
			place = e.Arguments[0]
		case *ast.IndexExpression:
			if e.Dot {
				if base := cg.localContainerOf(e.Left); base.kind == containerADT {
					if record, isRecord := recordDefinitionShape(cg.adtTypes[base.adtName]); isRecord && record.Layout != nil && record.Layout.Packed {
						return true
					}
				}
			}
			place = e.Left
		default:
			return false
		}
	}
}

// unalignedPlaceType declares, at the current statement position, the type
// ctype at alignment 1 and returns its name: what a pointer to storage
// inside a packed record points to. The attribute on a typedef lowers the
// alignment of the type it names (GCC and Clang, the recorded C targets),
// so the C compiler assumes nothing about the address.
func (cg *CodeGenerator) unalignedPlaceType(ctype string) string {
	name := fmt.Sprintf("oak__unaligned_%d", len(cg.capturedPlaces))
	cg.write(fmt.Sprintf("  typedef %s %s __attribute__((aligned(1)));\n", ctype, name))
	return name
}
