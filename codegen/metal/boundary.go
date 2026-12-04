package metal

// What crosses between the host and the device (docs/spec/56-kernels.md
// section 5).
//
// The host hands the device its own memory: a view or a span as a buffer
// of its elements, a scalar as a buffer of one value, a record as its
// fields, each a buffer of its own. An element therefore has on the device
// the size the host's realization gives it. That size is the layout
// model's (semir.FieldRepresentations): the C backend places every record
// by it and holds the C compiler to it, where a program asks for a size
// (codegen/layout_agreement.go) and for every element a launch records
// (codegen/launch.go). The emitter, the device runner (codegen/metal/gpu)
// and the launch harness ask the same table, through ElementSize.
//
// Metal's type for an element is the type the section 2 table gives it.
// Where that type has the model's size, the element crosses in it. A Bool
// does not: the host's Bool is the C backend's enumeration, four bytes on
// the recorded target model, and Metal's bool is one. A Bool that crosses
// is carried in the unsigned integer of the host's size and read against
// zero; inside the kernel it is a bool as before. Until 2026-12-04 a
// buffer of Bool was declared `bool*`, so the device read the bytes of the
// host's elements as elements, saw four times the length, and stored one
// byte where the host has four; a Bool scalar could not be launched
// (docs/notes/library-language-requests-2026-11.md, D68).
//
// What a Bool is in memory is the layout model's to say and may change
// (docs/spec/40-records.md section 6); this file follows the model.

import (
	"fmt"

	"github.com/SCKelemen/oak/semir"
)

// ElementSize is the number of bytes one value of a kernel's element type
// has in the host's memory, by the layout model. It is false for a type
// that is no element of a kernel.
func ElementSize(element string) (int, bool) {
	if _, isElement := scalarMSL[element]; !isElement {
		return 0, false
	}
	placed, ok := semir.FieldRepresentations[element]
	if !ok {
		return 0, false
	}
	return int(placed.Size), true
}

// mslSize is the size of Metal's scalar types (Metal Shading Language
// Specification, section 2.1, table 2.2).
var mslSize = map[string]int{
	"bool": 1, "char": 1, "uchar": 1, "short": 2, "ushort": 2,
	"int": 4, "uint": 4, "long": 8, "ulong": 8, "float": 4,
}

// carriers are the unsigned integers of Metal by size.
var carriers = map[int]string{1: "uchar", 2: "ushort", 4: "uint", 8: "ulong"}

// carrier is the Metal type in which an element crosses the boundary: the
// element's own type where it has the host's size, and for a Bool whose
// host size is another the unsigned integer of that size. It fails for an
// element no type of the device carries, so that a layout the device
// cannot read is refused and not read wrong.
func carrier(element string) (string, error) {
	msl, isElement := scalarMSL[element]
	size, placed := ElementSize(element)
	if !isElement || !placed {
		return "", fmt.Errorf("%s has no size in the layout model, so it cannot cross to the device", element)
	}
	if mslSize[msl] == size {
		return msl, nil
	}
	if unsigned, ok := carriers[size]; ok && element == "Bool" {
		return unsigned, nil
	}
	return "", fmt.Errorf("%s is %d bytes in the host's memory and Metal's %s is %d: no type of the device carries it", element, size, msl, mslSize[msl])
}
