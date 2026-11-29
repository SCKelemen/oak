package typechecker

import "github.com/SCKelemen/oak/semir"

// scalarViewPadding counts all gap and stride bytes in the layout the checker
// actually placed. Successful placement guarantees that disjoint field sizes
// sum to at most the record size, including for instantiated generic records.
func scalarViewPadding(layout semir.Representation) uint32 {
	padding := layout.Size
	for _, field := range layout.Fields {
		padding -= field.Size
	}
	return padding
}
