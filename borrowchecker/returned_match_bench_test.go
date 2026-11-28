package borrowchecker

import (
	"fmt"
	"strings"
	"testing"
)

// Reuse the same payload spelling across many sibling scopes, returning
// views of a single parameter. Both checker revisions accept this corpus.
func BenchmarkReturnedMatchBorrow(b *testing.B) {
	for _, tc := range []struct {
		name, setup string
		count       int
	}{
		{"2", "", 2}, {"32", "", 32}, {"128", "", 128},
		{"128-shadowed", "v := src; ", 128},
	} {
		b.Run(tc.name, func(b *testing.B) {
			var src strings.Builder
			src.WriteString("Boxed[T]: type = Full: T | Empty\nbox[R]: (src: View[u8,R]): Boxed[View[u8,R]] = .Full(src)\n")
			src.WriteString("choose: (src: []u8, index: u32): []u8 { ")
			src.WriteString(tc.setup)
			src.WriteString("a := box(src); index ? ")
			for i := 0; i < tc.count; i++ {
				fmt.Fprintf(&src, "| %d => { a ? | .Full(v) => v | .Empty => src } ", i)
			}
			src.WriteString("| _ => src }")
			checker, tree, types := setupBorrowCheckerForTest(src.String())
			if tree == nil {
				b.Fatal("match benchmark did not parse")
			}
			if errs := types.Errors(); len(errs) != 0 {
				b.Fatal(errs)
			}
			b.ReportAllocs()
			for b.Loop() {
				checker.CheckProgram(tree, types.Env())
				if ds := checker.Diagnostics(); len(ds) != 0 {
					b.Fatal(ds)
				}
			}
		})
	}
}
