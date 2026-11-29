package borrowchecker

import (
	"fmt"
	"strings"
	"testing"
)

// Measure calls that forward either one descriptor or all fields of a
// single-region record. The trees are parsed and typed outside the loop.
func BenchmarkRegionResultOrigins(b *testing.B) {
	for _, count := range []int{1, 8, 32, 128} {
		for _, result := range []string{"view", "record"} {
			b.Run(fmt.Sprintf("%s/%d", result, count), func(b *testing.B) {
				fields := make([]string, count)
				for i := range fields {
					fields[i] = fmt.Sprintf("f%d: View[u8,R]", i)
				}
				typ, value := "View[u8,R]", fmt.Sprintf("p.f%d", count-1)
				if result == "record" {
					typ, value = "Payload[R]", "p"
				}
				source := fmt.Sprintf("Payload[R]: type = struct { %s }\nselectValue[R]: (p: Payload[R]): %s = %s\nforward[R]: (p: Payload[R]): %s { r := selectValue(p); r }", strings.Join(fields, ", "), typ, value, typ)
				checker, tree, types := setupBorrowCheckerForTest(source)
				if tree == nil || len(types.Errors()) != 0 {
					b.Fatalf("invalid benchmark source: %v", types.Errors())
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
}
