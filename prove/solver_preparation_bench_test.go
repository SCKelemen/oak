package prove

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
)

// Repeated independent declarations reflect packages with many small laws.
// Type checking is outside the timed region, as it is in the proof ladder.
func BenchmarkScalarLawPackage(b *testing.B) {
	for _, count := range []int{16, 128, 512} {
		b.Run(fmt.Sprint(count), func(b *testing.B) {
			var source strings.Builder
			for i := 0; i < count; i++ {
				fmt.Fprintf(&source, "law_%d: theorem (x:u32) = x + u32(0) == x\n", i)
			}
			model, err := compiler.New().WithSyntaxRewrite(Obligations).WithSource("laws.oak", source.String()).Check().Get()
			if err != nil {
				b.Fatal(err)
			}
			b.ReportAllocs()
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				rows, err := Theorems(model, 1)
				if err != nil || len(rows) != count {
					b.Fatalf("got %d rows: %v", len(rows), err)
				}
				for _, r := range rows {
					if r.Status != Decided {
						b.Fatalf("%s: %s", r.Name, r.Detail)
					}
				}
			}
		})
	}
}
