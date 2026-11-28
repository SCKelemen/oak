package borrowchecker

import (
	"fmt"
	"strings"
	"testing"
)

// Measure the borrow phase on checked source, including transitive global
// summaries. The live view either aliases the global writer or a local array.
func BenchmarkBorrowCheckCallChain(b *testing.B) {
	for _, depth := range []int{8, 128} {
		for _, owner := range []string{"local", "store"} {
			b.Run(fmt.Sprintf("%d/%s", depth, owner), func(b *testing.B) {
				var source strings.Builder
				source.WriteString("store: [16]u8\nstep0: (): u8 { store[0] = 1; store[0] }\n")
				for n := 1; n < depth; n++ {
					fmt.Fprintf(&source, "step%d: (): u8 = step%d()\n", n, n-1)
				}
				fmt.Fprintf(&source, "use: (): u8 { local: [16]u8; v: []u8 = view(&%s); step%d(); v[0] }", owner, depth-1)
				checker, program, types := setupBorrowCheckerForTest(source.String())
				if program == nil {
					b.Fatal("could not parse call-chain fixture")
				}
				if errs := types.Errors(); len(errs) != 0 {
					b.Fatal(errs)
				}
				wantConflict := owner == "store"
				b.ReportAllocs()
				for b.Loop() {
					checker.CheckProgram(program, types.Env())
					diagnostics := checker.Diagnostics()
					if wantConflict {
						if len(diagnostics) != 1 || diagnostics[0].Code != string(CodeOwnerWrittenDuringView) {
							b.Fatalf("expected a single owner-write conflict, got %v", diagnostics)
						}
					} else if len(diagnostics) != 0 {
						b.Fatalf("independent owner rejected: %v", diagnostics)
					}
				}
			})
		}
	}
}
