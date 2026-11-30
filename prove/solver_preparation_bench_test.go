package prove

import (
	"fmt"
	"os"
	"reflect"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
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

// Compare preparing the same translation obligation with and without first
// exporting the source as standalone CNF. Type checking, solving and replay
// are outside the timed region.
func BenchmarkScalarTranslationPreparation(b *testing.B) {
	mask, err := os.ReadFile("../experiments/mixed-width/roundtrip.oak")
	if err != nil {
		b.Fatal(err)
	}
	for _, tc := range []struct{ name, source string }{
		{"wide", scalarWideningSource}, {"guarded_shift", scalarShiftSource}, {"masked_roundtrip", string(mask)},
	} {
		m, err := compiler.New().WithSource(tc.name+".oak", tc.source).Check().Get()
		if err != nil {
			b.Fatal(err)
		}
		fns, err := proofFunctions(m.Tree.Root)
		if err != nil {
			b.Fatal(err)
		}
		fn := fns[tc.name]
		produced, why, err := CNFFor(m, tc.name)
		if err != nil || why != "" {
			b.Fatal(why, err)
		}
		exportFirst := func() (asm.CNF, error) {
			source, err := asm.ScalarSourceCNF(fn, m.TypeChecker)
			if err != nil {
				return asm.CNF{}, err
			}
			return asm.ScalarTranslationCNF(fn, source, produced)
		}
		direct := func() (asm.CNF, error) { return asm.CheckedScalarTranslation(fn, m.TypeChecker, produced) }
		before, err := exportFirst()
		if err != nil {
			b.Fatal(err)
		}
		after, err := direct()
		if err != nil || before.Text != after.Text || !reflect.DeepEqual(before.Settled, after.Settled) {
			b.Fatalf("%s: translation obligation changed: %v", tc.name, err)
		}
		for _, variant := range []struct {
			name    string
			prepare func() (asm.CNF, error)
		}{{"export-first", exportFirst}, {"direct", direct}} {
			b.Run(tc.name+"/"+variant.name, func(b *testing.B) {
				b.ReportAllocs()
				for b.Loop() {
					if _, err := variant.prepare(); err != nil {
						b.Fatal(err)
					}
				}
			})
		}
	}
}
