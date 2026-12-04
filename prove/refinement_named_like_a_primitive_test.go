package prove

import (
	"fmt"
	"testing"

	"github.com/SCKelemen/oak/compiler"
)

// A refinement may carry a primitive's name: `u8: type = u32 where value
// > 5` makes the call `u8(x)` a construction over a u32. The Go lowering
// gave the call the width of its spelling (asm operandContract), so
// `u32(u8(x))` was widened from 8 bits: "f(x) < 256" was decided, which
// is false at 300, and "f(x) == x" refuted, which holds
// (docs/spec/94-assembler.md §9, "A refinement named like a
// primitive"). The theorems have the verdicts they have under another
// name (a constant index through the construction, whose predicate
// fails, among them: read as the constant it dropped the trap), over a
// u32 and over a u16, where the enumeration over all 65,536
// values is the reference; and the Go serializer of the Oak lowering does
// not hand the call on as a primitive's constructor.
func TestRefinementNamedLikeAPrimitiveHasItsBaseWidth(t *testing.T) {
	for _, base := range []string{"u32", "u16"} {
		for _, name := range []string{"u8", "Above"} {
			t.Run(base+"/"+name, func(t *testing.T) {
				source := fmt.Sprintf(`%[2]s: type = %[1]s where value > 5
f: (x: %[1]s): %[1]s = %[1]s(%[2]s(x))
g: (x: %[1]s): u64 = u64(%[2]s(x))
small: theorem (x: %[1]s) { x <= 5 || f(x) < %[1]s(256) }
keeps: theorem (x: %[1]s) { x <= 5 || f(x) == x }
wide_small: theorem (x: %[1]s) { x <= 5 || g(x) < u64(256) }
wide_keeps: theorem (x: %[1]s) { x <= 5 || g(x) == u64(x) }
traps: theorem (x: %[1]s) { f(x) == x }
at: (x: %[1]s): %[1]s {
  t: [8]%[1]s = [%[1]s(10), %[1]s(11), %[1]s(12), %[1]s(13), %[1]s(14), %[1]s(15), %[1]s(16), %[1]s(17)]
  t[%[2]s(1)] + x
}
index_traps: theorem (x: %[1]s) { at(x) == %[1]s(11) + x }
main: (): i32 = 0
`, base, name)
				model, err := compiler.New().WithSyntaxRewrite(Obligations).WithSource("refined.oak", source).Check().Get()
				if err != nil {
					t.Fatal(err)
				}
				want := map[string]Status{"small": Refuted, "keeps": Decided, "wide_small": Refuted, "wide_keeps": Decided, "traps": Refuted, "index_traps": Refuted}
				for theorem, status := range want {
					r, ok := GoDecision(model, theorem, "")
					if !ok || r.Status != status {
						t.Errorf("%s: the Go decider says %s (%s), want %s", theorem, r.Status, r.Detail, status)
					}
					if base == "u16" {
						if e, ok := GoEnumeration(model, theorem, 0); !ok || e.Status != status && !(status == Refuted && e.Status == Open) {
							t.Errorf("%s: the enumeration says %s (%s), want %s", theorem, e.Status, e.Detail, status)
						}
					}
					if _, ok := GoSyntax(model, theorem); ok {
						t.Errorf("%s: the Go serializer handed a refinement's construction to the Oak lowering", theorem)
					}
				}
			})
		}
	}
}
