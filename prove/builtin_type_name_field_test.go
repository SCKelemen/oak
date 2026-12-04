package prove

import (
	"testing"

	"github.com/SCKelemen/oak/compiler"
)

// Where a type is written a builtin's name is the builtin, whatever the
// program declares under it: with `int: type = u32 where value > 5` the
// field `f: int` is an int and holds -3. The Go lowering read the
// field's type through the decider's guards, so the field was the
// refinement's base under its predicate, and a theorem over the record
// assumed `value > 5`: "r.f > 5" was decided (docs/spec/94-assembler.md
// §9, "A builtin type's name where a type is written"). A builtin the
// lowering has no model of is not read through a guard or a
// declaration: the Go decider does not decide either theorem. (The
// lowering written in Oak is prove/'s own.)
func TestBuiltinTypeNameOfAFieldIsNotTheRefinement(t *testing.T) {
	for _, name := range []string{"int", "uint", "uptr"} {
		source := name + `: type = u32 where value > 5
R: type = struct { f: ` + name + `, g: u32 }
low: theorem (r: R) { r.f > 5 }
nonneg: theorem (r: R) { r.f >= 0 }
main: (): i32 = 0
`
		model, err := compiler.New().WithSyntaxRewrite(Obligations).WithSource("field.oak", source).Check().Get()
		if err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		for _, theorem := range []string{"low", "nonneg"} {
			if r, ok := GoDecision(model, theorem, ""); ok && r.Status == Decided {
				t.Errorf("%s, %s: the Go decider decides it (%s); the field is the builtin, which holds values the refinement does not", name, theorem, r.Detail)
			}
		}
	}
}
