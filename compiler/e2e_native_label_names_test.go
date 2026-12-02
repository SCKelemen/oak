package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/diagnostic"
)

// Labels and call targets share an object's name space, and the encoder
// resolves a name to a label of the body first (docs/spec/94-assembler.md,
// "Labels and call targets"). A program function spelled like a generated
// label — head_1, ret_2, endif_3 — was called by a `bl` that the encoder
// turned into a jump to the caller's own label: the build succeeded and the
// program did not return. The generator now never spells a label as a
// program function, and the seam checker refuses a body that does
// (asm.TestCheckerRejections, "label named as a function"). Every function
// here must be lowered and proven, and the program must compute its value.
func TestE2ENativeFunctionsNamedLikeLabels(t *testing.T) {
	requireArm64Host(t)
	source := `pub head_1: (x: u32): u32 = x + u32(1)

pub ret_2: (x: u32): u32 = x > u32(5) ? x - u32(5) | x

pub endif_3: (x: u32): u32 = head_1(x) * u32(2)

pub trap_4: (x: u32): u32 = x / u32(3)

pub arm_5: (x: u32): u32 = x & u32(255)

f: (x: u32): u32 = head_1(x) + ret_2(x) + endif_3(x) + trap_4(x) + arm_5(x)

main: (): i32 {
  (f(u32(1)) == u32(8) ? 0 | 1) +
  (f(u32(9)) == u32(46) ? 0 | 1) +
  (f(u32(300)) == u32(1342) ? 0 | 1)
}
`
	var msgs []string
	comp := New().WithSource("labels.oak", source).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d.Source == "native" {
			msgs = append(msgs, d.Message)
		}
	})
	model, err := comp.SemanticModel().Get()
	if err != nil {
		t.Fatalf("the native lane must build the program: %v\n%s", err, strings.Join(msgs, "\n"))
	}
	for _, name := range []string{"head_1", "ret_2", "endif_3", "trap_4", "arm_5", "f"} {
		verdict, lowered := model.NativeVerdicts[name]
		if !lowered {
			t.Errorf("%s was not lowered natively\n%s", name, strings.Join(msgs, "\n"))
			continue
		}
		if verdict.Kind != asm.VerdictProven {
			t.Errorf("%s: want proven, got %s: %s", name, verdict.Kind, verdict.Message)
		}
	}
	if failures, abnormal := runNativeLane(t, "labels", source); abnormal || failures != 0 {
		t.Errorf("%d of 3 rows computed the wrong value on the native lane (abnormal exit: %v)", failures, abnormal)
	}
}
