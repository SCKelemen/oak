package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/diagnostic"
)

// An instance of a generic type at a type the root declares under a name
// the language means. The tree writes the argument under the root's
// internal spelling (ast.GivenUpName) and the checker names the instance
// as the program wrote it, so the lane's join of the tree's spellings
// (asm.TypeApplicationName) named no declaration and the function was
// left to the C backend, where the lane lowered it before the root gave
// the name up. The lane and its verifier ask the checker for the
// instance's name (asm.Function.ApplicationName): the functions are
// units again, and the program has its value.
func TestE2ENativeInstanceAtAGivenUpType(t *testing.T) {
	requireArm64Host(t)
	for _, c := range []struct{ name, source string }{
		{"a generic record at the root's type under a called builtin's name", `Pair[T]: type = struct { a: T, b: u32 }
len: type = struct { n: u32 }

second: (p: Pair[len]): u32 = p.b
first: (p: Pair[len]): u32 = p.a.n

main: (): i32 {
  p: Pair[len] = Pair { a: len { n: 40 }, b: 2 }
  first(p) + second(p) == u32(42) ? 42 | 7
}
`},
		{"the root's generic record under a builtin type's name", `u8[T]: type = struct { v: T, w: u32 }

value: (b: u8[u16]): u32 = u32(b.v) + b.w

main: (): i32 {
  b: u8[u16] = u8 { v: 40, w: 2 }
  value(b) == u32(42) ? 42 | 7
}
`},
	} {
		t.Run(c.name, func(t *testing.T) {
			var msgs []string
			comp := New().WithSource("instance.oak", c.source).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
				if d.Source == "native" {
					msgs = append(msgs, d.Message)
				}
			})
			report := func() string { return strings.Join(msgs, "\n") }
			model, err := comp.SemanticModel().Get()
			if err != nil {
				t.Fatalf("the native lane must build the program: %v\n%s", err, report())
			}
			for name, reason := range model.NativeFallbacks {
				if name != "main" {
					t.Errorf("%s is left to the C backend (%s):\n%s", name, reason, report())
				}
			}
			for name, v := range model.NativeVerdicts {
				if v.Kind == asm.VerdictMismatch {
					t.Errorf("%s: %s", name, v.Message)
				}
			}
			if strings.Contains(report(), "0own_") {
				t.Errorf("the report prints an internal spelling:\n%s", report())
			}
			if code, abnormal := runNativeLane(t, "instance", c.source); abnormal || code != 42 {
				t.Errorf("the native lane gives %d, want 42 (abnormal %v)\n%s", code, abnormal, report())
			}
		})
	}
}
