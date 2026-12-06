package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// An instance is named by the checker's spelling of its value argument.
// The native lane spelled the argument itself, from the literal's signed
// field, so for `Tag[18446744073709551615]` it asked for a declaration
// `Tag_-1` that does not exist: the function that names the type in a
// local, a field or a parameter was left to the C backend, where the same
// program at 41 was a proven unit of the lane
// (docs/spec/94-assembler.md §9, "The name of an instance at a wide
// value"). Each program here is lowered whole at 41, at 2^63 and at
// 2^64-1, with the same lines of the lane, and gives 42.
func TestE2ENativeInstanceAtAWideValueArgument(t *testing.T) {
	requireArm64Host(t)
	programs := []struct{ name, source string }{
		{"a local with a value", "Tag[N: u64]: type = struct { x: u8 }\nmain: (): i32 {\n  t: Tag[V] = Tag { x: 42 }\n  i32(t.x)\n}\n"},
		{"a field", "Tag[N: u64]: type = struct { x: u8 }\nHolder: type = struct { t: Tag[V] }\nmain: (): i32 {\n  h: Holder\n  i32(h.t.x) + 42\n}\n"},
		{"a parameter of a called function", "Tag[N: u64]: type = struct { x: u8 }\n\nread: (t: Tag[V]): u8 = t.x\n\nmain: (): i32 {\n  t: Tag[V] = Tag { x: 42 }\n  i32(read(t))\n}\n"},
		{"a local handed to an instance", "Tag[N: u64]: type = struct { x: u8 }\ntag_of[M: u64]: (t: Tag[M]): u64 = M\nmain: (): i32 {\n  t: Tag[V]\n  tag_of(t) == u64(V) ? 42 | 7\n}\n"},
	}
	lines := func(t *testing.T, source string) string {
		var msgs []string
		comp := New().WithSource("wide_value.oak", source).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
			if d.Source == "native" {
				msgs = append(msgs, d.Message)
			}
		})
		if _, err := comp.SemanticModel().Get(); err != nil {
			t.Fatalf("the native lane must build the program: %v\n%s", err, strings.Join(msgs, "\n"))
		}
		return strings.Join(msgs, "\n")
	}
	for _, program := range programs {
		t.Run(program.name, func(t *testing.T) {
			small := lines(t, strings.ReplaceAll(program.source, "V", "41"))
			if strings.Contains(small, "left to the C backend") || !strings.Contains(small, "asm unit main: proven") {
				t.Fatalf("at 41 main is not a proven unit of the lane; the test's premise is gone:\n%s", small)
			}
			for _, value := range []string{"9223372036854775808", "18446744073709551615"} {
				source := strings.ReplaceAll(program.source, "V", value)
				report := lines(t, source)
				if strings.Contains(report, "left to the C backend") {
					t.Errorf("at %s a function is left to the C backend:\n%s", value, report)
				}
				if !strings.Contains(report, "asm unit main: proven") {
					t.Errorf("at %s main is not proven:\n%s", value, report)
				}
				if got, want := strings.Count(report, ": proven"), strings.Count(small, ": proven"); got != want {
					t.Errorf("at %s the lane proves %d units, at 41 it proves %d:\n%s", value, got, want, report)
				}
				if code, abnormal := runNativeLane(t, "wide_value", source); abnormal || code != 42 {
					t.Errorf("at %s the native lane gives %d, want 42 (abnormal %v)", value, code, abnormal)
				}
			}
		})
	}
}
