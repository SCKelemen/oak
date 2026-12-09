package compiler

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/diagnostic"
)

// A pattern binder that shadows a local of its name is the binder inside
// its arm only (docs/spec/94-assembler.md, "A pattern binder that shadows a
// local"). The verifier's reading of the Oak body merged the payload into
// the outer local where the arms join, so it judged correct machine code
// different from a body it had misread: `x: u32 = 1` followed by
// `o ? .Some(x) => x | .None => 0` left x holding the payload. Each body
// here must be proven and compute the language's value at run time.
func TestE2ENativeArmBinderShadowsLocal(t *testing.T) {
	// Native lowering and its execution need an AArch64 host: the x86-64 CI
	// shards have no native lane, so no native verdict is produced there.
	requireArm64Host(t)
	const prelude = "Opt: type = None | Some: u32\n\nPair: type = struct {\n  a: u32\n  b: u32\n}\n\nBox: type = Empty | Full: Pair\n\n"
	values := []uint32{0, 1, 7, 4294967295}
	eq := func(call string, want uint32) string { return fmt.Sprintf("(%s == u32(%d) ? 0 | 1)", call, want) }
	for _, c := range []struct {
		name, decl string
		checks     func() []string
	}{
		{"value match", "f: (o: Opt): u32 {\n  x: u32 = 1\n  y: u32 = o ? .Some(x) => x | .None => u32(0)\n  x * u32(10) + y\n}", func() (out []string) {
			for _, v := range values {
				out = append(out, eq(fmt.Sprintf("f(.Some(u32(%d)))", v), 10+v))
			}
			return append(out, eq("f(.None)", 10))
		}},
		{"another arm writes the local", "f: (o: Opt): u32 {\n  x: u32 = 1\n  y: u32 = 0\n  o ? .Some(x) => { y = x } | .None => { x = u32(7) }\n  x * u32(10) + y\n}", func() (out []string) {
			for _, v := range values {
				out = append(out, eq(fmt.Sprintf("f(.Some(u32(%d)))", v), 10+v))
			}
			return append(out, eq("f(.None)", 70))
		}},
		{"binder of another kind", "f: (o: Box): u32 {\n  x: u32 = 3\n  y: u32 = o ? .Full(x) => x.a + x.b | .Empty => u32(0)\n  x * u32(10) + y\n}", func() (out []string) {
			for _, v := range values {
				out = append(out, eq(fmt.Sprintf("f(.Full(Pair{a: u32(%d), b: u32(2)}))", v), 30+v+2))
			}
			return append(out, eq("f(.Empty)", 30))
		}},
		{"two matches reuse the binder", "f: (o: Opt, p: Opt): u32 {\n  x: u32 = 1\n  y: u32 = o ? .Some(x) => x | .None => u32(0)\n  z: u32 = p ? .Some(x) => x + x | .None => u32(5)\n  x * u32(100) + y + z\n}", func() (out []string) {
			for _, v := range values {
				out = append(out, eq(fmt.Sprintf("f(.Some(u32(%d)), .Some(u32(3)))", v), 100+v+6))
				out = append(out, eq(fmt.Sprintf("f(.None, .Some(u32(%d)))", v), 100+v+v))
			}
			return append(out, eq("f(.None, .None)", 105))
		}},
	} {
		t.Run(c.name, func(t *testing.T) {
			checks := c.checks()
			source := fmt.Sprintf("%s%s\n\nmain: (): i32 {\n  %s\n}\n", prelude, c.decl, strings.Join(checks, " +\n  "))
			var msgs []string
			comp := New().WithSource("shadow.oak", source).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
				if d.Source == "native" {
					msgs = append(msgs, d.Message)
				}
			})
			model, err := comp.SemanticModel().Get()
			if err != nil {
				t.Fatalf("the native lane must build the body: %v\n%s\n%s", err, strings.Join(msgs, "\n"), source)
			}
			verdict, lowered := model.NativeVerdicts["f"]
			if !lowered {
				t.Fatalf("f was not lowered natively\n%s\n%s", strings.Join(msgs, "\n"), source)
			}
			if verdict.Kind != asm.VerdictProven {
				t.Errorf("want proven, got %s: %s\n%s", verdict.Kind, verdict.Message, source)
			}
			if failures, abnormal := runNativeLane(t, "shadow", source); abnormal || failures != 0 {
				t.Errorf("%d of %d rows computed the wrong value on the native lane (abnormal exit: %v)\n%s", failures, len(checks), abnormal, source)
			}
		})
	}
}
