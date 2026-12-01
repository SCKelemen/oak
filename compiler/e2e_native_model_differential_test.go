package compiler

import (
	"fmt"
	"math"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/diagnostic"
)

// The bodies on which the verifier's Oak-side model disagreed with the
// interpreter (asm.TestModelDifferential, 2026-12-01;
// docs/spec/94-assembler.md, "The model differential"), on the native lane
// and the C lane against values computed here in Go. The native lowering
// reads the checker's types and computed every one of them correctly; the
// Oak side guessed a narrower width, so the verifier called the correct
// machine code a mismatch and the build was refused. Each body must now
// build, compute the language's value on both lanes, and carry no mismatch.
// asm.TestVerifyConditionalTypedByItsContext and its neighbors hold the
// other half: machine code computing the old reading is not proven.
func TestE2ENativeModelDifferentialFindings(t *testing.T) {
	bools := []bool{false, true}
	u8s := []uint8{0, 1, 33, 100, 127, 128, 200, 255}
	u16s := []uint16{0, 1, 255, 256, 27967, 32767, 32768, 65535}
	u32s := []uint32{0, 1, 255, 65536, 4294967293, 4294967295}
	f32s := []float32{1, -0.1, 2.5, 1e20, -3.5e-12, 16777216}
	i32 := func(v int32) string { return fmt.Sprintf("i32_bits_u32(u32(%d))", uint32(v)) }
	i16 := func(v int16) string { return fmt.Sprintf("i16_bits_u16(u16(%d))", uint16(v)) }
	f32 := func(v float32) string { return fmt.Sprintf("f32_bits_u32(u32(0x%x))", math.Float32bits(v)) }
	f64bits := func(call string, want float64) string {
		return fmt.Sprintf("(u64_bits_f64(%s) == u64(0x%x) ? 0 | 1)", call, math.Float64bits(want))
	}
	eq := func(call, want string) string { return fmt.Sprintf("(%s == %s ? 0 | 1)", call, want) }
	saturatingAdd16 := func(a, b uint16) uint16 {
		if sum := uint32(a) + uint32(b); sum <= 65535 {
			return uint16(sum)
		}
		return 65535
	}
	saturatingSub16 := func(a, b uint16) uint16 {
		if a < b {
			return 0
		}
		return a - b
	}
	type finding struct {
		name, decl string
		checks     func() []string
	}
	for _, c := range []finding{
		{"negated conditional", "f: (a: u8, b: Bool): u16 = -(b ? a | a)", func() (out []string) {
			for _, a := range u8s {
				for _, b := range bools {
					out = append(out, eq(fmt.Sprintf("f(u8(%d), %t)", a, b), fmt.Sprintf("u16(%d)", -uint16(a))))
				}
			}
			return
		}},
		{"complemented conditional", "f: (a: u8, b: Bool): u32 = ^(b ? a | a)", func() (out []string) {
			for _, a := range u8s {
				for _, b := range bools {
					out = append(out, eq(fmt.Sprintf("f(u8(%d), %t)", a, b), fmt.Sprintf("u32(%d)", ^uint32(a))))
				}
			}
			return
		}},
		{"conditional left of a sum", "f: (a: u32, d: u8, c: Bool): u64 = (c ? d | d) + a", func() (out []string) {
			for _, a := range u32s {
				for _, d := range u8s {
					out = append(out, eq(fmt.Sprintf("f(u32(%d), u8(%d), %t)", a, d, d%2 == 0), fmt.Sprintf("u64(%d)", uint64(d)+uint64(a))))
				}
			}
			return
		}},
		{"conditional left of a shift", "f: (a: u8, c: Bool): u64 = (c ? a | a) << 4", func() (out []string) {
			for _, a := range u8s {
				for _, b := range bools {
					out = append(out, eq(fmt.Sprintf("f(u8(%d), %t)", a, b), fmt.Sprintf("u64(%d)", uint64(a)<<4)))
				}
			}
			return
		}},
		{"conditional of literals", "f: (c: Bool, x: u8): u32 = (c ? 200 | 100) + x", func() (out []string) {
			for _, x := range u8s {
				out = append(out, eq(fmt.Sprintf("f(true, u8(%d))", x), fmt.Sprintf("u32(%d)", 200+uint32(x))))
				out = append(out, eq(fmt.Sprintf("f(false, u8(%d))", x), fmt.Sprintf("u32(%d)", 100+uint32(x))))
			}
			return
		}},
		{"negated saturating sum", "f: (c: u16): u32 = -u16_saturating_add(c, c)", func() (out []string) {
			for _, v := range u16s {
				out = append(out, eq(fmt.Sprintf("f(u16(%d))", v), fmt.Sprintf("u32(%d)", uint32(-saturatingAdd16(v, v)))))
			}
			return
		}},
		{"product with a saturating difference", "f: (a: u8, c: u16): u16 = a * u16_saturating_sub(c, u16(a))", func() (out []string) {
			for _, a := range u8s {
				for _, v := range u16s {
					out = append(out, eq(fmt.Sprintf("f(u8(%d), u16(%d))", a, v), fmt.Sprintf("u16(%d)", uint16(a)*saturatingSub16(v, uint16(a)))))
				}
			}
			return
		}},
		{"product with a trapping sum", "f: (a: i16): i32 = i8_trunc_i16(a) * i16_trapping_add(a, a)", func() (out []string) {
			for _, a := range []int16{0, 1, 63, -5, 100, 300, -1000, 16383, -16384} {
				out = append(out, eq(fmt.Sprintf("f(%s)", i16(a)), i32(int32(int16(int8(a))*(a+a)))))
			}
			return
		}},
		{"intrinsic over literals", "f: (b: f64): Bool = is_normal(1.0e-40)", func() []string {
			return []string{"(f(f64_bits_u64(u64(0))) ? 0 | 1)"}
		}},
		{"intrinsic over literals beside an f32", "f: (b: f32): f64 = copysign(100.0, 0.0) / b", func() (out []string) {
			for _, b := range f32s {
				out = append(out, f64bits(fmt.Sprintf("f(%s)", f32(b)), 100.0/float64(b)))
			}
			return
		}},
		{"conditional of float literals", "f: (c: Bool, b: f32): f64 = (c ? 0.1 | 2.5) - b", func() (out []string) {
			for _, b := range f32s {
				out = append(out, f64bits(fmt.Sprintf("f(true, %s)", f32(b)), 0.1-float64(b)))
				out = append(out, f64bits(fmt.Sprintf("f(false, %s)", f32(b)), 2.5-float64(b)))
			}
			return
		}},
	} {
		t.Run(c.name, func(t *testing.T) {
			checks := c.checks()
			source := fmt.Sprintf("%s\n\nmain: (): i32 {\n  %s\n}\n", c.decl, strings.Join(checks, " +\n  "))
			var msgs []string
			comp := New().WithSource("finding.oak", source).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
				if d.Source == "native" {
					msgs = append(msgs, d.Message)
				}
			})
			model, err := comp.SemanticModel().Get()
			if err != nil {
				t.Fatalf("the native lane must build %s: %v\n%s", c.decl, err, strings.Join(msgs, "\n"))
			}
			if verdict, lowered := model.NativeVerdicts["f"]; lowered && verdict.Kind == asm.VerdictMismatch {
				t.Errorf("f must not be a mismatch: %s", verdict.Message)
			}
			if failures, abnormal := runNativeLane(t, "finding", source); abnormal || failures != 0 {
				t.Errorf("%d of %d rows computed the wrong value on the native lane (abnormal exit: %v)\n%s", failures, len(checks), abnormal, source)
			}
			if failures, abnormal := buildAndRun(t, "finding", source); abnormal || failures != 0 {
				t.Errorf("%d of %d rows computed the wrong value on the C lane (abnormal exit: %v)\n%s", failures, len(checks), abnormal, source)
			}
		})
	}
}
