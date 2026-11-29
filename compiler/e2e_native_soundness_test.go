package compiler

import (
	"regexp"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/nativegen"
	"github.com/SCKelemen/oak/target"
)

func nativeModelWithTarget(t *testing.T, filename, source string, tgt *target.Target) (*SemanticModel, string, Compilation) {
	t.Helper()
	var msgs []string
	comp := New().WithSource(filename, source).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d.Source == "native" {
			msgs = append(msgs, d.Message)
		}
	})
	if tgt != nil {
		comp = comp.WithTarget(*tgt)
	}
	model, err := comp.SemanticModel().Get()
	if err != nil {
		t.Fatalf("native compilation failed: %v\n%s", err, strings.Join(msgs, "\n"))
	}
	return model, strings.Join(msgs, "\n"), comp
}

// Optimizer F4: freestanding/arm64 must not auto-vectorize scalar loops into
// NEON instructions or vector registers.
func TestNativeFreestandingArm64EmitsNoNeon(t *testing.T) {
	src := `
pub sum: (v: []u32): u32 {
  i: u32 = 0
  acc: u32 = 0
  while i < len(v) {
    acc = acc + v[i]
    i = i + u32(1)
  }
  acc
}
`
	tgt := target.Target{OS: target.OSFreestanding, Arch: target.ArchArm64}
	model, joined, _ := nativeModelWithTarget(t, "freestanding_sum.oak", src, &tgt)
	var sumFn *asm.Function
	for _, fn := range model.AsmFunctions {
		if fn.Name == "sum" {
			sumFn = fn
		}
	}
	if sumFn == nil {
		t.Fatalf("sum was not lowered natively:\n%s", joined)
	}
	if v := model.NativeVerdicts["sum"]; v.Kind != asm.VerdictProven {
		t.Fatalf("sum verdict = %s (%s), want proven", v.Kind, v.Message)
	}
	text := strings.ToLower(nativegen.Describe(sumFn))
	vecReg := regexp.MustCompile(`\b[vdqshb][0-9]+\b`)
	if vecReg.MatchString(text) {
		t.Fatalf("freestanding/arm64 scalar loop emitted NEON/FP registers:\n%s", text)
	}
}

// Native F1a: zero-initializing an odd-sized record local returned indirectly
// through x8 must not write past the record's byte extent.
func TestNativeOddSizedRecordZeroInit(t *testing.T) {
	requireArm64Host(t)
	src := `
B17: type = struct {
  packed: [16]u8
  scale: u8
}
B19: type = struct {
  packed: [16]u8
  tag: u16
  flags: u8
}

make17: (k: u8): B17 {
  block: B17
  block.scale = k
  i: u32 = u32(0)
  while i < u32(16) {
    block.packed[i] = u8_trunc_u32(i) + k
    i = i + u32(1)
  }
  block
}

make19: (k: u8): B19 {
  block: B19
  block.tag = u16(k) + u16(3)
  block.flags = k
  block
}

main: (): i32 {
  b17: B17 = make17(u8(3))
  b19: B19 = make19(u8(5))
  ok: Bool = b17.packed[5] == u8(8) && b17.scale == u8(3) && b19.tag == u16(8) && b19.flags == u8(5) && b19.packed[0] == u8(0)
  ok ? 42 | 1
}
`
	model, joined, comp := nativeModelWithTarget(t, "odd_record.oak", src, nil)
	for _, name := range []string{"make17", "make19"} {
		if v := model.NativeVerdicts[name]; v.Kind != asm.VerdictProven {
			t.Fatalf("%s verdict = %s (%s), want proven\n%s", name, v.Kind, v.Message, joined)
		}
	}
	_, code, abnormal := buildAndRunFrom(t, "odd_record_native", comp)
	if abnormal || code != 42 {
		t.Fatalf("native: exit=(%d, abnormal=%v), want 42", code, abnormal)
	}
}

// Native F1c: a ninth f32 parameter on linux/arm64 (AAPCS64 8-byte stack slot,
// 4-byte ldr sN load) must pass the seam checker and verify.
func TestNativeLinuxArm64StackFloatParam(t *testing.T) {
	src := `
sum9: (a: f32, b: f32, c: f32, d: f32, e: f32, f: f32, g: f32, h: f32, i: f32, n: u32): f32 {
  s: f32 = a + b + c + d + e + f + g + h
  t: u32 = u32(0)
  while t < n {
    s = s + i
    t = t + u32(1)
  }
  s
}

main: (): i32 {
  r: f32 = sum9(f32(1.0), f32(2.0), f32(3.0), f32(4.0), f32(5.0), f32(6.0), f32(7.0), f32(8.0), f32(0.5), u32(4))
  r == f32(38.0) ? 42 | 1
}
`
	tgt := target.Target{OS: target.OSLinux, Arch: target.ArchArm64}
	model, joined, _ := nativeModelWithTarget(t, "linux_f9.oak", src, &tgt)
	if v := model.NativeVerdicts["sum9"]; v.Kind != asm.VerdictProven {
		t.Fatalf("linux/arm64 sum9 verdict = %s (%s), want proven\n%s", v.Kind, v.Message, joined)
	}
}

// Red Team Arith F10 & Native F1e/F2 #2: i32_trunc_f32(-2^31) must succeed
// (not trap due to binary32 rounding of -2^31 - 1), out-of-range/NaN must trap
// identically on both sides, and the verifier's Oak model must match.
func TestNativeFloatTruncLowerBoundAndNaNTrap(t *testing.T) {
	requireArm64Host(t)
	validSrc := `
pub low: (x: f32): i32 = i32_trunc_f32(x)
main: (): i32 {
  min_i32: i32 = i32(0) - i32(2147483647) - i32(1)
  low(f32(-2147483648.0)) == min_i32 ? 42 | 1
}
`
	model, joined, comp := nativeModelWithTarget(t, "trunc_low.oak", validSrc, nil)
	if v := model.NativeVerdicts["low"]; v.Kind != asm.VerdictProven {
		t.Fatalf("low verdict = %s (%s), want proven\n%s", v.Kind, v.Message, joined)
	}
	_, code, abnormal := buildAndRunFrom(t, "trunc_low_native", comp)
	if abnormal || code != 42 {
		t.Fatalf("native low(-2^31): exit=(%d, abnormal=%v), want 42", code, abnormal)
	}
	if cCode, cAbn := buildAndRun(t, "trunc_low_c", validSrc); cAbn || cCode != 42 {
		t.Fatalf("C low(-2^31): exit=(%d, abnormal=%v), want 42", cCode, cAbn)
	}

	// Next smaller f32 (-2^31 - 256) must prove equal to Oak and keep its
	// lower-bound trap guard (`b.lt`, never `b.le`).
	belowMinSrc := `
pub low: (x: f32): i32 = i32_trunc_f32(x)
main: (): i32 {
  _ = low(f32(-2147483904.0))
  0
}
`
	belowModel, belowJoined, _ := nativeModelWithTarget(t, "trunc_below.oak", belowMinSrc, nil)
	if v := belowModel.NativeVerdicts["low"]; v.Kind != asm.VerdictProven {
		t.Fatalf("below-min low verdict = %s (%s), want proven\n%s", v.Kind, v.Message, belowJoined)
	}
	var lowFn *asm.Function
	for _, fn := range belowModel.AsmFunctions {
		if fn.Name == "low" {
			lowFn = fn
		}
	}
	if lowFn == nil {
		t.Fatal("low was not lowered natively")
	}
	lowAsm := nativegen.Describe(lowFn)
	if !strings.Contains(lowAsm, "b.lt ") || !strings.Contains(lowAsm, "brk #1") || strings.Contains(lowAsm, "b.le ") {
		t.Fatalf("i32_trunc_f32 must guard -2^31 with b.lt (not b.le) and brk #1:\n%s", lowAsm)
	}

	// Native F1e: runtime NaN truncation in main must verify without false
	// mismatch (Oak's model records the NaN truncation trap).
	nanSrc := `
opaque: (x: u64, n: u32): u64 {
  r: u64 = x
  i: u32 = u32(0)
  while i < n {
    r = r + u64(1)
    i = i + u32(1)
  }
  r
}
main: (): i32 {
  x: f64 = f64_bits_u64(opaque(u64(9221120237041090559), u32(1)))
  i32_trunc_f64(x)
}
`
	nanModel, nanJoined, _ := nativeModelWithTarget(t, "trunc_nan.oak", nanSrc, nil)
	if v := nanModel.NativeVerdicts["main"]; v.Kind == asm.VerdictMismatch {
		t.Fatalf("native NaN truncation main returned false mismatch: %s\n%s", v.Message, nanJoined)
	}
}

// Native F1b & F2 #3/#4: storing a record literal with an array field through
// a span must write the array leaf memory and model the span bounds trap.
func TestNativeRecordSpanArrayFieldStoreAndBoundsTrap(t *testing.T) {
	requireArm64Host(t)
	src := `
R5: type = struct {
  a: [4]u8
  b: u8
}

set5: (s: [*]R5, i: u32, k: u8): () {
  s[i] = R5 { a: [4]u8{ k, k + u8(1), k + u8(2), k + u8(3) }, b: k + u8(4) }
}

main: (): i32 {
  xs: [3]R5
  set5(span(&xs), u32(1), u8(10))
  ok: Bool = xs[1].a[0] == u8(10) && xs[1].a[3] == u8(13) && xs[1].b == u8(14) && xs[2].a[0] == u8(0)
  ok ? 42 | 1
}
`
	model, joined, comp := nativeModelWithTarget(t, "record_span_array.oak", src, nil)
	if v := model.NativeVerdicts["set5"]; v.Kind != asm.VerdictProven {
		t.Fatalf("set5 verdict = %s (%s), want proven\n%s", v.Kind, v.Message, joined)
	}
	_, code, abnormal := buildAndRunFrom(t, "record_span_array_native", comp)
	if abnormal || code != 42 {
		t.Fatalf("native: exit=(%d, abnormal=%v), want 42", code, abnormal)
	}
}

// Native F1d & F2 #1: a 64-bit index >= 2^32 must trap in the verifier's Oak
// model rather than being truncated modulo 2^32.
func TestNativeU64IndexTrapMatchesMachine(t *testing.T) {
	requireArm64Host(t)
	paramSrc := `
pub at64: (v: []u32, i: u64): u32 = v[i]
main: (): i32 {
  xs: [4]u32 = [4]u32{ u32(3), u32(5), u32(7), u32(9) }
  at64(view(&xs), u64(2)) == u32(7) ? 42 | 1
}
`
	model, joined, comp := nativeModelWithTarget(t, "at64_param.oak", paramSrc, nil)
	if v := model.NativeVerdicts["at64"]; v.Kind != asm.VerdictProven {
		t.Fatalf("at64 verdict = %s (%s), want proven\n%s", v.Kind, v.Message, joined)
	}
	_, code, abnormal := buildAndRunFrom(t, "at64_param_native", comp)
	if abnormal || code != 42 {
		t.Fatalf("native at64: exit=(%d, abnormal=%v), want 42", code, abnormal)
	}

	trapSrc := `
opaque: (x: u64, n: u32): u64 {
  r: u64 = x
  i: u32 = u32(0)
  while i < n {
    r = r + u64(1)
    i = i + u32(1)
  }
  r
}
main: (): i32 {
  xs: [4]u32 = [4]u32{ u32(3), u32(5), u32(7), u32(9) }
  i: u64 = opaque(u64(4294967295), u32(2))
  v: []u32 = view(&xs)
  i32_bits_u32(v[i])
}
`
	trapModel, trapJoined, _ := nativeModelWithTarget(t, "at64_trap.oak", trapSrc, nil)
	if v := trapModel.NativeVerdicts["main"]; v.Kind != asm.VerdictProven {
		t.Fatalf("at64 trap main verdict = %s (%s), want proven\n%s", v.Kind, v.Message, trapJoined)
	}
	var mainFn *asm.Function
	for _, fn := range trapModel.AsmFunctions {
		if fn.Name == "main" {
			mainFn = fn
		}
	}
	if mainFn == nil {
		t.Fatal("at64 trap main was not lowered natively")
	}
	if mainAsm := nativegen.Describe(mainFn); !strings.Contains(mainAsm, "lsr ") || !strings.Contains(mainAsm, "brk #1") {
		t.Fatalf("u64 index trap must guard high 32 bits and trap:\n%s", mainAsm)
	}
}
