package compiler

import (
	"os"
	"path/filepath"
	"runtime"
	"testing"
)

func requireOperandOrder(t *testing.T, source string, want int) {
	t.Helper()
	if got := interpretChecked(t, source); int64(want) != got {
		t.Fatalf("checked interpreter returned %d, want %d", got, want)
	}
	comp := New().WithSource("operands.oak", source)
	t.Run("C", func(t *testing.T) {
		if _, code, abnormal := buildAndRunFrom(t, "operands", comp); abnormal || code != want {
			t.Fatalf("C exit %d, abnormal %t, want %d", code, abnormal, want)
		}
	})
	t.Run("mixed", func(t *testing.T) {
		requireArm64Host(t)
		if _, code, abnormal := buildAndRunFrom(t, "operands", comp.WithNativeBodies().WithNativeAsm()); abnormal || code != want {
			t.Fatalf("mixed ARM64 exit %d, abnormal %t, want %d", code, abnormal, want)
		}
	})
	t.Run("verified_ARM64", func(t *testing.T) {
		code, abnormal := runVerifiedOperandProgram(t, comp)
		if abnormal || code != want {
			t.Fatalf("verified ARM64 exit %d, abnormal %t, want %d", code, abnormal, want)
		}
	})
}

func runVerifiedOperandProgram(t *testing.T, comp Compilation) (int, bool) {
	t.Helper()
	requireArm64Host(t)
	if runtime.GOOS != "darwin" && runtime.GOOS != "linux" {
		t.Skip("requires an ARM64 host executable supported by the Oak linker")
	}
	image, err := comp.WithVerifiedProfile().EmitExecutable().Get()
	if err != nil {
		t.Fatal(err)
	}
	if runtime.GOOS == "darwin" {
		return runOakMachO(t, "operands", image)
	}
	path := filepath.Join(t.TempDir(), "operands")
	if err := os.WriteFile(path, image, 0o755); err != nil {
		t.Fatal(err)
	}
	_, code, abnormal := runE2EBinary(t, path)
	return code, abnormal
}

func TestNativeScalarOperandEvaluation(t *testing.T) {
	requireOperandOrder(t, `
sum: (n: u32): u32 {
  x: u32 = n
  result: u32 = x + (true ? { x = x + 1; x } | u32(0))
  result
}
signed: (n: i32): i32 {
  x: i32 = n
  x - (true ? { x = x + 1; x } | i32(0))
}
comparison: (n: u32): u32 {
  x: u32 = n
  x < (true ? { x = x + 1; x } | u32(0)) ? u32(11) | u32(12)
}
product: (n: u32, scale: u32): u32 {
  x: u32 = n
  (x * scale) + (true ? { x = x + 1; x } | u32(0))
}
quotient: (n: u32): u32 {
  x: u32 = n
  x / (true ? { x = 2; x } | u32(1))
}
remainder: (n: u32): u32 {
  x: u32 = n
  x % (true ? { x = 2; x } | u32(1))
}
float_sum: (n: f64): f64 {
  x: f64 = n
  x + (true ? { x = x + 1.0; x } | 0.0)
}
twice: (n: f32): f32 {
  x: f32 = n
  (true ? { x = x + 1.0; x } | 0.0) + (true ? { x = x + 1.0; x } | 0.0)
}
main: (): i32 {
  assert(signed(-2) == -1)
  assert(comparison(5) == 11)
  assert(product(5,2) == 16)
  assert(quotient(5) == 2)
  assert(remainder(5) == 1)
  assert(float_sum(5.0) == 11.0)
  assert(twice(5.0) == 13.0)
  i32_bits_u32(sum(5))
}
`, 11)
}

func TestNativeSIMDOperandEvaluation(t *testing.T) {
	requireOperandOrder(t, `
sum: (n: f32): f32 {
  v: simd.F32x4 = simd.splat_f32x4(n)
  next: simd.F32x4 = simd.add_f32x4(v, true ? { v = simd.splat_f32x4(6.0); v } | v)
  simd.extract_f32x4(next, u32(0))
}
main: (): i32 = i32_trunc_f32(sum(5.0))
`, 11)
}

func TestNativeSIMDStoreCapturesIndexBeforeValue(t *testing.T) {
	requireOperandOrder(t, `
fill: (v: [*]u8): () {
  i: u32 = 0
  simd.store_u8x16(v, i, true ? { i = 1; simd.splat_u8x16(u8(42)) } | simd.splat_u8x16(u8(1)))
}
main: (): i32 {
  data: [17]u8
  fill(span(&data))
  i32(data[0])
}
`, 42)
}

func TestNativeShortCircuitLocalEffects(t *testing.T) {
	requireOperandOrder(t, `
both: (b: Bool): u32 {
  x: u32 = 7
  a: Bool = b && ((true ? { x = 42; u32(7) } | u32(0)) == u32(7))
  x
}
either: (b: Bool): u32 {
  x: u32 = 7
  a: Bool = b || ((true ? { x = 42; u32(7) } | u32(0)) == u32(7))
  x
}
aggregate: (b: Bool): u32 {
  xs: [2]u32 = [7,9]
  a: Bool = b && ((true ? { xs[0] = 42; xs[1] } | u32(0)) == u32(9))
  xs[0]
}
main: (): i32 {
  assert(both(false) == 7)
  assert(both(true) == 42)
  assert(either(true) == 7)
  assert(either(false) == 42)
  assert(aggregate(false) == 7)
  i32_bits_u32(aggregate(true))
}
`, 42)
}

const guardedScanSource = `
nonzero: (src: []u8, offset: u32): Bool = src[offset] != u8(0)
scan: (src: []u8): Bool {
  offset: u32 = u32(0)
  while nonzero(src, offset) { offset = offset + u32(1) }
  true
}
and_scan: (take: Bool, src: []u8): Bool = take && scan(src)
or_scan: (done: Bool, src: []u8): Bool = done || scan(src)
`

func TestNativeShortCircuitHeaderRead(t *testing.T) {
	requireOperandOrder(t, guardedScanSource+`
DATA: [3]u8 = [3]u8{1, 2, 0}
main: (): i32 {
  data: []u8 = view(&DATA)
  empty: []u8 = subslice(data, u32(0), u32(0))
  !and_scan(false, empty) && or_scan(true, empty) && and_scan(true, data) && or_scan(false, data) ? i32(0) | i32(1)
}
`, 0)

	for _, call := range []string{"and_scan(true, short)", "or_scan(false, short)"} {
		t.Run(call, func(t *testing.T) {
			// The terminator exists in the backing array just past the end of the view.
			comp := New().WithSource("selected.oak", guardedScanSource+`
DATA: [3]u8 = [3]u8{1, 2, 0}
main: (): i32 {
  data: []u8 = view(&DATA)
  short: []u8 = subslice(data, u32(0), u32(2))
  `+call+` ? i32(0) | i32(1)
}
`)
			if code, abnormal := runVerifiedOperandProgram(t, comp); !abnormal {
				t.Fatalf("scan past the end of the view exited normally with %d", code)
			}
		})
	}
}
