package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// A vector load or store through a local view of an owned array, or
// through the view parameter of a function the lane expands at a call that
// passes `view(&array)`, is an access of the array
// (docs/spec/94-assembler.md §9, "A vector access through a view of an
// array"). The lane lowered it the span's way: the element's address
// formed from the array's, then sixteen bytes read through it. The checker
// knows that address as one element of a region and refused the read, so
// the build ended in an error on a program the C lane runs. Each program
// here builds on the native lane and exits 0, and `value` is proven where
// the verifier follows the body (a store through a span local it does not,
// and the verdict is the trusted one, labeled so).
func TestE2ENativeVectorAccessThroughAViewOfAnArray(t *testing.T) {
	requireArm64Host(t)
	const data = "data: [7]u32 = [u32(1), u32(2), u32(3), u32(4), u32(5), u32(6), u32(7)]\n\n"
	const op = "op: (v: []u32, at: u32): simd.U32x4 effects { } = simd.load_u32x4(v, at)\n\n"
	const sum = "  u64(out[0]) + u64(out[3])\n}\n\nmain: (): i32 = value() == u64(7) ? 0 | 1\n"
	cases := []struct {
		name, source string
		trusted      bool
	}{
		{"callee_loads_from_a_view_of_a_global", op + data + `value: (): u64 {
  out: [4]u32
  simd.store_u32x4(span(&out), u32(0), op(view(&data), u32(1)))
` + sum, false},
		{"callee_loads_from_a_view_of_a_local", op + `value: (): u64 {
  data: [7]u32 = [u32(1), u32(2), u32(3), u32(4), u32(5), u32(6), u32(7)]
  out: [4]u32
  simd.store_u32x4(span(&out), u32(0), op(view(&data), u32(1)))
` + sum, false},
		{"callee_result_reduced", op + data + `value: (): u64 {
  simd.any_u32x4(op(view(&data), u32(1))) ? u64(7) | u64(0)
}

main: (): i32 = value() == u64(7) ? 0 | 1
`, false},
		{"local_view_of_a_global", data + `value: (): u64 {
  v: []u32 = view(&data)
  out: [4]u32
  simd.store_u32x4(span(&out), u32(0), simd.load_u32x4(v, u32(1)))
` + sum, false},
		{"store_through_a_local_span", data + `value: (): u64 {
  out: [6]u32
  s: [*]u32 = span(&out)
  simd.store_u32x4(s, u32(2), simd.load_u32x4(view(&data), u32(1)))
  u64(s[2]) + u64(s[5])
}

main: (): i32 = value() == u64(7) ? 0 | 1
`, true},
		{"byte_view", "bytes: (v: []u8, at: u32): simd.U8x16 effects { } = simd.load_u8x16(v, at)\n\n" + `table: [20]u8 = [u8(0), u8(1), u8(2), u8(3), u8(4), u8(5), u8(6), u8(7), u8(8), u8(9), u8(10), u8(11), u8(12), u8(13), u8(14), u8(15), u8(16), u8(17), u8(18), u8(19)]

value: (): u64 {
  out: [16]u8
  simd.store_u8x16(span(&out), u32(0), bytes(view(&table), u32(2)))
  u64(out[0]) + u64(out[3])
}

main: (): i32 = value() == u64(7) ? 0 | 1
`, false},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			var msgs []string
			comp := New().WithSource(tc.name+".oak", tc.source).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
				if d.Source == "native" {
					msgs = append(msgs, d.Message)
				}
			})
			report := func() string { return strings.Join(msgs, "\n") }
			if _, err := comp.SemanticModel().Get(); err != nil {
				t.Fatalf("the native lane must build the program: %v\n%s", err, report())
			}
			want := "asm unit value: proven"
			if tc.trusted {
				want = "asm unit value: not verified"
			}
			if !strings.Contains(report(), want) {
				t.Errorf("the report lacks %q:\n%s", want, report())
			}
			if failures, abnormal := runNativeLane(t, tc.name, tc.source); abnormal || failures != 0 {
				t.Errorf("the native lane computed another value: exit %d, abnormal %v\n%s", failures, abnormal, report())
			}
		})
	}
}

// A vector load at an index that is no literal, through a local view of an
// owned array, has no form the checker admits: the function is left to the
// C backend and the program still builds and runs.
func TestE2ENativeVectorLoadAtAComputedIndexOfAnArrayView(t *testing.T) {
	requireArm64Host(t)
	const source = `data: [7]u32 = [u32(1), u32(2), u32(3), u32(4), u32(5), u32(6), u32(7)]

value: (k: u32): u64 {
  v: []u32 = view(&data)
  out: [4]u32
  simd.store_u32x4(span(&out), u32(0), simd.load_u32x4(v, k))
  u64(out[0]) + u64(out[3])
}

main: (): i32 = value(u32(1)) == u64(7) ? 0 | 1
`
	var msgs []string
	comp := New().WithSource("computed.oak", source).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d.Source == "native" {
			msgs = append(msgs, d.Message)
		}
	})
	if _, err := comp.SemanticModel().Get(); err != nil {
		t.Fatalf("the native lane must build the program: %v\n%s", err, strings.Join(msgs, "\n"))
	}
	if report := strings.Join(msgs, "\n"); !strings.Contains(report, "value left to the C backend") {
		t.Errorf("value was not left to the C backend:\n%s", report)
	}
	if failures, abnormal := runNativeLane(t, "computed", source); abnormal || failures != 0 {
		t.Errorf("the program computed another value: exit %d, abnormal %v", failures, abnormal)
	}
}

// A vector load through a `subslice` local of a span parameter. The lane
// compares the count in a scratch register, copies it to the derived
// span's home, and writes the slack difference `sub wT, wL, #4` to the
// freed scratch register. The checker stated the slack fact against the
// span's primary length register, which was that scratch register, so the
// write that made the fact also dropped it, and the sixteen bytes were
// refused ("memory operands go through the declared sp frame or a bound
// span base"). The fact now names a length register that survives the
// write (docs/spec/94-assembler.md §9, "A slack fact names a live
// length").
func TestE2ENativeVectorLoadThroughASubsliceLocal(t *testing.T) {
	requireArm64Host(t)
	const source = `value: (v: []u32): u64 {
  len(v) >= u32(6) ? {
    w: []u32 = subslice(v, u32(1), u32(6))
    simd.any_u32x4(simd.load_u32x4(w, u32(1))) ? u64(v[2]) + u64(v[5]) | u64(0)
  } | u64(0)
}

data: [7]u32 = [u32(1), u32(2), u32(3), u32(4), u32(5), u32(6), u32(7)]

main: (): i32 = value(view(&data)) == u64(9) ? 0 | 1
`
	var msgs []string
	comp := New().WithSource("subslice.oak", source).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d.Source == "native" {
			msgs = append(msgs, d.Message)
		}
	})
	if _, err := comp.SemanticModel().Get(); err != nil {
		t.Fatalf("the native lane must build the program: %v\n%s", err, strings.Join(msgs, "\n"))
	}
	if report := strings.Join(msgs, "\n"); !strings.Contains(report, "asm unit value: proven") {
		t.Errorf("value is not proven on the native lane:\n%s", report)
	}
	if failures, abnormal := runNativeLane(t, "subslice", source); abnormal || failures != 0 {
		t.Errorf("the native lane computed another value: exit %d, abnormal %v", failures, abnormal)
	}
}

// A vector store through a `subslice` local of a span parameter: the
// lanes land at start + i of the root span. The verifier's Oak side logged
// them at i (docs/spec/94-assembler.md §9, "A vector store through a
// derived span"), so the lane's body disagreed with it. The stored lanes
// are read back through the root.
func TestE2ENativeVectorStoreThroughASubsliceLocal(t *testing.T) {
	requireArm64Host(t)
	const source = `put: (s: [*]u32, at: u32, x: simd.U32x4): () effects { } {
  part: [*]u32 = subslice(s, u32(1), u32(5))
  simd.store_u32x4(part, at, x)
}

main: (): i32 {
  cells: [7]u32
  put(span(&cells), u32(1), simd.splat_u32x4(u32(9)))
  cells[1] == u32(0) && cells[2] == u32(9) && cells[5] == u32(9) && cells[6] == u32(0) ? 0 | 1
}
`
	var msgs []string
	comp := New().WithSource("subslice_store.oak", source).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d.Source == "native" {
			msgs = append(msgs, d.Message)
		}
	})
	if _, err := comp.SemanticModel().Get(); err != nil {
		t.Fatalf("the native lane must build the program: %v\n%s", err, strings.Join(msgs, "\n"))
	}
	if report := strings.Join(msgs, "\n"); !strings.Contains(report, "asm unit put_neon_abi: proven") && !strings.Contains(report, "asm unit put: proven") {
		t.Errorf("put is not proven on the native lane:\n%s", report)
	}
	if failures, abnormal := runNativeLane(t, "subslice_store", source); abnormal || failures != 0 {
		t.Errorf("the native lane computed another value: exit %d, abnormal %v", failures, abnormal)
	}
}
