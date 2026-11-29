package compiler

import (
	"strings"
	"testing"
)

// Scalar views of record views (docs/spec/50-borrowing.md section 8d, the
// ml pilot's F6): view_as[U](rows) is the same storage as a []U when every
// field of the record is U or a fixed array of U, and tensor_strided lays a
// field across positions out as a tensor without a copy.

const scalarViewProgram = `package main

t := import("tensor")

Row: type = struct { q: [2]f32, k: [2]f32, v: [2]f32 }

main: (): i32 = {
  cache: [3]Row = [
    Row { q: [1.0, 2.0], k: [3.0, 4.0], v: [5.0, 6.0] },
    Row { q: [7.0, 8.0], k: [9.0, 10.0], v: [11.0, 12.0] },
    Row { q: [13.0, 14.0], k: [15.0, 16.0], v: [17.0, 18.0] }
  ]
  flat: []f32 = view_as[f32](view(&cache))
  ks: t.Tensor2 = t.tensor_strided(flat, 3, 2, 6, 1, 2)
  len(flat) != 18 ? 10 | flat[0] != 1.0 ? 11 | flat[17] != 18.0 ? 12 |
  t.tensor_at(ks, 0, 0) != 3.0 ? 13 | t.tensor_at(ks, 1, 1) != 10.0 ? 14 | t.tensor_at(ks, 2, 0) != 15.0 ? 15 |
  t.tensor_sum(ks) != 57.0 ? 16 | 42
}
`

func TestE2EScalarViewOfRecords(t *testing.T) {
	root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": scalarViewProgram})
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}
	emitted, err := New().WithPackageDir(root).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(emitted, "oak_0view_as_oak_Row_f32( (oak_view_oak_Row){ cache.v, 3 } )") {
		t.Fatalf("the scalar view must be the source's storage with the record's scalar count:\n%s", emitted)
	}
}

// The interpreter reads the same scalars in declaration order, fixed-array
// fields spliced; the extraction is the flatMap of the fields.
func TestScalarViewInterpretedAndExtracted(t *testing.T) {
	src := `
Pair: type = struct { lo: u32, hi: [2]u32 }
total: (v: []u32): u32 = {
  acc: u32 = 0
  i: u32 = 0
  n: u32 = len(v)
  while i < n {
    acc = acc + v[i] * (i + 1)
    i = i + 1
  }
  acc
}
main: (): i32 = {
  pairs: [2]Pair = [Pair { lo: 1, hi: [2, 3] }, Pair { lo: 4, hi: [5, 6] }]
  flat: []u32 = view_as[u32](view(&pairs))
  i32_bits_u32(total(flat) - 49)
}
`
	// 1*1 + 2*2 + 3*3 + 4*4 + 5*5 + 6*6 = 91; 91 - 49 = 42.
	if got := interpret(t, src); got != 42 {
		t.Fatalf("interpreter = %d, want 42", got)
	}
	code, abnormal := buildAndRun(t, "scalar_view_pairs", src)
	if abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}
	extracted, err := New().WithSource("scalar_view.oak", src).EmitLean("Oak.ScalarView").Get()
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(extracted, ".toList.flatMap (fun r => ([] : List UInt32) ++ [r.lo] ++ r.hi.toList)).toArray)") {
		t.Fatalf("view_as must extract as the flatMap of the fields:\n%s", extracted)
	}
}

// The rule fails closed: a field of another type, a non-record source, a
// span source, a missing target type, a target that is not a scalar, and a
// record whose declared layout pads it. The padded record is the review's
// probe c02 (redteam-memory-safety MS-12): its scalar view was accepted and
// read one field and two bytes of padding where the interpreter read three
// fields.
func TestScalarViewRejections(t *testing.T) {
	cases := map[string][2]string{
		"padded record": {`Row: type = struct(align: 16) { a: u8 }
main: (): i32 = {
  rows: [3]Row = [Row { a: 1 }, Row { a: 2 }, Row { a: 4 }]
  flat: []u8 = view_as[u8](view(&rows))
  i32(flat[0]) + i32(flat[1]) + i32(flat[2])
}`, "view_as[u8]: Row is 16 bytes under its declared layout, 15 more than its u8 scalars"},
		"padded record span": {`Row: type = struct(align: 16) { a: u8 }
main: (): i32 = {
  rows: [3]Row = [Row { a: 1 }, Row { a: 2 }, Row { a: 4 }]
  true ? {
    whole: [*]Row = span(&rows)
    flat: [*]u8 = span_as[u8](whole)
    flat[1] = 9
  }
  i32(rows[1].a)
}`, "span_as[u8]: Row is 16 bytes under its declared layout, 15 more than its u8 scalars"},
		"padded field": {`Row: type = struct { a: u32, b(align: 16): u32 }
main: (): i32 = {
  rows: [1]Row = [Row { a: 1, b: 2 }]
  flat: []u32 = view_as[u32](view(&rows))
  i32_bits_u32(flat[1])
}`, "view_as[u32]: Row is 32 bytes under its declared layout, 24 more than its u32 scalars"},
		"mixed fields": {`Mixed: type = struct { a: f32, n: u32 }
main: (): i32 = {
  xs: [1]Mixed = [Mixed { a: 1.0, n: 2 }]
  flat: []f32 = view_as[f32](view(&xs))
  i32(len(flat))
}`, "field n of Mixed is u32"},
		"non-record": {`main: (): i32 = {
  xs: [4]u32 = [1, 2, 3, 4]
  flat: []u8 = view_as[u8](view(&xs))
  i32(len(flat))
}`, "reinterprets a view of records"},
		"span source": {`Row: type = struct { a: f32 }
main: (): i32 = {
  xs: [1]Row = [Row { a: 1.0 }]
  flat: []f32 = view_as[f32](span(&xs))
  i32(len(flat))
}`, "view_as takes a read-only view"},
		"missing target": {`Row: type = struct { a: f32 }
main: (): i32 = {
  xs: [1]Row = [Row { a: 1.0 }]
  flat: []f32 = view_as(view(&xs))
  i32(len(flat))
}`, "takes its target type"},
		"record target": {`Row: type = struct { a: f32 }
main: (): i32 = {
  xs: [1]Row = [Row { a: 1.0 }]
  flat: []Row = view_as[Row](view(&xs))
  i32(len(flat))
}`, "the target is a fixed-width integer or floating-point type"},
	}
	for name, c := range cases {
		_, err := New().WithSource("bad.oak", c[0]).EmitC().Get()
		if err == nil {
			t.Fatalf("%s: compiled; want %q", name, c[1])
		}
		if !strings.Contains(err.Error(), c[1]) {
			t.Fatalf("%s: want %q, got %v", name, c[1], err)
		}
	}
}

func TestScalarViewUsesDeclaredOrderAfterEffects(t *testing.T) {
	const src = `
Pair: type = struct { first: u32, second: u32 }
next: (counter: [*]u32): u32 {
	counter[0] = counter[0] + 1
	counter[0]
}
main: (): i32 {
	counter: [1]u32
	rows: [1]Pair = [Pair { second: next(span(&counter)), first: next(span(&counter)) }]
	scalars: []u32 = view_as[u32](view(&rows))
	scalars[0] == 2 && scalars[1] == 1 && counter[0] == 2 ? 42 | 1
}`
	if got := interpretChecked(t, src); got != 42 {
		t.Fatalf("checked interpreter = %d, want 42", got)
	}
	if got := interpret(t, src); got != 42 {
		t.Fatalf("interpreter = %d, want 42", got)
	}
	if got, abnormal := buildAndRun(t, "scalar_order", src); abnormal || got != 42 {
		t.Fatalf("compiled result = %d, abnormal %v", got, abnormal)
	}
}

// A declared alignment that leaves the record exactly its scalars keeps
// its scalar view: sixteen bytes of four f32 at alignment 16, eight bytes
// of two u32 at alignment 8.
func TestScalarViewOfAlignedRecords(t *testing.T) {
	src := `
Quad: type = struct(align: 16) { v: [4]f32 }
Pair: type = struct(align: 8) { lo: u32, hi: u32 }
main: (): i32 = {
  quads: [2]Quad = [Quad { v: [1.0, 2.0, 3.0, 4.0] }, Quad { v: [5.0, 6.0, 7.0, 8.0] }]
  pairs: [2]Pair = [Pair { lo: 1, hi: 2 }, Pair { lo: 3, hi: 4 }]
  floats: []f32 = view_as[f32](view(&quads))
  words: []u32 = view_as[u32](view(&pairs))
  // 8 + 4 scalars, words 1 + 2 + 3 + 4 = 10, and 20 more
  len(floats) != 8 ? 10 | floats[4] != 5.0 ? 11 | floats[7] != 8.0 ? 12 |
  i32_bits_u32(len(floats) + len(words) + words[0] + words[1] + words[2] + words[3]) + 20
}
`
	if got := interpret(t, src); got != 42 {
		t.Fatalf("interpreter = %d, want 42", got)
	}
	code, abnormal := buildAndRun(t, "scalar_view_aligned", src)
	if abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}
}
