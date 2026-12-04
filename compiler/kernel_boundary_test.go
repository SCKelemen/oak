package compiler

import (
	"context"
	"encoding/binary"
	"fmt"
	"math"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/codegen/metal"
	"github.com/SCKelemen/oak/codegen/metal/gpu"
	"github.com/SCKelemen/oak/semir"
)

// What crosses between the host and the device (docs/spec/56-kernels.md
// section 5, codegen/metal/boundary.go). The host hands the device its own
// memory, so an element has on the device the size the host's realization
// gives it, which is the layout model's.
//
// Found on 2026-12-04 (docs/notes/library-language-requests-2026-11.md,
// D68): the host's Bool is four bytes and the device read and stored a
// Bool at one. A view of [true, true, false, true] was [1, 0, 0, 0] on the
// device and sixteen elements long, a store into a span of Bool wrote one
// byte of four, and a Bool scalar could not be launched: the harness
// recorded four bytes and the device's runner took one.

// boundaryType is a type a kernel takes across the boundary: three of its
// values as Oak writes them, each value's bits as a u64 (what the rows
// store, so that every bit is compared), and the Oak expression that
// makes those bits of a value.
type boundaryType struct {
	name   string
	values [3]string
	bits   [3]uint64
	encode func(e string) string
}

func widenUnsigned(e string) string { return "u64(" + e + ")" }
func widenSigned(e string) string   { return "u64_bits_i64(i64(" + e + "))" }

var boundaryTypes = []boundaryType{
	{"u8", [3]string{"200", "1", "255"}, [3]uint64{200, 1, 255}, widenUnsigned},
	{"u16", [3]string{"60000", "1", "65535"}, [3]uint64{60000, 1, 65535}, widenUnsigned},
	{"u32", [3]string{"4000000000", "1", "4294967295"}, [3]uint64{4000000000, 1, 4294967295}, widenUnsigned},
	{"u64", [3]string{"18446744073709551000", "1", "18446744073709551615"}, [3]uint64{18446744073709551000, 1, 18446744073709551615}, func(e string) string { return e }},
	{"i8", [3]string{"-3", "1", "-128"}, [3]uint64{signedBits(-3), 1, signedBits(-128)}, widenSigned},
	{"i16", [3]string{"-300", "1", "-32768"}, [3]uint64{signedBits(-300), 1, signedBits(-32768)}, widenSigned},
	{"i32", [3]string{"-70000", "1", "-2147483647"}, [3]uint64{signedBits(-70000), 1, signedBits(-2147483647)}, widenSigned},
	{"i64", [3]string{"-5000000000", "1", "-9223372036854775807"}, [3]uint64{signedBits(-5000000000), 1, signedBits(-9223372036854775807)}, func(e string) string { return "u64_bits_i64(" + e + ")" }},
	{"f32", [3]string{"1.5", "-2.25", "16777216.0"}, [3]uint64{uint64(math.Float32bits(1.5)), uint64(math.Float32bits(-2.25)), uint64(math.Float32bits(16777216))}, func(e string) string { return "u64(u32_bits_f32(" + e + "))" }},
	{"Bool", [3]string{"true", "true", "false"}, [3]uint64{1, 1, 0}, func(e string) string { return "(" + e + " ? 1 | 0)" }},
}

func signedBits(v int64) uint64 { return uint64(v) }

// typed is a value of the type where nothing else types it.
func (b boundaryType) typed(i int) string {
	if b.name == "Bool" || b.name == "f32" {
		return b.values[i]
	}
	return b.name + "(" + b.values[i] + ")"
}

// zero is the type's zero as Oak writes it.
func (b boundaryType) zero() string {
	switch b.name {
	case "Bool":
		return "false"
	case "f32":
		return "0.0"
	}
	return "0"
}

// hostBytes is a value as the host's memory holds it: its low bytes at
// the size the layout model gives the type.
func (b boundaryType) hostBytes(t *testing.T, i int) []byte {
	t.Helper()
	size, ok := metal.ElementSize(b.name)
	if !ok {
		t.Fatalf("%s has no size at the boundary", b.name)
	}
	out := make([]byte, 8)
	binary.LittleEndian.PutUint64(out, b.bits[i])
	return out[:size]
}

func (b boundaryType) hostValues(t *testing.T, indices ...int) gpu.Arg {
	var out []byte
	for _, i := range indices {
		out = append(out, b.hostBytes(t, i)...)
	}
	return out
}

func u64s(values ...uint64) gpu.Arg {
	out := make([]byte, 8*len(values))
	for i, v := range values {
		binary.LittleEndian.PutUint64(out[8*i:], v)
	}
	return out
}

// boundaryRow is one place a type crosses: the kernel, what main does to
// run it on the host and the condition that holds afterwards, and the
// launch on the device with the spans it has to leave.
type boundaryRow struct {
	name, place string
	typ         boundaryType
	text        string
	run, holds  string
	grid        uint32
	args        func(t *testing.T) map[string]gpu.Arg
	want        func(t *testing.T) map[string]gpu.Arg
}

func boundaryRows() []boundaryRow {
	var rows []boundaryRow
	for _, b := range boundaryTypes {
		b := b
		low := strings.ToLower(b.name)
		list := b.values[0] + ", " + b.values[1] + ", " + b.values[2]
		zeros := b.zero() + ", " + b.zero() + ", " + b.zero()
		stored := "gid == 0 ? " + b.typed(0) + " | (gid == 1 ? " + b.typed(1) + " | " + b.typed(2) + ")"
		equal := func(array string) string {
			var parts []string
			for i := 0; i < 3; i++ {
				switch {
				case b.name == "Bool" && b.bits[i] == 1:
					parts = append(parts, fmt.Sprintf("%s[%d]", array, i))
				case b.name == "Bool":
					parts = append(parts, fmt.Sprintf("!%s[%d]", array, i))
				default:
					parts = append(parts, fmt.Sprintf("%s[%d] == %s", array, i, b.values[i]))
				}
			}
			return strings.Join(parts, " && ")
		}
		four := func(kernel, arguments, out string) string {
			var calls []string
			for g := 0; g < 4; g++ {
				calls = append(calls, fmt.Sprintf("%s(%d, %s, span(&%s))", kernel, g, arguments, out))
			}
			return strings.Join(calls, "\n  ")
		}
		read := func(out string, length uint64) string {
			return fmt.Sprintf("%s[0] == %d && %s[1] == %d && %s[2] == %d && %s[3] == %d", out, b.bits[0], out, b.bits[1], out, b.bits[2], out, length)
		}
		// A scalar parameter.
		name := "b_scalar_" + low
		rows = append(rows, boundaryRow{
			name: name, place: "a scalar parameter", typ: b,
			text:  fmt.Sprintf("%s: (gid: u32, s: %s, y: [*]u64): () (kernel) = {\n  gid < len(y) ? { y[gid] = %s }\n}\n", name, b.name, b.encode("s")),
			run:   fmt.Sprintf("y_%s: [1]u64 = [0]\n  %s(0, %s, span(&y_%s))", name, name, b.typed(0), name),
			holds: fmt.Sprintf("y_%s[0] == %d", name, b.bits[0]),
			grid:  1,
			args: func(t *testing.T) map[string]gpu.Arg {
				return map[string]gpu.Arg{"s": b.hostValues(t, 0), "y": u64s(0)}
			},
			want: func(t *testing.T) map[string]gpu.Arg { return map[string]gpu.Arg{"y": u64s(b.bits[0])} },
		})
		// A view's elements, and the view's length.
		name = "b_view_" + low
		rows = append(rows, boundaryRow{
			name: name, place: "a view's element", typ: b,
			text:  fmt.Sprintf("%s: (gid: u32, x: []%s, y: [*]u64): () (kernel) = {\n  gid < len(y) ? { y[gid] = gid < 3 ? %s | u64(len(x)) }\n}\n", name, b.name, b.encode("x[gid]")),
			run:   fmt.Sprintf("x_%s: [3]%s = [%s]\n  y_%s: [4]u64 = [0, 0, 0, 0]\n  %s", name, b.name, list, name, four(name, "view(&x_"+name+")", "y_"+name)),
			holds: read("y_"+name, 3),
			grid:  4,
			args: func(t *testing.T) map[string]gpu.Arg {
				return map[string]gpu.Arg{"x": b.hostValues(t, 0, 1, 2), "y": u64s(0, 0, 0, 0)}
			},
			want: func(t *testing.T) map[string]gpu.Arg {
				return map[string]gpu.Arg{"y": u64s(b.bits[0], b.bits[1], b.bits[2], 3)}
			},
		})
		// A span's elements, stored.
		name = "b_store_" + low
		rows = append(rows, boundaryRow{
			name: name, place: "a span's element, stored", typ: b,
			text:  fmt.Sprintf("%s: (gid: u32, z: [*]%s): () (kernel) = {\n  gid < len(z) ? { z[gid] = %s }\n}\n", name, b.name, stored),
			run:   fmt.Sprintf("z_%s: [3]%s = [%s]\n  %s(0, span(&z_%s))\n  %s(1, span(&z_%s))\n  %s(2, span(&z_%s))", name, b.name, zeros, name, name, name, name, name, name),
			holds: equal("z_" + name),
			grid:  3,
			args: func(t *testing.T) map[string]gpu.Arg {
				return map[string]gpu.Arg{"z": make([]byte, 3*len(b.hostBytes(t, 0)))}
			},
			want: func(t *testing.T) map[string]gpu.Arg { return map[string]gpu.Arg{"z": b.hostValues(t, 0, 1, 2)} },
		})
		// A span's elements, read.
		name = "b_read_" + low
		rows = append(rows, boundaryRow{
			name: name, place: "a span's element, read", typ: b,
			text:  fmt.Sprintf("%s: (gid: u32, z: [*]%s, y: [*]u64): () (kernel) = {\n  gid < len(y) ? { y[gid] = gid < 3 ? %s | u64(len(z)) }\n}\n", name, b.name, b.encode("z[gid]")),
			run:   fmt.Sprintf("z_%s: [3]%s = [%s]\n  y_%s: [4]u64 = [0, 0, 0, 0]\n  %s", name, b.name, list, name, four(name, "span(&z_"+name+")", "y_"+name)),
			holds: read("y_"+name, 3),
			grid:  4,
			args: func(t *testing.T) map[string]gpu.Arg {
				return map[string]gpu.Arg{"z": b.hostValues(t, 0, 1, 2), "y": u64s(0, 0, 0, 0)}
			},
			want: func(t *testing.T) map[string]gpu.Arg {
				return map[string]gpu.Arg{"y": u64s(b.bits[0], b.bits[1], b.bits[2], 3), "z": b.hostValues(t, 0, 1, 2)}
			},
		})
		// A record's field, between two fields of other sizes.
		name = "b_field_" + low
		record := "BField" + strings.ToUpper(b.name[:1]) + b.name[1:]
		rows = append(rows, boundaryRow{
			name: name, place: "a record's field", typ: b,
			text: fmt.Sprintf("%s: type = struct {\n  a: u8\n  v: %s\n  b: u16\n}\n%s: (gid: u32, r: %s, y: [*]u64): () (kernel) = {\n  gid < len(y) ? { y[gid] = gid == 0 ? u64(r.a) | (gid == 1 ? %s | u64(r.b)) }\n}\n",
				record, b.name, name, record, b.encode("r.v")),
			run: fmt.Sprintf("r_%s: %s = %s { a: 201, v: %s, b: 60001 }\n  y_%s: [3]u64 = [0, 0, 0]\n  %s(0, r_%s, span(&y_%s))\n  %s(1, r_%s, span(&y_%s))\n  %s(2, r_%s, span(&y_%s))",
				name, record, record, b.values[0], name, name, name, name, name, name, name, name, name, name),
			holds: fmt.Sprintf("y_%s[0] == 201 && y_%s[1] == %d && y_%s[2] == 60001", name, name, b.bits[0], name),
			grid:  3,
			args: func(t *testing.T) map[string]gpu.Arg {
				return map[string]gpu.Arg{"r.a": []byte{201}, "r.v": b.hostValues(t, 0), "r.b": []byte{0x61, 0xea}, "y": u64s(0, 0, 0)}
			},
			want: func(t *testing.T) map[string]gpu.Arg { return map[string]gpu.Arg{"y": u64s(201, b.bits[0], 60001)} },
		})
		// A record that holds a view.
		name = "b_recview_" + low
		record = "BView" + strings.ToUpper(b.name[:1]) + b.name[1:]
		rows = append(rows, boundaryRow{
			name: name, place: "a record's view", typ: b,
			text: fmt.Sprintf("%s[R]: type = struct {\n  data: View[%s, R]\n  n: u32\n}\nmk_%s[R]: (data: View[%s, R], n: u32): %s[R] = %s { data: data, n: n }\n%s[R]: (gid: u32, r: %s[R], y: [*]u64): () (kernel) = {\n  gid < len(y) ? { y[gid] = gid < 3 ? %s | u64(len(r.data)) + u64(r.n) }\n}\n",
				record, b.name, name, b.name, record, record, name, record, b.encode("r.data[gid]")),
			run:   fmt.Sprintf("x_%s: [3]%s = [%s]\n  y_%s: [4]u64 = [0, 0, 0, 0]\n  r_%s: %s = mk_%s(view(&x_%s), 7)\n  %s", name, b.name, list, name, name, record, name, name, four(name, "r_"+name, "y_"+name)),
			holds: read("y_"+name, 10),
			grid:  4,
			args: func(t *testing.T) map[string]gpu.Arg {
				return map[string]gpu.Arg{"r.data": b.hostValues(t, 0, 1, 2), "r.n": u32s(7), "y": u64s(0, 0, 0, 0)}
			},
			want: func(t *testing.T) map[string]gpu.Arg {
				return map[string]gpu.Arg{"y": u64s(b.bits[0], b.bits[1], b.bits[2], 10)}
			},
		})
		// A record that holds a span.
		name = "b_recspan_" + low
		record = "BSpan" + strings.ToUpper(b.name[:1]) + b.name[1:]
		rows = append(rows, boundaryRow{
			name: name, place: "a record's span", typ: b,
			text: fmt.Sprintf("%s[R]: type = struct {\n  data: Span[%s, R]\n  n: u32\n}\nmk_%s[R]: (data: Span[%s, R], n: u32): %s[R] = %s { data: data, n: n }\n%s[R]: (gid: u32, r: %s[R]): () (kernel) = {\n  gid < len(r.data) ? { r.data[gid] = %s }\n}\n",
				record, b.name, name, b.name, record, record, name, record, stored),
			run:   fmt.Sprintf("z_%s: [3]%s = [%s]\n  {\n    r_%s: %s = mk_%s(span(&z_%s), 7)\n    %s(0, r_%s)\n    %s(1, r_%s)\n    %s(2, r_%s)\n  }", name, b.name, zeros, name, record, name, name, name, name, name, name, name, name),
			holds: equal("z_" + name),
			grid:  3,
			args: func(t *testing.T) map[string]gpu.Arg {
				return map[string]gpu.Arg{"r.data": make([]byte, 3*len(b.hostBytes(t, 0))), "r.n": u32s(7)}
			},
			want: func(t *testing.T) map[string]gpu.Arg { return map[string]gpu.Arg{"r.data": b.hostValues(t, 0, 1, 2)} },
		})
	}
	// A record of every type, in an order that makes the host pad it. Its
	// fields cross one by one, so neither side's padding does.
	order := []int{0, 3, 9, 1, 8, 4, 7, 2, 5, 6}
	var fields, literal, bits []string
	arms := "u64(0)"
	for i := len(order) - 1; i >= 0; i-- {
		arms = fmt.Sprintf("gid == %d ? %s | (%s)", i, boundaryTypes[order[i]].encode(fmt.Sprintf("r.f%d", i)), arms)
	}
	for i, index := range order {
		b := boundaryTypes[index]
		fields = append(fields, fmt.Sprintf("  f%d: %s\n", i, b.name))
		literal = append(literal, fmt.Sprintf("f%d: %s", i, b.values[0]))
		bits = append(bits, fmt.Sprintf("y_b_padded[%d] == %d", i, b.bits[0]))
	}
	var calls []string
	for g := range order {
		calls = append(calls, fmt.Sprintf("b_padded(%d, r_b_padded, span(&y_b_padded))", g))
	}
	rows = append(rows, boundaryRow{
		name: "b_padded", place: "a record of every type", typ: boundaryType{name: "every type"},
		text:  "BPadded: type = struct {\n" + strings.Join(fields, "") + "}\nb_padded: (gid: u32, r: BPadded, y: [*]u64): () (kernel) = {\n  gid < len(y) ? { y[gid] = " + arms + " }\n}\n",
		run:   "r_b_padded: BPadded = BPadded { " + strings.Join(literal, ", ") + " }\n  y_b_padded: [10]u64 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]\n  " + strings.Join(calls, "\n  "),
		holds: strings.Join(bits, " && "),
		grid:  10,
		args: func(t *testing.T) map[string]gpu.Arg {
			out := map[string]gpu.Arg{"y": u64s(make([]uint64, 10)...)}
			for i, index := range order {
				out[fmt.Sprintf("r.f%d", i)] = boundaryTypes[index].hostValues(t, 0)
			}
			return out
		},
		want: func(t *testing.T) map[string]gpu.Arg {
			var values []uint64
			for _, index := range order {
				values = append(values, boundaryTypes[index].bits[0])
			}
			return map[string]gpu.Arg{"y": u64s(values...)}
		},
	})
	return rows
}

// kernelBoundaryProgram is the rows as one program. Its main runs each kernel on
// the host and answers 42, or the number of the first row that does not
// hold.
func kernelBoundaryProgram(rows []boundaryRow) string {
	var kernels, runs strings.Builder
	tail := "42"
	for i := len(rows) - 1; i >= 0; i-- {
		tail = fmt.Sprintf("(%s ? %s | %d)", rows[i].holds, tail, i+1)
	}
	for _, r := range rows {
		kernels.WriteString(r.text)
		runs.WriteString("  " + r.run + "\n")
	}
	return kernels.String() + "main: (): i32 {\n" + runs.String() + "  " + tail + "\n}\n"
}

// TestKernelElementsCrossAtTheLayoutModelsSize holds the size of an
// element at the boundary to the layout model, and the layout model to
// the C realization: the emitter, the device's runner and the launch
// harness ask one table, and a program that asks the size of each type
// builds only where the C compiler has that size
// (codegen/layout_agreement.go).
func TestKernelElementsCrossAtTheLayoutModelsSize(t *testing.T) {
	var terms []string
	for _, b := range boundaryTypes {
		placed, ok := semir.FieldRepresentations[b.name]
		if !ok {
			t.Fatalf("the layout model does not place %s", b.name)
		}
		size, known := metal.ElementSize(b.name)
		if !known || size != int(placed.Size) {
			t.Errorf("%s is %d bytes at the boundary and %d in the layout model", b.name, size, placed.Size)
		}
		if runner, known := gpu.ElementSize(b.name); !known || runner != size {
			t.Errorf("the device's runner sizes %s at %d bytes, and the boundary at %d", b.name, runner, size)
		}
		terms = append(terms, fmt.Sprintf("size_of[%s]() == %d", b.name, size))
	}
	for _, outside := range []string{"f64", "u128", "byte", "rune", "string", "uint"} {
		if size, known := metal.ElementSize(outside); known {
			t.Errorf("%s is no element of a kernel and has %d bytes at the boundary", outside, size)
		}
	}
	skipInShort(t)
	source := "main: (): i32 = " + strings.Join(terms, " && ") + " ? 42 | 1\n"
	if code, abnormal := buildAndRun(t, "boundary_sizes", source); abnormal || code != 42 {
		t.Errorf("the C realization does not have the layout model's sizes: exit=(%d, abnormal=%v) for\n%s", code, abnormal, source)
	}
}

// TestABoolCrossesInTheHostsSize reads the Metal of the rows: every type
// but Bool crosses in its own type, and a Bool, whose size on the host is
// not Metal's, crosses in the unsigned integer of the host's size and is
// read against zero. The carrier follows the layout model: where the
// model gives a Bool one byte, it crosses as a bool and the text is what
// it was.
func TestABoolCrossesInTheHostsSize(t *testing.T) {
	rows := boundaryRows()
	result, err := New().WithSource("boundary.oak", kernelBoundaryProgram(rows)).EmitMetal().Get()
	if err != nil {
		t.Fatalf("the Metal emitter refuses the rows: %v", err)
	}
	size, _ := metal.ElementSize("Bool")
	carrier := map[int]string{1: "bool", 2: "ushort", 4: "uint", 8: "ulong"}[size]
	if carrier == "" {
		t.Fatalf("a Bool of %d bytes has no carrier", size)
	}
	own := map[string]string{"u8": "uchar", "u16": "ushort", "u32": "uint", "u64": "ulong", "i8": "char", "i16": "short", "i32": "int", "i64": "long", "f32": "float"}
	for _, r := range rows {
		if r.typ.name == "every type" {
			continue
		}
		body := metalBody(t, result.Source, r.name)
		msl, converted := own[r.typ.name], false
		if r.typ.name == "Bool" {
			msl, converted = carrier, carrier != "bool"
		}
		var wants []string
		switch r.place {
		case "a scalar parameter":
			if converted {
				wants = []string{"constant " + msl + "& $@s [[buffer(0)]]", "  bool $s = ($@s != (" + msl + ")0);"}
			} else {
				wants = []string{"constant " + msl + "& $s [[buffer(0)]]"}
			}
		case "a view's element":
			wants = []string{"device const " + msl + "* $x [[buffer(0)]]"}
			if converted {
				wants = append(wants, "($x[oak_check($gid, $#x, oak_fault)] != ("+msl+")0)")
			}
		case "a span's element, stored":
			wants = []string{"device " + msl + "* $z [[buffer(0)]]"}
			if converted {
				wants = append(wants, "$z[$gid] = (("+msl+")")
			}
		case "a span's element, read":
			wants = []string{"device " + msl + "* $z [[buffer(0)]]"}
			if converted {
				wants = append(wants, "($z[oak_check($gid, $#z, oak_fault)] != ("+msl+")0)")
			}
		case "a record's field":
			wants = []string{"constant " + msl + "& $[r.v] [[buffer(1)]]"}
			if converted {
				wants = append(wants, "$[r.a], ($[r.v] != ("+msl+")0), $[r.b] };")
			}
		case "a record's view":
			wants = []string{"device const " + msl + "* $[r.data] [[buffer(0)]]"}
		case "a record's span":
			wants = []string{"device " + msl + "* $[r.data] [[buffer(0)]]"}
		}
		for _, want := range wants {
			if want = metalText(want); !strings.Contains(body, want) {
				t.Errorf("%s as %s: the Metal does not hold %q:\n%s", r.typ.name, r.place, want, body)
			}
		}
	}
	// The struct of a record that holds a buffer of Bool points at the
	// carrier, and the record's own Bool is a bool.
	for _, want := range []string{
		"struct $T[BViewBool] {\n  device const " + carrier + "* $data;\n  uint $#data;",
		"struct $T[BFieldBool] {\n  uchar $a;\n  bool $v;\n  ushort $b;\n};",
	} {
		if want = metalText(want); !strings.Contains(result.Source, want) {
			t.Errorf("the Metal does not hold %q", want)
		}
	}
}

// TestE2EKernelTypesCrossOnTheHost runs the rows through the interpreter
// and the C realization: every type has its values in every place.
func TestE2EKernelTypesCrossOnTheHost(t *testing.T) {
	skipInShort(t)
	rows := boundaryRows()
	source := kernelBoundaryProgram(rows)
	if got := interpretChecked(t, source); got != 42 {
		t.Errorf("interpreted %d, want 42 (the number of a row is the first that does not hold: %s)", got, boundaryRowAt(rows, got))
	}
	if code, abnormal := buildAndRun(t, "kernel_boundary", source); abnormal || code != 42 {
		t.Errorf("compiled exit=(%d, abnormal=%v), want 42 (%s)", code, abnormal, boundaryRowAt(rows, int64(code)))
	}
}

func boundaryRowAt(rows []boundaryRow, number int64) string {
	if number >= 1 && int(number) <= len(rows) {
		return rows[number-1].typ.name + " as " + rows[number-1].place
	}
	return "no row"
}

// TestE2EKernelTypesCrossOnDevice launches every row on the device with
// the bytes the host's memory holds: the spans come back as the host has
// them, with the fault word at zero. Until 2026-12-04 the rows of Bool
// did not: three were refused by the runner and five had other values.
func TestE2EKernelTypesCrossOnDevice(t *testing.T) {
	if reason := gpu.Available(); reason != "" {
		t.Skip(reason)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Minute)
	defer cancel()
	rows := boundaryRows()
	result, err := New().WithSource("boundary.oak", kernelBoundaryProgram(rows)).EmitMetal().Get()
	if err != nil {
		t.Fatalf("the Metal emitter refuses the rows: %v", err)
	}
	for _, r := range rows {
		out, err := gpu.Run(ctx, result.Source, kernelNamed(t, result, r.name), r.grid, r.args(t))
		if err != nil {
			t.Errorf("%s as %s: %v", r.typ.name, r.place, err)
			continue
		}
		if out.Fault != 0 {
			t.Errorf("%s as %s: the device raised fault %d", r.typ.name, r.place, out.Fault)
		}
		for span, want := range r.want(t) {
			if got := out.Spans[span]; string(got) != string(want) {
				t.Errorf("%s as %s: the span %s is %x on the device, and %x on the host", r.typ.name, r.place, span, got, []byte(want))
			}
		}
	}
}

// A window that does not fit, and what follows it. On the host the window
// traps. On the device its check raises the fault word and yields an
// empty window at the buffer's start (docs/spec/56-kernels.md section 3):
// the window's length is zero from then on, and an index into it fails
// its own check. Until 2026-12-04 the length was the count the check had
// refused, and the device read through it with no second fault: under a
// guard against the window's length, which discharges the access, past
// the end of the buffer.
const kernelWindowProgram = `
win_len: (gid: u32, n: u32, x: []u32, y: [*]u32): () (kernel) = {
  gid < len(y) ? {
    w: []u32 = subslice(x, 4, n)
    y[gid] = len(w) + 1000
  }
}

win_read: (gid: u32, n: u32, i: u32, x: []u32, y: [*]u32): () (kernel) = {
  gid < len(y) ? {
    w: []u32 = subslice(x, 4, n)
    y[gid] = w[i] + 1000
  }
}

win_guarded: (gid: u32, n: u32, x: []u32, y: [*]u32): () (kernel) = {
  w: []u32 = subslice(x, 0, n)
  gid < len(y) ? { y[gid] = gid < len(w) ? w[gid] + 1000 | 9 }
}
`

// kernelWindowRows are launches over x = [10, 20, 30, 40, 50, 60, 70, 80]:
// the kernel, its count and index, whether the host traps, and what the
// device stores (the launch's span is no result where it faults; it is
// held here because it shows which length the kernel went on with).
var kernelWindowRows = []struct {
	kernel string
	n, i   uint32
	traps  bool
	stored uint32
}{
	{"win_len", 4, 0, false, 1004},
	{"win_len", 100, 0, true, 1000},
	{"win_read", 4, 3, false, 1080},
	{"win_read", 100, 2, true, 1010},
	{"win_read", 100, 6, true, 1010},
	{"win_read", 3, 6, true, 1050},
}

// TestAFailedWindowIsEmpty reads the runtime: the window's check takes
// the count by reference and leaves it zero where it fails.
func TestAFailedWindowIsEmpty(t *testing.T) {
	result, err := New().WithSource("window.oak", kernelWindowProgram+"main: (): i32 = 0\n").EmitMetal().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"static inline uint oak_subslice(uint start, thread uint& n, uint len, device atomic_uint* fault) {\n  if ((ulong)start + (ulong)n > (ulong)len) { oak_raise(fault, 4u); n = 0u; return 0u; }\n  return start;\n}",
		"uint $#w = $n;\n    device const uint* $w = $x + oak_subslice(4u, $#w, $#x, oak_fault);",
		"$y[$gid] = ($#w + 1000u);",
		// Under a guard against the window's length the read is the raw
		// load: the length is all that stands between it and the buffer.
		"$y[$gid] = (($gid < $#w) ? ($w[$gid] + 1000u) : 9u);",
	} {
		if want = metalText(want); !strings.Contains(result.Source, want) {
			t.Errorf("the Metal does not hold %q:\n%s", want, result.Source)
		}
	}
}

// TestE2EAFailedWindowOnTheHostAndOnDevice runs the rows: the host traps
// where the window does not fit or the index is past it, and the device
// has a nonzero fault word there and went on with an empty window.
func TestE2EAFailedWindowOnTheHostAndOnDevice(t *testing.T) {
	skipInShort(t)
	for i, r := range kernelWindowRows {
		call := fmt.Sprintf("%s(0, %d, view(&x), span(&y))", r.kernel, r.n)
		if r.kernel == "win_read" {
			call = fmt.Sprintf("%s(0, %d, %d, view(&x), span(&y))", r.kernel, r.n, r.i)
		}
		source := kernelWindowProgram + fmt.Sprintf("main: (): i32 {\n  x: [8]u32 = [10, 20, 30, 40, 50, 60, 70, 80]\n  y: [1]u32 = [0]\n  %s\n  y[0] == %d ? 42 | 1\n}\n", call, r.stored)
		code, abnormal := buildAndRun(t, fmt.Sprintf("kernel_window_%d", i), source)
		switch {
		case r.traps && !abnormal:
			t.Errorf("%s with n = %d, i = %d: the host exits %d and does not trap", r.kernel, r.n, r.i, code)
		case !r.traps && (abnormal || code != 42):
			t.Errorf("%s with n = %d, i = %d: the host exit=(%d, abnormal=%v), want 42", r.kernel, r.n, r.i, code, abnormal)
		}
	}
	if reason := gpu.Available(); reason != "" {
		t.Skip(reason)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
	defer cancel()
	result, err := New().WithSource("window.oak", kernelWindowProgram+"main: (): i32 = 0\n").EmitMetal().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, r := range kernelWindowRows {
		args := map[string]gpu.Arg{"n": u32s(r.n), "x": u32s(10, 20, 30, 40, 50, 60, 70, 80), "y": u32s(0)}
		if r.kernel == "win_read" {
			args["i"] = u32s(r.i)
		}
		out, err := gpu.Run(ctx, result.Source, kernelNamed(t, result, r.kernel), 1, args)
		if err != nil {
			t.Errorf("%s with n = %d, i = %d: %v", r.kernel, r.n, r.i, err)
			continue
		}
		stored := binary.LittleEndian.Uint32(out.Spans["y"])
		if (out.Fault != 0) != r.traps || stored != r.stored {
			t.Errorf("%s with n = %d, i = %d: the device has fault %d and stored %d; the host traps: %v, and an empty window stores %d", r.kernel, r.n, r.i, out.Fault, stored, r.traps, r.stored)
		}
	}
}

// TestE2EAGuardedReadOfAFailedWindow launches sixteen positions over a
// view of eight elements. Each reads its element of a window under a
// guard against the window's length, which is the raw load, and stores 9
// where the guard does not hold. With a count of 8 the window is the
// buffer: eight elements and eight nines. With a count of 100 the host
// traps at the window, and the device raises the fault and finds the
// window empty at every position. Until 2026-12-04 the guard held at all
// sixteen, and positions 8 to 15 loaded what lies past the end of the
// buffer.
func TestE2EAGuardedReadOfAFailedWindow(t *testing.T) {
	skipInShort(t)
	for _, r := range []struct {
		n     uint32
		traps bool
	}{{8, false}, {100, true}} {
		source := kernelWindowProgram + fmt.Sprintf("main: (): i32 {\n  x: [8]u32 = [10, 20, 30, 40, 50, 60, 70, 80]\n  y: [10]u32 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]\n  win_guarded(0, %d, view(&x), span(&y))\n  win_guarded(7, %d, view(&x), span(&y))\n  win_guarded(9, %d, view(&x), span(&y))\n  y[0] == 1010 && y[7] == 1080 && y[9] == 9 ? 42 | 1\n}\n", r.n, r.n, r.n)
		code, abnormal := buildAndRun(t, fmt.Sprintf("kernel_window_guarded_%d", r.n), source)
		switch {
		case r.traps && !abnormal:
			t.Errorf("a count of %d: the host exits %d and does not trap", r.n, code)
		case !r.traps && (abnormal || code != 42):
			t.Errorf("a count of %d: the host exit=(%d, abnormal=%v), want 42", r.n, code, abnormal)
		}
	}
	if reason := gpu.Available(); reason != "" {
		t.Skip(reason)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
	defer cancel()
	result, err := New().WithSource("window.oak", kernelWindowProgram+"main: (): i32 = 0\n").EmitMetal().Get()
	if err != nil {
		t.Fatal(err)
	}
	nines := []uint32{9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9}
	for _, r := range []struct {
		n     uint32
		fault bool
		want  []uint32
	}{
		{8, false, append([]uint32{1010, 1020, 1030, 1040, 1050, 1060, 1070, 1080}, nines[:8]...)},
		{100, true, nines},
	} {
		out, err := gpu.Run(ctx, result.Source, kernelNamed(t, result, "win_guarded"), 16, map[string]gpu.Arg{"n": u32s(r.n), "x": u32s(10, 20, 30, 40, 50, 60, 70, 80), "y": u32s(make([]uint32, 16)...)})
		if err != nil {
			t.Errorf("a count of %d: %v", r.n, err)
			continue
		}
		if got := out.Spans["y"]; (out.Fault != 0) != r.fault || string(got) != string(u32s(r.want...)) {
			t.Errorf("a count of %d: the device has fault %d and stored %x, want a fault: %v, and %x", r.n, out.Fault, got, r.fault, []byte(u32s(r.want...)))
		}
	}
}

// An empty buffer crosses as an empty buffer: its length is zero on the
// device, a guard against the length holds for no position, and a span
// of no elements comes back with none. The device must be given a
// buffer, so the runner binds a few bytes for one, and until 2026-12-04
// it handed them back as the span: a Launch target with an empty span
// failed, "span z has 16 bytes on the device, 0 on the host".
func emptyBufferProgram() string {
	var kernels, runs strings.Builder
	tail := "42"
	for i := len(boundaryTypes) - 1; i >= 0; i-- {
		tail = fmt.Sprintf("(y_%s[0] == 1000 ? %s | %d)", strings.ToLower(boundaryTypes[i].name), tail, i+1)
	}
	for _, b := range boundaryTypes {
		low := strings.ToLower(b.name)
		fmt.Fprintf(&kernels, "e_%s: (gid: u32, x: []%s, z: [*]%s, y: [*]u64): () (kernel) = {\n  gid < len(z) ? { z[gid] = %s }\n  gid < len(y) ? { y[gid] = u64(len(x)) + u64(len(z)) * 100 + 1000 }\n}\n", low, b.name, b.name, b.typed(0))
		fmt.Fprintf(&runs, "  x_%s: [0]%s = []\n  z_%s: [0]%s = []\n  y_%s: [1]u64 = [0]\n  e_%s(0, view(&x_%s), span(&z_%s), span(&y_%s))\n", low, b.name, low, b.name, low, low, low, low, low)
	}
	return kernels.String() + "main: (): i32 {\n" + runs.String() + "  " + tail + "\n}\n"
}

// TestE2EAnEmptyBufferIsEmptyOnTheHostAndOnDevice runs a kernel of each
// type over an empty view and an empty span, at sixteen positions on the
// device: the lengths are zero, nothing is stored, and the span comes
// back with no bytes.
func TestE2EAnEmptyBufferIsEmptyOnTheHostAndOnDevice(t *testing.T) {
	skipInShort(t)
	source := emptyBufferProgram()
	if got := interpretChecked(t, source); got != 42 {
		t.Errorf("interpreted %d, want 42 (a number is the first type whose kernel does not find its buffers empty)", got)
	}
	if code, abnormal := buildAndRun(t, "kernel_empty_buffers", source); abnormal || code != 42 {
		t.Errorf("compiled exit=(%d, abnormal=%v), want 42 (a number is the first type whose kernel does not find its buffers empty)", code, abnormal)
	}
	if reason := gpu.Available(); reason != "" {
		t.Skip(reason)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
	defer cancel()
	result, err := New().WithSource("empty.oak", source).EmitMetal().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, b := range boundaryTypes {
		out, err := gpu.Run(ctx, result.Source, kernelNamed(t, result, "e_"+strings.ToLower(b.name)), 16, map[string]gpu.Arg{"x": {}, "z": {}, "y": u64s(0)})
		if err != nil {
			t.Errorf("%s: %v", b.name, err)
			continue
		}
		if out.Fault != 0 || len(out.Spans["z"]) != 0 || string(out.Spans["y"]) != string(u64s(1000)) {
			t.Errorf("%s: the device has fault %d, a span z of %d bytes and y = %x; want no fault, no byte and %x", b.name, out.Fault, len(out.Spans["z"]), out.Spans["y"], []byte(u64s(1000)))
		}
	}
}

// A failed check over an empty buffer. A check that fails yields zero,
// and the access is made at element 0, which an empty buffer does not
// have (docs/spec/56-kernels.md section 3): the host traps at the index,
// and the device raises the fault and reads or stores into the buffer
// that was bound for the empty one. What the launch reports is the
// fault, and the span comes back with no element; until 2026-12-04 the
// runner handed back the sixteen bytes it binds, the stored 7 in them.
const emptyCheckProgram = `
read_empty: (gid: u32, i: u32, x: []u32, y: [*]u32): () (kernel) = {
  gid < len(y) ? { y[gid] = x[i] + 1000 }
}

store_empty: (gid: u32, z: [*]u32, y: [*]u32): () (kernel) = {
  gid < len(y) ? {
    z[gid] = 7
    y[gid] = 1000
  }
}
`

func TestE2EAFailedCheckOverAnEmptyBuffer(t *testing.T) {
	skipInShort(t)
	for name, call := range map[string]string{
		"a read":  "read_empty(0, 0, view(&x), span(&y))",
		"a store": "store_empty(0, span(&z), span(&y))",
	} {
		source := emptyCheckProgram + "main: (): i32 {\n  x: [0]u32 = []\n  z: [0]u32 = []\n  y: [1]u32 = [0]\n  " + call + "\n  y[0] == 1000 ? 42 | 1\n}\n"
		if code, abnormal := buildAndRun(t, "kernel_empty_check", source); !abnormal {
			t.Errorf("%s of element 0 of an empty buffer: the host exits %d and does not trap", name, code)
		}
	}
	if reason := gpu.Available(); reason != "" {
		t.Skip(reason)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
	defer cancel()
	result, err := New().WithSource("empty.oak", emptyCheckProgram+"main: (): i32 = 0\n").EmitMetal().Get()
	if err != nil {
		t.Fatal(err)
	}
	read, err := gpu.Run(ctx, result.Source, kernelNamed(t, result, "read_empty"), 1, map[string]gpu.Arg{"i": u32s(0), "x": {}, "y": u32s(0)})
	if err != nil {
		t.Fatal(err)
	}
	if read.Fault == 0 {
		t.Errorf("a read of element 0 of an empty view: the device raises no fault, and the host traps")
	}
	store, err := gpu.Run(ctx, result.Source, kernelNamed(t, result, "store_empty"), 1, map[string]gpu.Arg{"z": {}, "y": u32s(0)})
	if err != nil {
		t.Fatal(err)
	}
	if store.Fault == 0 || len(store.Spans["z"]) != 0 {
		t.Errorf("a store into element 0 of an empty span: the device has fault %d and hands back a span of %d bytes; the host traps, and the span has no element", store.Fault, len(store.Spans["z"]))
	}
}
