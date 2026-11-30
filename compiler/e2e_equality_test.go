package compiler

import (
	"strings"
	"testing"
)

// The equality function of an owned array is emitted once, at file scope,
// before the first function that calls it, whether the array is a field, a
// payload or an operand (docs/spec/30-adts-patterns.md section 14). The
// review found it emitted where it was first asked for, inside the equality
// function of the record that held the array, which no C compiler accepts
// (adt-patterns-records F9, probe d5b).
func TestEqualityFunctionsAreEmittedOncePerType(t *testing.T) {
	src := `
same: (x: [4]u8, y: [4]u8): Bool = x == y

Buffer: type = struct { buf: [4]u8, n: u32 }
Pair: type = struct { head: [4]u8, tail: [4]u8, flags: [2]Bool }
Frame: type =
  | Raw: [4]u8
  | Parsed: Buffer
  | Missing

main: (): i32 {
  x: Buffer = Buffer { buf: [u8(1), u8(2), u8(3), u8(4)], n: 7 }
  y: Buffer = Buffer { buf: [u8(1), u8(2), u8(3), u8(4)], n: 7 }
  z: Buffer = Buffer { buf: [u8(1), u8(2), u8(3), u8(5)], n: 7 }
  p: Pair = Pair { head: x.buf, tail: z.buf, flags: [true, false] }
  q: Pair = Pair { head: x.buf, tail: y.buf, flags: [true, false] }
  raw: Frame = .Raw(x.buf)
  parsed: Frame = .Parsed(x)
  ok: Bool = x == y && x != z && p != q && raw != parsed && raw == Frame.Raw(y.buf) && same(x.buf, y.buf) && x.buf != z.buf
  ok ? 42 | 1
}
`
	output, err := New().WithSource("equality.oak", src).EmitC().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	// Each equality function is defined once, and the array's before every
	// function that calls it.
	array := "static inline Bool oak_eq_oak_arr_u8_4( oak_arr_u8_4 a, oak_arr_u8_4 b ) {"
	at := strings.Index(output, array)
	if at < 0 {
		t.Fatalf("no equality function for [4]u8:\n%s", output)
	}
	for _, definition := range []string{
		array,
		"static inline Bool oak_eq_oak_arr_Bool_2( oak_arr_Bool_2 a, oak_arr_Bool_2 b ) {",
		"static inline Bool oak_eq_oak_Buffer( oak_Buffer a, oak_Buffer b ) {",
		"static inline Bool oak_eq_oak_Pair( oak_Pair a, oak_Pair b ) {",
		"static inline Bool oak_eq_oak_Frame( oak_Frame a, oak_Frame b ) {",
	} {
		if got := strings.Count(output, definition); got != 1 {
			t.Errorf("%d definitions of %q, want 1", got, definition)
		}
	}
	for _, caller := range []string{
		"static inline Bool oak_eq_oak_Buffer(",
		"static inline Bool oak_eq_oak_Pair(",
		"static inline Bool oak_eq_oak_Frame(",
		"oak_eq_oak_arr_u8_4( x, y )",
	} {
		if use := strings.Index(output, caller); use < at {
			t.Errorf("%q (at %d) precedes the equality function of [4]u8 (at %d)", caller, use, at)
		}
	}
	// A function definition inside a function is what the C compiler
	// refused: the array's function ends before the record's begins.
	if record := strings.Index(output, "static inline Bool oak_eq_oak_Buffer("); record > at {
		if body := output[at:record]; strings.Count(body, "{") != strings.Count(body, "}") {
			t.Errorf("the equality function of [4]u8 is still open where the record's begins:\n%s", body)
		}
	}
	for _, call := range []string{
		"oak_eq_oak_arr_u8_4( a.buf, b.buf )",
		"oak_eq_oak_arr_u8_4( a.head, b.head )",
		"oak_eq_oak_arr_u8_4( a.tail, b.tail )",
		"oak_eq_oak_arr_Bool_2( a.flags, b.flags )",
		"oak_eq_oak_arr_u8_4( a.payload.Raw, b.payload.Raw )",
		"oak_eq_oak_Buffer( a.payload.Parsed, b.payload.Parsed )",
		"!oak_eq_oak_arr_u8_4( ",
	} {
		if !strings.Contains(output, call) {
			t.Errorf("the emitted C lacks %q", call)
		}
	}
	if strings.Contains(output, "OAK_UNSUPPORTED") {
		t.Errorf("the emitted C holds a fail-closed marker:\n%s", output)
	}
	if code, abnormal := buildAndRun(t, "equality_once", src); abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
}

// A comparison the specification refuses, or that no backend could build,
// is refused by the checker (OAK-T0601), so it never reaches a backend. The
// review found the first of these accepted and refused by the C compiler
// instead (adt-patterns-records F9, probe d6); the others were found beside
// it. A comparison that built and ran, and that the specification is silent
// on, is not here: function values and register handles are left as they
// were (docs/spec/30-adts-patterns.md section 14.1).
func TestEqualityRefusals(t *testing.T) {
	for _, test := range []struct{ name, source, reason string }{
		{"generic sum instance", `
Opt[T]: type =
  | Some: T
  | None

main: (): i32 {
  a: Opt[i32] = .Some(1)
  b: Opt[i32] = .Some(1)
  (a == b) ? 42 | 1
}
`, "operator == is not defined on Opt[i32]: Opt[i32] is a generic instantiation"},
		{"standard Option and Result", `
import(std)

main: (): i32 {
  a: Option[u32] = .Some(u32(1))
  b: Option[u32] = .Some(u32(1))
  c: Result[i32, i32] = .Ok(1)
  d: Result[i32, i32] = .Ok(1)
  ok: Bool = a != b || c == d
  ok ? 42 | 1
}
`, "operator != is not defined on Option[u32]: Option[u32] is a generic instantiation"},
		{"generic record instance", `
Box[A]: type = struct { a: A, n: u32 }

main: (): i32 {
  x: Box[u8]
  y: Box[u8]
  ok: Bool = x == y
  ok ? 42 | 1
}
`, "operator == is not defined on Box[u8]: Box[u8] is a generic instantiation"},
		{"generic function at a generic sum instance", `
Opt[T]: type =
  | Some: T
  | None

same[T]: (a: T, b: T): Bool = a == b

main: (): i32 {
  a: Opt[i32] = .Some(1)
  same(a, a) ? 42 | 1
}
`, "Opt[i32] is a generic instantiation"},
		{"view", `
main: (): i32 {
  a: [4]u8 = [u8(1), u8(2), u8(3), u8(4)]
  b: [4]u8 = [u8(1), u8(2), u8(3), u8(4)]
  v: []u8 = view(&a)
  w: []u8 = view(&b)
  ok: Bool = v == w
  ok ? 42 | 1
}
`, "operator == is not defined on []u8: a view or span is a borrow"},
		{"owned array of floats", `
main: (): i32 {
  x: [2]f64 = [1.0, 2.0]
  y: [2]f64 = [1.0, 2.0]
  ok: Bool = x == y
  ok ? 42 | 1
}
`, "operator == is not defined on [2]f64: arrays of floats have no equality"},
		{"vector", `
main: (): i32 {
  xs: [4]f32 = [4]f32{3.0, 3.0, 3.0, 3.0}
  a: simd.F32x4 = simd.load_f32x4(view(&xs), 0)
  b: simd.F32x4 = simd.load_f32x4(view(&xs), 0)
  ok: Bool = a == b
  ok ? 42 | 1
}
`, "operator == is not defined on simd.F32x4: simd.F32x4 has no equality"},
		{"storage float in a record", `
Half: type = struct { h: f16, n: u8 }

main: (): i32 {
  x: Half = Half { h: f16_round_f32(0.5), n: 1 }
  y: Half = Half { h: f16_round_f32(0.5), n: 1 }
  ok: Bool = x == y
  ok ? 42 | 1
}
`, "operator == is not defined on Half: field h: f16 is a storage format"},
		{"unit", `
nothing: (): () { }

main: (): i32 {
  ok: Bool = nothing() == nothing()
  ok ? 42 | 1
}
`, "operator == is not defined on (): () has one value"},
		// docs/spec/92-ffi.md section 2.10.1: a foreign function pointer is
		// not an Oak function value and cannot be compared. This one built
		// and ran before the operands were checked.
		{"foreign function pointer", `
dlopen: (path: c.Ptr, mode: c.Int): c.Ptr = c.extern("dlopen")
dlsym: (handle: c.Ptr, name: c.String): c.Ptr = c.extern("dlsym")

main: (): i32 {
  handle: c.Ptr = dlopen(c.null(), c.Int(i32(2)))
  strlen_ptr: c.Ptr = dlsym(handle, c.String("strlen"))
  r: i32 = 7
  unsafe {
    f: c.Fn[(c.String) -> c.UInt64] = c.fn_at(strlen_ptr)
    g: c.Fn[(c.String) -> c.UInt64] = c.fn_at(strlen_ptr)
    same: Bool = f == g
    same ? { r = 42 }
  }
  r
}
`, "operator == is not defined on c.Fn[(c.String) -> c.UInt64]: a foreign function pointer cannot be compared"},
	} {
		t.Run(test.name, func(t *testing.T) {
			for stage, compile := range map[string]func(Compilation) error{
				"check":  func(comp Compilation) error { _, err := comp.Check().Get(); return err },
				"emit C": func(comp Compilation) error { _, err := comp.EmitC().Get(); return err },
			} {
				err := compile(New().WithSource("refused.oak", test.source))
				if err == nil {
					t.Fatalf("%s: the comparison was accepted:\n%s", stage, test.source)
				}
				if !strings.Contains(err.Error(), "OAK-T0601") || !strings.Contains(err.Error(), test.reason) {
					t.Fatalf("%s: expected OAK-T0601 with %q, got: %v", stage, test.reason, err)
				}
			}
		})
	}
}

// Equality never reads the bytes between fields (docs/spec/40-records.md
// section 16: "padding never takes part"). The program fills one record
// with 0xFF bytes and another with zero bytes through C, writes the same
// fields into both, and checks first that the two do differ byte for
// byte, so the test cannot pass for want of padding, and then that `==`
// holds. The interpreter has no layout; this runs the two compiled lanes.
func TestEqualityNeverReadsPadding(t *testing.T) {
	src := `
memset: (dst: c.Ptr, value: c.Int, n: c.Size): c.Ptr = c.extern("memset")
memcmp: (a: c.Ptr, b: c.Ptr, n: c.Size): c.Int = c.extern("memcmp")

Padded: type = struct { a: u8, b: u32, c: u8 }

main: (): i32 {
  dirty: Padded = Padded { a: 0, b: 0, c: 0 }
  clean: Padded = Padded { a: 0, b: 0, c: 0 }
  filled: c.Ptr = memset(c.out(dirty), c.Int(i32(255)), c.Size(size_of[Padded]()))
  zeroed: c.Ptr = memset(c.out(clean), c.Int(i32(0)), c.Size(size_of[Padded]()))
  dirty.a = u8(1)
  dirty.b = u32(2)
  dirty.c = u8(3)
  clean.a = u8(1)
  clean.b = u32(2)
  clean.c = u8(3)
  bytes_differ: Bool = i32(memcmp(c.out(dirty), c.out(clean), c.Size(size_of[Padded]()))) != 0
  equal: Bool = dirty == clean && !(dirty != clean)
  bytes_differ ? (equal ? 42 | 1) | 2
}
`
	check := func(t *testing.T, code int, abnormal bool) {
		t.Helper()
		switch {
		case abnormal:
			t.Fatalf("the program trapped")
		case code == 2:
			t.Fatalf("the two records hold the same bytes: the padding was not what differed, so the test shows nothing")
		case code != 42:
			t.Fatalf("exit = %d: == read the padding of two records whose fields are equal", code)
		}
	}
	for _, level := range []string{"-O1", "-O0"} {
		t.Run("c "+level, func(t *testing.T) {
			_, code, abnormal := buildAndRunFrom(t, "equality_padding", New().WithSource("equality_padding.oak", src), level)
			check(t, code, abnormal)
		})
	}
	t.Run("native", func(t *testing.T) {
		code, abnormal := buildNativeAndRun(t, "equality_padding_native", New().WithSource("equality_padding.oak", src))
		check(t, code, abnormal)
	})
}
