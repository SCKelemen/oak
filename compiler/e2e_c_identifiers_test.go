package compiler

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// Oak identifiers that are C keywords, leading-underscore names, or spelled
// in the emitter's oak_ namespace mangle to oak_id_<name> at every C
// emission site (codegen/identifiers.go): locals, parameters, globals,
// record fields (declarators, access, designators), and match binders.
func TestE2ECReservedIdentifiersMangle(t *testing.T) {
	code, abnormal := buildAndRun(t, "cidents", `
Frame: type = struct {
  short: u32
  register: u32
}

Slot: type = Some: u32 | None

default: u32 = 40
_hidden: u32 = 1

signed: (int_like: u32, volatile: u32): u32 = int_like + volatile

main: (): i32 {
  oak_assert: u32 = 1
  f: Frame = Frame { short: default, register: oak_assert }
  f.register = f.register + _hidden
  auto: Slot = .Some(u32(0))
  extra: u32 = auto ?
    | .Some(unsigned) => unsigned
    | .None => u32(9)
  assert(signed(f.short, f.register) + extra == u32(42))
  assert(offset_of[Frame](register) == u32(4))
  42
}
`)
	if abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
}

// The programs of compiler-pipeline F4 and c-backend finding 11
// (docs/notes/v1-review-2026-11): each passed the front end and failed in
// the C compiler, because a name of the program was also a name of the
// generated C. codegen's TestReservedNamesBuildAndRun covers every such
// name; these are the review's own programs.
func TestE2ENamesOfTheGeneratedC(t *testing.T) {
	cases := []struct {
		name, src string
		want      int
	}{
		// `add[u8]` is named add_u8: the prelude's wrapping add was oak_add_u8.
		{"generic instance named like a helper", `
add[T]: (a: T, b: T): T { a + b }

main: (): i32 {
  i32(add[u8](u8(1), u8(2))) - i32(3)
}
`, 0},
		{"locals named like C keywords and macros", `
main: (): i32 {
  register: i32 = 1
  int: i32 = 2
  double: i32 = 3
  errno: i32 = 4
  stdout: i32 = 5
  register + int + double + errno + stdout - i32(15)
}
`, 0},
		// oak_store is a macro of the prelude, oak_report a helper of
		// freestanding builds.
		{"functions named like helpers", `
store: (x: u32): u32 = x
assert_ok: (x: u32): u32 = x
report: (x: u32): u32 = x
main: (): i32 {
  store(u32(1)) + report(u32(2)) + assert_ok(u32(0)) == u32(3) ? i32(0) | i32(1)
}
`, 0},
		// A sum type also defines oak_<T>_tag and a constructor
		// oak_<T>_<Variant>; the type gives way to a function or a type
		// spelled like one of them.
		{"function named like a constructor", `
Color: type = Red | Green
Color_Red: (a: u32, b: u32): u32 = a + b + u32(1)
paint: (c: Color): u32 = c == .Red ? u32(0) | u32(1)
main: (): i32 {
  x: u32 = Color_Red(u32(20), u32(21)) + paint(.Red)
  i32_bits_u32(x)
}
`, 42},
		{"type named like a tag enumeration", `
Color: type = Red | Green
Color_tag: type = struct { v: u32 }
paint: (c: Color): u32 = c == .Green ? u32(2) | u32(0)
main: (): i32 {
  t: Color_tag = Color_tag { v: u32(40) }
  i32_bits_u32(t.v + paint(.Green))
}
`, 42},
		// A top-level binding is a file-scope variable beside <stdio.h>.
		{"global named like a C library function", `
printf: u32 = 40
remove: u32 = 1
main: (): i32 {
  remove = remove + u32(1)
  x: u32 = printf + remove
  i32_bits_u32(x)
}
`, 42},
		// The predicate of a refinement reads its guard's parameter, `value`,
		// whatever else the program calls value.
		{"function named value beside a refinement", `
Small: type = u8 where value < u8(40)
value: (x: u32): u32 = x + u32(1)
main: (): i32 {
  s: Small = Small(u8(1))
  i32_bits_u32(value(u32(40))) + i32(u8(s))
}
`, 42},
		// A declaration spelled like the instantiation Result[u8, Overflow]
		// moves the instantiation to its encoded name; the checked
		// conversion's helper has to follow it there.
		{"declaration named like an instantiation", `
Overflow: type = | Overflow
Result[T, E]: type = Ok: T | Err: E
Result_u8_Overflow: (x: u32): u32 = x + u32(2)
main: (): i32 {
  narrow: i32 = u8_checked_u32(u32(40)) ?
    | .Ok(v) => i32(v)
    | .Err(e) => 0 - 1
  narrow + i32_bits_u32(Result_u8_Overflow(u32(0)))
}
`, 42},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			code, abnormal := buildAndRun(t, "names", tc.src)
			if abnormal || code != tc.want {
				t.Fatalf("exit = (%d, abnormal=%v), want %d", code, abnormal, tc.want)
			}
		})
	}
}

// The header and the C file are written by one emitter, so they agree on
// every escaped spelling (docs/spec/92-ffi.md section 2.9.2): a root pub
// function whose oak_<name> is a helper's is listed under oak_0_<name>, a
// type that gave way to a function under the name it took, a field or a
// parameter spelled like a C keyword under oak_id_<name>. A C consumer that
// includes only the header calls and reads them.
func TestE2EHeaderCarriesEscapedNames(t *testing.T) {
	comp := New().WithSource("names.oak", `
Color: type = Red | Green
view_u8: type = struct { int: u32, time: u32 }

pub store: (x: u32): u32 = x + u32(1)
pub add_u8: (a: u8, b: u8): u8 = a + b
pub Color_Red: (shade: Color): u32 = shade == .Red ? u32(1) | u32(2)
pub read: (register: view_u8): u32 = register.int + register.time
probe: (): c.Int32 = c.extern("probe_names")

main: (): i32 {
  assert(i32(probe()) == 42)
  42
}
`)
	header, err := comp.EmitHeader().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"u32 oak_0_store( u32 x );",
		"u8 oak_0_add_u8( u8 a, u8 b );",
		"typedef struct oak_0_view_u8 {",
		"u32 oak_id_int;",
		"u32 time;",
		"u32 oak_Color_Red( oak_0_Color shade );",
		"u32 oak_read( oak_0_view_u8 oak_id_register );",
	} {
		if !strings.Contains(header, want) {
			t.Fatalf("header lacks %q:\n%s", want, header)
		}
	}
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "names.h"), []byte(header), 0o644); err != nil {
		t.Fatal(err)
	}
	consumer := `
#include "names.h"
int32_t probe_names(void) {
  oak_0_view_u8 v;
  v.oak_id_int = 30;
  v.time = 5;
  if (oak_0_store(1u) != 2u) { return 0; }
  if (oak_0_add_u8(2, 3) != 5) { return 0; }
  if (oak_Color_Red(oak_0_Color_Red()) != 1u) { return 0; }
  return (int32_t)(oak_read(v) + 7u); /* 30 + 5 + 7 */
}
`
	consumerPath := filepath.Join(dir, "consumer.c")
	if err := os.WriteFile(consumerPath, []byte(consumer), 0o644); err != nil {
		t.Fatal(err)
	}
	_, code, abnormal := buildAndRunFrom(t, "names", comp, "-I"+dir, consumerPath)
	if abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
}
