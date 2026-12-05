package compiler

import (
	"os"
	"path/filepath"
	"regexp"
	"runtime"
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
		"u32 (oak_0_store)( u32 oak_id_x );",
		"u8 (oak_0_add_u8)( u8 oak_id_a, u8 oak_id_b );",
		"typedef struct oak_0_view_u8 {",
		"u32 oak_id_int;",
		"u32 time;",
		"u32 (oak_Color_Red)( oak_0_Color oak_id_shade );",
		"u32 (oak_read)( oak_0_view_u8 oak_id_register );",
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

// containerElementPrograms are modules in which two element types have C
// spellings that mangle to one fragment, so the typedefs and helpers of
// their views, spans and arrays had one name (codegen/arrays.go,
// elementIdent). The typedef was declared once, for the element that came
// first, and the other element was read through it.
var containerElementPrograms = []struct {
	name  string
	files map[string]string
	// want is the result of main on every lane.
	want int
	// foreign marks a program that holds values of the C boundary, which
	// the interpreter does not model.
	foreign bool
	// emitted are lines the generated C must contain.
	emitted []string
}{
	// The program reported with the slice helpers (pull request 883):
	// slab.SlabSlot is oak_slab__SlabSlot and the root's slab_SlabSlot is
	// oak_slab_SlabSlot. It built with a warning and returned 1.
	{name: "library record beside a root record", want: 71, files: map[string]string{"main.oak": `package main

import("slab")

slab_SlabSlot: type = struct { generation: u64, pad: [120]u8 }

main: (): i32 {
  mine: [1]slab_SlabSlot
  theirs: [3]slab.SlabSlot
  theirs[2].generation = u32(7)
  seen: u32 = 0
  {
    a: []slab_SlabSlot = view(&mine)
    seen = len(a)
  }
  got: u32 = 0
  {
    b: []slab.SlabSlot = view(&theirs)
    got = b[2].generation
  }
  i32_bits_u32(got * u32(10) + seen)
}
`}},
	// A package imported by path, whose record is
	// oak_example_dcom_selements_sgrid__Cell, beside the root record that
	// is spelled like the fragment. Both are held in arrays of one length,
	// viewed, spanned, sliced and stored through.
	{name: "package record beside a root record", want: 65, files: map[string]string{
		"grid/grid.oak": `package grid

pub Cell: type = struct { row: u32, col: u32 }

pub sum_rows: (cells: []Cell): u32 {
  total: u32 = 0
  i: u32 = 0
  while i < len(cells) {
    total = total + cells[i].row
    i = i + u32(1)
  }
  total
}
`,
		"main.oak": `package main

import("example.com/elements/grid")

example_dcom_selements_sgrid_Cell: type = struct { weight: u64, pad: [5]u64, mark: u8 }

weigh: (cells: []example_dcom_selements_sgrid_Cell): u64 {
  total: u64 = 0
  i: u32 = 0
  while i < len(cells) {
    total = total + cells[i].weight
    i = i + u32(1)
  }
  total
}

main: (): i32 {
  theirs: [3]grid.Cell
  mine: [3]example_dcom_selements_sgrid_Cell
  i: u32 = 0
  while i < u32(3) {
    theirs[i] = grid.Cell { row: i + u32(1), col: u32(9) }
    mine[i].weight = u64(i) + u64(4)
    mine[i].mark = u8(1)
    i = i + u32(1)
  }
  // rows 1, 2, 3 and weights 4, 5, 6
  rows: u32 = 0
  {
    their_view: []grid.Cell = view(&theirs)
    rows = grid.sum_rows(their_view[u32(1):u32(3)])
  }
  weights: u64 = 0
  {
    my_view: []example_dcom_selements_sgrid_Cell = view(&mine)
    weights = weigh(my_view[u32(0):u32(2)])
  }
  {
    their_span: [*]grid.Cell = span(&theirs)
    their_span[2].row = u32(20)
    their_cut: [*]grid.Cell = their_span[u32(2):u32(3)]
    their_cut[0].col = u32(1)
  }
  {
    my_span: [*]example_dcom_selements_sgrid_Cell = span(&mine)
    my_tail: [*]example_dcom_selements_sgrid_Cell = my_span[u32(1):u32(3)]
    my_tail[1].weight = u64(30)
  }
  // 5 + 9 + 20 + 1 + 30
  i32_bits_u32(rows + u32_trunc_u64(weights) + theirs[2].row + theirs[2].col + u32_trunc_u64(mine[2].weight))
}
`}},
	// Two records of the root package: the mangling drops the underscore
	// that ends a name.
	{name: "name that ends in an underscore", want: 57, files: map[string]string{"main.oak": `package main

Cell: type = struct { tag: u8, value: u64 }
Cell_: type = struct { value: u64, tag: u8, more: [3]u64 }

main: (): i32 {
  plain: [2]Cell
  wide: [2]Cell_
  plain[1].value = u64(3)
  wide[1].value = u64(7)
  wide[1].more[2] = u64(20)
  seen: u64 = 0
  {
    a: []Cell = view(&plain)
    seen = a[1].value
  }
  got: u64 = 0
  {
    b: []Cell_ = view(&wide)
    got = b[1].value + b[1].more[2]
  }
  // Each array is erased through the span of its own element: the eraser
  // is named after the element as the span is.
  volatile_zero(span(&plain))
  volatile_zero(span(&wide))
  left: u64 = plain[1].value + wide[1].value + wide[1].more[2]
  // (7 + 20) * 2 + 3 + 0
  i32_bits_u32(u32_trunc_u64(got * u64(2) + seen + left))
}
`}, emitted: []string{
		"static inline void oak_volatile_zero_oak_Cell(oak_span_oak_Cell s) {",
		"static inline void oak_volatile_zero_0oak_Cell(oak_span_0oak_Cell s) {",
	}},
	// c.Bool is C's _Bool, one byte; Bool is an enumeration. The array of
	// one was declared with the other's elements.
	{name: "C boolean beside Bool", want: 21, foreign: true, files: map[string]string{"main.oak": `package main

main: (): i32 {
  flags: [2]Bool
  raw: [2]c.Bool
  flags[1] = true
  seen: u32 = 0
  {
    a: []Bool = view(&flags)
    seen = a[1] ? u32(1) | u32(0)
  }
  got: u32 = 0
  {
    b: []c.Bool = view(&raw)
    got = len(b)
  }
  i32_bits_u32(got * u32(10) + seen)
}
`}, emitted: []string{
		"typedef struct oak_arr_Bool_2 { Bool v[ 2 ]; } oak_arr_Bool_2;",
		"typedef struct oak_arr_0Bool_2 { _Bool v[ 2 ]; } oak_arr_0Bool_2;",
	}},
}

var (
	// arrayTypedef and borrowTypedef read the name and the element of a
	// container typedef off generated C (codegen/arrays.go arrayTypeName,
	// codegen/codegen.go emitViewType and emitSpanType).
	arrayTypedef  = regexp.MustCompile(`typedef struct (oak_arr_\w+) \{ (.+?) v\[ \d+ \]; \}`)
	borrowTypedef = regexp.MustCompile(`typedef struct (oak_(?:view|span)_\w+) \{\n\s*(.+?)\s*\* *(?:const)? *base;`)
	// escapedContainer matches the name of a container whose element gave
	// way to another with the same fragment: oak_view_0oak_slab_SlabSlot.
	escapedContainer = regexp.MustCompile(`^(oak_(?:arr|view|span)_)0+`)
)

// containerElements maps each container typedef of generated C to the
// spelling of its element.
func containerElements(t *testing.T, generated string) map[string]string {
	t.Helper()
	elements := map[string]string{}
	for _, pattern := range []*regexp.Regexp{arrayTypedef, borrowTypedef} {
		for _, match := range pattern.FindAllStringSubmatch(generated, -1) {
			name, element := match[1], strings.TrimPrefix(match[2], "const ")
			if other, declared := elements[name]; declared && other != element {
				t.Errorf("%s is declared for %s and for %s", name, other, element)
			}
			elements[name] = element
		}
	}
	return elements
}

// Two element types whose spellings mangle to one fragment have their own
// container typedefs and helpers (docs/spec/90-backend.md, "C identifier
// mangling"): the C lane, the C lane under AddressSanitizer and
// UndefinedBehaviorSanitizer, the native lane as oak build --native
// configures it and the interpreter agree on each program, no container
// name is declared for two elements, and the header names each container
// as the C file does.
func TestE2EContainerElementNames(t *testing.T) {
	for _, tt := range containerElementPrograms {
		t.Run(tt.name, func(t *testing.T) {
			files := map[string]string{"oak.mod": "module example.com/elements\noak 0.1.0\n"}
			for name, text := range tt.files {
				files[name] = text
			}
			root := writeModule(t, files)
			comp := New().WithPackageDir(root)

			generated, err := comp.EmitC().Get()
			if err != nil {
				t.Fatalf("compilation failed: %v", err)
			}
			for _, want := range tt.emitted {
				if !strings.Contains(generated, want) {
					t.Errorf("the generated C lacks %q", want)
				}
			}
			inC := containerElements(t, generated)
			pairs := 0
			for name, element := range inC {
				first := escapedContainer.ReplaceAllString(name, "${1}")
				if first == name {
					continue
				}
				// An array of the other element may have another length.
				other, declared := inC[first]
				if !declared && strings.HasPrefix(name, "oak_arr_") {
					continue
				}
				pairs++
				if !declared || other == element {
					t.Errorf("%s holds %s; %s holds %q", name, element, first, other)
				}
			}
			if pairs == 0 {
				t.Errorf("no element of the program gave way: the program does not test the fragment table")
			}
			header, err := comp.EmitHeader().Get()
			if err != nil {
				t.Fatalf("header failed: %v", err)
			}
			inHeader := containerElements(t, header)
			if len(inHeader) == 0 {
				t.Errorf("no container typedef was read from the header")
			}
			for name, element := range inHeader {
				if inC[name] != element {
					t.Errorf("the header declares %s for %s, the C file for %q", name, element, inC[name])
				}
			}

			agreeOnLanes(t, root, tt.want, true, !tt.foreign)
		})
	}
}

// agreeOnLanes holds a module to one result on the C lane, on the C lane
// under AddressSanitizer and UndefinedBehaviorSanitizer, on the native lane
// as oak build --native configures it (where the host has one and native
// is set) and in the interpreter (where interpreted is set).
func agreeOnLanes(t *testing.T, root string, want int, native, interpreted bool) {
	t.Helper()
	comp := New().WithPackageDir(root)
	agree := func(lane string, exit int, abnormal bool) {
		t.Helper()
		if abnormal || exit != want {
			t.Errorf("%s lane: exit = (%d, abnormal=%v), want %d", lane, exit, abnormal, want)
		}
	}
	_, exit, abnormal := buildAndRunFrom(t, "names_c", comp)
	agree("C", exit, abnormal)
	_, exit, abnormal = buildAndRunFrom(t, "names_sanitized", comp, "-O0", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all")
	agree("sanitized C", exit, abnormal)
	if native && runtime.GOARCH == "arm64" {
		_, exit, abnormal = buildAndRunFrom(t, "names_native", comp.WithNativeBodies().WithNativeAsm().WithEntryReachable())
		agree("native", exit, abnormal)
	}
	if interpreted {
		if got := interpretModule(t, root); got != int64(want) {
			t.Errorf("interpreter: main() = %d, want %d", got, want)
		}
	}
}

// libraryNamedVariablePrograms have top-level bindings spelled like
// functions of the C library, which are escaped (codegen/identifiers.go,
// cVariable), beside other variables of the same names.
var libraryNamedVariablePrograms = []struct {
	name  string
	files map[string]string
	// native is unset for a program the native lane refuses for a reason
	// of its own, with any names: its model of the source keeps a match
	// binder in scope after the match, and reads a binder of another
	// package's function as the root's top-level binding of that name. A
	// body that reads a binding some function assigns then disagrees with
	// that model, and the lane refuses the program.
	native bool
}{
	// A match binder, a quantifier binder and a parameter of a function
	// literal may be spelled like a top-level binding of their package, and
	// hide it. time is declared by a header this unit does not include:
	// the program built before the bindings were escaped.
	{name: "binders that hide the binding", native: true, files: map[string]string{"main.oak": `package main

printf: u32 = 40
time: u32 = 2

Slot: type = Full: u32 | Empty

pick: (s: Slot): u32 {
  base: u32 = printf
  s ?
    | .Full(printf) => printf + base
    | .Empty => base
}

apply: (f: (u32) -> u32, x: u32): u32 = f(x)

main: (): i32 {
  assert(forall (time: Bool) { time || !time })
  assert(exists (printf: Bool) { printf })
  assert(pick(.Full(u32(2))) == u32(42))
  assert(pick(.Empty) == u32(40))
  assert(apply(fn(printf: u32): u32 = printf + u32(1), u32(4)) == u32(5))
  time = time + u32(1)
  i32_bits_u32(printf + time - u32(1))
}
`}},
	// The binding is read again after the match whose binder hid it.
	{name: "binding read after its binder", files: map[string]string{"main.oak": `package main

time: u32 = 2

Slot: type = Full: u32 | Empty

later: (s: Slot): u32 {
  seen: u32 = s ?
    | .Full(time) => time
    | .Empty => u32(0)
  seen + time
}

main: (): i32 {
  time = time + u32(1)
  i32_bits_u32(later(.Full(u32(36))) + time)
}
`}},
	// The functions of another package cannot see the root's bindings and
	// name their own variables as they like: parameters, a variadic
	// parameter, locals, an owned array, a receiver, binders, and the
	// parameters of a tail call and of a pair of mutual tail calls. Each
	// result differs from what the root's binding would give.
	{name: "variables of another package", files: map[string]string{
		"lib/lib.oak": `package lib

pub Slot: type = Full: u32 | Empty

pub Box: type = Held: u32 | Bare

pub add: (printf: u32, time: u32): u32 = printf + time

pub twice: (x: u32): u32 {
  time: u32 = x + x
  time
}

pub tally: (printf: u32, time: ...u32): u32 {
  printf + len(time)
}

pub countdown: (time: u32, printf: u32): u32 {
  time == u32(0) ? { printf } | { countdown(time - u32(1), printf + u32(2)) }
}

pub ping: (time: u32): u32 {
  time > u32(100) ? { time } | { pong(time * u32(2)) }
}

pong: (time: u32): u32 {
  time > u32(100) ? { time } | { ping(time + u32(1)) }
}

pub held: (s: Slot): u32 {
  s ?
    | .Full(time) => time
    | .Empty => u32(0)
}

fn (printf: Box) weight(): u32 {
  printf ?
    | .Held(time) => time
    | .Bare => u32(0)
}

pub weigh: (b: Box): u32 = b.weight()

pub row: (): u32 {
  time: [2]u32
  time[1] = u32(6)
  time[0] + time[1]
}

pub all: (): Bool = forall (printf: Bool) { printf || !printf }
`,
		"main.oak": `package main

import("example.com/elements/lib")

printf: u32 = 40
time: u32 = 2

main: (): i32 {
  assert(lib.add(u32(3), u32(4)) == u32(7))
  assert(lib.twice(u32(5)) == u32(10))
  assert(lib.tally(u32(1), u32(9), u32(9)) == u32(3))
  assert(lib.countdown(u32(3), u32(1)) == u32(7))
  assert(lib.ping(u32(30)) == u32(122))
  assert(lib.held(.Full(u32(8))) == u32(8))
  assert(lib.weigh(.Held(u32(9))) == u32(9))
  assert(lib.row() == u32(6))
  assert(lib.all())
  time = time + u32(1)
  i32_bits_u32(printf + time - u32(1))
}
`}},
}

// A top-level binding spelled like a function of the C library is emitted
// as oak_id_<name>, and so is every other variable of that name in the
// unit, so that a variable hides the binding in C where it does in Oak
// (docs/spec/90-backend.md, "C identifier mangling").
func TestE2EVariablesSpelledLikeLibraryFunctions(t *testing.T) {
	for _, tt := range libraryNamedVariablePrograms {
		t.Run(tt.name, func(t *testing.T) {
			files := map[string]string{"oak.mod": "module example.com/elements\noak 0.1.0\n"}
			for name, text := range tt.files {
				files[name] = text
			}
			agreeOnLanes(t, writeModule(t, files), 42, tt.native, true)
		})
	}
}
