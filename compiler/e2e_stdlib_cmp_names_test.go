package compiler

import (
	"strings"
	"testing"
)

// cmp exports min and max, the names of the float intrinsics of
// docs/spec/20-types.md section 11.3.5. These tests pin what makes that
// safe: import("cmp") binds only the name cmp (docs/spec/83-modules.md
// section 3.4), and cmp is not part of the flat import(std) view, so a bare
// min, max or abs is the intrinsic wherever the package is imported, and the
// package's members are reached only as cmp.min and cmp.max.

// cmpNamesBody is shared by the root-package and library-package programs.
// It returns 42 when every bare name is the intrinsic and every qualified
// name is the package's. The NaN checks tell the intrinsics from any integer
// template: IEEE 754-2019 minimum and maximum propagate a NaN operand.
//
// min_u32 and max_u32 are hand-written beside the instances cmp.min[u32] and
// cmp.max[u32]: an instance's name is distinct from every declared name.
const cmpNamesBody = `
Version: type = struct { major: u32, minor: u32 }

compare: (a: Version, b: Version): Ordering =
  cmp.then(cmp.compare(a.major, b.major), cmp.compare(a.minor, b.minor))

older: (a: Version, b: Version): Version = cmp.is_greater(compare(a, b)) ? b | a
newer: (a: Version, b: Version): Version = cmp.is_less(compare(a, b)) ? b | a

min_u32: (a: u32, b: u32): u32 = u32(1000)
max_u32: (a: u32, b: u32): u32 = u32(2000)

floats: (): Bool {
  zero: f64 = 0.0
  nan: f64 = zero / zero
  low: f32 = 1.5
  high: f32 = 2.5
  wide: Bool = min(1.5, 2.5) == 1.5 && max(1.5, 2.5) == 2.5 && abs(-1.5) == 1.5
  narrow: Bool = min(low, high) == low && max(low, high) == high && abs(-low) == low
  propagated: Bool = min(nan, 1.0) != min(nan, 1.0) && max(1.0, nan) != max(1.0, nan)
  wide && narrow && propagated
}

integers: (): Bool {
  unsigned: Bool = cmp.min(u32(3), u32(9)) == u32(3) && cmp.max(u32(3), u32(9)) == u32(9)
  signed: Bool = cmp.min(i64(-3), i64(2)) == i64(-3) && cmp.max(i64(-3), i64(2)) == i64(2)
  explicit: Bool = cmp.min[u32](7, 5) == u32(5) && cmp.max[u32](7, 5) == u32(7) && cmp.min[u8](200, 100) == u8(100) && cmp.max[i8](-100, 100) == i8(100)
  written: Bool = min_u32(u32(3), u32(9)) == u32(1000) && max_u32(u32(3), u32(9)) == u32(2000)
  unsigned && signed && explicit && written
}

records: (): Bool {
  first: Version = Version { major: u32(1), minor: u32(9) }
  second: Version = Version { major: u32(2), minor: u32(0) }
  third: Version = Version { major: u32(2), minor: u32(4) }
  lowest: Version = older(older(first, second), third)
  highest: Version = newer(newer(first, second), third)
  lowest.major == u32(1) && lowest.minor == u32(9) && highest.major == u32(2) && highest.minor == u32(4) && cmp.max(lowest.minor, highest.minor) == u32(9)
}

score: (): i32 = !floats() ? i32(1) | !integers() ? i32(2) | !records() ? i32(3) | i32(42)
`

const cmpNamesStdLine = "  flat: Bool = bytes_range_fits(u32(3), u32(1), u32(2))\n"

// cmpNamesProgram spells the root program, with or without the flat prelude.
// With import(std) the program also calls a flat member, so the prelude is
// loaded and used beside the package.
func cmpNamesProgram(std bool) string {
	header := "package main\n\nimport(\"cmp\")\n"
	body := cmpNamesBody + "\nmain: (): i32 = score()\n"
	if std {
		header = "package main\n\nimport(std)\nimport(\"cmp\")\n"
		body = cmpNamesBody + "\nmain: (): i32 {\n" + cmpNamesStdLine + "  flat ? score() | i32(4)\n}\n"
	}
	return header + body
}

// cmpNamesLibrary spells the same declarations as a library package.
func cmpNamesLibrary(std bool) string {
	header := "package ordering\n\nimport(\"cmp\")\n"
	body := cmpNamesBody + "\npub answer: (): i32 = score()\n"
	if std {
		header = "package ordering\n\nimport(std)\nimport(\"cmp\")\n"
		body = cmpNamesBody + "\npub answer: (): i32 {\n" + cmpNamesStdLine + "  flat ? score() | i32(4)\n}\n"
	}
	return header + body
}

const cmpNamesLibraryMain = `package main

ordering := import("example.com/hello/ordering")

main: (): i32 = ordering.answer()
`

// Bare min, max and abs are the float intrinsics beside import("cmp"), with
// and without import(std), in a root package and in a library package, and
// cmp.min and cmp.max answer at integers; through the interpreter and the C
// backend.
func TestE2EStdlibCmpMinMaxLeaveBuiltins(t *testing.T) {
	for _, program := range []struct {
		name  string
		files map[string]string
	}{
		{"root package", map[string]string{"main.oak": cmpNamesProgram(false)}},
		{"root package with import(std)", map[string]string{"main.oak": cmpNamesProgram(true)}},
		{"library package", map[string]string{"main.oak": cmpNamesLibraryMain, "ordering/ordering.oak": cmpNamesLibrary(false)}},
		{"library package with import(std)", map[string]string{"main.oak": cmpNamesLibraryMain, "ordering/ordering.oak": cmpNamesLibrary(true)}},
	} {
		t.Run(program.name, func(t *testing.T) {
			expectBothBackends(t, program.files, 42)
		})
	}
}

// A program declares its own top-level min and max beside import("cmp"):
// the bare names are the program's, the qualified ones the package's, and
// neither reserves the other. With import(std) the same holds.
func TestE2EStdlibCmpProgramDeclaresMinAndMax(t *testing.T) {
	const declarations = `
min: (a: u32, b: u32): u32 = u32(5)
max: (a: u32, b: u32): u32 = u32(6)

main: (): i32 {
  own: Bool = min(u32(9), u32(9)) == u32(5) && max(u32(9), u32(9)) == u32(6)
  qualified: Bool = cmp.min(u32(9), u32(4)) == u32(4) && cmp.max(u32(9), u32(4)) == u32(9) && cmp.min[u32](1, 2) == u32(1)
  own && qualified ? 42 | 1
}
`
	for _, program := range []struct{ name, header string }{
		{"qualified only", "package main\n\nimport(\"cmp\")\n"},
		{"with import(std)", "package main\n\nimport(std)\nimport(\"cmp\")\n"},
	} {
		t.Run(program.name, func(t *testing.T) {
			expectBothBackends(t, map[string]string{"main.oak": program.header + declarations}, 42)
		})
	}
}

// A bare min, max or abs at integers is the intrinsic's rejection, never a
// silent resolution to the package and never advice to qualify: importing
// cmp gives the bare names no integer meaning, with or without import(std).
func TestE2EStdlibCmpBareIntegerMinIsTheIntrinsic(t *testing.T) {
	for _, header := range []string{
		"package main\n\nimport(\"cmp\")\n",
		"package main\n\nimport(std)\nimport(\"cmp\")\n",
	} {
		for _, call := range []struct{ name, expression string }{
			{"min", "min(u32(1), u32(2)) == u32(1)"},
			{"max", "max(i64(1), i64(2)) == i64(2)"},
			{"abs", "abs(i32(-1)) == i32(1)"},
		} {
			rejected := packageDiagnostics(t, map[string]string{"main.oak": header + `
main: (): i32 {
  used: Bool = cmp.min(u32(1), u32(2)) == u32(1)
  used && ` + call.expression + ` ? 42 | 1
}
`})
			if d := findDiagnostic(rejected, CodeUnqualifiedMember); d != nil {
				t.Fatalf("bare %s at an integer was reported as a member of cmp: %v", call.name, rejected)
			}
			if want := call.name + " requires floating-point operands"; !strings.Contains(rejected.Error(), want) {
				t.Fatalf("bare %s at an integer: expected the intrinsic's %q, got: %v", call.name, want, rejected)
			}
			if strings.Contains(rejected.Error(), "cmp.oak") {
				t.Fatalf("bare %s at an integer reached the package: %v", call.name, rejected)
			}
		}
	}
}
