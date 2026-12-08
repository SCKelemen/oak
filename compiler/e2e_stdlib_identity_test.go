package compiler

import (
	"strings"
	"testing"
)

// The flat import(std) surface and the qualified packages must be two
// spellings of one nominal API (docs/spec/75-standard-library.md section 5).
// These tests pin the vertical slice: strings/TextBuilder, bytes, and host.

func stdlibIdentityModule(t *testing.T, main string) string {
	t.Helper()
	return writeModule(t, map[string]string{
		"oak.mod":  "module example.com/stdlib_identity\noak 0.1.0\n",
		"main.oak": main,
	})
}

func TestE2EStdlibIdentityStringsFlatAndQualified(t *testing.T) {
	root := stdlibIdentityModule(t, `package main

import(std)
import("strings")

flat_length: (builder: TextBuilder): u32 = builder.length
qualified_length: (builder: strings.TextBuilder): u32 = builder.length

main: (): i32 {
  storage: [64]u8
  dst: [*]u8 = span(&storage)
  flat: TextBuilder = text_builder()
  qualified: strings.TextBuilder = strings.text_builder()
  // The flat free-function spellings and the qualified fluent form both
  // build the same canonical value.
  flat = append_text(flat, dst, text_literal("hello"))
  flat = append_rune(flat, dst, u32(32))
  flat = append_text(flat, dst, text_literal("world"))
  qualified = qualified.append_text(dst, text_literal("hey"))
  flat_n: u32 = text_result_value(flat.finish_text())
  qualified_n: u32 = qualified.finish_text() ? | .Ok(value) => value | .Err(reason) => u32(0)
  assert(flat_n == u32(11) && qualified_n == u32(3))
  assert(flat_length(flat) == u32(11))
  assert(qualified_length(qualified) == u32(3))
  // One nominal type: either spelling accepts the other's values.
  same_a: strings.TextBuilder = flat
  same_b: TextBuilder = qualified
  assert(flat_length(same_a) == u32(11))
  assert(qualified_length(same_b) == u32(3))
  0
}
`)
	if got := interpretModule(t, root); got != 0 {
		t.Fatalf("interpreted identity program returned %d", got)
	}
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal || code != 0 {
		t.Fatalf("exit=(%d,%v), want 0", code, abnormal)
	}
}

func TestE2EStdlibIdentityBytesFlatAndQualified(t *testing.T) {
	root := stdlibIdentityModule(t, `package main

import(std)
import("bytes")

accept: (reason: bytes.RangeError): u32 = reason ? | .OutOfBounds => u32(1)

main: (): i32 {
  a: []u8 = text_literal("abc")
  b: []u8 = text_literal("abd")
  reason: ByteRangeError = .OutOfBounds
  assert(accept(reason) == u32(1))
  assert(!bytes.equal(a, b))
  assert(!bytes_equal(a, b))
  assert(bytes_compare(a, b) == bytes.compare(a, b))
  assert(bytes_range_fits(u32(4), u32(1), u32(2)))
  0
}
`)
	if got := interpretModule(t, root); got != 0 {
		t.Fatalf("interpreted bytes identity program returned %d", got)
	}
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal || code != 0 {
		t.Fatalf("exit=(%d,%v), want 0", code, abnormal)
	}
}

func TestE2EStdlibPreludeScoping(t *testing.T) {
	// A qualified package loads only the core prelude, so its names do not
	// reserve the flat standard library's names in the importing package.
	root := stdlibIdentityModule(t, `package main

import("bytes")

ring_push: (value: u32): u32 = value + u32(1)
bytes_equal: (a: []u8, b: []u8): Bool = true
TextBuilder: type = struct { n: u32 }

main: (): i32 {
  a: []u8 = text_literal("abc")
  b: []u8 = text_literal("abd")
  _ = bytes.equal(a, b)
  assert(ring_push(u32(1)) == u32(2))
  assert(bytes_equal(a, b))
  builder: TextBuilder = TextBuilder { n: u32(9) }
  assert(builder.n == u32(9))
  0
}
`)
	if got := interpretModule(t, root); got != 0 {
		t.Fatalf("interpreted prelude-scoping program returned %d", got)
	}
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal || code != 0 {
		t.Fatalf("exit=(%d,%v), want 0", code, abnormal)
	}
}

func TestE2EStdlibIdentityHostQualified(t *testing.T) {
	// host is a library-only package: its names are qualified in both
	// import styles, and neither style reserves them flat.
	for _, test := range []struct {
		name    string
		imports string
	}{
		{name: "qualified", imports: `import("host")`},
		{name: "flat and qualified", imports: "import(std)\nimport(\"host\")"},
	} {
		t.Run(test.name, func(t *testing.T) {
			root := stdlibIdentityModule(t, `package main

`+test.imports+`

host_write: (value: u32): u32 = value + u32(1)
host_stdout: u32 = u32(7)

main: (): i32 {
  assert(host_write(host_stdout) == u32(8))
  assert(host.host_stdout() == i64(1))
  _ = host.host_write_all(host.host_stdout(), text_literal("x"))
  0
}
`)
			code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
			if abnormal || code != 0 {
				t.Fatalf("exit=(%d,%v), want 0", code, abnormal)
			}
		})
	}
}

func TestE2EStdlibQualifiedImportBindsOnlyItsAlias(t *testing.T) {
	for _, test := range []struct {
		name     string
		body     string
		contains string
	}{
		{
			name: "strings",
			body: `import("strings")
main: (): i32 {
  builder: TextBuilder = strings.text_builder()
  0
}`,
			contains: "strings.TextBuilder",
		},
		{
			name: "bytes",
			body: `import("bytes")
main: (): i32 {
  _ = bytes.equal(text_literal("a"), text_literal("b"))
  _ = bytes_equal(text_literal("a"), text_literal("b"))
  0
}`,
			contains: "bytes_equal",
		},
		{
			name: "host",
			body: `import("host")
main: (): i32 {
  _ = host.host_stdout()
  _ = host_write(i64(1), text_literal("x"))
  0
}`,
			contains: "host.host_write",
		},
	} {
		t.Run(test.name, func(t *testing.T) {
			rejected := packageDiagnostics(t, map[string]string{
				"main.oak": "package main\n\n" + test.body + "\n",
			})
			if !strings.Contains(rejected.Error(), test.contains) {
				t.Fatalf("rejection does not mention %q: %v", test.contains, rejected)
			}
			if test.name != "bytes" {
				if d := findDiagnostic(rejected, CodeUnqualifiedMember); d == nil {
					t.Fatalf("expected %s for a qualified-only unqualified name, got: %v", CodeUnqualifiedMember, rejected)
				}
			}
		})
	}
}
