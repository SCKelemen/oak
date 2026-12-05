package compiler

import (
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// An `export("symbol")` marker gives a pub function of any package a stable
// C ABI symbol (docs/spec/92-ffi.md section 2.9): the header names it with
// the right prototype and its package, the generated C defines it, and a C
// consumer that only includes the header calls it. The root's implicit
// `oak_<name>` exports are unchanged; a dependency's plain pub functions no
// longer leak into the header under the elaborator's internal names.
func TestE2EExportsFromAnyPackage(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod": "module example.com/ml\noak 0.1.0\n",
		"ops/ops.oak": `package ops

export("oak_ml_add") pub add: (a: i32, b: i32): i32 = a + b
export("oak_ml_bump") pub bump: (p: [*]i32): () { p[0] = p[0] + i32(1) }
export("oak_ml_pair") pub pair: (lo: u32, hi: u32): u64 = (u64(lo) << u64(32)) | u64(hi)
pub scale: (a: i32): i32 = a * i32(2)
helper: (a: i32): i32 = a
`,
		"main.oak": `import("example.com/ml/ops")

Pair: type = struct { lo: i32, hi: i32 }
export("oak_ml_total") pub total: (p: Pair): i32 = p.lo + p.hi
pub root_visible: (): i32 = i32(7)
probe: (): c.Int32 = c.extern("probe_exports")
main: (): i32 {
  assert(ops.add(1, 2) == i32(3))
  assert(i32(probe()) == 42)
  42
}
`,
	})
	comp := New().WithPackageDir(root)
	header, err := comp.EmitHeader().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"typedef struct oak_Pair {",
		"i32 (oak_root_visible)( void );",
		"/* explicit C ABI exports (export(\"symbol\") markers) */",
		"/* example.com/ml/ops: add */",
		`i32 (oak_ml_add)( i32 oak_id_a, i32 oak_id_b ) OAK_HEADER_SYMBOL("oak_ml_add");`,
		"/* example.com/ml/ops: pair */",
		`u64 (oak_ml_pair)( u32 oak_id_lo, u32 oak_id_hi ) OAK_HEADER_SYMBOL("oak_ml_pair");`,
		`void (oak_ml_bump)( oak_span_i32 oak_id_p ) OAK_HEADER_SYMBOL("oak_ml_bump");`,
		"/* the root package: total */",
		`i32 (oak_ml_total)( oak_Pair oak_id_p ) OAK_HEADER_SYMBOL("oak_ml_total");`,
	} {
		if !strings.Contains(header, want) {
			t.Fatalf("header lacks %q:\n%s", want, header)
		}
	}
	// Exports are listed sorted by symbol after the implicit root exports.
	// A prototype names its function in parentheses (docs/spec/92-ffi.md
	// section 2.6).
	at := func(symbol string) int {
		index := strings.Index(header, "("+symbol+")(")
		if index < 0 {
			t.Fatalf("the header has no prototype of %s:\n%s", symbol, header)
		}
		return index
	}
	if at("oak_root_visible") > at("oak_ml_add") || at("oak_ml_add") > at("oak_ml_bump") || at("oak_ml_bump") > at("oak_ml_pair") || at("oak_ml_pair") > at("oak_ml_total") {
		t.Fatalf("explicit exports are not sorted by symbol:\n%s", header)
	}
	// An explicit marker in the root replaces the implicit oak_<name> in the
	// header; the Oak definition keeps its internal name for Oak callers.
	for _, private := range []string{"__add", "__scale", "__helper", "oak_main", "probe_exports", "helper(", "helper)(", "oak_total(", "oak_total)("} {
		if strings.Contains(header, private) {
			t.Fatalf("header exposes %q:\n%s", private, header)
		}
	}
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "ml.h"), []byte(header), 0o644); err != nil {
		t.Fatal(err)
	}
	consumer := `
#include "ml.h"
int32_t probe_exports(void) {
  i32 cells[1] = { 4 };
  oak_span_i32 span = { cells, 1 };
  oak_ml_bump(span);
  if (oak_ml_pair(1u, 2u) != (((uint64_t)1 << 32) | 2u)) { return 0; }
  oak_Pair p = { oak_ml_add(10, 5), cells[0] };
  if (oak_root_visible() != 7) { return 0; }
  return oak_ml_total(p) + 22; /* 15 + 5 + 22 */
}
`
	consumerPath := filepath.Join(dir, "consumer.c")
	if err := os.WriteFile(consumerPath, []byte(consumer), 0o644); err != nil {
		t.Fatal(err)
	}
	_, code, abnormal := buildAndRunFrom(t, "ml_exports", comp, "-I"+dir, consumerPath)
	if abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
}

// Two exports may not share a symbol, whether both are explicit or one is
// the root's implicit `oak_<name>` (OAK-F0108); the diagnostic names both
// packages.
func TestExportSymbolCollisions(t *testing.T) {
	cases := []struct {
		name  string
		files map[string]string
		want  []string
	}{
		{
			name: "two packages",
			files: map[string]string{
				"oak.mod":  "module example.com/ml\noak 0.1.0\n",
				"a/a.oak":  "package a\nexport(\"oak_ml_op\") pub first: (x: i32): i32 = x\n",
				"b/b.oak":  "package b\nexport(\"oak_ml_op\") pub second: (x: i32): i32 = x\n",
				"main.oak": "import(\"example.com/ml/a\")\nimport(\"example.com/ml/b\")\nmain: (): i32 { a.first(1) + b.second(2) }\n",
			},
			want: []string{"OAK-F0108", `export symbol "oak_ml_op" is already used by`, "example.com/ml/"},
		},
		{
			name: "implicit root export",
			files: map[string]string{
				"oak.mod":  "module example.com/ml\noak 0.1.0\n",
				"a/a.oak":  "package a\nexport(\"oak_step\") pub first: (x: i32): i32 = x\n",
				"main.oak": "import(\"example.com/ml/a\")\npub step: (x: i32): i32 = a.first(x)\nmain: (): i32 { step(1) }\n",
			},
			want: []string{"OAK-F0108", `export symbol "oak_step" is already used by step in the root package`, "exported implicitly"},
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			root := writeModule(t, tc.files)
			_, err := New().WithPackageDir(root).EmitC().Get()
			if err == nil {
				t.Fatal("expected the export collision to be rejected")
			}
			for _, want := range tc.want {
				if !strings.Contains(err.Error(), want) {
					t.Fatalf("error lacks %q:\n%v", want, err)
				}
			}
		})
	}
}

// An export may not spell a function's internal C name, its own or
// another's (OAK-F0108): the wrapper and the function would define one
// symbol twice, which cc reports as a redefinition.
func TestExportSymbolsAvoidInternalNames(t *testing.T) {
	cases := []struct {
		name, src, want string
	}{
		{"its own name", "export(\"oak_answer\") pub answer: (): i32 = 42\nmain: (): i32 { answer() }\n",
			`export symbol "oak_answer" is the C name Oak gives the function answer`},
		{"another function's name", "helper: (): i32 = 1\nexport(\"oak_helper\") pub other: (): i32 = 2\nmain: (): i32 { helper() + other() }\n",
			`export symbol "oak_helper" is the C name Oak gives the function helper`},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, err := New().WithSource("main.oak", tc.src).EmitC().Get()
			var rejected *DiagnosticError
			if !errors.As(err, &rejected) || len(rejected.Diagnostics) != 1 || rejected.Diagnostics[0].Code != "OAK-F0108" {
				t.Fatalf("want one OAK-F0108, got %v", err)
			}
			if !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("error lacks %q:\n%v", tc.want, err)
			}
		})
	}
	// Under a package name the internal names carry it, so oak_answer is free.
	if _, err := New().WithSource("lib.oak", "export(\"oak_answer\") pub answer: (): i32 = 42\n").WithPackageName("lib").EmitC().Get(); err != nil {
		t.Fatalf("package lib: %v", err)
	}
}

// An FFI symbol is emitted as written, so one the generated C already uses
// is refused at the declaration (docs/spec/92-ffi.md sections 2.3 and 2.9,
// docs/spec/90-backend.md "C identifier mangling"): a C keyword, a name
// the unit defines, a helper, or the C name of a top-level binding. These
// reached the C compiler as syntax errors and redefinitions.
func TestFFISymbolsAvoidGeneratedNames(t *testing.T) {
	cases := []struct {
		name, src, code, want string
	}{
		{"export a keyword", "export(\"int\") pub f: (): i32 = 42\nmain: (): i32 { f() }\n",
			"OAK-F0109", `export symbol "int" is a C keyword`},
		{"export a helper", "export(\"oak_add_u8\") pub f: (): i32 = 42\nmain: (): i32 { f() }\n",
			"OAK-F0108", `export symbol "oak_add_u8" is a helper of the generated C`},
		{"export a typedef", "export(\"u8\") pub f: (): i32 = 42\nmain: (): i32 { f() }\n",
			"OAK-F0108", `export symbol "u8" is a name the generated C defines`},
		{"export an escaped spelling", "export(\"oak_id_int\") pub f: (): i32 = 42\nmain: (): i32 { f() }\n",
			"OAK-F0108", `export symbol "oak_id_int" is a spelling the generated C keeps`},
		{"export a binding's name", "counter: u32 = 1\nexport(\"counter\") pub f: (): i32 = 42\nmain: (): i32 { f() + i32_bits_u32(counter) }\n",
			"OAK-F0108", `export symbol "counter" is the C name Oak gives the top-level binding counter`},
		{"export an escaped function's name", "store: (x: u32): u32 = x\nexport(\"oak_0_store\") pub f: (): i32 = 42\nmain: (): i32 { f() + i32_bits_u32(store(u32(0))) }\n",
			"OAK-F0108", `export symbol "oak_0_store" is a spelling the generated C keeps`},
		{"bind a keyword", "f: (x: c.Int): c.Int = c.extern(\"register\")\nmain: (): i32 { i32(f(c.Int(1))) }\n",
			"OAK-F0102", `extern symbol "register" is a C keyword`},
		{"bind a helper", "f: (x: c.UInt8, y: c.UInt8): c.UInt8 = c.extern(\"oak_add_u8\")\nmain: (): i32 { i32(u8(f(c.UInt8(u8(1)), c.UInt8(u8(2))))) }\n",
			"OAK-F0102", `extern symbol "oak_add_u8" is a helper of the generated C`},
		{"bind a typedef", "f: (x: c.Int): c.Int = c.extern(\"string\")\nmain: (): i32 { i32(f(c.Int(1))) }\n",
			"OAK-F0102", `extern symbol "string" is a name the generated C defines`},
		{"bind a binding's name", "counter: u32 = 1\nf: (x: c.Int): c.Int = c.extern(\"counter\")\nmain: (): i32 { i32(f(c.Int(1))) + i32_bits_u32(counter) }\n",
			"OAK-F0102", `extern symbol "counter" is the C name Oak gives the top-level binding counter`},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, err := New().WithSource("main.oak", tc.src).EmitC().Get()
			var rejected *DiagnosticError
			if !errors.As(err, &rejected) || len(rejected.Diagnostics) != 1 || rejected.Diagnostics[0].Code != tc.code {
				t.Fatalf("want one %s, got %v", tc.code, err)
			}
			if !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("error lacks %q:\n%v", tc.want, err)
			}
		})
	}
	// What the FFI exists for stays legal: the C library, the emitter's
	// shims, a symbol under oak_ that no helper uses, and a function of the
	// program bound by its own C name.
	accepted := []struct{ name, src string }{
		{"the C library", "putchar: (ch: c.Int): c.Int = c.extern(\"putchar\")\nmain: (): i32 { _ = putchar(c.Int(10))\n  0 }\n"},
		{"a host shim", "oak_host_arg_count: (): c.Int32 = c.extern(\"oak_host_arg_count\")\nmain: (): i32 { i32(oak_host_arg_count()) }\n"},
		{"an oak_ symbol", "export(\"oak_ml_add\") pub add: (a: i32, b: i32): i32 = a + b\nmain: (): i32 { add(1, 2) }\n"},
		{"the program's own function", "pub twice: (x: i32): i32 = x + x\nagain: (x: c.Int32): c.Int32 = c.extern(\"oak_twice\")\nmain: (): i32 { twice(1) + i32(again(c.Int32(2))) }\n"},
	}
	for _, tc := range accepted {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := New().WithSource("main.oak", tc.src).EmitC().Get(); err != nil {
				t.Fatalf("a legal FFI symbol was refused: %v", err)
			}
		})
	}
}

// An export must name a C identifier and mark a pub, non-generic free
// function (OAK-F0109); the parser refuses the marker before anything but
// a pub function declaration.
func TestExportMarkerRejections(t *testing.T) {
	cases := []struct {
		name string
		src  string
		want string
	}{
		{"not a C identifier", "export(\"oak-ml.add\") pub add: (a: i32): i32 = a\nmain: (): i32 { add(1) }\n", "OAK-F0109"},
		{"generic template", "export(\"oak_ml_id\") pub id[T]: (a: T): T = a\nmain: (): i32 { id[i32](1) }\n", "OAK-F0109"},
		{"not pub", "export(\"oak_ml_add\") add: (a: i32): i32 = a\nmain: (): i32 { add(1) }\n", "must be followed by a pub function declaration"},
		{"not a function", "export(\"oak_ml_k\") pub K: u32 = 3\nmain: (): i32 { i32(0) }\n", "must be followed by a pub function declaration"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, err := New().WithSource("main.oak", tc.src).EmitC().Get()
			if err == nil {
				t.Fatal("expected the export to be rejected")
			}
			if !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("error lacks %q:\n%v", tc.want, err)
			}
		})
	}
}

// A dependency's plain pub functions are not part of the C surface: only
// explicit exports and the root's pub functions reach the header.
func TestHeaderOmitsDependencyInternalNames(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod":     "module example.com/ml\noak 0.1.0\n",
		"ops/ops.oak": "package ops\npub add: (a: i32, b: i32): i32 = a + b\n",
		"main.oak":    "import(\"example.com/ml/ops\")\nmain: (): i32 { ops.add(1, 2) }\n",
	})
	header, err := New().WithPackageDir(root).EmitHeader().Get()
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(header, "__add") || strings.Contains(header, "oak_example") {
		t.Fatalf("header leaks the dependency's internal name:\n%s", header)
	}
}
