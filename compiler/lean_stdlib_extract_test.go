package compiler

import (
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/stdlib"
)

// leanStdlibPackages lists the standard-library packages whose Lean
// extraction is committed under spec/lean/Oak/Stdlib (docs/spec/95-extraction.md
// section 5). Each package's program is the core prelude plus the flattened
// texts of its dependencies and itself; the roots are the package's own
// declarations (plus a driver instantiating generic templates, which the
// checker materializes under mangled names), and the extraction closes over
// their callees.
// leanFloatKernelsSource is the ml-shaped float program (roadmap E4) whose
// extraction is committed as FloatKernelsExtracted.lean; the faithfulness
// test compiles the same text.
const leanFloatKernelsSource = `
// dot_f32 combines products left to right (docs/spec/20-types.md section 11.3.3).
pub dot_f32: (a: []f32, b: []f32): f32 {
  acc: f32 = 0.0
  i: u32 = 0
  while i < len(a) && i < len(b) {
    acc = acc + a[i] * b[i]
    i = i + u32(1)
  }
  acc
}
pub sum_f32: (xs: []f32): f32 {
  acc: f32 = 0.0
  i: u32 = 0
  while i < len(xs) {
    acc = acc + xs[i]
    i = i + u32(1)
  }
  acc
}
pub sum_f64: (xs: []f64): f64 {
  acc: f64 = 0.0
  i: u32 = 0
  while i < len(xs) {
    acc = acc + xs[i]
    i = i + u32(1)
  }
  acc
}
// axpy writes y[i] = a * x[i] + y[i] with two roundings, never contracted.
pub axpy_f32: (a: f32, x: []f32, y: [*]f32): () {
  i: u32 = 0
  while i < len(x) && i < len(y) {
    y[i] = a * x[i] + y[i]
    i = i + u32(1)
  }
}
pub max_abs_f32: (xs: []f32): f32 {
  best: f32 = 0.0
  i: u32 = 0
  while i < len(xs) {
    m: f32 = abs(xs[i])
    m > best ? { best = m }
    i = i + u32(1)
  }
  best
}
pub widen_mean: (xs: []f32): f64 {
  total: f64 = 0.0
  i: u32 = 0
  while i < len(xs) {
    total = total + f64(xs[i])
    i = i + u32(1)
  }
  len(xs) == u32(0) ? 0.0 | total / f64_round_u32(len(xs))
}
pub quantize_u8: (x: f32, scale: f32): u8 = u8_saturating_f32(round(x / scale))
pub bits_roundtrip: (x: f64): Bool = f64_bits_u64(u64_bits_f64(x)) == x || is_nan(x)
`

var leanStdlibPackages = []struct {
	name      string
	file      string
	namespace string
	deps      []string
	driver    string
	// source, when set, is the program itself (over the core prelude and
	// deps) instead of a library package: a committed extraction of a
	// program shape rather than of a package.
	source string
	// rootsFile selects a pure fragment; extraction still closes over its callees.
	rootsFile string
	// excludeRoots drops roots outside the extracted subset; a function with
	// a function parameter is one, and is extracted through the driver's
	// calls that bind the parameter instead.
	excludeRoots []string
}{
	{name: "bytes", file: "BytesExtracted.lean", namespace: "Oak.Stdlib.Bytes"},
	{name: "bitset", file: "BitsetExtracted.lean", namespace: "Oak.Stdlib.Bitset"},
	{name: "endian", file: "EndianExtracted.lean", namespace: "Oak.Stdlib.Endian", deps: []string{"bytes"}},
	{name: "buffer", file: "BufferExtracted.lean", namespace: "Oak.Stdlib.Buffer", driver: `
drive_peek: (cursor: [*]Cursor, storage: []u8): []u8 = peek(cursor, storage)
`},
	// The byte-stream contract (docs/spec/122-stream.md): the transfer and
	// status values, the in-memory reader and writer, the progress and copy
	// machines, and read_full and write_all bound to named operations — a
	// source that reports Ready with nothing, one that fills every request,
	// a sink that takes nothing and one that takes everything. The two
	// helpers take function values, so they are extracted through these
	// calls and are not roots themselves.
	{name: "stream", file: "StreamExtracted.lean", namespace: "Oak.Stdlib.Stream", driver: `
drive_stalls: (dst: [*]u8): Transfer = ready(u32(0))
drive_fills: (dst: [*]u8): Transfer {
  i: u32 = 0
  while i < len(dst) {
    dst[i] = u8(7)
    i = i + u32(1)
  }
  ready(len(dst))
}
drive_refuses: (src: []u8): Transfer = ready(u32(0))
drive_accepts: (src: []u8): Transfer = ready(len(src))
drive_read_full_stalled: (dst: [*]u8): Progress = read_full(drive_stalls, dst)
drive_read_full_filled: (dst: [*]u8): Progress = read_full(drive_fills, dst)
drive_write_all_refused: (src: []u8): Progress = write_all(drive_refuses, src)
drive_write_all_accepted: (src: []u8): Progress = write_all(drive_accepts, src)
`, excludeRoots: []string{"read_full", "write_all"}},
	{name: "array_list", file: "ArrayListExtracted.lean", namespace: "Oak.Stdlib.ArrayList", driver: `
drive_push_u8: (cursor: [*]Cursor, storage: [*]u8, value: u8): Result[u32, Error] = push[u8](cursor, storage, value)
drive_get_u8: (cursor: [*]Cursor, storage: []u8, index: u32): Result[u8, Error] = get[u8](cursor, storage, index)
drive_set_u8: (cursor: [*]Cursor, storage: [*]u8, index: u32, value: u8): Result[u8, Error] = set[u8](cursor, storage, index, value)
drive_pop_u8: (cursor: [*]Cursor, storage: [*]u8): Result[u8, Error] = pop[u8](cursor, storage)
drive_insert_u8: (cursor: [*]Cursor, storage: [*]u8, index: u32, value: u8): Result[u32, Error] = insert[u8](cursor, storage, index, value)
drive_remove_u8: (cursor: [*]Cursor, storage: [*]u8, index: u32): Result[u8, Error] = remove[u8](cursor, storage, index)
drive_swap_remove_u8: (cursor: [*]Cursor, storage: [*]u8, index: u32): Result[u8, Error] = swap_remove[u8](cursor, storage, index)
`},
	{name: "varint", file: "VarintExtracted.lean", namespace: "Oak.Stdlib.Varint", deps: []string{"bytes"}},
	{name: "encoding", file: "EncodingExtracted.lean", namespace: "Oak.Stdlib.Encoding"},
	{name: "hash", file: "HashExtracted.lean", namespace: "Oak.Stdlib.Hash"},
	{name: "random", file: "RandomExtracted.lean", namespace: "Oak.Stdlib.Random", driver: `
drive_shuffle_u32: (state: [*]Xoshiro, items: [*]u32): () { random_shuffle[u32](state, items) }
`},
	{name: "time", file: "TimeCalendarExtracted.lean", namespace: "Oak.Stdlib.Time", rootsFile: "time_calendar.oak", excludeRoots: []string{"offset_datetime_to_instant"}},
	{name: "uuid", file: "UuidExtracted.lean", namespace: "Oak.Stdlib.Uuid", deps: []string{"random", "encoding"}},
	{name: "float", file: "FloatExtracted.lean", namespace: "Oak.Stdlib.Float"},
	// Tensors as records over views (docs/spec/56-kernels.md section 8):
	// the shape and stride arithmetic, transposition, and the row-major
	// reductions with their named grouping.
	{name: "tensor", file: "TensorExtracted.lean", namespace: "Oak.Stdlib.Tensor"},
	{name: "math", file: "MathExtracted.lean", namespace: "Oak.Stdlib.Math"},
	// The ml shape (docs/notes/ml-feedback-2026-09.md, roadmap E4): fixed
	// reductions over f32 and f64 in the stated sequential order, an axpy
	// into a span, and the f32/f64 rows of 20-types.md section 11.3.4.
	{name: "floatkernels", file: "FloatKernelsExtracted.lean", namespace: "Oak.Stdlib.FloatKernels", source: leanFloatKernelsSource},
	{name: "unicode", file: "UnicodeExtracted.lean", namespace: "Oak.Stdlib.Unicode"},
	{name: "strings", file: "StringsExtracted.lean", namespace: "Oak.Stdlib.Strings", deps: []string{"bytes", "unicode"}},
	{name: "url", file: "UrlExtracted.lean", namespace: "Oak.Stdlib.Url"},
	{name: "path", file: "PathExtracted.lean", namespace: "Oak.Stdlib.Path", deps: []string{"bytes", "unicode", "strings"}},
	{name: "grapheme", file: "GraphemeExtracted.lean", namespace: "Oak.Stdlib.Grapheme", deps: []string{"bytes", "unicode", "strings"}},
	{name: "normalize", file: "NormalizeExtracted.lean", namespace: "Oak.Stdlib.Normalize", deps: []string{"bytes", "unicode", "strings"}},
	{name: "sort", file: "SortU32Extracted.lean", namespace: "Oak.Stdlib.SortU32", driver: `
sort_u32_is_sorted: (items: []u32): Bool = sort_is_sorted[u32](items)
sort_u32_insertion: (items: [*]u32): () { sort_insertion[u32](items) }
sort_u32_heap: (items: [*]u32): () { sort_heap[u32](items) }
sort_u32_span: (items: [*]u32): () { sort_span[u32](items) }
sort_u32_search: (items: []u32, key: u32): Option[u32] = sort_search[u32](items, key)
sort_u32_lower_bound: (items: []u32, key: u32): u32 = sort_lower_bound[u32](items, key)
sort_u32_dedup: (items: [*]u32): u32 = sort_dedup[u32](items)
sort_u32_reverse: (items: [*]u32): () { sort_reverse[u32](items) }
`},
}

// leanStdlibProgram assembles a package's extraction program and its roots.
func leanStdlibProgram(t *testing.T, name string, deps []string, driver, source_ string) (string, []string) {
	t.Helper()
	var source strings.Builder
	source.WriteString(stdlib.Prelude)
	source.WriteString("\n")
	for _, dep := range deps {
		text, ok := stdlib.Packages[dep]
		if !ok {
			t.Fatalf("no standard library package %q", dep)
		}
		source.WriteString(stdlib.Flatten(text))
		source.WriteString("\n")
	}
	packageText := source_
	if packageText == "" {
		text, ok := stdlib.Packages[name]
		if !ok {
			t.Fatalf("no standard library package %q", name)
		}
		packageText = stdlib.Flatten(text)
	}
	source.WriteString(packageText)
	source.WriteString("\n")
	source.WriteString(driver)
	roots := topLevelNames(t, packageText)
	roots = append(roots, topLevelNames(t, driver)...)
	sort.Strings(roots)
	return source.String(), roots
}

// topLevelNames lists the functions and types a source text declares.
func topLevelNames(t *testing.T, text string) []string {
	t.Helper()
	if strings.TrimSpace(text) == "" {
		return nil
	}
	p := parser.New(scanner.New(text))
	program := p.ParseProgram()
	if len(p.Errors()) != 0 {
		t.Fatalf("parse: %v", p.Errors())
	}
	var names []string
	for _, stmt := range program.Statements {
		switch s := stmt.(type) {
		case *ast.FunctionStatement:
			if s.Name != nil {
				names = append(names, s.Name.Value)
			}
		case *ast.ADTType:
			if s.Name != nil {
				names = append(names, s.Name.Value)
			}
		}
	}
	return names
}

// The committed extractions are regenerated from the library sources and
// compared byte for byte; OAK_LEAN_EXTRACT_UPDATE=1 rewrites them.
func TestLeanStdlibExtract(t *testing.T) {
	for _, pkg := range leanStdlibPackages {
		t.Run(pkg.name, func(t *testing.T) {
			source, roots := leanStdlibProgram(t, pkg.name, pkg.deps, pkg.driver, pkg.source)
			if pkg.rootsFile != "" {
				fragment, err := os.ReadFile(filepath.Join("..", "stdlib", pkg.rootsFile))
				if err != nil {
					t.Fatal(err)
				}
				roots = topLevelNames(t, string(fragment))
				sort.Strings(roots)
			}
			for _, excluded := range pkg.excludeRoots {
				kept := roots[:0]
				for _, root := range roots {
					if root != excluded {
						kept = append(kept, root)
					}
				}
				roots = kept
			}
			comp := New().WithSource("stdlib_"+pkg.name+".oak", source)
			// A package's asm units ride along as the loader attaches them
			// (stdlib.AsmUnits): their body-less declarations are dispatch
			// realizations whose bodies the units provide.
			for _, p := range append([]string{pkg.name}, pkg.deps...) {
				for _, unit := range stdlib.AsmUnits[p] {
					comp = comp.WithAsmUnit(unit.Path, unit.Text)
				}
			}
			extracted, err := comp.EmitLeanRoots(pkg.namespace, roots).Get()
			if err != nil {
				t.Fatalf("extraction failed: %v", err)
			}
			if strings.Contains(extracted, "sorry") {
				t.Fatalf("extraction contains sorry")
			}
			target := filepath.Join("..", "spec", "lean", "Oak", "Stdlib", pkg.file)
			if os.Getenv("OAK_LEAN_EXTRACT_UPDATE") == "1" {
				if err := os.MkdirAll(filepath.Dir(target), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(target, []byte(extracted), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			committed, err := os.ReadFile(target)
			if err != nil {
				t.Fatalf("read committed extraction: %v (run with OAK_LEAN_EXTRACT_UPDATE=1 to create it)", err)
			}
			if string(committed) != extracted {
				t.Fatalf("%s is out of date with the library sources; rerun with OAK_LEAN_EXTRACT_UPDATE=1", target)
			}
		})
	}
}
