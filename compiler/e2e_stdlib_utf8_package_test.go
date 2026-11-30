package compiler

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"unicode/utf8"

	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/target"
)

// The utf8 leaf's scalar operations (docs/spec/72-utf8.md) against Go's
// unicode/utf8 as the independent oracle: every Table 3-7 boundary and every
// ill-formed class.
var utf8PackageCases = [][]byte{
	{},
	{0x41},
	{0x7F},
	{0xC2, 0x80},                         // U+0080, first two-byte
	{0xDF, 0xBF},                         // U+07FF, last two-byte
	{0xE0, 0xA0, 0x80},                   // U+0800, first three-byte
	{0xED, 0x9F, 0xBF},                   // U+D7FF, last before the surrogates
	{0xEE, 0x80, 0x80},                   // U+E000, first after the surrogates
	{0xEF, 0xBF, 0xBF},                   // U+FFFF
	{0xF0, 0x90, 0x80, 0x80},             // U+10000, first four-byte
	{0xF4, 0x8F, 0xBF, 0xBF},             // U+10FFFF, last scalar value
	{0x61, 0xC3, 0xA9, 0xE2, 0x82, 0xAC}, // mixed widths
	{0x61, 0x62, 0x63, 0x64, 0x65, 0x66, 0x67, 0x68, 0x69, 0xF0, 0x9F, 0x98, 0x80, 0x6A}, // an ASCII word, then four bytes
	{0x80},                   // stray continuation
	{0x41, 0xBF, 0x41},       // stray continuation inside
	{0xC0, 0x80},             // overlong two-byte
	{0xC1, 0xBF},             // overlong two-byte
	{0xE0, 0x9F, 0xBF},       // overlong three-byte
	{0xED, 0xA0, 0x80},       // surrogate U+D800
	{0xED, 0xBF, 0xBF},       // surrogate U+DFFF
	{0xF0, 0x8F, 0xBF, 0xBF}, // overlong four-byte
	{0xF4, 0x90, 0x80, 0x80}, // above U+10FFFF
	{0xF5, 0x80, 0x80, 0x80}, // invalid lead
	{0xFF},                   // invalid lead
	{0xC2},                   // truncated two-byte
	{0xE2, 0x82},             // truncated three-byte
	{0xF0, 0x9F, 0x98},       // truncated four-byte
	{0x41, 0x42, 0xE2, 0x82}, // truncated after ASCII
	{0xE2, 0x82, 0x41},       // lead not continued
	{0x61, 0x62, 0x63, 0x64, 0x65, 0x66, 0x67, 0x68, 0x69, 0x6A, 0xED, 0xA0, 0x80}, // ill-formed after an ASCII word
}

// utf8OracleFirstError is the offset of the first ill-formed byte at or after
// start by Go's decoder, or len(b): the lead of the sequence that fails.
func utf8OracleFirstError(b []byte, start int) int {
	for at := start; at < len(b); {
		r, size := utf8.DecodeRune(b[at:])
		if r == utf8.RuneError && size <= 1 {
			return at
		}
		at += size
	}
	return len(b)
}

func utf8PackageProgram(imports string, withStrings bool) string {
	var src strings.Builder
	src.WriteString("package main\n\n" + imports + "\n")
	src.WriteString("counted: (result: Result[u32, utf8.Error]): u32 = result ? | .Ok(n) => n | .Err(reason) => u32(4294967295)\n")
	src.WriteString("rejected: (result: Result[u32, utf8.Error]): Bool = result ? | .Ok(n) => false | .Err(reason) => reason ? | .InvalidEncoding => true\n")
	if withStrings {
		src.WriteString("text_counted: (result: Result[u32, strings.TextError]): u32 = result ? | .Ok(n) => n | .Err(reason) => u32(4294967295)\n")
	}
	src.WriteString("\nmain: (): i32 {\n")
	for _, value := range []uint32{0, 0x7F, 0x80, 0x7FF, 0x800, 0xD7FF, 0xD800, 0xDFFF, 0xE000, 0xFFFF, 0x10000, 0x10FFFF, 0x110000, 0xFFFFFFFF} {
		scalar := value <= 0x10FFFF && utf8.ValidRune(rune(value))
		fmt.Fprintf(&src, "  assert(utf8.is_scalar(u32(%d)) == %v)\n", value, scalar)
		width := 4
		switch {
		case value < 0x80:
			width = 1
		case value < 0x800:
			width = 2
		case value < 0x10000:
			width = 3
		}
		if scalar && utf8.RuneLen(rune(value)) != width {
			panic("width oracle disagrees with unicode/utf8")
		}
		fmt.Fprintf(&src, "  assert(utf8.scalar_width(u32(%d)) == u32(%d))\n", value, width)
		if withStrings {
			fmt.Fprintf(&src, "  assert(strings.unicode_is_scalar(u32(%d)) == utf8.is_scalar(u32(%d)))\n", value, value)
			fmt.Fprintf(&src, "  assert(strings.utf8_width(u32(%d)) == utf8.scalar_width(u32(%d)))\n", value, value)
		}
	}
	for k, data := range utf8PackageCases {
		// A zero-length array is not declared: the empty view is a slice of
		// a one-byte array.
		size := len(data)
		if size == 0 {
			size = 1
		}
		fmt.Fprintf(&src, "  data%d: [%d]u8\n", k, size)
		for i, b := range data {
			fmt.Fprintf(&src, "  data%d[%d] = u8(%d)\n", k, i, b)
		}
		fmt.Fprintf(&src, "  whole%d: []u8 = view(&data%d)\n", k, k)
		fmt.Fprintf(&src, "  v%d: []u8 = whole%d[u32(0):u32(%d)]\n", k, k, len(data))
		first := utf8OracleFirstError(data, 0)
		fmt.Fprintf(&src, "  assert(utf8.first_error(v%d) == u32(%d))\n", k, first)
		fmt.Fprintf(&src, "  assert(utf8.locate(v%d) == u32(%d))\n", k, first)
		fmt.Fprintf(&src, "  assert(utf8.valid(v%d) == %v)\n", k, utf8.Valid(data))
		for start := 0; start <= len(data)+1; start++ {
			want := len(data)
			if start < len(data) {
				want = utf8OracleFirstError(data, start)
			}
			fmt.Fprintf(&src, "  assert(utf8.first_error_at(v%d, u32(%d)) == u32(%d))\n", k, start, want)
			if withStrings {
				fmt.Fprintf(&src, "  assert(strings.utf8_first_error_at(v%d, u32(%d)) == u32(%d))\n", k, start, want)
			}
		}
		if utf8.Valid(data) {
			fmt.Fprintf(&src, "  assert(counted(utf8.count(v%d)) == u32(%d))\n", k, utf8.RuneCount(data))
		} else {
			fmt.Fprintf(&src, "  assert(rejected(utf8.count(v%d)))\n", k)
		}
		if withStrings {
			fmt.Fprintf(&src, "  assert(strings.utf8_validate(v%d) == %v)\n", k, utf8.Valid(data))
			fmt.Fprintf(&src, "  assert(strings.utf8_first_error(v%d) == utf8.first_error(v%d))\n", k, k)
			fmt.Fprintf(&src, "  assert(text_counted(strings.utf8_count(v%d)) == counted(utf8.count(v%d)))\n", k, k)
		}
	}
	src.WriteString("  42\n}\n")
	return src.String()
}

// The package alone: it loads without strings or any other library package,
// and its scalar operations agree with the oracle compiled and interpreted.
func TestE2EStdlibUtf8PackageIsALeaf(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/utf8-leaf\noak 0.1.0\n",
		"main.oak": utf8PackageProgram(`import("utf8")`, false),
	})
	comp := New().WithPackageDir(root)
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}
	info := model.Tree.Modules
	if info == nil || !info.StandardLibrary["utf8"] {
		t.Fatalf("utf8 was not loaded as a standard library package: %+v", info)
	}
	for path := range info.StandardLibrary {
		if path != "utf8" {
			t.Errorf("importing utf8 loaded the library package %q: utf8 is a leaf", path)
		}
	}
	if got := info.Imports["utf8"]; len(got) != 0 {
		t.Errorf("utf8 imports %v, want none", got)
	}
	output, err := comp.EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, forbidden := range []string{"malloc(", "calloc(", "realloc(", "OAK_UNSUPPORTED", "oak_strings__", "oak_bytes__", "oak_unicode__"} {
		if strings.Contains(output, forbidden) {
			t.Fatalf("the utf8 leaf emitted forbidden %q", forbidden)
		}
	}
	code, abnormal := buildPackageAndRun(t, comp)
	if abnormal || code != 42 {
		t.Fatalf("compiled utf8 leaf exited (%d, abnormal=%v)", code, abnormal)
	}
}

// strings restates the leaf under its established names; both spellings
// agree on every case, compiled and interpreted.
func TestE2EStdlibUtf8PackageAgreesWithStrings(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/utf8-strings\noak 0.1.0\n",
		"main.oak": utf8PackageProgram("import(\"utf8\")\nimport(\"strings\")", true),
	})
	comp := New().WithPackageDir(root)
	code, abnormal := buildPackageAndRun(t, comp)
	if abnormal || code != 42 {
		t.Fatalf("compiled utf8 and strings exited (%d, abnormal=%v)", code, abnormal)
	}
}

// The scalar operations under the interpreter. The vector validator is the
// compiled program's; the interpreter's reference stays scalar
// (docs/spec/70-strings.md section 4), so this program names only the
// scalar members.
func TestE2EStdlibUtf8PackageInterpreted(t *testing.T) {
	program := utf8PackageProgram(`import("utf8")`, false)
	var scalar strings.Builder
	for _, line := range strings.Split(program, "\n") {
		if strings.Contains(line, "utf8.valid(") || strings.Contains(line, "utf8.locate(") {
			continue
		}
		scalar.WriteString(line + "\n")
	}
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/utf8-interpreted\noak 0.1.0\n",
		"main.oak": scalar.String(),
	})
	model, err := New().WithPackageDir(root).Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if result := evaluator.Eval(model.Tree.Root, env); result != nil {
		if evalErr, isErr := result.(*object.Error); isErr {
			t.Fatalf("interpreter error evaluating the utf8 package: %s", evalErr.Message)
		}
	}
	call := parser.New(layout.New(scanner.New("main()"))).ParseProgram()
	result := evaluator.Eval(call, env)
	if evalErr, isErr := result.(*object.Error); isErr {
		t.Fatalf("interpreter error in main: %s", evalErr.Message)
	}
	integer, ok := result.(*object.Integer)
	if !ok || integer.Value != 42 {
		t.Fatalf("interpreter returned %s", result.Inspect())
	}
}

// The flat prelude keeps the established names with their meaning, the leaf
// enters it only under utf8_pkg_ spellings, and the short names stay free
// for the program.
func TestE2EStdlibUtf8PackageAgreesWithFlatPrelude(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod": "module example.com/utf8-flat\noak 0.1.0\n",
		"main.oak": `package main

import(std)
import("utf8")

count: (): u32 = u32(7)
first_error: (): u32 = u32(8)
first_error_at: (): u32 = u32(9)
is_scalar: (): Bool = true
scalar_width: (): u32 = u32(10)
valid: (): Bool = true
locate: (): u32 = u32(11)
step: (): u32 = u32(12)

flat_count: (result: Result[u32, TextError]): u32 = result ? | .Ok(n) => n | .Err(reason) => u32(99)
leaf_count: (result: Result[u32, utf8.Error]): u32 = result ? | .Ok(n) => n | .Err(reason) => u32(99)
flat_leaf_count: (result: Result[u32, Utf8Error]): u32 = result ? | .Ok(n) => n | .Err(reason) => u32(99)

main: (): i32 {
  good: [6]u8 = [6]u8{ 97, 195, 169, 226, 130, 172 }
  bad: [4]u8 = [4]u8{ 97, 237, 160, 128 }
  g: []u8 = view(&good)
  b: []u8 = view(&bad)
  agree: Bool = utf8.first_error(g) == utf8_first_error(g) && utf8.first_error(b) == utf8_first_error(b) && utf8_first_error(b) == u32(1)
  starts: Bool = utf8.first_error_at(b, u32(2)) == utf8_first_error_at(b, u32(2))
  counts: Bool = leaf_count(utf8.count(g)) == flat_count(utf8_count(g)) && flat_count(utf8_count(g)) == u32(3) && flat_count(utf8_count(b)) == u32(99)
  flat_leaf: Bool = flat_leaf_count(utf8_pkg_count(g)) == u32(3) && utf8_pkg_first_error(b) == u32(1)
  verdicts: Bool = utf8_validate(g) && !utf8_validate(b) && utf8.valid(g) && !utf8.valid(b)
  scalars: Bool = unicode_is_scalar(u32(55296)) == utf8.is_scalar(u32(55296)) && utf8_width(u32(8364)) == utf8.scalar_width(u32(8364))
  locals: Bool = count() == u32(7) && first_error() == u32(8) && first_error_at() == u32(9) && is_scalar() && scalar_width() == u32(10) && valid() && locate() == u32(11) && step() == u32(12)
  agree && starts && counts && flat_leaf && verdicts && scalars && locals ? 42 | 1
}
`,
	})
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal || code != 42 {
		t.Fatalf("flat and qualified utf8 exited (%d, abnormal=%v)", code, abnormal)
	}
}

// Count and locate through short-circuit calls. The longer malformed input
// reaches a full SIMD block on a guarded call. Every body must link under --verified.
func TestE2EStdlibUtf8CountVerifiedARM64(t *testing.T) {
	const src = `package main
import("utf8")

DATA: [%d]u8 = %s
BAD: [%d]u8 = %s
count_bytes: (src: []u8): u32 = utf8.count(src) ?
  | .Ok(n) => n
  | .Err(reason) => u32(4294967295)
main: (): i32 {
  good: []u8 = view(&DATA)
  bad: []u8 = view(&BAD)
  counts: Bool = count_bytes(good) == u32(%d) && count_bytes(bad) == u32(4294967295)
  offsets: Bool = utf8.first_error_at(good, u32(0)) == len(good) && utf8.first_error_at(good, u32(%d)) == u32(%d) && utf8.first_error_at(bad, u32(0)) == u32(%d)
  counts && offsets ? i32(0) | i32(1)
}
`
	host := target.Host()
	tgt := target.Target{OS: target.OSLinux, Arch: target.ArchArm64}
	if host == darwinArm64 {
		tgt = host
	}
	for _, tc := range []struct {
		lead            int
		tail, badPrefix string
	}{
		{16, "bc", ""},
		{8, "AAAAAAAAbc", ""},
		{19, strings.Repeat("A", 15), strings.Repeat("aaλ", 4) + "aa"},
	} {
		t.Run(fmt.Sprintf("ascii-prefix-%d", tc.lead), func(t *testing.T) {
			data := []byte(strings.Repeat("A", tc.lead) + "€" + tc.tail)
			bad := []byte(tc.badPrefix + "\xe2\x82")
			source := fmt.Sprintf(src, len(data), oakByteArray(data), len(bad), oakByteArray(bad),
				utf8.RuneCount(data), tc.lead+1, tc.lead+1, len(tc.badPrefix))
			root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": source})
			image, err := New().WithPackageDir(root).WithTarget(tgt).WithVerifiedProfile().EmitExecutable().Get()
			if err != nil {
				t.Fatal(err)
			}
			if tgt == host {
				program := filepath.Join(t.TempDir(), "count")
				if err := os.WriteFile(program, image, 0755); err != nil {
					t.Fatal(err)
				}
				if _, code, abnormal := runE2EBinary(t, program); code != 0 || abnormal {
					t.Fatalf("verified UTF-8 count: exit %d, abnormal %t", code, abnormal)
				}
			}
		})
	}
}
