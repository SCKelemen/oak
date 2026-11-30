package compiler

import (
	"errors"
	"fmt"
	"math/big"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/target"
)

// The largest type a compiled lane lays out (docs/spec/90-backend.md
// section 6b). A type larger than the C compiler lays out reached the user
// as the C compiler's error: `a: [65536][65536][65536][65536]u8` as a
// local, a global or the payload of a sum passed `oak vet`, and `oak build`
// stopped on clang's "array is too large (65536 elements)" (review:
// compiler-pipeline F5, the part #1084 left: it refused the type as a record
// field only). The check of compiler/type_sizes.go runs before any backend,
// for every compilation that lowers for a code generator and for one that
// asks (`oak vet`), and reports the type, its size, the target and the
// limit under OAK-R0306.

// The limit is the target's. wideTarget has 64-bit pointers and
// narrowTarget 32-bit ones, whatever the host is.
var (
	wideTarget   = target.Target{OS: target.OSLinux, Arch: target.ArchArm64}
	narrowTarget = target.Target{OS: target.OSFreestanding, Arch: target.ArchArm}
)

const (
	// hugeArray is 2^64 bytes: one more than a u64 counts.
	hugeArray = "[65536][65536][65536][65536]u8"
	hugeBytes = "18446744073709551616"
	// atWideLimit is 2^60 - 1 bytes, (2^30 - 1)(2^30 + 1), and overWideLimit
	// is one byte more.
	atWideLimit   = "[1073741823][1073741825]u8"
	overWideLimit = "[1073741824][1073741824]u8"
	wideLimit     = "1152921504606846975"
	narrowLimit   = "4294967295"
	// gibibyteRow declares a record of 2^30 bytes, the element of the
	// arrays that are over the limit without a nested array type.
	gibibyteRow = "Row: type = struct { cells: [1073741824]u8 }\n"
)

// tooLarge is the title of the diagnostic for the wide target.
func tooLarge(what, bytes string) string {
	return fmt.Sprintf("%s is %s bytes, and a type built for linux/arm64 is at most %s bytes", what, bytes, wideLimit)
}

// refusedTypeSizes returns the stage's rejection by the size check, failing
// the test for anything else.
func refusedTypeSizes(t *testing.T, name string, err error) *DiagnosticError {
	t.Helper()
	var refused *DiagnosticError
	if !errors.As(err, &refused) || refused.Phase != "layout" {
		t.Fatalf("%s = %v, want a rejection by the layout phase", name, err)
	}
	for _, d := range refused.Diagnostics {
		if err := d.Validate(); err != nil || d.Severity != diagnostic.SeverityError || d.Code != CodeTypeSize || !d.HasPosition() {
			t.Fatalf("%s: want %s as an error with a position, got (%v) %s", name, CodeTypeSize, err, d.PlainText())
		}
	}
	return refused
}

// onlyNote is the one note of a diagnostic, or "" when it has another
// number of them or any other advice.
func onlyNote(d *diagnostic.Diagnostic) string {
	if len(d.Advice) != 1 || d.Advice[0].Kind != diagnostic.AdviceNote {
		return ""
	}
	return d.Advice[0].Message
}

// placed lists the diagnostics of a rejection as `line:column title`.
func placed(refused *DiagnosticError) []string {
	var lines []string
	for _, d := range refused.Diagnostics {
		lines = append(lines, fmt.Sprintf("%d:%d %s", d.Range.Start.Line+1, d.Range.Start.Character+1, d.Title))
	}
	return lines
}

// oversizedTypes are programs that declare a type over the limit of a
// 64-bit target, one for each place a type is laid out from: the
// declarations, and each diagnostic's position and title in the order the
// check reports them.
var oversizedTypes = []struct {
	name, declarations string
	want               []string
}{
	{
		// The assignment's first probe, a8-huge-local.oak.
		name:         "a local",
		declarations: "probe: (): i32 {\n  a: " + hugeArray + "\n  7\n}\n",
		want:         []string{"2:3 " + tooLarge("the type "+hugeArray, hugeBytes)},
	},
	{
		// The second, a8b-huge-payload.oak.
		name:         "the payload of a sum",
		declarations: "Big: type =\n  | Has: " + hugeArray + "\n  | Not\n",
		want:         []string{"2:5 " + tooLarge("the type "+hugeArray, hugeBytes)},
	},
	{
		name:         "a global",
		declarations: "big: " + hugeArray + "\n",
		want:         []string{"1:1 " + tooLarge("the type "+hugeArray, hugeBytes)},
	},
	{
		name:         "a local in a nested block",
		declarations: "probe: (): i32 {\n  i: u32 = 0\n  while i < u32(1) {\n    a: " + hugeArray + "\n    i = i + u32(1)\n  }\n  7\n}\n",
		want:         []string{"4:5 " + tooLarge("the type "+hugeArray, hugeBytes)},
	},
	{
		// The local has no annotation: its type is the checker's.
		name:         "an inferred local",
		declarations: "big: " + hugeArray + "\nprobe: (): i32 {\n  a := big\n  7\n}\n",
		want: []string{
			"1:1 " + tooLarge("the type "+hugeArray, hugeBytes),
			"3:3 " + tooLarge("the type "+hugeArray, hugeBytes),
		},
	},
	{
		name:         "a parameter",
		declarations: "first: (a: " + hugeArray + "): u8 = 3\n",
		want:         []string{"1:9 " + tooLarge("the type "+hugeArray, hugeBytes)},
	},
	{
		// A theorem is a function the C lane emits.
		name:         "a parameter of a theorem",
		declarations: "same: theorem (a: " + hugeArray + ") { a[0][0][0][0] == a[0][0][0][0] }\n",
		want:         []string{"1:16 " + tooLarge("the type "+hugeArray, hugeBytes)},
	},
	{
		name:         "a result",
		declarations: "build: (): " + hugeArray + " {\n  a: " + hugeArray + "\n  a\n}\n",
		want: []string{
			"1:1 " + tooLarge("the type "+hugeArray, hugeBytes),
			"2:3 " + tooLarge("the type "+hugeArray, hugeBytes),
		},
	},
	{
		name:         "a parameter of a function literal",
		declarations: "probe: (): i32 {\n  f := fn(a: " + hugeArray + "): u32 = u32(1)\n  7\n}\n",
		want:         []string{"2:11 " + tooLarge("the type "+hugeArray, hugeBytes)},
	},
	{
		// #1084 reported this one as a record without a layout
		// (OAK-R0305); the limit has one code wherever the type is written.
		name:         "a field of a record",
		declarations: "Big: type = struct { cells: " + hugeArray + " }\n",
		want:         []string{"1:22 " + tooLarge("the type "+hugeArray, hugeBytes)},
	},
	{
		// A lane lays out what a view points to.
		name:         "the element of a view",
		declarations: "count: (v: []" + hugeArray + "): u32 = len(v)\n",
		want:         []string{"1:9 " + tooLarge("the type "+hugeArray, hugeBytes)},
	},
	{
		name:         "the element of a span",
		declarations: "count: (s: [*]" + hugeArray + "): u32 = u32(1)\n",
		want:         []string{"1:9 " + tooLarge("the type "+hugeArray, hugeBytes)},
	},
	{
		name:         "a view in a field",
		declarations: "R: type = struct { v: []" + hugeArray + ", n: u8 }\n",
		want:         []string{"1:20 " + tooLarge("the type "+hugeArray, hugeBytes)},
	},
	{
		name:         "the parameter of a function type",
		declarations: "apply: (f: (" + hugeArray + ") -> u32, x: u32): u32 = x\n",
		want:         []string{"1:9 " + tooLarge("the type "+hugeArray, hugeBytes)},
	},
	{
		name:         "the result of a function type",
		declarations: "apply: (f: (u32) -> " + hugeArray + ", x: u32): u32 = x\n",
		want:         []string{"1:9 " + tooLarge("the type "+hugeArray, hugeBytes)},
	},
	{
		// No array type here is over the limit by its lengths alone: the
		// element is a record of 2^30 bytes.
		name:         "an array of records",
		declarations: gibibyteRow + "rows: [1073741824]Row\n",
		want:         []string{"2:1 " + tooLarge("the type [1073741824]Row", "1152921504606846976")},
	},
	{
		// Each field is within the limit, and the two together are not.
		name:         "a record as a whole",
		declarations: gibibyteRow + "Wide: type = struct { a: [1073741823]Row, b: [1073741823]Row }\n",
		want:         []string{"2:14 " + tooLarge("record Wide", "2305843007066210304")},
	},
	{
		// The payload is at the limit; the tag puts the sum over it.
		name:         "a sum as a whole",
		declarations: "Big: type =\n  | Has: " + atWideLimit + "\n  | Not\n",
		want:         []string{"1:1 " + tooLarge("tagged union Big", "1152921504606846980")},
	},
	{
		// One diagnostic, at the cause: every other type here is over the
		// limit only because it holds Huge.
		name:         "a record held by other types",
		declarations: "Huge: type = struct { cells: " + hugeArray + " }\nh: Huge\npair: [2]Huge\nsize: (x: Huge): u32 = u32(1)\nWrap: type = struct { inner: Huge, n: u8 }\nPick: type =\n  | One: Huge\n  | None\n",
		want:         []string{"1:23 " + tooLarge("the type "+hugeArray, hugeBytes)},
	},
	{
		// The field is the template's; the report names the instantiation,
		// as the source applies the template (docs/spec/15-diagnostics.md
		// section 4). The instantiation of two rows is laid out.
		name:         "an instantiation of a record template",
		declarations: gibibyteRow + "Ring[T, N: u32]: type = struct { head: u32, buffer: [N]T }\nfull: Ring[Row, 1073741824]\nsmall: Ring[Row, 2]\n",
		want:         []string{"2:45 " + tooLarge("the type [1073741824]Row in Ring[Row, 1073741824]", "1152921504606846976")},
	},
	{
		// A type argument reaches a layout through the instance.
		name:         "an instance of a generic function",
		declarations: gibibyteRow + "fill[N: u32]: (): u32 {\n  rows: [N]Row\n  u32(1)\n}\nprobe: (): u32 = fill[1073741824]() + fill[4]()\n",
		want:         []string{"3:3 " + tooLarge("the type [1073741824]Row in fill[1073741824]", "1152921504606846976")},
	},
	{
		// The placement rule has no size for a foreign type. The array is
		// counted with one byte for each element, the least a lane stores,
		// and the message says the size is a bound.
		name:         "an element with no size in the layout model",
		declarations: "count: (codes: [65536][65536][65536][65536]c.Int): u32 = u32(1)\n",
		want:         []string{"1:9 " + tooLarge("the type [65536][65536][65536][65536]c.Int", "at least "+hugeBytes)},
	},
	{
		// A sum with a payload of no size is counted without it: its tag.
		name:         "an element with a member of no size",
		declarations: "Status: type =\n  | Code: c.Int\n  | Unknown\ncount: (all: [65536][65536][65536][65536]Status): u32 = u32(1)\n",
		want:         []string{"4:9 " + tooLarge("the type [65536][65536][65536][65536]Status", "at least 73786976294838206464")},
	},
}

func TestTypeOverTheSizeLimitIsRefusedBeforeAnyBackend(t *testing.T) {
	for _, tt := range oversizedTypes {
		t.Run(tt.name, func(t *testing.T) {
			comp := New().WithSource("size.oak", tt.declarations+"main: (): i32 = 0\n").WithTarget(wideTarget)
			// What the checker alone is asked: `oak prove` and the REPL lay
			// nothing out, and keep a program that declares such a type.
			if _, err := comp.Check().Get(); err != nil {
				t.Fatalf("Check = %v, want the program accepted", err)
			}
			_, emitErr := comp.EmitC().Get()
			_, nativeErr := comp.EmitNative(ObjectFormat(wideTarget)).Get()
			_, vetErr := comp.WithCodegenChecks().Check().Get()
			built := refusedTypeSizes(t, "EmitC", emitErr)
			for name, err := range map[string]error{"EmitNative": nativeErr, "WithCodegenChecks().Check": vetErr} {
				if other := refusedTypeSizes(t, name, err); other.Error() != built.Error() {
					t.Fatalf("EmitC and %s disagree:\n%v\n%v", name, built, other)
				}
			}
			if got := placed(built); strings.Join(got, "\n") != strings.Join(tt.want, "\n") {
				t.Fatalf("diagnostics:\n%s\nwant:\n%s", strings.Join(got, "\n"), strings.Join(tt.want, "\n"))
			}
			for _, d := range built.Diagnostics {
				if note := onlyNote(d); !strings.Contains(note, "the limit is the C lane's") || !strings.Contains(note, "2^60 - 1 bytes") {
					t.Fatalf("the diagnostic must say whose limit it is: %q", note)
				}
			}
		})
	}
}

// positions are the places a boundary is tested in: each makes a program
// that lays out one type.
var positions = map[string]func(typ string) string{
	"a global":    func(typ string) string { return "big: " + typ + "\nmain: (): i32 = 7\n" },
	"a local":     func(typ string) string { return "main: (): i32 {\n  a: " + typ + "\n  7\n}\n" },
	"a parameter": func(typ string) string { return "first: (a: " + typ + "): u8 = 3\nmain: (): i32 = 7\n" },
}

// A type exactly at the limit is laid out, and one byte over is the
// diagnostic, for each kind of target: 2^60 - 1 bytes where pointers are 64
// bits wide and 2^32 - 1 where they are 32.
func TestTypeSizeBoundary(t *testing.T) {
	for _, tt := range []struct {
		name         string
		built        target.Target
		at, over     string
		bytes, limit string
		note         string
	}{
		{"64-bit pointers", wideTarget, atWideLimit, overWideLimit, "1152921504606846976", wideLimit, "a structure of at most 2^60 - 1 bytes"},
		{"32-bit pointers", narrowTarget, "[4294967295]u8", "[65536][65536]u8", "4294967296", narrowLimit, "at most 2^32 - 1 bytes"},
	} {
		for place, program := range positions {
			t.Run(tt.name+"/"+place, func(t *testing.T) {
				at := New().WithSource("at.oak", program(tt.at)).WithTarget(tt.built)
				if _, err := at.WithCodegenChecks().Check().Get(); err != nil {
					t.Fatalf("a type at the limit: WithCodegenChecks().Check = %v, want the program accepted", err)
				}
				if _, err := at.EmitC().Get(); err != nil {
					t.Fatalf("a type at the limit: EmitC = %v, want C", err)
				}
				over := New().WithSource("over.oak", program(tt.over)).WithTarget(tt.built)
				_, err := over.EmitC().Get()
				refused := refusedTypeSizes(t, "EmitC", err)
				want := fmt.Sprintf("the type %s is %s bytes, and a type built for %s is at most %s bytes", tt.over, tt.bytes, tt.built, tt.limit)
				if len(refused.Diagnostics) != 1 || refused.Diagnostics[0].Title != want {
					t.Fatalf("one byte over the limit:\n%s\nwant:\n%s", strings.Join(placed(refused), "\n"), want)
				}
				if note := onlyNote(refused.Diagnostics[0]); !strings.Contains(note, tt.note) {
					t.Fatalf("the note must give the reason of this target's limit (%s): %q", tt.note, note)
				}
			})
		}
	}
}

// The limit refuses nothing that is built today under it: on a 64-bit
// target a global, a local, a parameter and a payload of 4 GiB, of 8 GiB
// and of 2^48 bytes pass, as they did, though the layout model counts a
// record field in a u32 (docs/spec/90-backend.md section 6b, "two
// bounds").
func TestTypeUnderTheSizeLimitIsKept(t *testing.T) {
	for _, typ := range []string{"[65536][65536]u8", "[2][65536][65536]u8", "[2147483648]u32", "[65536][65536][65536]u8", atWideLimit} {
		for place, program := range positions {
			t.Run(typ+"/"+place, func(t *testing.T) {
				if _, err := New().WithSource("kept.oak", program(typ)).WithTarget(wideTarget).WithCodegenChecks().Check().Get(); err != nil {
					t.Fatalf("WithCodegenChecks().Check = %v, want the program accepted", err)
				}
			})
		}
		if typ == atWideLimit {
			// A sum with this payload is over the limit by its tag.
			continue
		}
		t.Run(typ+"/a payload", func(t *testing.T) {
			src := "Big: type =\n  | Has: " + typ + "\n  | Not\nmain: (): i32 = 7\n"
			if _, err := New().WithSource("kept.oak", src).WithTarget(wideTarget).WithCodegenChecks().Check().Get(); err != nil {
				t.Fatalf("WithCodegenChecks().Check = %v, want the program accepted", err)
			}
		})
	}
}

// A pointer is counted at the width of the target, so the limit of a 32-bit
// target is not met by a type that fits it: 2^30 - 1 function values are
// 2^32 - 4 bytes there and twice that on a 64-bit target, which lays both
// out.
func TestTypeSizeCountsThePointerOfTheTarget(t *testing.T) {
	program := func(count string) string {
		return "apply: (table: [" + count + "](u32) -> u32, x: u32): u32 = x\nmain: (): i32 = 7\n"
	}
	for _, built := range []target.Target{narrowTarget, wideTarget} {
		if _, err := New().WithSource("fits.oak", program("1073741823")).WithTarget(built).WithCodegenChecks().Check().Get(); err != nil {
			t.Fatalf("%s: 2^30 - 1 function values: %v, want the program accepted", built, err)
		}
	}
	_, err := New().WithSource("over.oak", program("1073741824")).WithTarget(narrowTarget).WithCodegenChecks().Check().Get()
	refused := refusedTypeSizes(t, "WithCodegenChecks().Check", err)
	want := "1:9 the type [1073741824](u32) -> u32 is 4294967296 bytes, and a type built for freestanding/arm is at most 4294967295 bytes"
	if got := placed(refused); len(got) != 1 || got[0] != want {
		t.Fatalf("2^30 function values on a 32-bit target:\n%s\nwant:\n%s", strings.Join(got, "\n"), want)
	}
	if _, err := New().WithSource("over.oak", program("1073741824")).WithTarget(wideTarget).WithCodegenChecks().Check().Get(); err != nil {
		t.Fatalf("2^30 function values on a 64-bit target: %v, want the program accepted", err)
	}
}

// declaredType finds the type a program writes for the global called name.
func declaredType(t *testing.T, model *SemanticModel, name string) ast.Expression {
	t.Helper()
	for _, statement := range model.Tree.Root.Statements {
		if declaration, ok := statement.(*ast.VariableDeclaration); ok && declaration.Name != nil && declaration.Name.Value == name {
			return declaration.Type
		}
	}
	t.Fatalf("the program declares no global %s", name)
	return nil
}

// A size is a product of lengths, and it is counted without a bound. The
// layout model multiplied in a u64: 2^62 elements of four bytes came to 0,
// the array was placed as a field of no bytes, `size_of` of the record
// around it answered 4 and a static_assert of that passed, while the
// emitter, with the same product, wrote the array for the C compiler to
// refuse.
func TestTypeSizeIsCountedWithoutWrapping(t *testing.T) {
	const wraps = "[4611686018427387904]u32" // 2^62 elements of 4 bytes: 2^64
	t.Run("the count", func(t *testing.T) {
		model, err := New().WithSource("count.oak", "big: "+hugeArray+"\nwrapped: "+wraps+"\nwide: [18446744073709551615]u8\nmain: (): i32 = 0\n").WithTarget(wideTarget).Check().Get()
		if err != nil {
			t.Fatalf("Check = %v, want the program accepted", err)
		}
		layouts := newLayoutModel(model.Tree.Root, model.TypeChecker)
		twoTo64 := new(big.Int).Lsh(big.NewInt(1), 64)
		for name, want := range map[string]*big.Int{
			"big":     twoTo64,
			"wrapped": twoTo64,
			"wide":    new(big.Int).Sub(twoTo64, big.NewInt(1)),
		} {
			extent := layouts.extent(declaredType(t, model, name))
			if !extent.known || extent.atLeast || extent.size.Cmp(want) != 0 {
				t.Errorf("%s: counted %v bytes (known %v, a bound %v), want %v", name, extent.size, extent.known, extent.atLeast, want)
			}
			if layouts.oversize(declaredType(t, model, name)) == nil {
				t.Errorf("%s is within the limit", name)
			}
		}
	})
	t.Run("a field", func(t *testing.T) {
		src := "R: type = struct { a: " + wraps + ", n: u8 }\nmain: (): i32 = 0\n"
		_, err := New().WithSource("field.oak", src).WithTarget(wideTarget).EmitC().Get()
		want := "1:20 " + tooLarge("the type "+wraps, hugeBytes)
		if got := placed(refusedTypeSizes(t, "EmitC", err)); len(got) != 1 || got[0] != want {
			t.Fatalf("diagnostics:\n%s\nwant:\n%s", strings.Join(got, "\n"), want)
		}
		// Behind the check the emitter fails closed too: it marks the
		// record instead of writing an array of a size that wrapped.
		if code := emitCWithoutCodegenChecks(t, "field.oak", src); !strings.Contains(code, recordLayoutMarker+"R)") {
			t.Fatalf("the emitter laid out a record whose size wrapped:\n%s", code)
		}
	})
	t.Run("a local", func(t *testing.T) {
		_, err := New().WithSource("local.oak", "main: (): i32 {\n  a: "+wraps+"\n  0\n}\n").WithTarget(wideTarget).EmitC().Get()
		want := "2:3 " + tooLarge("the type "+wraps, hugeBytes)
		if got := placed(refusedTypeSizes(t, "EmitC", err)); len(got) != 1 || got[0] != want {
			t.Fatalf("diagnostics:\n%s\nwant:\n%s", strings.Join(got, "\n"), want)
		}
	})
	// A layout builtin is answered on every lane, so its refusal is every
	// command's (docs/spec/40-records.md section 6b).
	reason := "the type " + wraps + " is " + hugeBytes + " bytes, and a type built for a 64-bit target is at most " + wideLimit + " bytes"
	for name, tt := range map[string]struct{ src, code, title string }{
		"size_of": {
			src:   "main: (): i32 {\n  n: u32 = size_of[" + wraps + "]()\n  n == u32(0) ? 1 | 0\n}\n",
			code:  CodeLayoutQuery,
			title: "size_of[" + wraps + "]() has no value in Oak's layout model: " + reason,
		},
		"a claim about the record": {
			src:   "R: type = struct { a: " + wraps + ", n: u8 }\nstatic_assert(size_of[R]() == u32(4))\nmain: (): i32 = 0\n",
			code:  CodeStaticAssert,
			title: "static_assert cannot be decided at compile time: size_of[R]() has no value in Oak's layout model: record R has no layout: field a: " + reason,
		},
	} {
		t.Run(name, func(t *testing.T) {
			_, err := New().WithSource("query.oak", tt.src).WithTarget(wideTarget).Check().Get()
			var refused *DiagnosticError
			if !errors.As(err, &refused) || len(refused.Diagnostics) != 1 {
				t.Fatalf("Check = %v, want one diagnostic", err)
			}
			if d := refused.Diagnostics[0]; d.Code != tt.code || d.Title != tt.title {
				t.Fatalf("diagnostic:\n%s %s\nwant:\n%s %s", d.Code, d.Title, tt.code, tt.title)
			}
		})
	}
}

// extent counts by the placement rule of the layout model, in more bits:
// for every record and tagged union the model places, the two agree on the
// size and the alignment.
func TestTypeExtentIsThePlacementRule(t *testing.T) {
	if _, pointerBits := target.Host().DataModel(); pointerBits != 64 {
		t.Skip("the layout model records a 64-bit pointer (docs/spec/92-ffi.md section 2.4)")
	}
	compared := 0
	for name, declarations := range placedRecords {
		model, err := New().WithSource("placed.oak", declarations+"main: (): i32 = 0\n").Check().Get()
		if err != nil {
			t.Fatalf("%s: Check = %v, want the program accepted", name, err)
		}
		layouts := newLayoutModel(model.Tree.Root, model.TypeChecker)
		for _, declared := range append(append([]string{}, layouts.recordOrder...), layouts.unionOrder...) {
			layout, err := layouts.named(declared)
			if err != nil {
				continue
			}
			extent := layouts.extentOf(declared)
			if !extent.known || extent.atLeast || !extent.size.IsUint64() || extent.size.Uint64() != uint64(layout.Size) || extent.align != uint64(layout.Alignment) {
				t.Errorf("%s: %s is %d bytes aligned to %d in the layout model, and counted as %v bytes aligned to %d (known %v, a bound %v)",
					name, declared, layout.Size, layout.Alignment, extent.size, extent.align, extent.known, extent.atLeast)
			}
			compared++
		}
	}
	if compared < len(placedRecords)/2 {
		t.Fatalf("compared %d types of %d programs", compared, len(placedRecords))
	}
}

// The number is the C compiler's (compiler/type_sizes.go, typeSizeLimit):
// the C emitted for a type at the limit compiles, and the C the emitter
// would write for one byte more does not. A driver that refuses the first
// has a lower bound, and the limit has to follow it.
func TestTypeSizeLimitIsTheCCompilers(t *testing.T) {
	if _, pointerBits := target.Host().DataModel(); pointerBits != 64 {
		t.Skip("measured for a host with 64-bit pointers")
	}
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	version, _ := exec.Command(cc, "--version").CombinedOutput()
	// The bound of 2^60 bytes for a structure is clang's. GCC lays out
	// more (it documents PTRDIFF_MAX), so only the first half is asked of
	// it.
	clang := strings.Contains(string(version), "clang")
	compile := func(t *testing.T, code string) (string, error) {
		t.Helper()
		dir := t.TempDir()
		file := filepath.Join(dir, "size.c")
		if err := os.WriteFile(file, []byte(code), 0o644); err != nil {
			t.Fatal(err)
		}
		out, err := exec.Command(cc, append(append([]string{}, testCFlags...), "-O1", "-c", "-o", filepath.Join(dir, "size.o"), file)...).CombinedOutput()
		return string(out), err
	}
	// Each program makes the C compiler lay the type out. It lays out a
	// function it emits and an object the program names, and nothing else:
	// a private function that is never called, and a global that is never
	// read, compile at any size under 2^61 bytes.
	for place, program := range map[string]func(typ string) string{
		"a local": positions["a local"],
		"an argument": func(typ string) string {
			return "first: (a: " + typ + "): u8 = 3\nmain: (): i32 {\n  a: " + typ + "\n  i32(first(a)) + 4\n}\n"
		},
		"a global the program reads": func(typ string) string {
			return "big: " + typ + "\nmain: (): i32 = i32(big[0][0]) + 7\n"
		},
	} {
		t.Run(place, func(t *testing.T) {
			code, err := New().WithSource("at.oak", program(atWideLimit)).EmitC().Get()
			if err != nil {
				t.Fatalf("a type at the limit: EmitC = %v, want C", err)
			}
			if out, err := compile(t, code); err != nil {
				t.Fatalf("the C compiler refuses a type at the limit, so the limit is too high for it: %v\n%s", err, out)
			}
			over := program(overWideLimit)
			_, err = New().WithSource("over.oak", over).EmitC().Get()
			refusedTypeSizes(t, "EmitC", err)
			out, err := compile(t, emitCWithoutCodegenChecks(t, "over.oak", over))
			switch {
			case !clang:
				t.Logf("%s on one byte over the limit: %v\n%s", cc, err, out)
			case err == nil || !strings.Contains(out, "too large"):
				t.Fatalf("clang lays out a type one byte over the limit, so the limit is too low for it: %v\n%s", err, out)
			}
		})
	}
}
