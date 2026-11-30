package compiler

import (
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/codegen"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/lowering"
)

// A record with a field the layout model cannot place has no layout
// (docs/spec/40-records.md section 6), and no backend has a struct to emit
// for it. The C backend said so in the emitted C: `oak vet` accepted the
// program and `oak build` stopped in the C compiler on
// `'oak_record_oak_Big_has_no_supported_C_layout' declared as an array
// with a negative size` (review: compiler-pipeline F5, diagnostics finding
// 4; library request D11). The check of compiler/record_layouts.go runs
// before any backend, for every compilation that lowers for a code
// generator and for one that asks (`oak vet`), and reports the record, the
// field and the reason under OAK-R0305.

// refusedRecordLayouts returns the stage's rejection by the record layout
// check, failing the test for anything else.
func refusedRecordLayouts(t *testing.T, name string, err error) *DiagnosticError {
	t.Helper()
	var refused *DiagnosticError
	if !errors.As(err, &refused) || refused.Phase != "layout" {
		t.Fatalf("%s = %v, want a rejection by the layout phase", name, err)
	}
	for _, d := range refused.Diagnostics {
		if err := d.Validate(); err != nil || d.Severity != diagnostic.SeverityError || d.Code != CodeRecordLayout || !d.HasPosition() {
			t.Fatalf("%s: want %s as an error with a position, got (%v) %s", name, CodeRecordLayout, err, d.PlainText())
		}
	}
	return refused
}

// emitCWithoutCodegenChecks generates the C of a program without the checks
// that belong to code generation (Compilation.codegenChecks), which is what
// the emitter would be handed if one of them missed: the backstops behind
// those checks are tested through it.
func emitCWithoutCodegenChecks(t *testing.T, name, src string) string {
	t.Helper()
	model, err := New().WithSource(name, src).Check().Get()
	if err != nil {
		t.Fatalf("Check of %s = %v, want the program accepted", name, err)
	}
	tc := model.TypeChecker
	code, err := codegen.New("main", tc).Generate(lowering.LowerProgram(model.Tree.Root, tc), tc)
	if err != nil {
		t.Fatalf("code generation of %s: %v", name, err)
	}
	return code
}

// recordLayoutMarker is what the emitter writes for a record it cannot lay
// out (codegen/records.go, emitUnsupportedRecordLayout).
const recordLayoutMarker = "OAK_UNSUPPORTED_RECORD_LAYOUT(oak_"

// unplacedRecords are programs that declare a record without a layout: the
// declarations, and each diagnostic's position and title in source order.
var unplacedRecords = []struct {
	name, declarations string
	want               []string
}{
	{
		name:         "an array of no elements",
		declarations: "R: type = struct { a: u8, z: [0]u32 }\n",
		want:         []string{"1:27 record R has no layout: field z: the array [0]u32 has no elements, and so no placement"},
	},
	{
		// 2^32 bytes: the layout model counts a field in a u32. The type
		// is under the limit of a 64-bit target, which is what a field over
		// it is refused for (compiler/type_sizes.go, OAK-R0306).
		name:         "more bytes than a u32 counts",
		declarations: "Big: type = struct { cells: [65536][65536]u8 }\n",
		want:         []string{"1:22 record Big has no layout: field cells: the array [65536][65536]u8 is larger than a u32 can count"},
	},
	{
		name:         "a string",
		declarations: "Person: type = { name: string, age: i32 }\n",
		want:         []string{"1:18 record Person has no layout: field name: the type string has no established placement"},
	},
	{
		name:         "a machine-sized integer",
		declarations: "P: type = struct { n: u8, count: int }\n",
		want:         []string{"1:27 record P has no layout: field count: the type int has no established placement"},
	},
	{
		name:         "a foreign type",
		declarations: "F: type = struct { code: c.Int, n: u8 }\n",
		want:         []string{"1:20 record F has no layout: field code: the type c.Int has no established placement"},
	},
	{
		name:         "a field aligned below its type",
		declarations: "A: type = struct { tag: u8, word(align: 2): u32 }\n",
		want:         []string{"1:29 record A has no layout: field word declares alignment 2, below its natural alignment 4"},
	},
	{
		name:         "the payload of a union field",
		declarations: "Slot: type =\n  | Full: [0]u8\n  | Empty\nHolder: type = struct { slot: Slot, n: u8 }\n",
		want:         []string{"4:25 record Holder has no layout: field slot: tagged union Slot has no layout: variant Full: the array [0]u8 has no elements, and so no placement"},
	},
	{
		// Outer and Rows have no layout either, and only because Inner has
		// none: one diagnostic, at the cause.
		name:         "a record held by other records",
		declarations: "Outer: type = struct { inner: Inner, n: u8 }\nInner: type = struct { z: [0]u8 }\nRows: type = struct { rows: [2]Outer }\nPick: type =\n  | One: Outer\n  | None\nBoxed: type = struct { pick: Pick }\n",
		want:         []string{"2:24 record Inner has no layout: field z: the array [0]u8 has no elements, and so no placement"},
	},
	{
		name:         "two causes",
		declarations: "A: type = struct { z: [0]u8 }\nB: type = struct { n: u8, s: string }\nBoth: type = struct { a: A, b: B }\n",
		want: []string{
			"1:20 record A has no layout: field z: the array [0]u8 has no elements, and so no placement",
			"2:27 record B has no layout: field s: the type string has no established placement",
		},
	},
	{
		// The field is the template's; the record is the instantiation,
		// under the spelling it was written with.
		name:         "an instantiation of a template",
		declarations: "Ring[T, N: u32]: type = struct { head: u32, buffer: [N]T }\nempty: Ring[u8, 0]\nfull: Ring[u8, 4]\n",
		want:         []string{"1:45 record Ring[u8, 0] has no layout: field buffer: the array [0]u8 has no elements, and so no placement"},
	},
}

func TestRecordWithoutALayoutIsRefusedBeforeAnyBackend(t *testing.T) {
	for _, tt := range unplacedRecords {
		t.Run(tt.name, func(t *testing.T) {
			comp := New().WithSource("record.oak", tt.declarations+"main: (): i32 = 0\n")
			// What the checker alone is asked: the interpreter and `oak
			// prove` hold a record as its fields and run it without a layout
			// (evaluator.TestAtomicEvaluatorZeroLengthStorage,
			// prove.TestZeroLengthAtomicStorageTheorems).
			if _, err := comp.Check().Get(); err != nil {
				t.Fatalf("Check = %v, want the program accepted", err)
			}
			_, emitErr := comp.EmitC().Get()
			_, nativeErr := comp.EmitNative(HostObjectFormat()).Get()
			_, vetErr := comp.WithCodegenChecks().Check().Get()
			built := refusedRecordLayouts(t, "EmitC", emitErr)
			for name, err := range map[string]error{"EmitNative": nativeErr, "WithCodegenChecks().Check": vetErr} {
				if other := refusedRecordLayouts(t, name, err); other.Error() != built.Error() {
					t.Fatalf("EmitC and %s disagree:\n%v\n%v", name, built, other)
				}
			}
			var got []string
			for _, d := range built.Diagnostics {
				got = append(got, fmt.Sprintf("%d:%d %s", d.Range.Start.Line+1, d.Range.Start.Character+1, d.Title))
			}
			if strings.Join(got, "\n") != strings.Join(tt.want, "\n") {
				t.Fatalf("diagnostics:\n%s\nwant:\n%s", strings.Join(got, "\n"), strings.Join(tt.want, "\n"))
			}
		})
	}
}

// placedRecords are records the layout model places, by the kind of field
// that could keep one from a layout. The emitter did not lay out the first
// group: a record that holds a tagged union inside an owned array, or a
// union whose payload is another union, was emitted before the union it
// needed and reached the C compiler as the unsupported-layout marker, and
// a fixed vector in a field (or in any type but a plain signature or
// local) without a vector operation in the program was a C type nothing
// declared.
var placedRecords = map[string]string{
	"an array of tagged unions":             "Slot: type =\n  | Full: u32\n  | Empty\nR: type = struct { slots: [4]Slot, n: u8 }\n",
	"a nested array of tagged unions":       "Slot: type =\n  | Full: u32\n  | Empty\nR: type = struct { grid: [2][3]Slot, n: u8 }\n",
	"an array of an instantiated union":     "Opt[T]: type =\n  | Some: T\n  | None\nR: type = struct { maybes: [2]Opt[u8], n: u8 }\n",
	"a union whose payload is a union":      "Inner: type =\n  | A: u32\n  | B\nOuter: type =\n  | Has: Inner\n  | Not\nR: type = struct { o: Outer, n: u8 }\n",
	"a union whose payload is unions":       "Inner: type =\n  | A: u32\n  | B\nOuter: type =\n  | Many: [2]Inner\n  | Not\nR: type = struct { o: Outer, n: u8 }\n",
	"a union of an instantiated union":      "Opt[T]: type =\n  | Some: T\n  | None\nOuter: type =\n  | Has: Opt[u16]\n  | Not\nR: type = struct { o: Outer, n: u8 }\n",
	"an instantiated union of a union":      "Opt[T]: type =\n  | Some: T\n  | None\nInner: type =\n  | A: u32\n  | B\nR: type = struct { o: Opt[Inner], n: u8 }\n",
	"a union that holds later unions":       "Outer: type =\n  | Many: [2]Inner\n  | Not\nInner: type =\n  | A: u32\n  | B\n",
	"a fixed vector":                        "R: type = struct { w: simd.F32x4, n: u8 }\n",
	"an array of fixed vectors":             "R: type = struct { ws: [2]simd.F32x4, n: u8 }\n",
	"a fixed vector in a union":             "V: type =\n  | Wide: simd.F32x4\n  | Narrow\n",
	"an array of fixed vectors, passed":     "first: (vs: [2]simd.F32x4): i32 = 7\n",
	"scalars":                               "R: type = struct { a: u8, b: u32, c: u64, d: Bool, e: f64, h: f16, w: u128 }\n",
	"a tagged union":                        "Slot: type =\n  | Full: u32\n  | Empty\nR: type = struct { slot: Slot, n: u8 }\n",
	"an array of records":                   "In: type = struct { a: u8, b: u32 }\nR: type = struct { rows: [3]In, n: u8 }\n",
	"a record declared later":               "R: type = struct { inner: Later, n: u8 }\nLater: type = struct { a: u8, b: u32 }\n",
	"a union with a record payload":         "R: type = struct { slot: Slot, n: u8 }\nSlot: type =\n  | Full: In\n  | Empty\nIn: type = struct { a: u8, b: u32 }\n",
	"an instantiated record":                "Box[A]: type = struct { a: A, n: u32 }\nR: type = struct { boxes: [2]Box[u8], one: Box[u64], n: u8 }\n",
	"a refinement":                          "Slot: type = u16 where value < u16(8)\nR: type = struct { s: Slot, row: [2]Slot, n: u8 }\n",
	"views, spans and a Buffer":             "R: type = struct { v: []u8, s: [*]u32, data: Buffer[u8], n: u8 }\n",
	"a function":                            "R: type = struct { f: (i32) -> i32, n: u8 }\n",
	"atomic cells":                          "R: type = struct { hits: Atomic[u32], lanes: [4]Atomic[u32], n: u8 }\n",
	"a declared layout":                     "P: type = struct(packed) { a: u8, b: u32, c: u16 }\nL: type = struct(align: 16) { a: u8, b: u64 }\nF: type = struct { a: u8, b(align: 8): u32 }\n",
	"a union with an unplaced payload":      "Msg: type =\n  | Text: string\n  | Empty\nZero: type =\n  | Full: [0]u8\n  | None\n",
	"a template that is never instantiated": "Ring[T, N: u32]: type = struct { head: u32, buffer: [N]T }\n",
	// A record with no fields is not a struct: nothing is emitted for it,
	// and it is a phantom type argument (docs/spec/40-records.md section
	// 11). As the type of a field it is the checker's to refuse.
	"a record with no fields":           "Z: type = struct { }\n",
	"a record with no fields, as a tag": "Meters: type = struct { }\nIdx[P]: type = struct { raw: u32 }\nR: type = struct { i: Idx[Meters], n: u8 }\n",
}

// The check and the emitter give one verdict: a record the check refuses is
// one the emitter marks, and a program the check accepts is emitted without
// a marker, as C the C compiler accepts.
func TestRecordLayoutVerdictIsTheEmittersMarker(t *testing.T) {
	cc, ccErr := exec.LookPath("cc")
	for _, tt := range unplacedRecords {
		t.Run("refused/"+tt.name, func(t *testing.T) {
			src := tt.declarations + "main: (): i32 = 0\n"
			if _, err := New().WithSource("record.oak", src).EmitC().Get(); err == nil {
				t.Fatal("EmitC accepted the program")
			}
			if code := emitCWithoutCodegenChecks(t, "record.oak", src); !strings.Contains(code, recordLayoutMarker) {
				t.Fatalf("the check refuses a record the emitter lays out:\n%s", code)
			}
		})
	}
	for name, declarations := range placedRecords {
		t.Run("accepted/"+name, func(t *testing.T) {
			src := declarations + "main: (): i32 = 0\n"
			comp := New().WithSource("record.oak", src)
			if _, err := comp.WithCodegenChecks().Check().Get(); err != nil {
				t.Fatalf("WithCodegenChecks().Check = %v, want the program accepted", err)
			}
			code, err := comp.EmitC().Get()
			if err != nil {
				t.Fatalf("EmitC = %v, want C", err)
			}
			if strings.Contains(code, recordLayoutMarker) {
				t.Fatalf("the emitter marks a record the check accepts:\n%s", code)
			}
			if ccErr != nil {
				t.Skip("no C compiler on PATH")
			}
			file := filepath.Join(t.TempDir(), "record.c")
			if err := os.WriteFile(file, []byte(code), 0o644); err != nil {
				t.Fatal(err)
			}
			if out, err := exec.Command(cc, append(append([]string{}, testCFlags...), "-fsyntax-only", file)...).CombinedOutput(); err != nil || len(out) != 0 {
				t.Fatalf("the C compiler on an accepted program: %v\n%s", err, out)
			}
		})
	}
}

// A record that holds tagged unions in an owned array, and one that holds a
// union of a union, are laid out and run: the unions are emitted ahead of
// the record that needs their layout (codegen/mono.go, emitHeldUnions).
func TestE2ERecordHoldsUnionsByValue(t *testing.T) {
	for name, tt := range map[string]struct {
		src  string
		exit int
	}{
		"an array of unions": {
			src: `
Slot: type =
  | Full: i32
  | Empty
R: type = struct { slots: [4]Slot, n: u8 }
worth: (s: Slot): i32 {
  s ?
    | .Full(v) => v
    | .Empty => 0
}
main: (): i32 {
  r: R = { slots: [.Full(3), .Empty, .Full(4), .Empty], n: 1 }
  i32(r.n) + worth(r.slots[0]) + worth(r.slots[1]) + worth(r.slots[2]) + worth(r.slots[3])
}
`,
			exit: 8,
		},
		"a union of a union": {
			src: `
Inner: type =
  | A: i32
  | B
Outer: type =
  | Has: Inner
  | Not
R: type = struct { o: Outer, n: u8 }
inner: (x: Inner): i32 {
  x ?
    | .A(v) => v
    | .B => 2
}
outer: (o: Outer): i32 {
  o ?
    | .Has(x) => inner(x)
    | .Not => 3
}
main: (): i32 {
  r: R = { o: .Has(.A(6)), n: 1 }
  outer(r.o) + i32(r.n)
}
`,
			exit: 7,
		},
		"a union that holds an array of a later union": {
			src: `
Outer: type =
  | Many: [2]Inner
  | Not
Inner: type =
  | A: i32
  | B
first: (x: Inner): i32 {
  x ?
    | .A(v) => v + 2
    | .B => 1
}
pick: (o: Outer): i32 {
  o ?
    | .Many(xs) => first(xs[0])
    | .Not => 0
}
main: (): i32 {
  o: Outer = .Many([.A(5), .B])
  pick(o)
}
`,
			exit: 7,
		},
	} {
		t.Run(name, func(t *testing.T) {
			code, abnormal := buildAndRun(t, "held", tt.src)
			if abnormal || code != tt.exit {
				t.Fatalf("exit = (%d, abnormal=%v), want %d", code, abnormal, tt.exit)
			}
		})
	}
}
