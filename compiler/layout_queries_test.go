package compiler

import (
	"fmt"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/typechecker"
)

// layoutZoo declares one type of every shape the layout builtins admit
// (docs/spec/40-records.md sections 6, 6a and 6b; docs/spec/92-ffi.md
// section 2.6).
const layoutZoo = `
Ring: type = struct { head: u32, tail: u32, buffer: [8]u8 }
Mixed: type = struct { a: u8, b: u64, c: u16 }
Line: type = struct(align: 64) { cell: u32 }
Wire: type = struct(packed) { magic: u32, kind: u8, length: u16 }
Dense: type = struct(no_padding) { checksum: u128, op: u64, size: u32, kind: u16, a: u8, b: u8 }
Queue: type = struct { head(align: 64): u32, tail(align: 64): u32, slots: [8]u8 }
Nested: type = struct { wire: Wire, crc: u32, line: Line }
Floats: type = struct { tiny: f8e4m3, half: f16, brain: bf16, single: f32, wide: f64 }
Cells: type = struct { ready: Bool, count: Atomic[u32], total: Atomic[u64] }
Borrow: type = struct { bytes: []u8, words: [*]u64, n: u8 }
Step: type = struct { run: (u32) -> u32 effects { }, n: u8 }
Biquad: type = struct { b0: simd.F32x4, b1: simd.U8x16, gain: f32, tail: u8 }
Weights: type = struct { data: Buffer[f32], scale: f32 }
Small: type = u16 where value < u16(8)
Holder: type = struct { a: u8, s: Small, w: Wide }
Slot[T]: type = struct(align: 16) { value: T, tag: u8 }
Pair[A, B]: type = struct { first: A, second: B }
Table[T, N: u32]: type = struct { head: u32, slots: [N]T }
Generic: type = struct { s: Slot[u32], p: Pair[u8, u64], t: Table[u16, 4] }
Mode: type = Idle | Busy
Effect: type = None | Send: u32 | Yield: u8
Wide: type = A: u64 | B: u8
Shape: type = Dot: Ring | Empty
Meters: type = u32
Maybe: type = struct { n: u8, found: Option[u32] }
`

// layoutZooAnswers is every query the tests ask of the zoo, spelled as the
// source spells it, with the number the layout model must give.
var layoutZooAnswers = map[string]uint32{
	// Natural placement: order kept, each field at its alignment.
	"size_of[Ring]()": 16, "align_of[Ring]()": 4, "offset_of[Ring](tail)": 4, "offset_of[Ring](buffer)": 8,
	"size_of[Mixed]()": 24, "align_of[Mixed]()": 8, "offset_of[Mixed](b)": 8, "offset_of[Mixed](c)": 16,
	// Declared layout (section 6a).
	"size_of[Line]()": 64, "align_of[Line]()": 64,
	"size_of[Wire]()": 7, "align_of[Wire]()": 1, "offset_of[Wire](kind)": 4, "offset_of[Wire](length)": 5,
	"size_of[Dense]()": 32, "align_of[Dense]()": 16, "offset_of[Dense](kind)": 28, "offset_of[Dense](b)": 31,
	"size_of[Queue]()": 128, "align_of[Queue]()": 64, "offset_of[Queue](tail)": 64, "offset_of[Queue](slots)": 68,
	"size_of[Nested]()": 128, "offset_of[Nested](crc)": 8, "offset_of[Nested](line)": 64,
	// Field kinds: storage floats, atomic cells, views and spans, a
	// function pointer, fixed vectors, a Buffer, a refinement, a tagged
	// union.
	"size_of[Floats]()": 24, "offset_of[Floats](half)": 2, "offset_of[Floats](brain)": 4, "offset_of[Floats](single)": 8, "offset_of[Floats](wide)": 16,
	"size_of[Cells]()": 16, "offset_of[Cells](count)": 4, "offset_of[Cells](total)": 8,
	"size_of[Borrow]()": 40, "align_of[Borrow]()": 8, "offset_of[Borrow](words)": 16, "offset_of[Borrow](n)": 32,
	"size_of[Step]()": 16, "offset_of[Step](n)": 8,
	"size_of[Biquad]()": 40, "align_of[Biquad]()": 4, "offset_of[Biquad](b1)": 16, "offset_of[Biquad](gain)": 32, "offset_of[Biquad](tail)": 36,
	"size_of[Weights]()": 24, "offset_of[Weights](scale)": 16,
	"size_of[Holder]()": 24, "offset_of[Holder](s)": 2, "offset_of[Holder](w)": 8,
	// Instantiations of templates, const parameters included.
	"size_of[Slot[u32]]()": 16, "align_of[Slot[u32]]()": 16, "offset_of[Slot[u32]](tag)": 4,
	"size_of[Pair[u8, u64]]()": 16, "offset_of[Pair[u8, u64]](second)": 8,
	"size_of[Table[u16, 4]]()": 12, "offset_of[Table[u16, 4]](slots)": 4,
	"size_of[Generic]()": 48, "offset_of[Generic](p)": 16, "offset_of[Generic](t)": 32,
	// Tagged unions: a u32 tag, then the payload union (92-ffi.md 2.6).
	"size_of[Mode]()": 4, "align_of[Mode]()": 4, "offset_of[Mode](tag)": 0,
	"size_of[Effect]()": 8, "align_of[Effect]()": 4, "offset_of[Effect](payload)": 4,
	"size_of[Wide]()": 16, "align_of[Wide]()": 8, "offset_of[Wide](payload)": 8,
	"size_of[Shape]()": 20, "offset_of[Shape](payload)": 4,
	"size_of[Meters]()": 8, "offset_of[Meters](payload)": 4,
	"size_of[Maybe]()": 12, "offset_of[Maybe](found)": 4,
	// Primitives.
	"size_of[u8]()": 1, "size_of[u16]()": 2, "size_of[u32]()": 4, "size_of[u64]()": 8, "size_of[u128]()": 16,
	"align_of[u64]()": 8, "align_of[u128]()": 16, "size_of[i64]()": 8,
	"size_of[f32]()": 4, "size_of[f64]()": 8, "size_of[f16]()": 2, "size_of[f8e5m2]()": 1, "align_of[f64]()": 8,
}

// layoutZooQueries is the table's queries in a fixed order.
func layoutZooQueries() []string {
	queries := make([]string, 0, len(layoutZooAnswers))
	for query := range layoutZooAnswers {
		queries = append(queries, query)
	}
	sort.Strings(queries)
	return queries
}

// recordedSpelling is a query as the checker records it: an application of
// a template is named by its instantiation.
var recordedSpelling = strings.NewReplacer("Slot[u32]", "Slot_u32", "Pair[u8, u64]", "Pair_u8_u64", "Table[u16, 4]", "Table_u16_4")

// The layout model answers every query from semir's table and placement
// policies, with no C compiler in sight: this is what `oak vet`, the
// native and WebAssembly lanes and the interpreter read.
func TestLayoutModelAnswers(t *testing.T) {
	var body strings.Builder
	for _, query := range layoutZooQueries() {
		fmt.Fprintf(&body, "  n = n + %s\n", query)
	}
	src := "import(std)\n" + layoutZoo + "ask: (): u32 {\n  n: u32 = 0\n" + body.String() + "  n\n}\nmain: (): i32 = 0\n"
	model, err := New().WithSource("zoo.oak", src).Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}
	got := map[string]uint32{}
	for _, entry := range model.TypeChecker.AnsweredLayoutQueries() {
		got[renderLayoutQuery(entry.Query)] = entry.Query.Value
	}
	for query, value := range layoutZooAnswers {
		answer, answered := got[recordedSpelling.Replace(query)]
		if !answered {
			t.Errorf("%s: the layout model gave no answer", query)
		} else if answer != value {
			t.Errorf("%s = %d, want %d", query, answer, value)
		}
	}
	if len(got) != len(layoutZooAnswers) {
		t.Errorf("the model answered %d distinct queries, want %d: %v", len(got), len(layoutZooAnswers), got)
	}
}

// byte and rune are their carriers, and the machine-sized names take the
// width the target's data model gives them (docs/spec/20-types.md section
// 11): `int` and `uint` are 32 bits on every target of the closed set,
// `ptr` and `uptr` are the pointer width.
func TestLayoutModelMachineSizedPrimitives(t *testing.T) {
	queries := []string{"size_of[byte]()", "size_of[rune]()", "size_of[int]()", "size_of[uint]()", "size_of[uptr]()", "align_of[uptr]()"}
	var body strings.Builder
	for _, query := range queries {
		fmt.Fprintf(&body, "  n = n + %s\n", query)
	}
	src := "ask: (): u32 {\n  n: u32 = 0\n" + body.String() + "  n\n}\nmain: (): i32 = 0\n"
	for _, c := range []struct {
		name     string
		int, ptr int
		want     map[string]uint32
	}{
		{"LP64", 32, 64, map[string]uint32{"size_of[u8]()": 1, "size_of[u32]()": 4, "size_of[int]()": 4, "size_of[uint]()": 4, "size_of[uptr]()": 8, "align_of[uptr]()": 8}},
		{"ILP32", 32, 32, map[string]uint32{"size_of[u8]()": 1, "size_of[u32]()": 4, "size_of[int]()": 4, "size_of[uint]()": 4, "size_of[uptr]()": 4, "align_of[uptr]()": 4}},
	} {
		t.Run(c.name, func(t *testing.T) {
			model, err := New().WithSource("prims.oak", src).WithPlatformSizes(c.int, c.ptr).Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			got := map[string]uint32{}
			for _, entry := range model.TypeChecker.AnsweredLayoutQueries() {
				got[renderLayoutQuery(entry.Query)] = entry.Query.Value
			}
			if fmt.Sprint(got) != fmt.Sprint(c.want) {
				t.Fatalf("answers:\n got %v\nwant %v", got, c.want)
			}
		})
	}
}

// A type the table cannot place leaves its record, and everything holding
// that record, without a layout; the model says which field stopped it and
// never guesses. The C backend fails closed on the same declarations.
func TestLayoutModelHasNoAnswerForWhatItCannotPlace(t *testing.T) {
	src := `
Named: type = struct { name: string, n: u8 }
Sized: type = struct { n: int }
Outer: type = struct { inner: Named }
Under: type = struct { x(align: 2): u64 }
Tagged: type = Text: string | Blank
main: (): i32 = 0
`
	model, err := New().WithSource("unplaced.oak", src).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	layouts := newLayoutModel(model.Tree.Root, model.TypeChecker)
	for query, want := range map[typechecker.LayoutQuery]string{
		{Kind: "size_of", TypeName: "Named", Record: true}:                 "record Named has no layout: field name: the type string has no established placement",
		{Kind: "size_of", TypeName: "Sized", Record: true}:                 "record Sized has no layout: field n: the type int has no established placement",
		{Kind: "align_of", TypeName: "Outer", Record: true}:                "record Outer has no layout: field inner: record Named has no layout",
		{Kind: "size_of", TypeName: "Under", Record: true}:                 "field x declares alignment 2, below its natural alignment 8",
		{Kind: "size_of", TypeName: "Tagged", Record: true}:                "tagged union Tagged has no layout: variant Text: the type string has no established placement",
		{Kind: "size_of", TypeName: "Missing", Record: true}:               "Missing is not a declared record or tagged union of this program",
		{Kind: "offset_of", TypeName: "Tagged", Record: true, Field: "x"}:  "tagged union Tagged has no layout",
		{Kind: "size_of", TypeName: "string"}:                              "string has no placement in the layout model",
		{Kind: "offset_of", TypeName: "u32", Field: "x"}:                   "u32 has no fields",
		{Kind: "offset_of", TypeName: "Under", Record: true, Field: "nil"}: "record Under has no layout",
	} {
		value, err := layouts.answer(query)
		if err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want an error containing %q, got %d, %v", renderLayoutQuery(query), want, value, err)
		}
	}
}

// The same numbers, held against the C compiler twice: the program asserts
// each at run time, where the builtin is the C compiler's
// sizeof/_Alignof/offsetof over the emitted type, and the emitted agreement
// assertions make the same comparison at C compile time, one per distinct
// query. A layout model that drifts from the emitted types fails here.
func TestLayoutModelAgreesWithC(t *testing.T) {
	var body strings.Builder
	for _, query := range layoutZooQueries() {
		fmt.Fprintf(&body, "  assert(%s == u32(%d))\n", query, layoutZooAnswers[query])
	}
	// The vector typedefs are emitted for a program that computes with
	// vectors; the two bindings make this one.
	src := "import(std)\n" + layoutZoo + "main: (): i32 {\n  lanes: simd.F32x4 = simd.splat_f32x4(1.0)\n  bytes: simd.U8x16 = simd.splat_u8x16(u8(1))\n" + body.String() + "  42\n}\n"
	emitted, err := New().WithSource("zoo_c.oak", src).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	if lines := strings.Count(emitted, "typedef char oak_layout_models_disagree_"); lines != len(layoutZooAnswers) {
		t.Fatalf("emitted C has %d agreement assertions, want one for each of the %d distinct queries", lines, len(layoutZooAnswers))
	}
	if code, abnormal := buildAndRun(t, "zoo_c", src); abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
}
