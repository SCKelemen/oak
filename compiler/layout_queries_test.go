package compiler

import (
	"errors"
	"fmt"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/semir"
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

// recordedQuery is a query under the name it is recorded and answered by,
// which is the name of the emitted type: `size_of[Slot_u32]()`. A
// diagnostic prints the source's spelling instead (renderLayoutQuery).
func recordedQuery(query typechecker.LayoutQuery) string {
	return fmt.Sprintf("%s[%s](%s)", query.Kind, query.TypeName, query.Field)
}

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
		got[recordedQuery(entry.Query)] = entry.Query.Value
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
				got[recordedQuery(entry.Query)] = entry.Query.Value
			}
			if fmt.Sprint(got) != fmt.Sprint(c.want) {
				t.Fatalf("answers:\n got %v\nwant %v", got, c.want)
			}
		})
	}
}

// The C backend writes a layout query over a name of the target's width
// through the fixed-width name the checker reads it as, so the built program
// returns the number the layout model answers and a static_assert decides
// (docs/spec/20-types.md section 11.0c; requests note, D70). Written by its
// Oak spelling, `size_of[uint]()` passed `oak vet` and stopped every build in
// the C compiler: C has no type `uint`, `uptr` or `ptr`, and `size_of[int]()`
// built only because C has a type of that name.
func TestTheCBackendWritesAMachineSizedQueryAsTheModelAnswersIt(t *testing.T) {
	for _, c := range []struct {
		name     string
		int, ptr int
		written  map[string]string
	}{
		{"LP64", 32, 64, map[string]string{"int": "i32", "uint": "u32", "ptr": "i64", "uptr": "u64"}},
		{"ILP32", 32, 32, map[string]string{"int": "i32", "uint": "u32", "ptr": "i32", "uptr": "u32"}},
	} {
		t.Run(c.name, func(t *testing.T) {
			for _, name := range []string{"int", "uint", "ptr", "uptr"} {
				src := fmt.Sprintf("pub ask: (): u32 = size_of[%s]() + align_of[%s]()\nmain: (): i32 = 0\n", name, name)
				model, err := New().WithSource("query.oak", src).WithPlatformSizes(c.int, c.ptr).Check().Get()
				if err != nil {
					t.Fatalf("%s: %v", name, err)
				}
				fixed := c.written[name]
				placement := semir.FieldRepresentations[fixed]
				answered := map[string]uint32{}
				for _, entry := range model.TypeChecker.AnsweredLayoutQueries() {
					answered[entry.Query.Kind] = entry.Query.Value
				}
				if answered["size_of"] != placement.Size || answered["align_of"] != placement.Alignment {
					t.Errorf("%s: the model answers size %d and alignment %d, and %s is %d at %d", name, answered["size_of"], answered["align_of"], fixed, placement.Size, placement.Alignment)
				}
				emitted, err := New().WithSource("query.oak", src).WithPlatformSizes(c.int, c.ptr).EmitC().Get()
				if err != nil {
					t.Fatalf("%s: %v", name, err)
				}
				for _, want := range []string{"((u32)sizeof(" + fixed + "))", "((u32)_Alignof(" + fixed + "))"} {
					if !strings.Contains(emitted, want) {
						t.Errorf("%s: the emitted C has no %s", name, want)
					}
				}
				for _, spelled := range []string{"((u32)sizeof(" + name + "))", "((u32)_Alignof(" + name + "))"} {
					if strings.Contains(emitted, spelled) {
						t.Errorf("%s: the emitted C writes the query by its Oak spelling: %s", name, spelled)
					}
				}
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
		{Kind: "size_of", TypeName: "string"}:                              "the type string has no established placement",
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

// layoutMatrix declares what the matrix below instantiates: a generic
// record, a generic sum, and the prelude's Option and Result (import(std)).
const layoutMatrix = `import(std)
Box[A]: type = struct { a: A }
Pair[A, B]: type = struct { first: A, second: B }
Opt[T]: type = Some: T | None
Point: type = struct { x: u8, y: u32 }
Slot: type = u16 where value < u16(4)
Meters: type = u32
ByteBox: type = Box[u8]
`

// layoutMatrixAnswers is one query of every kind of type the layout model
// places that is not a declared record, a declared tagged union or a
// fixed-width primitive (the zoo above asks about those): an instance of a
// generic sum or record at any nesting, an array, view or span of such
// types, a refinement, an alias, Bool and an atomic cell. The builtins
// refused the generic sums ("size_of requires a declared record, tagged
// union, or primitive type, got Option[u8]"), Bool and the atomic cell,
// and an array, view or span in the bracket did not parse.
var layoutMatrixAnswers = map[string]uint32{
	// Instances of a generic sum: the u32 tag, then the payload union.
	"size_of[Option[u8]]()": 8, "align_of[Option[u8]]()": 4, "offset_of[Option[u8]](payload)": 4,
	"size_of[Option[u64]]()": 16, "align_of[Option[u64]]()": 8, "offset_of[Option[u64]](payload)": 8,
	"size_of[Result[u8, u32]]()": 8, "offset_of[Result[u8, u32]](tag)": 0,
	"size_of[Opt[u8]]()": 8, "size_of[Opt[u64]]()": 16, "align_of[Opt[u64]]()": 8, "offset_of[Opt[u64]](payload)": 8,
	// Nesting: a sum of a record instance, a record of a sum instance, a
	// sum of a sum, and three levels.
	"size_of[Opt[Box[u8]]]()": 8, "size_of[Box[Opt[u8]]]()": 8, "offset_of[Box[Opt[u64]]](a)": 0,
	"size_of[Opt[Opt[u8]]]()": 12, "align_of[Opt[Opt[u8]]]()": 4,
	"size_of[Pair[u8, Opt[u64]]]()": 24, "offset_of[Pair[u8, Opt[u64]]](second)": 8,
	"size_of[Opt[Pair[u8, Opt[u64]]]]()": 32, "align_of[Opt[Pair[u8, Opt[u64]]]]()": 8,
	"size_of[Box[Box[Option[u32]]]]()": 8,
	// Arrays: N elements at the element's alignment.
	"size_of[[4]u8]()": 4, "align_of[[4]u8]()": 1, "size_of[[2][4]u8]()": 8,
	"size_of[[4]Point]()": 32, "align_of[[4]Point]()": 4,
	"size_of[[4]Box[u8]]()": 4, "size_of[[4]Opt[u8]]()": 32, "align_of[[4]Opt[u8]]()": 4,
	"size_of[[3]Option[u64]]()": 48, "align_of[[3]Option[u64]]()": 8,
	"size_of[[2]Opt[Box[u8]]]()": 16, "size_of[[2][3]Result[u8, u32]]()": 48,
	"size_of[[4]Slot]()": 8, "size_of[[4]Bool]()": 16, "size_of[[2]Meters]()": 16,
	// Views and spans: a pointer and a u32 (92-ffi.md 2.4).
	"size_of[[]u8]()": 16, "align_of[[]u8]()": 8, "size_of[[*]u8]()": 16, "size_of[[]Opt[u8]]()": 16,
	"size_of[[*]Box[u64]]()": 16, "size_of[[4][]u8]()": 64,
	// A refinement is its base; an alias is the one-variant sum it declares.
	"size_of[Slot]()": 2, "align_of[Slot]()": 2, "size_of[Box[Slot]]()": 2,
	"size_of[Meters]()": 8, "size_of[ByteBox]()": 8, "offset_of[ByteBox](payload)": 4,
	// Bool and an atomic cell (its carrier).
	"size_of[Bool]()": 4, "align_of[Bool]()": 4,
	"size_of[Atomic[u32]]()": 4, "align_of[Atomic[u64]]()": 8, "size_of[[2]Atomic[u64]]()": 16,
}

// layoutMatrixQueries is the matrix's queries in a fixed order.
func layoutMatrixQueries() []string {
	queries := make([]string, 0, len(layoutMatrixAnswers))
	for query := range layoutMatrixAnswers {
		queries = append(queries, query)
	}
	sort.Strings(queries)
	return queries
}

// The layout builtins ask about every type the layout model places
// (docs/spec/40-records.md section 6b), and the answer is one number
// everywhere: each query of the matrix is claimed in a static_assert, which
// Oak decides with the model; computed at run time on the C lane, where
// the builtin is the C compiler's sizeof, _Alignof or offsetof over the
// emitted type; evaluated by the interpreter; and held against the C
// compiler by one agreement assertion for each distinct query. (The native
// lane leaves a function that calls a builtin to the C backend; the test
// below runs it.)
func TestLayoutBuiltinsAskAboutEveryPlacedType(t *testing.T) {
	queries := layoutMatrixQueries()
	var claims, checks strings.Builder
	for _, query := range queries {
		fmt.Fprintf(&claims, "static_assert(%s == u32(%d))\n", query, layoutMatrixAnswers[query])
		fmt.Fprintf(&checks, "  wrong = wrong + (%s == u32(%d) ? u32(0) | u32(1))\n", query, layoutMatrixAnswers[query])
	}
	src := layoutMatrix + claims.String() + "main: (): i32 {\n  wrong: u32 = 0\n" + checks.String() + "  i32(7) + i32_bits_u32(wrong)\n}\n"
	emitted, err := New().WithSource("matrix.oak", src).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	if lines := strings.Count(emitted, "typedef char oak_layout_models_disagree_"); lines != len(queries) {
		t.Fatalf("emitted C has %d agreement assertions, want one for each of the %d distinct queries", lines, len(queries))
	}
	for _, line := range []string{
		"typedef char oak_layout_models_disagree_size_of_Option_u8[ (((u32)sizeof(oak_Option_u8)) == 8u) ? 1 : -1 ];",
		"typedef char oak_layout_models_disagree_offset_of_Option_u64__payload[ (((u32)offsetof(oak_Option_u64, payload)) == 8u) ? 1 : -1 ];",
		"typedef char oak_layout_models_disagree_size_of__4_Opt_u8[ (((u32)sizeof(oak_arr_oak_Opt_u8_4)) == 32u) ? 1 : -1 ];",
		"typedef char oak_layout_models_disagree_size_of__2__3_Result_u8_u32[ (((u32)sizeof(oak_arr_oak_arr_oak_Result_u8_u32_3_2)) == 48u) ? 1 : -1 ];",
		"typedef char oak_layout_models_disagree_size_of___Opt_u8[ (((u32)sizeof(oak_view_oak_Opt_u8)) == 16u) ? 1 : -1 ];",
		"typedef char oak_layout_models_disagree_size_of_Bool[ (((u32)sizeof(Bool)) == 4u) ? 1 : -1 ];",
		"typedef char oak_layout_models_disagree_size_of_Atomic_u32_[ (((u32)sizeof(_Atomic(u32))) == 4u) ? 1 : -1 ];",
	} {
		if !strings.Contains(emitted, line) {
			t.Errorf("emitted C lacks %q", line)
		}
	}
	if code, abnormal := buildAndRun(t, "matrix", src); abnormal || code != 7 {
		t.Errorf("C lane: exit = (%d, abnormal=%v), want 7", code, abnormal)
	}
	if got := interpretWithLayout(t, src); got != 7 {
		t.Errorf("interpreter: main() = %d, want 7", got)
	}
}

// A query is one query however its type is written: an instance spelled as
// an application or reached through a template's parameter, an array whose
// length is a literal or a const parameter. Each specialization of a
// template asks about its own type, on the C lane, on the native lane and
// in the interpreter.
func TestLayoutBuiltinInATemplateAsksAboutItsOwnType(t *testing.T) {
	const src = `
Box[A]: type = struct { a: A }
Opt[T]: type = Some: T | None
rows[T]: (x: T): u32 = size_of[[4]T]() + size_of[Opt[T]]() + align_of[[]T]()
words[N: u32]: (x: u32): u32 = size_of[[N]u16]() + x
main: (): i32 {
  b: Box[u8]
  b.a = u8(1)
  small: u32 = rows(u8(1))
  wide: u32 = rows(u64(1))
  boxed: u32 = rows(b)
  ok: Bool = small == u32(4 + 8 + 8) && wide == u32(32 + 16 + 8) && boxed == u32(4 + 8 + 8) &&
    words[2](u32(0)) == u32(4) && words[8](u32(0)) == u32(16) && size_of[[4]Box[u8]]() == u32(4)
  ok ? i32(7) | i32(1)
}
`
	emitted, err := New().WithSource("template.oak", src).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	for line, count := range map[string]int{
		"typedef char oak_layout_models_disagree_size_of__4_u8[ (((u32)sizeof(oak_arr_u8_4)) == 4u) ? 1 : -1 ];":             1,
		"typedef char oak_layout_models_disagree_size_of__4_u64[ (((u32)sizeof(oak_arr_u64_4)) == 32u) ? 1 : -1 ];":          1,
		"typedef char oak_layout_models_disagree_size_of__4_Box_u8[ (((u32)sizeof(oak_arr_oak_Box_u8_4)) == 4u) ? 1 : -1 ];": 1,
		"typedef char oak_layout_models_disagree_size_of_Opt_u64[ (((u32)sizeof(oak_Opt_u64)) == 16u) ? 1 : -1 ];":           1,
		"typedef char oak_layout_models_disagree_size_of__2_u16[ (((u32)sizeof(oak_arr_u16_2)) == 4u) ? 1 : -1 ];":           1,
		"typedef char oak_layout_models_disagree_size_of__8_u16[ (((u32)sizeof(oak_arr_u16_8)) == 16u) ? 1 : -1 ];":          1,
	} {
		if got := strings.Count(emitted, line); got != count {
			t.Errorf("emitted C has %d of %q, want %d", got, line, count)
		}
	}
	templateLanes(t, "template_types", src)
}

// stageDiagnostics are the diagnostics of a program the static_assert stage
// rejected, which decides the claims and refuses the layout builtins the
// layout model has no answer for.
func stageDiagnostics(t *testing.T, err error) []*diagnostic.Diagnostic {
	t.Helper()
	var rejected *DiagnosticError
	if !errors.As(err, &rejected) || rejected.Phase != "static_assert" {
		t.Fatalf("want a rejection in the static_assert stage, got %T: %v", err, err)
	}
	for _, d := range rejected.Diagnostics {
		if err := d.Validate(); err != nil || d.Severity != diagnostic.SeverityError {
			t.Fatalf("malformed diagnostic (%v): %s", err, d.PlainText())
		}
	}
	return rejected.Diagnostics
}

// A builtin that asks about a type the layout model cannot place is
// refused, with the model's reason, wherever it stands: OAK-R0303 at the
// call, or, in a claim, the claim's OAK-R0302 (it cannot be decided). The
// C backend lowered such a builtin to sizeof before, so the C compiler
// alone gave the number; the checker refused some of these types by kind
// ("requires a declared record, tagged union, or primitive type") and
// accepted a sum with a string payload.
func TestLayoutBuiltinRefusesWhatTheModelCannotPlace(t *testing.T) {
	const declarations = `import(std)
Opt[T]: type = Some: T | None
Msg: type = Text: string | Empty
`
	// A record without a layout is refused where code is generated for it
	// (compiler/record_layouts.go), so it is declared only beside the
	// builtins that ask about it, which are refused first.
	const named = "Named: type = struct { name: string, n: u8 }\n"
	for query, reason := range map[string]string{
		"size_of[string]()":      "size_of[string]() has no value in Oak's layout model: the type string has no established placement",
		"align_of[[4]string]()":  "align_of[[4]string]() has no value in Oak's layout model: the type [4]string has no established placement",
		"size_of[Msg]()":         "size_of[Msg]() has no value in Oak's layout model: tagged union Msg has no layout: variant Text: the type string has no established placement",
		"size_of[Opt[string]]()": "size_of[Opt[string]]() has no value in Oak's layout model: tagged union Opt[string] has no layout: variant Some: the type string has no established placement",
		"size_of[[2]Msg]()":      "size_of[[2]Msg]() has no value in Oak's layout model: tagged union Msg has no layout: variant Text: the type string has no established placement",
		"size_of[[]Msg]()":       "",
		"size_of[Named]()":       "size_of[Named]() has no value in Oak's layout model: record Named has no layout: field name: the type string has no established placement",
		"offset_of[Named](n)":    "offset_of[Named](n) has no value in Oak's layout model: record Named has no layout: field name: the type string has no established placement",
		"size_of[[4]int]()":      "size_of[[4]int]() has no value in Oak's layout model: the type int has no established placement",
		// No backend has an expression for these: an array of function
		// values, an owned foreign buffer, an array of no elements, one of
		// more bytes than a u32 counts.
		"size_of[[2](u32) -> u32]()": "size_of[[2]fn(u32) -> u32]() has no value in Oak's layout model: the type [2]fn(u32) -> u32 has no established placement",
		"size_of[Buffer[f32]]()":     "size_of[Buffer[f32]]() has no value in Oak's layout model: the type Buffer[f32] has no established placement",
		"size_of[[0]u8]()":           "size_of[[0]u8]() has no value in Oak's layout model: the array [0]u8 has no elements, and so no placement",
		"size_of[[2147483648]u32]()": "size_of[[2147483648]u32]() has no value in Oak's layout model: the array [2147483648]u32 is larger than a u32 can count",
	} {
		header := declarations
		if strings.Contains(query, "Named") {
			header += named
		}
		call := header + "main: (): i32 {\n  n: u32 = " + query + "\n  i32_bits_u32(n)\n}\n"
		claim := header + "static_assert(" + query + " == u32(16))\nmain: (): i32 = 0\n"
		for emitter, emit := range map[string]func(Compilation) error{
			"Check": func(comp Compilation) error { _, err := comp.Check().Get(); return err },
			"EmitC": func(comp Compilation) error { _, err := comp.EmitC().Get(); return err },
		} {
			err := emit(New().WithSource("call.oak", call))
			if reason == "" {
				// A view of anything is a pointer and a length.
				if err != nil {
					t.Errorf("%s of %s: %v", emitter, query, err)
				}
				continue
			}
			diagnostics := stageDiagnostics(t, err)
			if len(diagnostics) != 1 || diagnostics[0].Code != CodeLayoutQuery || diagnostics[0].Title != reason {
				t.Errorf("%s of %s: want the one %s %q, got %v", emitter, query, CodeLayoutQuery, reason, err)
			}
			err = emit(New().WithSource("claim.oak", claim))
			diagnostics = stageDiagnostics(t, err)
			want := "static_assert cannot be decided at compile time: " + reason
			if len(diagnostics) != 1 || diagnostics[0].Code != CodeStaticAssert || diagnostics[0].Title != want {
				t.Errorf("%s of a claim over %s: want the one %s %q, got %v", emitter, query, CodeStaticAssert, want, err)
			}
		}
	}
	// offset_of asks about a field, and only a record or a tagged union
	// has one: the checker says so.
	for query, want := range map[string]string{
		"offset_of[[4]u8](x)":      "offset_of requires a record or tagged union, declared or an instance of a generic one, and [4]u8 is neither",
		"offset_of[Bool](x)":       "offset_of requires a record or tagged union, declared or an instance of a generic one, and Bool is neither",
		"offset_of[Opt[u8]](Some)": "offset_of: tagged union Opt[u8] has the fields tag and payload (docs/spec/92-ffi.md section 2.6), not Some",
	} {
		src := declarations + "main: (): i32 {\n  n: u32 = " + query + "\n  i32_bits_u32(n)\n}\n"
		_, err := New().WithSource("field.oak", src).Check().Get()
		if err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want an error containing %q, got %v", query, want, err)
		}
	}
	// An application of a name nothing declares names no type, and the
	// checker says so where the type is written (docs/spec/20-types.md
	// section 11.0a), before the layout model is asked. The model used to
	// answer for it: "Missing_u8 is not a declared record or tagged union
	// of this program".
	undeclared := declarations + "main: (): i32 {\n  n: u32 = size_of[Missing[u8]]()\n  i32_bits_u32(n)\n}\n"
	_, err := New().WithSource("undeclared.oak", undeclared).Check().Get()
	var rejected *DiagnosticError
	if !errors.As(err, &rejected) || rejected.Phase != "typecheck" || len(rejected.Diagnostics) != 1 || rejected.Diagnostics[0].Code != "OAK-T1002" {
		t.Errorf("size_of[Missing[u8]](): want the one OAK-T1002 of the type checker, got %v", err)
	}
}
