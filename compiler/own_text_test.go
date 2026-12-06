package compiler

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/typechecker"
)

// ownTextPath is the module every row of the table below is written in.
const ownTextPath = "example.com/d103"

// ownTextRow is a declaration under a name the language means, and a text
// that writes the name once. names are what the declarations declare, so
// that a root can import them by name.
type ownTextRow struct {
	name         string
	declarations string
	names        []string
	text         string
	// refused is the code one file refuses the text with, "" where one
	// file accepts it.
	refused string
}

// ownTextArray is a local the rows that call `len` measure.
const ownTextArray = "  xs: [3]u32 = [40, 1, 1]\n"

// ownTextRows are one row for each place where the reading of a package's
// own text decides between the declaration and the language's
// (compiler/builtin_shadow.go, ownReading), and beside each a row where
// the declaration is meant, so that the reading is not the builtin's
// everywhere.
func ownTextRows() []ownTextRow {
	return []ownTextRow{
		// The bracket of a layout query is a type: the builtin type's
		// size, beside a binding. The size of the binding's type, 4, is
		// a refusal of the assertion.
		{"layout-query-beside-a-binding", "i16: u32 = 7\n", []string{"i16"},
			"static_assert(size_of[i16]() == 2)\nrun: (): u32 = 42\n", ""},
		// Under the name of a builtin that is called, which is no type by
		// itself, the bracket of a layout query names the declaration,
		// and so do the annotations of a function whose type parameter
		// has the name.
		{"layout-query-of-a-type-under-a-called-builtin", "len: type = struct { v: u32 }\n", []string{"len"},
			"run: (): u32 = size_of[len]() == 4 ? 42 | 1\n", ""},
		{"type-parameter-under-a-called-builtin", "len: type = struct { v: u32 }\n", []string{"len"},
			"first[len]: (v: len): len = v\nrun: (): u32 = first[u32](42)\n", ""},
		// The bracket of a call of a generic function is a type too.
		{"type-argument-beside-a-binding", "i16: u32 = 7\n", []string{"i16"},
			"width[T]: (): u32 = size_of[T]()\nrun: (): u32 = width[i16]() == 2 ? 42 | 1\n", ""},
		// A subscript reads the binding.
		{"subscript-by-a-binding", "i16: u32 = 1\n", []string{"i16"},
			"run: (): u32 {\n  xs: [3]u32 = [40, 42, 1]\n  xs[i16]\n}\n", ""},
		// A binding that holds no function is never called: the call is
		// the builtin's conversion, and the builtin's `len`.
		{"conversion-beside-a-binding", "u16: u32 = 7\n", []string{"u16"},
			"run: (): u32 {\n  x := u16(7)\n  x == 7 ? 42 | 1\n}\n", ""},
		{"called-builtin-beside-a-binding", "len: u32 = 7\n", []string{"len"},
			"run: (): u32 {\n" + ownTextArray + "  len(xs) == 3 ? 42 | 1\n}\n", ""},
		// Nor is a type that is no refinement called by a builtin's name.
		{"called-builtin-beside-a-record", "len: type = struct { v: Bool }\n", []string{"len"},
			"run: (): u32 {\n" + ownTextArray + "  len(xs) == 3 ? 42 | 1\n}\n", ""},
		// After a dot the call is the plain call the form stands for.
		{"uniform-call-beside-a-binding", "len: u32 = 7\n", []string{"len"},
			"run: (): u32 {\n" + ownTextArray + "  xs.len() == 3 ? 42 | 1\n}\n", ""},
		// A function takes the calls of its name.
		{"called-builtin-beside-a-function", "len: (x: u32): u32 = x + 2\n", []string{"len"},
			"run: (): u32 = len(40)\n", ""},
		// The callee of a layout query is the query's, beside a function.
		{"layout-query-beside-a-function", "size_of: (x: u32): u32 = x + 1\n", []string{"size_of"},
			"run: (): u32 = size_of[u16]() == 2 ? 42 | 1\n", ""},
		// A floating-point intrinsic steps aside for a record's name, and
		// not for another type.
		{"intrinsic-beside-another-type", "sqrt: type = u64\n", []string{"sqrt"},
			"run: (): u32 {\n  x: f64 = 4.0\n  sqrt(x) == 2.0 ? 42 | 1\n}\n", ""},
		{"intrinsic-beside-a-record", "sqrt: type = struct { v: Bool }\n", []string{"sqrt"},
			"run: (): u32 {\n  x: f64 = 4.0\n  sqrt(x) == 2.0 ? 42 | 1\n}\n", "OAK-T1001"},
		// `Bool` has no constructor: a call of the name is looked up and
		// finds the declaration, which the refusal names.
		{"no-constructor-beside-a-record", "Bool: type = struct { v: u8 }\n", []string{"Bool"},
			"run: (): u32 {\n  x := Bool(true)\n  x == true ? 42 | 1\n}\n", "OAK-T1001"},
		{"no-constructor-beside-another-type", "Bool: type = u64\n", []string{"Bool"},
			"run: (): u32 {\n  x := Bool(true)\n  x == true ? 42 | 1\n}\n", "OAK-T1001"},
		// A binder of a function under the name answers for itself: where
		// it holds no function the call beside it is the builtin's, and
		// where it holds one, which the checker learns, the call is the
		// binder's.
		{"builtin-beside-a-local-that-holds-no-function", "len: type = u64\n", []string{"len"},
			"run: (): u32 {\n" + ownTextArray + "  len: u32 = 5\n  len(xs) == 3 && len == 5 ? 42 | 1\n}\n", ""},
		{"builtin-beside-a-parameter-that-holds-no-function", "len: type = u64\n", []string{"len"},
			"count: (len: u32): u32 {\n" + ownTextArray + "  len(xs) == 3 && len == 5 ? 42 | 1\n}\nrun: (): u32 = count(5)\n", ""},
		{"call-of-a-local-that-holds-a-function", "len: type = u64\n", []string{"len"},
			"twice: (x: u32): u32 = x + 2\nrun: (): u32 {\n  len := twice\n  len(40)\n}\n", ""},
		// A refinement is constructed by a call of its name.
		{"construction-of-a-refinement", "u16: type = u32 where value > 5\n", []string{"u16"},
			"run: (): u32 {\n  x := u16(7)\n  u32(x) == 7 ? 42 | 1\n}\n", ""},
		// The judgments that read a call by the name of its callee, from
		// the syntax, read the construction of a refinement under a
		// builtin's name by the name the program wrote (typechecker,
		// writtenCalleeOf). One file takes it for a constant form in the
		// initializer of a top-level binding: by itself, in an array, over
		// a negated literal and over an operator, read by a later
		// initializer, and under the name of a conversion and of a
		// floating-point type as under an integer type's. A package took
		// it for a call of the program (OAK-T0501).
		{"initializer-of-a-construction", "u8: type = u16 where value < 300\n", []string{"u8"},
			"stored := u8(257)\nrun: (): u32 = stored == 257 ? 42 | 1\n", ""},
		{"initializer-of-constructions-in-an-array", "u8: type = u16 where value < 300\n", []string{"u8"},
			"table: [2]u16 = [u8(1), u8(299)]\nrun: (): u32 = table[1] == 299 ? 42 | 1\n", ""},
		{"initializer-of-a-construction-of-a-negated-literal", "i8: type = i16 where value > -100 && value < 100\n", []string{"i8"},
			"below := i8(-42)\nrun: (): u32 = below == -42 ? 42 | 1\n", ""},
		{"initializer-of-a-construction-of-an-operator", "u8: type = u16 where value < 300\n", []string{"u8"},
			"summed := u8(200 + 57)\nrun: (): u32 = summed == 257 ? 42 | 1\n", ""},
		{"initializer-read-by-a-later-one", "u8: type = u16 where value < 300\n", []string{"u8"},
			"stored := u8(257)\nnext: u16 = stored + 1\nrun: (): u32 = next == 258 ? 42 | 1\n", ""},
		{"initializer-of-a-construction-under-a-conversion", "u8_trunc_u32: type = u32 where value < 300\n", []string{"u8_trunc_u32"},
			"stored := u8_trunc_u32(257)\nrun: (): u32 = stored == 257 ? 42 | 1\n", ""},
		{"initializer-of-a-construction-under-a-float-type", "f32: type = u32 where value < 300\n", []string{"f32"},
			"stored := f32(7)\nrun: (): u32 = stored == 7 ? 42 | 1\n", ""},
		// Outside the predicate the initializer has no value, and the
		// refusal is the evaluation's, in its words.
		{"initializer-of-a-construction-outside-the-predicate", "u8: type = u16 where value < 300\n", []string{"u8"},
			"stored := u8(300)\nrun: (): u32 = stored == 300 ? 42 | 1\n", "OAK-T0501"},
		// Under a name of the program's own the construction is a call in
		// one file and in a package alike. Whether a refinement's
		// construction is a constant form under every name or under none
		// is not settled here: a package reads what one file reads.
		{"initializer-of-a-construction-under-its-own-name", "Small: type = u16 where value < 300\n", []string{"Small"},
			"stored := Small(257)\nrun: (): u32 = stored == 257 ? 42 | 1\n", "OAK-T0501"},
		// A layout's constant: the condition of a static assertion is one
		// over such a construction, and is refused where it is evaluated,
		// not for its form.
		{"static-assertion-over-a-construction", "u8: type = u32 where value < 300\n", []string{"u8"},
			"static_assert(size_of[u32]() == u8(4))\nrun: (): u32 = 42\n", "OAK-R0302"},
		// A literal offset: a window that starts at a multiple of the
		// alignment keeps the fact, through such a construction too.
		{"literal-offset-of-an-aligned-window", "u16: type = u32 where value < 70000\n", []string{"u16"},
			"take: (region: [* align 16]u8): [* align 16]u8 = subslice(region, u16(16), 16)\nrun: (): u32 = 42\n", ""},
		// A layout query and a reinterpreting cast are calls. The same
		// spelling without a call is the declaration's, as any index
		// expression is: the application of a type declared under the
		// name where a type stands, and the subscript of a value
		// (ownReading.read). Read as a query's, each was refused in a
		// package, and under a cast's name, which the root gives up, in
		// one file too.
		{"application-of-a-generic-record-under-a-query", "size_of[T]: type = struct { v: T }\n", []string{"size_of"},
			"run: (): u32 {\n  b: size_of[u32] = size_of { v: 42 }\n  b.v\n}\n", ""},
		{"application-of-a-generic-sum-under-a-query", "align_of[T]: type =\n  | Some: T\n  | None\n", []string{"align_of"},
			"pick: (x: u32): align_of[u32] = x > 5 ? .Some(x) | .None\nrun: (): u32 = pick(42) ?\n  | .Some(n) => n\n  | .None => 1\n", ""},
		{"application-of-a-generic-record-under-a-cast", "view_as[T]: type = struct { v: T }\n", []string{"view_as"},
			"run: (): u32 {\n  b: view_as[u32] = view_as { v: 42 }\n  b.v\n}\n", ""},
		{"subscript-of-a-value-under-a-query", "size_of: [3]u32 = [40, 42, 1]\n", []string{"size_of"},
			"run: (): u32 = size_of[1]\n", ""},
		// The bracket of that subscript is no query's bracket: a binding
		// under a builtin type's name is read there, as in any subscript.
		{"subscript-of-a-value-under-a-query-by-a-binding", "size_of: [3]u32 = [40, 42, 1]\nu8: u32 = 1\n", []string{"size_of", "u8"},
			"run: (): u32 = size_of[u8]\n", ""},
		// Called, the name before the bracket is the query's beside a
		// type of the name.
		{"query-beside-a-generic-record-under-its-name", "size_of[T]: type = struct { v: T }\n", []string{"size_of"},
			"run: (): u32 = size_of[u16]() == 2 ? 42 | 1\n", ""},
		// And it is the query's, or the cast's, beside a value whose
		// elements are functions, subscripted and then called: one file
		// reads the query and refuses what stands in its bracket or its
		// arguments, beside a top-level binding and beside a local.
		{"call-of-an-element-of-a-value-under-a-query", "f: (x: u32): u32 = x + 2\ng: (x: u32): u32 = x + 1\nsize_of: [2]((u32) -> u32) = [f, g]\n", []string{"f", "g", "size_of"},
			"run: (): u32 = size_of[1](u32(41))\n", "OAK-T0000"},
		{"call-of-an-element-of-a-local-under-a-query", "f: (x: u32): u32 = x + 2\ng: (x: u32): u32 = x + 1\n", []string{"f", "g"},
			"run: (): u32 {\n  offset_of: [2]((u32) -> u32) = [f, g]\n  offset_of[1](u32(41))\n}\n", "OAK-T0000"},
		{"call-of-an-element-of-a-local-under-a-cast", "f: (x: u32): u32 = x + 2\ng: (x: u32): u32 = x + 1\n", []string{"f", "g"},
			"run: (): u32 {\n  view_as: [2]((u32) -> u32) = [f, g]\n  view_as[1](u32(41))\n}\n", "OAK-T0000"},
		// A generic function with a body under a query's name does not
		// take the call written with a bracket, at a type and at a value:
		// the query does. Under a cast's name, which a function takes
		// whole, the function is called.
		{"generic-function-under-a-query-at-a-type", "size_of[T]: (x: T): T = x\n", []string{"size_of"},
			"run: (): u32 = size_of[u32](u32(42))\n", "OAK-T0000"},
		{"generic-function-under-a-query-at-a-value", "align_of[K: u32]: (x: u32): u32 = x + K\n", []string{"align_of"},
			"run: (): u32 = align_of[3](u32(39))\n", "OAK-T0000"},
		{"generic-function-under-a-cast-at-a-type", "view_as[T]: (x: T): T = x\n", []string{"view_as"},
			"run: (): u32 = view_as[u32](u32(42))\n", ""},
		{"generic-function-under-a-cast-at-a-value", "span_as[K: u32]: (x: u32): u32 = x + K\n", []string{"span_as"},
			"run: (): u32 = span_as[3](u32(39))\n", ""},
		// A generic refinement under the name of a query or of a cast is
		// constructed by a call of its application, `size_of[50](42)`,
		// and what the bracket holds tells that call from the query. The
		// checker reads the bracket, in the pass that gives an
		// application of a generic refinement its instance, and the
		// elaborator leaves the callee its spelling for it
		// (typechecker/refinement_templates.go, templateOfKeptCallee).
		// An integer literal for each parameter is the construction,
		// beside the query and the cast themselves and beside the
		// application where a type stands.
		{"construction-of-a-generic-refinement-under-a-query", "size_of[K: u32]: type = u32 where value < K\n", []string{"size_of"},
			"run: (): u32 {\n  x := size_of[50](42)\n  u32(x)\n}\n", ""},
		{"construction-of-a-generic-refinement-under-a-cast", "view_as[K: u32]: type = u32 where value < K\n", []string{"view_as"},
			"run: (): u32 {\n  x := view_as[50](42)\n  u32(x)\n}\n", ""},
		{"construction-of-a-generic-refinement-of-two-parameters", "offset_of[A: u32, B: u32]: type = u32 where value < A + B\n", []string{"offset_of"},
			"run: (): u32 {\n  x := offset_of[1, 50](42)\n  u32(x)\n}\n", ""},
		{"query-beside-the-construction-of-a-generic-refinement", "align_of[K: u32]: type = u32 where value < K\n", []string{"align_of"},
			"run: (): u32 {\n  x := align_of[50](40)\n  u32(x) + align_of[u16]()\n}\n", ""},
		{"cast-beside-a-generic-refinement-under-its-name", "span_as[K: u32]: type = u32 where value < K\n", []string{"span_as"},
			"Row: type = struct { a: u16 }\nrun: (): u32 {\n  rows: [3]Row = [3]Row{ Row { a: 1 }, Row { a: 2 }, Row { a: 4 } }\n  sp: [*]Row = span(&rows)\n  s: [*]u16 = span_as[u16](sp)\n  s[2] == 4 ? 42 | 1\n}\n", ""},
		{"generic-refinement-under-a-query-where-a-type-stands", "size_of[K: u32]: type = u32 where value < K\n", []string{"size_of"},
			"get: (x: size_of[50]): u32 = u32(x)\nrun: (): u32 = get(size_of[50](42))\n", ""},
		// A name in the bracket is left to the checker without a word:
		// the call is the query's, or the cast's, and refused as that.
		{"generic-refinement-under-a-query-at-a-named-constant", "size_of[K: u32]: type = u32 where value < K\n", []string{"size_of"},
			"LIMIT: u32 = 50\nrun: (): u32 {\n  x := size_of[LIMIT](42)\n  u32(x)\n}\n", "OAK-T0000"},
		{"generic-refinement-under-a-cast-at-a-named-constant", "view_as[K: u32]: type = u32 where value < K\n", []string{"view_as"},
			"LIMIT: u32 = 50\nrun: (): u32 {\n  x := view_as[LIMIT](42)\n  u32(x)\n}\n", "OAK-T1002"},
		// Any other expression is refused by the pass in its own words,
		// and the call is then read as the language's: beside a cast
		// that is two lines, the refinement's and the cast's.
		{"generic-refinement-under-a-query-at-a-sum", "align_of[K: u32]: type = u32 where value < K\n", []string{"align_of"},
			"run: (): u32 {\n  x := align_of[25 + 25](42)\n  u32(x)\n}\n", "OAK-T0602"},
		{"generic-refinement-under-a-cast-at-a-sum", "span_as[K: u32]: type = u32 where value < K\n", []string{"span_as"},
			"run: (): u32 {\n  x := span_as[25 + 25](42)\n  u32(x)\n}\n", "OAK-T0602"},
		// The count of the arguments is the pass's to refuse, with a
		// name among them and with too few.
		{"generic-refinement-of-two-parameters-at-a-name", "view_as[A: u32, B: u32]: type = u32 where value < A + B\n", []string{"view_as"},
			"LIMIT: u32 = 50\nrun: (): u32 {\n  x := view_as[1, LIMIT](42)\n  u32(x)\n}\n", "OAK-T0602"},
		{"generic-refinement-of-two-parameters-at-one-argument", "offset_of[A: u32, B: u32]: type = u32 where value < A + B\n", []string{"offset_of"},
			"run: (): u32 {\n  x := offset_of[50](42)\n  u32(x)\n}\n", "OAK-T0602"},
		// A query is written with ONE bracket, and the checker reads
		// none through two: under a query's or a cast's name a call
		// through two brackets is the declaration's, a generic function
		// of two parameters called with both and an element of a local
		// of two dimensions, as an application of a generic type of two
		// parameters is where a type stands. With one bracket the same
		// function under a query's name is not called: the query is.
		{"generic-function-of-two-types-under-a-query", "size_of[X, Y]: (a: X, b: Y): Y = b\n", []string{"size_of"},
			"run: (): u32 = size_of[u8, u32](u8(1), u32(42))\n", ""},
		{"generic-function-of-two-types-under-a-cast", "span_as[X, Y]: (a: X, b: Y): Y = b\n", []string{"span_as"},
			"run: (): u32 = span_as[u8, u32](u8(1), u32(42))\n", ""},
		{"generic-function-of-a-type-and-a-value-under-a-query", "align_of[X, K: u32]: (a: X): u32 = u32(a) + K\n", []string{"align_of"},
			"run: (): u32 = align_of[u8, 3](u8(39))\n", ""},
		{"element-of-a-local-of-two-dimensions-under-a-query", "inc: (x: u32): u32 = x + 35\n", []string{"inc"},
			"run: (): u32 {\n  offset_of: [1][1](u32) -> u32 = [[inc]]\n  offset_of[0][0](u32(7))\n}\n", ""},
		{"generic-sum-of-two-types-under-a-cast-where-a-type-stands", "view_as[X, Y]: type =\n  | Left: X\n  | Right: Y\n", []string{"view_as"},
			"pick: (x: u32): view_as[u8, u32] = .Right(x)\nrun: (): u32 = pick(42) ?\n  | .Left(a) => u32(a)\n  | .Right(b) => b\n", ""},
		{"generic-function-of-two-types-under-a-query-at-one", "size_of[X, Y]: (a: X, b: Y): Y = b\n", []string{"size_of"},
			"run: (): u32 = size_of[u8](u8(1), u32(42))\n", "OAK-T0000"},
		// The subject of a refinement's predicate, `value`, is no name
		// in scope: the checker binds it for the predicate
		// (typechecker.RefinementSubject). Beside a member of the package
		// under that spelling the predicate reads its subject, and every
		// other text the member (compiler/unscoped_names.go).
		{"subject-of-a-predicate-beside-a-value", "value: u32 = 7\n", []string{"value"},
			"Small: type = u32 where value < 50\nrun: (): u32 {\n  x := Small(42)\n  u32(x) + value - 7\n}\n", ""},
		{"subject-of-a-predicate-beside-a-function", "value: (): u32 = 7\n", []string{"value"},
			"Small: type = u32 where value < 50\nrun: (): u32 {\n  x := Small(42)\n  u32(x) + value() - 7\n}\n", ""},
		{"subject-of-a-predicate-beside-a-record", "value: type = struct { v: u32 }\n", []string{"value"},
			"Small: type = u32 where value < 50\nrun: (): u32 {\n  w: value = value { v: 0 }\n  x := Small(42)\n  u32(x) + w.v\n}\n", ""},
		{"subject-of-a-predicate-written-twice-beside-a-value", "value: u32 = 7\n", []string{"value"},
			"Small: type = u32 where value > 5 && value < 50\nrun: (): u32 {\n  x := Small(42)\n  u32(x) + value - 7\n}\n", ""},
		{"subject-of-a-generic-refinements-predicate-beside-a-value", "value: u32 = 7\n", []string{"value"},
			"Bounded[N: u32]: type = u32 where value < N\nrun: (): u32 {\n  x := Bounded[50](42)\n  u32(x) + value - 7\n}\n", ""},
		// The field an offset_of query names is a field's label and no name in
		// scope (compiler/unscoped_names.go): beside a declaration of its
		// spelling the query asks the offset of the field, under an ordinary
		// name, a builtin type's, a called builtin's and a layout query's.
		{"offset-field-under-a-value", "count: u32 = 7\n", []string{"count"},
			"Rec: type = struct { a: u32, count: u32 }\nrun: (): u32 {\n  offset_of[Rec](count) == 4 ? 35 + count | 1\n}\n", ""},
		{"offset-field-under-a-function", "count: (): u32 = 7\n", []string{"count"},
			"Rec: type = struct { a: u32, count: u32 }\nrun: (): u32 {\n  offset_of[Rec](count) == 4 ? 35 + count() | 1\n}\n", ""},
		{"offset-field-under-a-record", "count: type = struct { v: u32 }\n", []string{"count"},
			"Rec: type = struct { a: u32, count: u32 }\nrun: (): u32 {\n  c: count = count { v: 42 }\n  offset_of[Rec](count) == 4 ? c.v | 1\n}\n", ""},
		{"offset-field-under-a-refinement", "count: type = u32 where value < 50\n", []string{"count"},
			"Rec: type = struct { a: u32, count: u32 }\nrun: (): u32 {\n  offset_of[Rec](count) == 4 ? u32(count(42)) | 1\n}\n", ""},
		{"offset-field-of-a-generic-record-under-a-value", "count: u32 = 7\n", []string{"count"},
			"Box[T]: type = struct { a: u32, count: T }\nrun: (): u32 {\n  offset_of[Box[u32]](count) == 4 ? 35 + count | 1\n}\n", ""},
		{"offset-field-under-a-value-of-a-builtin-types-name", "u8: u32 = 7\n", []string{"u8"},
			"Rec: type = struct { a: u32, u8: u32 }\nrun: (): u32 {\n  offset_of[Rec](u8) == 4 ? 35 + u8 | 1\n}\n", ""},
		{"offset-field-under-a-refinement-of-a-builtin-types-name", "u8: type = u16 where value < 300\n", []string{"u8"},
			"Rec: type = struct { a: u32, u8: u32 }\nrun: (): u32 {\n  offset_of[Rec](u8) == 4 ? u32(u16(u8(42))) | 1\n}\n", ""},
		{"offset-field-under-a-value-of-a-called-builtins-name", "len: u32 = 7\n", []string{"len"},
			"Rec: type = struct { a: u32, len: u32 }\nrun: (): u32 {\n  offset_of[Rec](len) == 4 ? 35 + len | 1\n}\n", ""},
		{"offset-field-under-a-function-of-a-called-builtins-name", "len: (x: u32): u32 = x\n", []string{"len"},
			"Rec: type = struct { a: u32, len: u32 }\nrun: (): u32 {\n  offset_of[Rec](len) == 4 ? len(u32(42)) | 1\n}\n", ""},
		{"offset-field-under-a-record-of-a-called-builtins-name", "len: type = struct { v: u32 }\n", []string{"len"},
			"Rec: type = struct { a: u32, len: u32 }\nrun: (): u32 {\n  c: len = len { v: 42 }\n  offset_of[Rec](len) == 4 ? c.v | 1\n}\n", ""},
		{"offset-field-under-a-value-of-a-querys-name", "size_of: u32 = 7\n", []string{"size_of"},
			"Rec: type = struct { a: u32, size_of: u32 }\nrun: (): u32 {\n  offset_of[Rec](size_of) == 4 ? 35 + size_of | 1\n}\n", ""},
		{"offset-field-under-a-function-of-a-querys-name", "size_of: (x: u32): u32 = x\n", []string{"size_of"},
			"Rec: type = struct { a: u32, size_of: u32 }\nrun: (): u32 {\n  offset_of[Rec](size_of) == 4 ? size_of(u32(42)) | 1\n}\n", ""},
		// After two brackets the call is a call of an element, and its argument
		// is a value: the declaration.
		{"element-call-of-a-local-under-offset_of", "count: u32 = 7\n", []string{"count"},
			"inc: (x: u32): u32 = x + 35\nrun: (): u32 {\n  offset_of: [1][1](u32) -> u32 = [[inc]]\n  offset_of[0][0](count)\n}\n", ""},
		// A state and a transition of a protocol are the declaration's own
		// words, and name no declaration of the program.
		{"protocol-state-under-a-value", "Held: u32 = 7\n", []string{"Held"},
			"Gate: protocol = {\n  data { level: u16 }\n  init { level: u16(9) }\n  initial Held\n  set(to: u16): Held -> Held then { data.level = to }\n}\nrun: (): u32 {\n  store: [1]GateData\n  data: [*]GateData = span(&store)\n  data[0] = gate_initial_data()\n  s: GateState = gate_initial()\n  s = gate_next(s, data, .Set(u16(42)))\n  u32(data[0].level) + Held - 7\n}\n", ""},
		{"protocol-state-under-a-function", "Held: (): u32 = 7\n", []string{"Held"},
			"Gate: protocol = {\n  data { level: u16 }\n  init { level: u16(9) }\n  initial Held\n  set(to: u16): Held -> Held then { data.level = to }\n}\nrun: (): u32 {\n  store: [1]GateData\n  data: [*]GateData = span(&store)\n  data[0] = gate_initial_data()\n  s: GateState = gate_initial()\n  s = gate_next(s, data, .Set(u16(42)))\n  u32(data[0].level) + Held() - 7\n}\n", ""},
		{"protocol-state-under-a-record", "Held: type = struct { v: u32 }\n", []string{"Held"},
			"Gate: protocol = {\n  data { level: u16 }\n  init { level: u16(9) }\n  initial Held\n  set(to: u16): Held -> Held then { data.level = to }\n}\nrun: (): u32 {\n  w: Held = Held { v: 0 }\n  store: [1]GateData\n  data: [*]GateData = span(&store)\n  data[0] = gate_initial_data()\n  s: GateState = gate_initial()\n  s = gate_next(s, data, .Set(u16(42)))\n  u32(data[0].level) + w.v\n}\n", ""},
		{"protocol-transition-under-a-value", "held: u32 = 7\n", []string{"held"},
			"Gate: protocol = {\n  data { level: u16 }\n  init { level: u16(9) }\n  initial Idle\n  held(to: u16): Idle -> Idle then { data.level = to }\n}\nrun: (): u32 {\n  store: [1]GateData\n  data: [*]GateData = span(&store)\n  data[0] = gate_initial_data()\n  s: GateState = gate_initial()\n  s = gate_next(s, data, .Held(u16(42)))\n  u32(data[0].level) + held - 7\n}\n", ""},
		{"protocol-transition-under-a-function", "held: (): u32 = 7\n", []string{"held"},
			"Gate: protocol = {\n  data { level: u16 }\n  init { level: u16(9) }\n  initial Idle\n  held(to: u16): Idle -> Idle then { data.level = to }\n}\nrun: (): u32 {\n  store: [1]GateData\n  data: [*]GateData = span(&store)\n  data[0] = gate_initial_data()\n  s: GateState = gate_initial()\n  s = gate_next(s, data, .Held(u16(42)))\n  u32(data[0].level) + held() - 7\n}\n", ""},
		{"protocol-transition-under-a-value-of-a-called-builtins-name", "len: u32 = 7\n", []string{"len"},
			"Gate: protocol = {\n  data { level: u16 }\n  init { level: u16(9) }\n  initial Idle\n  len(to: u16): Idle -> Idle then { data.level = to }\n}\nrun: (): u32 {\n  store: [1]GateData\n  data: [*]GateData = span(&store)\n  data[0] = gate_initial_data()\n  s: GateState = gate_initial()\n  s = gate_next(s, data, .Len(u16(42)))\n  u32(data[0].level) + len - 7\n}\n", ""},
		// The bracket of a buffer the program owns or borrows from foreign
		// code holds a type: the builtin type, beside a binding under its name
		// (typechecker, checkForeignBorrow).
		{"foreign-own-beside-a-binding-under-u8", "u8: u32 = 4\n", []string{"u8"},
			"malloc: (n: c.Size): c.Ptr = c.extern(\"malloc\")\nfree: (q: c.Ptr): () = c.extern(\"free\")\nrun: (): u32 {\n  q: c.Ptr = malloc(c.Size(u32(64)))\n  result: u32 = 0\n  unsafe {\n    b: Buffer[u8] = c.own[u8](q, u32(4))\n    result = len(view(&b)) + 38\n    free(c.disown(b))\n  }\n  result + u8 - 4\n}\n", ""},
		{"foreign-borrow-beside-a-binding-under-u8", "u8: u32 = 4\n", []string{"u8"},
			"malloc: (n: c.Size): c.Ptr = c.extern(\"malloc\")\nfree: (q: c.Ptr): () = c.extern(\"free\")\nrun: (): u32 {\n  q: c.Ptr = malloc(c.Size(u32(64)))\n  result: u32 = 0\n  unsafe {\n    seen: []u8 = c.borrow[u8](q, u32(4))\n    result = len(seen) + 38\n    free(q)\n  }\n  result + u8 - 4\n}\n", ""},
		{"foreign-borrow-beside-a-binding-under-u16", "u16: u32 = 4\n", []string{"u16"},
			"malloc: (n: c.Size): c.Ptr = c.extern(\"malloc\")\nfree: (q: c.Ptr): () = c.extern(\"free\")\nrun: (): u32 {\n  q: c.Ptr = malloc(c.Size(u32(64)))\n  result: u32 = 0\n  unsafe {\n    seen: []u16 = c.borrow[u16](q, u32(4))\n    result = len(seen) + 38\n    free(q)\n  }\n  result + u16 - 4\n}\n", ""},
		{"foreign-borrow-mut-beside-a-binding-under-u8", "u8: u32 = 4\n", []string{"u8"},
			"malloc: (n: c.Size): c.Ptr = c.extern(\"malloc\")\nfree: (q: c.Ptr): () = c.extern(\"free\")\nrun: (): u32 {\n  q: c.Ptr = malloc(c.Size(u32(64)))\n  result: u32 = 0\n  unsafe {\n    all: [*]u8 = c.borrow_mut[u8](q, u32(4))\n    result = len(all) + 38\n    free(q)\n  }\n  result + u8 - 4\n}\n", ""},
		{"foreign-borrow-mut-beside-a-binding-under-i64", "i64: u32 = 4\n", []string{"i64"},
			"malloc: (n: c.Size): c.Ptr = c.extern(\"malloc\")\nfree: (q: c.Ptr): () = c.extern(\"free\")\nrun: (): u32 {\n  q: c.Ptr = malloc(c.Size(u32(64)))\n  result: u32 = 0\n  unsafe {\n    all: [*]i64 = c.borrow_mut[i64](q, u32(4))\n    result = len(all) + 38\n    free(q)\n  }\n  result + i64 - 4\n}\n", ""},
		// The word `receiver` in the clause of the function a transition
		// goes `via` marks the receiver of a method, and is no name in
		// scope.
		{"receiver-of-a-via-clause-beside-a-value", "receiver: u32 = 7\n", []string{"receiver"},
			"Handle: type = Live: u32 | Dead\nfn (h: Handle) peek(): u32 = h ? | .Live(id) => id | .Dead => u32(0)\nfn (h: Handle) close(): () = {}\nLifecycle: protocol = {\n  resource Handle\n  initial Open\n  look: Open -> Open via Handle.peek(borrowed receiver)\n  shut: Open -> Closed via Handle.close(consumed receiver)\n}\nuse: (h: Handle): u32 {\n  n: u32 = h.peek()\n  h.close()\n  n\n}\nrun: (): u32 = use(Handle.Live(u32(42))) + receiver - 7\n", ""},
		{"receiver-of-a-via-clause-beside-a-function", "receiver: (): u32 = 7\n", []string{"receiver"},
			"Handle: type = Live: u32 | Dead\nfn (h: Handle) peek(): u32 = h ? | .Live(id) => id | .Dead => u32(0)\nfn (h: Handle) close(): () = {}\nLifecycle: protocol = {\n  resource Handle\n  initial Open\n  look: Open -> Open via Handle.peek(borrowed receiver)\n  shut: Open -> Closed via Handle.close(consumed receiver)\n}\nuse: (h: Handle): u32 {\n  n: u32 = h.peek()\n  h.close()\n  n\n}\nrun: (): u32 = use(Handle.Live(u32(42))) + receiver() - 7\n", ""},
		// The binder of a quantifier's predicate form binds its uses in
		// the predicate, and is a binder like any other: beside a
		// declaration of its spelling one file refuses the function the
		// lowering writes with it, and so does every placement.
		{"binder-of-a-quantifiers-predicate-beside-a-value", "p: u32 = 7\n", []string{"p"},
			"Peer: type = struct { acked: Bool }\nGate: protocol = {\n  data { peers: [3]Peer }\n  init { peers: [3]Peer{ Peer { acked: true }, Peer { acked: true }, Peer { acked: true } } }\n  initial Idle\n  go: Idle -> Idle when count(data.peers, p, p.acked) >= u32(2)\n}\nrun: (): u32 {\n  base: u32 = gate_legal(gate_initial(), gate_initial_data(), .Go) ? 42 | 7\n  base + p - 7\n}\n", "OAK-T1003"},
	}
}

// ownTextCasePath is the corpus case that found the judgments which read a
// call by the name of its callee: placed whole in a package, it was refused
// (OAK-T0501) where the case builds as one file.
const ownTextCasePath = "../regressions/cases/post-review/d53-refinement-named-like-a-builtin-inside-its-predicate.oak"

// ownTextCase is that case as a row: the refinements it declares under the
// names of builtin types are the declarations, and everything it writes
// beside them is the text, its theorems with it. The case's `main` is left
// out, since each placement writes its own.
func ownTextCase(t *testing.T) ownTextRow {
	t.Helper()
	source, err := os.ReadFile(filepath.FromSlash(ownTextCasePath))
	if err != nil {
		t.Fatal(err)
	}
	row := ownTextRow{name: "d53-refinement-named-like-a-builtin-inside-its-predicate"}
	for _, line := range strings.Split(string(source), "\n") {
		switch {
		case line == "", strings.HasPrefix(line, "//"), strings.HasPrefix(line, "main:"):
		case strings.Contains(line, ": type = "):
			row.declarations += line + "\n"
			row.names = append(row.names, line[:strings.Index(line, ":")])
		default:
			row.text += line + "\n"
		}
	}
	if len(row.names) != 2 || !strings.Contains(row.text, "probe: (): i32") || !strings.Contains(row.text, "stored := u8(257)") {
		t.Fatalf("%s is not the case this row was made from: it declares %v beside\n%s", ownTextCasePath, row.names, row.text)
	}
	row.text += "run: (): u32 = probe() == 42 ? 42 | 1\n"
	return row
}

// ownTextPlacements are the places of a row: one file, which every other
// is held to; a package that is not the root; a module declared inside
// the root's file; a root that imports the declaration by name; and a
// root that opens its package.
func ownTextPlacements() []string {
	return []string{"one-file", "package", "nested", "imported", "opened"}
}

// ownTextModule places a row.
func ownTextModule(placement string, row ownTextRow) map[string]string {
	files := map[string]string{"oak.mod": "module " + ownTextPath + "\noak 0.1.0\n"}
	exported := func(text string) string {
		var out []string
		for _, line := range strings.Split(strings.TrimSuffix(text, "\n"), "\n") {
			if line != "" && !strings.HasPrefix(line, " ") && !strings.HasPrefix(line, "}") && !strings.HasPrefix(line, "static_assert") {
				line = "pub " + line
			}
			out = append(out, line)
		}
		return strings.Join(out, "\n") + "\n"
	}
	switch placement {
	case "one-file":
		files["main.oak"] = "package main\n\n" + row.declarations + row.text + "main: (): i32 = i32_bits_u32(run())\n"
	case "package":
		files["p/p.oak"] = "package p\n\n" + exported(row.declarations+row.text)
		files["main.oak"] = "package main\n\nimport(\"" + ownTextPath + "/p\")\n\nmain: (): i32 = i32_bits_u32(p.run())\n"
	case "nested":
		var inner []string
		for _, line := range strings.Split(strings.TrimSuffix(exported(row.declarations+row.text), "\n"), "\n") {
			inner = append(inner, "  "+line)
		}
		files["main.oak"] = "package main\n\nmodule p {\n" + strings.Join(inner, "\n") + "\n}\n\nmain: (): i32 = i32_bits_u32(p.run())\n"
	case "imported", "opened":
		files["p/p.oak"] = "package p\n\n" + exported(row.declarations) + "pub one: (): u32 = 1\n"
		imported := "{ " + strings.Join(append(append([]string{}, row.names...), "one"), ", ") + " } := import(\"" + ownTextPath + "/p\")"
		if placement == "opened" {
			imported = "open import(\"" + ownTextPath + "/p\")"
		}
		files["main.oak"] = "package main\n\n" + imported + "\n\n" + row.text + "main: (): i32 = i32_bits_u32(run() + one() - 1)\n"
	default:
		panic("no placement " + placement)
	}
	return files
}

// ownTextCheck checks the module at dir as `oak vet` does and emits its C
// as a build does: "ok", or every line of the refusal. A row is held to
// all that one file says of it and not to the first line: where the
// checker's pass refuses the bracket of a generic refinement and the
// call is then read as a cast, one file says two things.
func ownTextCheck(dir string) (verdict string) {
	outer := ice.Current()
	defer func() {
		if value := recover(); value != nil {
			verdict = "internal: " + strings.Join(strings.Fields(fmt.Sprint(value)), " ")
			ice.Resume(outer)
		}
	}()
	clean := func(err error) string {
		var kept []string
		for _, line := range strings.Split(err.Error(), "\n") {
			if line = strings.Join(strings.Fields(line), " "); line != "" {
				kept = append(kept, line)
			}
		}
		return strings.ReplaceAll(strings.Join(kept, " // "), dir+string(filepath.Separator), "")
	}
	if _, err := New().WithPackageDir(dir).WithCodegenChecks().SemanticModel().Get(); err != nil {
		return "refused: " + clean(err)
	}
	if _, err := New().WithPackageDir(dir).WithCodegenChecks().EmitC().Get(); err != nil {
		return "build: " + clean(err)
	}
	return "ok"
}

var (
	// ownTextPlace is where a diagnostic stands, and ownTextPackage the
	// package a declaration is named with outside the root.
	ownTextPlace   = regexp.MustCompile(`[A-Za-z0-9_/]+\.oak:[0-9]+:[0-9]+: `)
	ownTextPackage = regexp.MustCompile(regexp.QuoteMeta(ownTextPath) + `/p\.`)
)

// TestAPackagesOwnTextIsReadAsOneFile holds the reading of a package's own
// text (library request D103). A package that declares something under a
// name the language means writes that name in its own text, and what the
// name means where it stands is what one file reads: the bracket of a
// layout query and of a generic call is a type, a subscript reads the
// declaration, a call is the builtin's beside a declaration that is not
// called, the callee of a query is the query's, and a builtin type
// without a constructor is looked up. A generic refinement under the
// name of a query or of a cast is constructed by a call of its
// application, which the checker tells from the query by what the
// bracket holds. The walk that gives a package's
// declarations their internal names read some of these another way than
// the checker reads one file, so that `size_of[i16]()` beside
// `i16: u32 = 7` was 4 in a package and 2 in one file.
//
// Each row is placed five ways and held to the row of the same text as
// one file: accepted where that is accepted, and refused in its words,
// with the place and the package's path taken out, where that is
// refused. What one file says of each row is held as well: the first
// form of this change gave a callee the spelling of a binder of its own
// function, and `len(xs)` beside a local `len: u32` was refused in one
// file too, where it is the builtin's. The words are held and not the code alone: `Bool(true)` beside
// a record of the package under `Bool` was refused with one file's code
// and as an undefined `Bool`, where one file names the declaration. The
// rows of the table of internal/rootnames hold the same reading over
// every builtin's name in a package that is not the root.
func TestAPackagesOwnTextIsReadAsOneFile(t *testing.T) {
	words := func(verdict string) string {
		verdict = ownTextPlace.ReplaceAllString(verdict, "")
		return ownTextPackage.ReplaceAllString(verdict, "")
	}
	accepted, refused := 0, 0
	for _, row := range append(ownTextRows(), ownTextCase(t)) {
		verdicts := map[string]string{}
		for _, placement := range ownTextPlacements() {
			dir := t.TempDir()
			for name, text := range ownTextModule(placement, row) {
				path := filepath.Join(dir, filepath.FromSlash(name))
				if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			verdicts[placement] = words(ownTextCheck(dir))
		}
		want := verdicts["one-file"]
		// One file's own reading is held too: the rows are what the
		// checker gives a file compiled alone, and a change that moved
		// it would move every placement with it.
		switch {
		case row.refused == "" && want != "ok":
			t.Errorf("%s as one file: %s, and one file accepts it", row.name, want)
		case row.refused != "" && !strings.Contains(want, row.refused):
			t.Errorf("%s as one file: %s, and one file refuses it with %s", row.name, want, row.refused)
		}
		if want == "ok" {
			accepted++
		} else {
			refused++
		}
		for _, placement := range ownTextPlacements() {
			if got := verdicts[placement]; got != want {
				t.Errorf("%s, %s: %s\n\tand the same text as one file: %s", row.name, placement, got, want)
			}
		}
	}
	t.Logf("%d rows in %d placements: %d accepted as one file and %d refused in its words", accepted+refused, len(ownTextPlacements()), accepted, refused)
}

// ownTextSubjectShapes are programs of more than one package in which one
// package declares something under `value` and ANOTHER holds a
// refinement: the spelling of the member is @M@, and the name of the
// refinement's subject is no declaration of any package. Each gives 42.
func ownTextSubjectShapes() map[string]map[string]string {
	const refinement = "Small: type = u32 where value < 50\n"
	const run = "run: (): u32 {\n  x := Small(42)\n  u32(x)\n}\n"
	module := "module " + ownTextPath + "\noak 0.1.0\n"
	library := "package p\n\n" + refinement + "pub " + run
	imports := func(pkg string) string { return "import(\"" + ownTextPath + "/" + pkg + "\")\n\n" }
	return map[string]map[string]string{
		// A root that declares a value, a function and a record under
		// the spelling, beside a package with a refinement.
		"root-value-beside-a-package": {
			"oak.mod": module, "p/p.oak": library,
			"main.oak": "package main\n\n" + imports("p") + "@M@: u32 = 7\nmain: (): i32 = i32_bits_u32(p.run() + @M@ - 7)\n",
		},
		"root-function-beside-a-package": {
			"oak.mod": module, "p/p.oak": library,
			"main.oak": "package main\n\n" + imports("p") + "@M@: (): u32 = 7\nmain: (): i32 = i32_bits_u32(p.run() + @M@() - 7)\n",
		},
		"root-record-beside-a-package": {
			"oak.mod": module, "p/p.oak": library,
			"main.oak": "package main\n\n" + imports("p") + "@M@: type = struct { v: u32 }\nmain: (): i32 {\n  w: @M@ = @M@ { v: 0 }\n  i32_bits_u32(p.run() + w.v)\n}\n",
		},
		// The root's own refinement beside it, constructed from the
		// root's value: the predicate reads its subject, the argument
		// the value.
		"root-value-and-refinement-beside-a-package": {
			"oak.mod": module, "p/p.oak": library,
			"main.oak": "package main\n\n" + imports("p") + "@M@: u32 = 7\nTiny: type = u32 where value < 9\nmain: (): i32 {\n  t := Tiny(@M@)\n  i32_bits_u32(p.run() + u32(t) - 7)\n}\n",
		},
		// A generic refinement of the package.
		"root-value-beside-a-packages-generic-refinement": {
			"oak.mod":  module,
			"p/p.oak":  "package p\n\nBounded[N: u32]: type = u32 where value < N\npub run: (): u32 {\n  x := Bounded[50](42)\n  u32(x)\n}\n",
			"main.oak": "package main\n\n" + imports("p") + "@M@: u32 = 7\nmain: (): i32 = i32_bits_u32(p.run() + @M@ - 7)\n",
		},
		// The refinement in a module declared inside the root's file.
		"root-value-beside-a-nested-module": {
			"oak.mod":  module,
			"main.oak": "package main\n\n@M@: u32 = 7\n\nmodule m {\n  " + refinement + "  pub run: (): u32 {\n    x := Small(42)\n    u32(x)\n  }\n}\n\nmain: (): i32 = i32_bits_u32(m.run() + @M@ - 7)\n",
		},
		// The refinement two imports away from the root.
		"root-value-two-imports-away": {
			"oak.mod": module, "p/p.oak": library,
			"q/q.oak":  "package q\n\n" + imports("p") + "pub run: (): u32 = p.run()\n",
			"main.oak": "package main\n\n" + imports("q") + "@M@: u32 = 7\nmain: (): i32 = i32_bits_u32(q.run() + @M@ - 7)\n",
		},
		// A package that is not the root declares the value; another
		// holds the refinement.
		"package-value-beside-another-package": {
			"oak.mod": module, "p/p.oak": library,
			"q/q.oak":  "package q\n\n" + imports("p") + "@M@: u32 = 7\npub run: (): u32 = p.run() + @M@ - 7\n",
			"main.oak": "package main\n\n" + imports("q") + "main: (): i32 = i32_bits_u32(q.run())\n",
		},
	}
}

// ownTextDataShapes are programs of more than one package in which one
// package declares something under `data` and ANOTHER holds a protocol
// with data: the spelling of the member is @M@, and the data a guard, an
// effect and a side of a liveness property read is no declaration of any
// package. Each gives 42.
func ownTextDataShapes() map[string]map[string]string {
	const protocol = "Gate: protocol = {\n  data { level: u16 }\n  init { level: u16(9) }\n  initial Idle\n" +
		"  set(to: u16): Idle -> Idle when data.level < u16(100) then { data.level = to }\n" +
		"  rest: Idle -> Idle when data.level < u16(100)\n  fair rest\n  eventually Idle -> data.level == u16(9)\n}\n"
	const run = "run: (): u32 {\n  store: [1]GateData\n  cells: [*]GateData = span(&store)\n  cells[0] = gate_initial_data()\n" +
		"  s: GateState = gate_initial()\n  s = gate_next(s, cells, .Set(u16(42)))\n  u32(cells[0].level)\n}\n"
	module := "module " + ownTextPath + "\noak 0.1.0\n"
	library := "package p\n\n" + protocol + "pub " + run
	imports := func(pkg string) string { return "import(\"" + ownTextPath + "/" + pkg + "\")\n\n" }
	indented := func(text string) string {
		var out []string
		for _, line := range strings.Split(strings.TrimSuffix(text, "\n"), "\n") {
			out = append(out, "  "+line)
		}
		return strings.Join(out, "\n") + "\n"
	}
	return map[string]map[string]string{
		// A root that declares a value and a function under the
		// spelling, beside a package with a protocol. Beside a root's
		// RECORD under it the protocol is refused by another rule, which
		// is not this test's: the functions the lowering writes take a
		// parameter `data`, and the rule against shadowing reads the
		// root's record through the package's boundary (OAK-T1003).
		"root-value-beside-a-package": {
			"oak.mod": module, "p/p.oak": library,
			"main.oak": "package main\n\n" + imports("p") + "@M@: u32 = 7\nmain: (): i32 = i32_bits_u32(p.run() + @M@ - 7)\n",
		},
		"root-function-beside-a-package": {
			"oak.mod": module, "p/p.oak": library,
			"main.oak": "package main\n\n" + imports("p") + "@M@: (): u32 = 7\nmain: (): i32 = i32_bits_u32(p.run() + @M@() - 7)\n",
		},
		// The protocol in a module declared inside the root's file.
		"root-value-beside-a-nested-module": {
			"oak.mod":  module,
			"main.oak": "package main\n\n@M@: u32 = 7\n\nmodule m {\n" + indented(protocol) + indented("pub "+run) + "}\n\nmain: (): i32 = i32_bits_u32(m.run() + @M@ - 7)\n",
		},
		// The protocol two imports away from the root.
		"root-value-two-imports-away": {
			"oak.mod": module, "p/p.oak": library,
			"q/q.oak":  "package q\n\n" + imports("p") + "pub run: (): u32 = p.run()\n",
			"main.oak": "package main\n\n" + imports("q") + "@M@: u32 = 7\nmain: (): i32 = i32_bits_u32(q.run() + @M@ - 7)\n",
		},
		// A package that is not the root declares the value; another
		// holds the protocol.
		"package-value-beside-another-package": {
			"oak.mod": module, "p/p.oak": library,
			"q/q.oak":  "package q\n\n" + imports("p") + "@M@: u32 = 7\npub run: (): u32 = p.run() + @M@ - 7\n",
			"main.oak": "package main\n\n" + imports("q") + "main: (): i32 = i32_bits_u32(q.run())\n",
		},
	}
}

// ownTextShapesAccepted checks each shape with its declaration under the
// spelling and under a name nothing else spells.
func ownTextShapesAccepted(t *testing.T, shapes map[string]map[string]string, spelling string) {
	t.Helper()
	names := make([]string, 0, len(shapes))
	for name := range shapes {
		names = append(names, name)
	}
	sort.Strings(names)
	for _, name := range names {
		for _, member := range []string{spelling, "amount"} {
			dir := t.TempDir()
			for file, text := range shapes[name] {
				path := filepath.Join(dir, filepath.FromSlash(file))
				if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(path, []byte(strings.ReplaceAll(text, "@M@", member)), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			if verdict := ownTextCheck(dir); verdict != "ok" {
				t.Errorf("%s, the declaration under %s: %s", name, member, verdict)
			}
		}
	}
	t.Logf("%d shapes, each with the declaration under %s and under another name: accepted", len(names), spelling)
}

// TestTheSubjectOfAPredicateIsNoDeclaration holds the subject of a
// refinement's predicate across packages (library request D103). The
// checker binds the value a refinement holds for its predicate under the
// fixed spelling `value` (typechecker.RefinementSubject), and in one file
// the predicate reads it beside any declaration of that spelling. The
// walk that gives a package's declarations their internal names took the
// subject for a name: beside a member `value` of the package it was
// given the member's name, and beside a member `value` of the ROOT every
// other package's subject stepped aside for it, so that a root with any
// declaration under `value` refused every refinement of every package it
// imports (OAK-T1001, `undefined variable: value`). The subject keeps its
// spelling (compiler/unscoped_names.go).
//
// Each shape is checked with the declaration under `value` and under a
// name nothing else spells, and both are accepted. The rows of
// TestAPackagesOwnTextIsReadAsOneFile hold the same beside a member of
// the refinement's own package, in the five placements.
func TestTheSubjectOfAPredicateIsNoDeclaration(t *testing.T) {
	ownTextShapesAccepted(t, ownTextSubjectShapes(), typechecker.RefinementSubject)
}

// TestTheDataOfAProtocolIsNoDeclaration holds the data of a protocol
// across packages (library request D103). A transition's guard and
// effects read the protocol's data by the fixed spelling `data`, which
// the protocol's lowering binds in the functions it writes
// (protocolDataName). The walk that gives a package's declarations their
// internal names took that `data` for a name, and beside a member `data`
// of the ROOT every other package's stepped aside for it: a root with any
// declaration under `data` refused every protocol with data of every
// package it imports (OAK-T1001, `undefined variable: data`). The data
// keeps its spelling (compiler/unscoped_names.go).
//
// A side of a liveness property that is no state's name reads the data
// too (`eventually Idle -> data.level == u16(9)`), and the lowering
// writes it as a function of the state and the data: the first form of
// this repair kept the data of a guard and of an effect and left that
// side, so a root with a value `data` still refused a package's protocol
// that has such a property.
//
// Each shape is checked with the declaration under `data` and under a
// name nothing else spells, and both are accepted.
func TestTheDataOfAProtocolIsNoDeclaration(t *testing.T) {
	ownTextShapesAccepted(t, ownTextDataShapes(), protocolDataName)
}

// ownTextLabelShapes are programs of more than one package in which one
// package declares something under the spelling of a label of ANOTHER
// package's text: the field an offset_of query names, a state of a
// protocol, a transition of one, and the word that marks the receiver of
// the method a transition goes `via`. The spelling of the member is @M@,
// and the label is written `count`, `Held`, `held` and `receiver`. Each
// is accepted.
func ownTextLabelShapes() map[string]map[string]string {
	const text = "Rec: type = struct { a: u32, count: u32 }\n" +
		"Gate: protocol = {\n  initial Idle\n  held: Idle -> Held\n  back: Held -> Idle\n}\n" +
		"Handle: type = Live: u32 | Dead\nfn (h: Handle) peek(): u32 = h ? | .Live(id) => id | .Dead => u32(0)\nfn (h: Handle) close(): () = {}\nLifecycle: protocol = {\n  resource Handle\n  initial Open\n  look: Open -> Open via Handle.peek(borrowed receiver)\n  shut: Open -> Closed via Handle.close(consumed receiver)\n}\n"
	const run = "run: (): u32 {\n  s: GateState = gate_next(gate_initial(), .Held)\n" +
		"  gate_legal(s, .Back) && offset_of[Rec](count) == 4 ? 42 | 7\n}\n"
	module := "module " + ownTextPath + "\noak 0.1.0\n"
	library := "package p\n\n" + text + "pub " + run
	imports := func(pkg string) string { return "import(\"" + ownTextPath + "/" + pkg + "\")\n\n" }
	indented := func(text string) string {
		var out []string
		for _, line := range strings.Split(strings.TrimSuffix(text, "\n"), "\n") {
			out = append(out, "  "+line)
		}
		return strings.Join(out, "\n") + "\n"
	}
	return map[string]map[string]string{
		"root-value-beside-a-package": {
			"oak.mod": module, "p/p.oak": library,
			"main.oak": "package main\n\n" + imports("p") + "@M@: u32 = 7\nmain: (): i32 = i32_bits_u32(p.run() + @M@ - 7)\n",
		},
		"root-function-beside-a-package": {
			"oak.mod": module, "p/p.oak": library,
			"main.oak": "package main\n\n" + imports("p") + "@M@: (): u32 = 7\nmain: (): i32 = i32_bits_u32(p.run() + @M@() - 7)\n",
		},
		"root-value-beside-a-nested-module": {
			"oak.mod":  module,
			"main.oak": "package main\n\n@M@: u32 = 7\n\nmodule m {\n" + indented(text) + indented("pub "+run) + "}\n\nmain: (): i32 = i32_bits_u32(m.run() + @M@ - 7)\n",
		},
		"package-value-beside-another-package": {
			"oak.mod": module, "p/p.oak": library,
			"q/q.oak":  "package q\n\n" + imports("p") + "@M@: u32 = 7\npub run: (): u32 = p.run() + @M@ - 7\n",
			"main.oak": "package main\n\n" + imports("q") + "main: (): i32 = i32_bits_u32(q.run())\n",
		},
	}
}

// TestALabelIsNoDeclarationOfAnotherPackage holds a label across
// packages (library request D103): the field an offset_of query names,
// the names a protocol gives its own states and transitions and the word
// `receiver` of a `via` clause name
// nothing in scope, and keep the spelling the program wrote beside a
// declaration of the root, or of a package the label's own does not
// import, under that spelling (compiler/unscoped_names.go). Stepped aside
// for a member `Held` of the root, the state of every other package's
// protocol was no state ("states are spelled like variants"), and a
// transition `held` was a step under another name; beside a member
// `receiver` of the root, a transition that marks the receiver of a
// method was refused for a parameter the method does not have. The rows
// of TestAPackagesOwnTextIsReadAsOneFile hold the same beside a member
// of the label's own package, in the five placements.
func TestALabelIsNoDeclarationOfAnotherPackage(t *testing.T) {
	for _, label := range []string{"count", "Held", "held", "receiver"} {
		ownTextShapesAccepted(t, ownTextLabelShapes(), label)
	}
}

// ownTextQuantifierRows are texts whose protocol reads a quantifier form
// (`count`, `all`, `any`, `none` over an array of its data,
// docs/spec/112-protocols.md section 1) beside a declaration of the
// form's spelling, or names the element's Bool field beside a declaration
// of the field's spelling. run() gives 42 where the line is read as the
// form.
func ownTextQuantifierRows() []ownTextRow {
	return []ownTextRow{
		// The callee of a form in a guard, beside a function of the form's
		// spelling that a call of the form's shape fits and that answers what
		// the form does not: called, it gives 7.
		{"quantifier-count-in-a-guard-beside-a-function", "count: (a: [3]Bool): u32 = u32(0)\n", []string{"count"},
			"Gate: protocol = {\n  data { acks: [3]Bool }\n  init { acks: [3]Bool{ true, true, true } }\n  initial Idle\n  go: Idle -> Idle when count(data.acks) >= u32(2)\n}\nrun: (): u32 {\n  held: [3]Bool = [true, true, true]\n  base: u32 = gate_legal(gate_initial(), gate_initial_data(), .Go) ? 42 | 7\n  base + count(held)\n}\n", ""},
		{"quantifier-any-in-a-guard-beside-a-function", "any: (a: [3]Bool): Bool = false\n", []string{"any"},
			"Gate: protocol = {\n  data { acks: [3]Bool }\n  init { acks: [3]Bool{ true, true, true } }\n  initial Idle\n  go: Idle -> Idle when any(data.acks)\n}\nrun: (): u32 {\n  held: [3]Bool = [true, true, true]\n  extra: u32 = any(held) ? 1 | 0\n  base: u32 = gate_legal(gate_initial(), gate_initial_data(), .Go) ? 42 | 7\n  base + extra\n}\n", ""},
		{"quantifier-all-in-a-guard-beside-a-function", "all: (a: [3]Bool): Bool = false\n", []string{"all"},
			"Gate: protocol = {\n  data { acks: [3]Bool }\n  init { acks: [3]Bool{ true, true, true } }\n  initial Idle\n  go: Idle -> Idle when all(data.acks)\n}\nrun: (): u32 {\n  held: [3]Bool = [true, true, true]\n  extra: u32 = all(held) ? 1 | 0\n  base: u32 = gate_legal(gate_initial(), gate_initial_data(), .Go) ? 42 | 7\n  base + extra\n}\n", ""},
		{"quantifier-none-in-a-guard-beside-a-function", "none: (a: [3]Bool): Bool = true\n", []string{"none"},
			"Gate: protocol = {\n  data { acks: [3]Bool }\n  init { acks: [3]Bool{ true, true, true } }\n  initial Idle\n  go: Idle -> Idle when !none(data.acks)\n}\nrun: (): u32 {\n  held: [3]Bool = [true, true, true]\n  extra: u32 = none(held) ? 0 | 1\n  base: u32 = gate_legal(gate_initial(), gate_initial_data(), .Go) ? 42 | 7\n  base + extra\n}\n", ""},
		// Beside a value and beside a record, which a call does not fit.
		{"quantifier-in-a-guard-beside-a-value", "count: u32 = 7\n", []string{"count"},
			"Gate: protocol = {\n  data { acks: [3]Bool }\n  init { acks: [3]Bool{ true, true, true } }\n  initial Idle\n  go: Idle -> Idle when count(data.acks) >= u32(2)\n}\nrun: (): u32 {\n  base: u32 = gate_legal(gate_initial(), gate_initial_data(), .Go) ? 42 | 7\n  base + count - 7\n}\n", ""},
		{"quantifier-in-a-guard-beside-a-record", "count: type = struct { v: u32 }\n", []string{"count"},
			"Gate: protocol = {\n  data { acks: [3]Bool }\n  init { acks: [3]Bool{ true, true, true } }\n  initial Idle\n  go: Idle -> Idle when count(data.acks) >= u32(2)\n}\nrun: (): u32 {\n  w: count = count { v: 0 }\n  base: u32 = gate_legal(gate_initial(), gate_initial_data(), .Go) ? 42 | 7\n  base + w.v\n}\n", ""},
		// In an effect, and in a side of a liveness property.
		{"quantifier-count-in-an-effect-beside-a-function", "count: (a: [3]Bool): u32 = u32(0)\n", []string{"count"},
			"Gate: protocol = {\n  data { acks: [3]Bool, n: u32, ok: Bool }\n  init { acks: [3]Bool{ true, true, true }, n: u32(0), ok: false }\n  initial Idle\n  tally: Idle -> Idle then { data.n = count(data.acks) }\n}\nrun: (): u32 {\n  held: [3]Bool = [true, true, true]\n  store: [1]GateData\n  cells: [*]GateData = span(&store)\n  cells[0] = gate_initial_data()\n  s: GateState = gate_initial()\n  s = gate_next(s, cells, .Tally)\n  base: u32 = cells[0].n == 3 ? 42 | 7\n  base + count(held)\n}\n", ""},
		{"quantifier-any-in-an-effect-beside-a-function", "any: (a: [3]Bool): Bool = false\n", []string{"any"},
			"Gate: protocol = {\n  data { acks: [3]Bool, n: u32, ok: Bool }\n  init { acks: [3]Bool{ true, true, true }, n: u32(0), ok: false }\n  initial Idle\n  tally: Idle -> Idle then { data.ok = any(data.acks) }\n}\nrun: (): u32 {\n  held: [3]Bool = [true, true, true]\n  extra: u32 = any(held) ? 1 | 0\n  store: [1]GateData\n  cells: [*]GateData = span(&store)\n  cells[0] = gate_initial_data()\n  s: GateState = gate_initial()\n  s = gate_next(s, cells, .Tally)\n  base: u32 = cells[0].ok ? 42 | 7\n  base + extra\n}\n", ""},
		{"quantifier-in-a-liveness-side-beside-a-function", "count: (a: [3]Bool): u32 = u32(0)\n", []string{"count"},
			"Gate: protocol = {\n  data { acks: [3]Bool }\n  init { acks: [3]Bool{ true, true, true } }\n  initial Idle\n  go: Idle -> Idle\n  fair go\n  eventually Idle -> count(data.acks) >= u32(2)\n}\nrun: (): u32 {\n  held: [3]Bool = [true, true, true]\n  base: u32 = gate_live1_to(gate_initial(), gate_initial_data()) ? 42 | 7\n  base + count(held)\n}\n", ""},
		// The second argument of the two-argument form names a Bool field of
		// the element: a field's label.
		{"quantifier-field-beside-a-value", "acked: u32 = 7\n", []string{"acked"},
			"Peer: type = struct { acked: Bool }\nGate: protocol = {\n  data { peers: [3]Peer }\n  init { peers: [3]Peer{ Peer { acked: true }, Peer { acked: true }, Peer { acked: true } } }\n  initial Idle\n  go: Idle -> Idle when any(data.peers, acked)\n}\nrun: (): u32 {\n  base: u32 = gate_legal(gate_initial(), gate_initial_data(), .Go) ? 42 | 7\n  base + acked - 7\n}\n", ""},
		{"quantifier-field-beside-a-function", "acked: (): u32 = 7\n", []string{"acked"},
			"Peer: type = struct { acked: Bool }\nGate: protocol = {\n  data { peers: [3]Peer }\n  init { peers: [3]Peer{ Peer { acked: true }, Peer { acked: true }, Peer { acked: true } } }\n  initial Idle\n  go: Idle -> Idle when any(data.peers, acked)\n}\nrun: (): u32 {\n  base: u32 = gate_legal(gate_initial(), gate_initial_data(), .Go) ? 42 | 7\n  base + acked() - 7\n}\n", ""},
	}
}

// ownTextQuantifierShapes are programs of more than one package in which
// one package declares something under the spelling of a quantifier form
// and ANOTHER holds a protocol that reads the form in a guard, in an
// effect and in a side of a liveness property: the spelling of the
// member is @M@. Each is accepted.
func ownTextQuantifierShapes(form string) map[string]map[string]string {
	read := map[string]string{
		"count": "count(data.acks) >= u32(2)", "all": "all(data.acks)", "any": "any(data.acks)", "none": "!none(data.acks)",
	}[form]
	protocol := "Gate: protocol = {\n  data { acks: [3]Bool, ok: Bool }\n  init { acks: [3]Bool{ true, true, true }, ok: false }\n  initial Idle\n" +
		"  go: Idle -> Idle when " + read + " then { data.ok = " + read + " }\n  fair go\n  eventually Idle -> " + read + "\n}\n"
	const run = "run: (): u32 = gate_legal(gate_initial(), gate_initial_data(), .Go) ? 42 | 7\n"
	module := "module " + ownTextPath + "\noak 0.1.0\n"
	library := "package p\n\n" + protocol + "pub " + run
	imports := func(pkg string) string { return "import(\"" + ownTextPath + "/" + pkg + "\")\n\n" }
	indented := func(text string) string {
		var out []string
		for _, line := range strings.Split(strings.TrimSuffix(text, "\n"), "\n") {
			out = append(out, "  "+line)
		}
		return strings.Join(out, "\n") + "\n"
	}
	return map[string]map[string]string{
		// A root that declares a value and a function under the
		// spelling, beside a package with the protocol.
		"root-value-beside-a-package": {
			"oak.mod": module, "p/p.oak": library,
			"main.oak": "package main\n\n" + imports("p") + "@M@: u32 = 7\nmain: (): i32 = i32_bits_u32(p.run() + @M@ - 7)\n",
		},
		"root-function-beside-a-package": {
			"oak.mod": module, "p/p.oak": library,
			"main.oak": "package main\n\n" + imports("p") + "@M@: (x: u32): u32 = x\nmain: (): i32 = i32_bits_u32(p.run() + @M@(7) - 7)\n",
		},
		// The protocol in a module declared inside the root's file.
		"root-value-beside-a-nested-module": {
			"oak.mod":  module,
			"main.oak": "package main\n\n@M@: u32 = 7\n\nmodule m {\n" + indented(protocol) + indented("pub "+run) + "}\n\nmain: (): i32 = i32_bits_u32(m.run() + @M@ - 7)\n",
		},
		// The protocol two imports away from the root.
		"root-value-two-imports-away": {
			"oak.mod": module, "p/p.oak": library,
			"q/q.oak":  "package q\n\n" + imports("p") + "pub run: (): u32 = p.run()\n",
			"main.oak": "package main\n\n" + imports("q") + "@M@: u32 = 7\nmain: (): i32 = i32_bits_u32(q.run() + @M@ - 7)\n",
		},
		// A package that is not the root declares the value; another
		// holds the protocol.
		"package-value-beside-another-package": {
			"oak.mod": module, "p/p.oak": library,
			"q/q.oak":  "package q\n\n" + imports("p") + "@M@: u32 = 7\npub run: (): u32 = p.run() + @M@ - 7\n",
			"main.oak": "package main\n\n" + imports("q") + "main: (): i32 = i32_bits_u32(q.run())\n",
		},
	}
}

// TestAQuantifierFormOfAProtocolIsNoDeclaration holds the quantifier
// forms of a protocol's line in a package (library request D103). The
// lowering of a protocol reads a call of `count`, `all`, `any` or `none`
// in a guard, in an effect and in a side of a liveness property by the
// callee's spelling, whatever the program declares under it, and writes a
// call of a function it projects in its place (quantifierForms); in the
// two-argument form the second argument names a Bool field of the
// element. Neither is a name in scope. The walk that gives a package's
// declarations their internal names took both for names: beside a
// function `count` of the package the guard
// `count(data.acks) >= u32(2)` called that function, and the program
// built to another value than the same text in one file, on every lane;
// beside a value or a type of the spelling it was refused; and beside a
// declaration of the root every other package's form stepped aside for
// it and named nothing. Both keep their spelling
// (compiler/unscoped_names.go).
//
// A row is accepted in each of the five placements and its program gives
// 42 there, which the interpreter says: the reading that calls the
// function is accepted too, and gives 7. A shape is a program of more
// than one package, checked with the declaration under each form's
// spelling and under a name nothing else spells.
func TestAQuantifierFormOfAProtocolIsNoDeclaration(t *testing.T) {
	rows := ownTextQuantifierRows()
	for _, row := range rows {
		for _, placement := range ownTextPlacements() {
			dir := t.TempDir()
			for name, text := range ownTextModule(placement, row) {
				path := filepath.Join(dir, filepath.FromSlash(name))
				if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			if verdict := ownTextCheck(dir); verdict != "ok" {
				t.Errorf("%s, %s: %s\n\tand the same text as one file is accepted", row.name, placement, verdict)
				continue
			}
			if value := interpretCheckedCompilation(t, New().WithPackageDir(dir)); value != 42 {
				t.Errorf("%s, %s: the program gives %d, and the same text as one file gives 42", row.name, placement, value)
			}
		}
	}
	t.Logf("%d rows in %d placements: each accepted, and 42", len(rows), len(ownTextPlacements()))
	for _, form := range []string{"count", "all", "any", "none"} {
		ownTextShapesAccepted(t, ownTextQuantifierShapes(form), form)
	}
}
