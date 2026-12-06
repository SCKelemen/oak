// Package checkedagain generates the programs of the table of the check a
// build makes again after a rewrite (docs/spec/90-backend.md section 16a).
//
// A build rewrites the program after it is checked and then checks it
// again, with another checker. The first check has changed the tree by
// then: a generic refinement has left it for its instances, a layout query
// and a reinterpreted view stand in it without their types, an untyped
// list literal carries the type its position gave it, and instances are
// named by the symbols the checker chose. What the tree no longer says the
// second checker is told (typechecker/checked_program.go), and what the
// first check wrote into the tree the second reads as the first did. Where
// either failed, a program `oak vet` accepts stopped every build with the
// compiler's own failure as soon as one rewrite fired anywhere in it, and
// the standard library holds identities that a rule rewrites, so importing
// it was enough.
//
// A row is one program and, beside it, its twin: the same program with
// the form written out, a generic declaration without its parameter, a
// list literal as an array and a span of it, a constructor under its
// type. A row states one kind of handing-on (a value or a type parameter
// handed to a refinement, a record, a length, a sum, a function), at one
// place an instance stands, with one rewrite. The program and its twin
// are accepted by `oak vet` and by the check a build makes, which the
// test of this package holds, and main is written to return 42 in both:
// the cases of the corpus hold that value on the lanes that build
// (regressions/cases/post-review, d104). The last rows state, as
// programs, the forms the first check leaves in the tree: no program may
// write them, and each is refused where it is written.
package checkedagain

import (
	"fmt"
	"strings"
)

// Gives is what main returns in every row but those of a layout place,
// which return the sum of the layout answers.
const Gives = 42

// Row is one program of the table.
type Row struct {
	// Name is Kind, Place and Rewrite joined by dots.
	Name string
	// Kind is the form the program holds.
	Kind string
	// Place is where the instance stands, or the form is used.
	Place string
	// Rewrite is the rewrite that makes the build check the program
	// again: none, an identity of integers or of Bools in the function
	// that holds the form or in another, or library, where the program
	// imports the standard library and writes no identity of its own
	// (the library holds identities; the forms a build refused have such
	// a row).
	Rewrite string
	// Source is the program.
	Source string
	// Twin is the same program with the form written out. A row that is
	// no program has none.
	Twin string
	// Layout says that main returns layout answers and not Gives.
	Layout bool
	// Refused is the code the program is refused with, for a row that
	// states a form only a check writes.
	Refused string
	// Package and TwinPackage are the one file of the package the program
	// and its twin import, for a row at the place package. Such a row is
	// a module of two packages: Source and Twin are the file of its root,
	// and the package stands in the directory Imported under it.
	Package, TwinPackage string
}

// A row at the place package is a module whose root imports one package.
const (
	// Module is the path of the module.
	Module = "example.com/held"
	// Imported is the name of the package and of its directory, and of
	// the module of the file at the place module.
	Imported = "lib"
)

// Rewrites lists the rewrites of a row, in the order of the table.
var Rewrites = []string{"none", "integer-same", "integer-other", "bool-same", "bool-other", "library"}

// kind is one form: its declarations as the program and as the twin
// write them, and how a place holds it.
type kind struct {
	name             string
	decls, twinDecls string
	// swaps turn the program's text into the twin's, in order.
	swaps [][2]string
	// An instance of a generic type: its spelling, the stores that fill
	// one at a place, and the value read back from it, which is 16.
	instance string
	fill     func(place string) []string
	read     func(place string) string
	// field is a field for offset_of, of a record.
	field string
	// initial is the initializer of an instance that has no zero value.
	initial string
	// A form that is one use: the statements and the value, which is 16.
	statements []string
	value      string
	use        string
	// library says that the form has a row whose only rewrite is the
	// standard library's: the forms a build refused.
	library bool
}

const (
	under   = "Under[L: u8]: type = u64 where value != L\n"
	under41 = "Under41: type = u64 where value != 41\n"
	table   = under + "Table[M: u8]: type = struct { slot: Under[M], n: u8 }\n"
	table41 = under41 + "Table41: type = struct { slot: Under41, n: u8 }\n"
	indexed = "Expr[T]: type =\n  | Int: i64   => Expr[i64]\n  | Flag: Bool => Expr[Bool]\n"
	pairs   = "Pair: type = struct { lo: u32, hi: u32 }\n"
)

var tableSwaps = [][2]string{{"Table[41]", "Table41"}, {"Under[41]", "Under41"}}

func with(first [][2]string, more ...[2]string) [][2]string {
	return append(append([][2]string{}, first...), more...)
}

var kinds = []kind{
	// A record's value parameter handed on to a generic refinement.
	{
		library: true,
		name:    "record-to-refinement", decls: table, twinDecls: table41, swaps: tableSwaps,
		instance: "Table[41]", field: "n",
		fill: func(p string) []string { return []string{p + ".slot = Under[41](7)", p + ".n = 9"} },
		read: func(p string) string { return "u32(" + p + ".n) + u32_trunc_u64(u64(" + p + ".slot))" },
	},
	// The same, and nothing constructs the refinement: the first check
	// makes the instance where the record is instantiated and declares it
	// below everything else, so a type that names the record stands
	// above the declaration of the instance in the tree a build checks
	// again.
	{
		library: true,
		name:    "record-to-refinement-never-constructed", decls: table, twinDecls: table41, swaps: tableSwaps,
		instance: "Table[41]", field: "n",
		fill: func(p string) []string { return []string{p + ".n = 16"} },
		read: func(p string) string { return "u32(" + p + ".n) + u32_trunc_u64(u64(" + p + ".slot))" },
	},
	// The same, the instance made by a literal of the template: the
	// checker writes the instance's symbol where the template's name stood.
	{
		library: true,
		name:    "record-to-refinement-by-literal", decls: table, twinDecls: table41,
		swaps:    with(tableSwaps, [2]string{"Table {", "Table41 {"}),
		instance: "Table[41]", field: "n", initial: "Table { slot: Under[41](7), n: 9 }",
		read: func(p string) string { return "u32(" + p + ".n) + u32_trunc_u64(u64(" + p + ".slot))" },
	},
	// Two levels: a record hands its parameter to a record that hands it
	// to a generic refinement.
	{
		library:   true,
		name:      "record-to-record-to-refinement",
		decls:     table + "Wrap[K: u8]: type = struct { inner: Table[K], k: u8 }\n",
		twinDecls: table41 + "Wrap41: type = struct { inner: Table41, k: u8 }\n",
		swaps:     with([][2]string{{"Wrap[41]", "Wrap41"}}, tableSwaps...),
		instance:  "Wrap[41]", field: "k",
		fill: func(p string) []string { return []string{p + ".inner.slot = Under[41](7)", p + ".inner.n = 9"} },
		read: func(p string) string {
			return "u32(" + p + ".inner.n) + u32_trunc_u64(u64(" + p + ".inner.slot))"
		},
	},
	// A generic refinement applied to a literal where it is used.
	{
		name: "refinement-alone", decls: under, twinDecls: under41, swaps: [][2]string{{"Under[41]", "Under41"}},
		instance: "Under[41]",
		fill:     func(p string) []string { return []string{p + " = Under[41](16)"} },
		read:     func(p string) string { return "u32_trunc_u64(u64(" + p + "))" },
	},
	// A record's value parameter handed on to another generic record,
	// which hands it to a length.
	{
		name:      "record-to-record",
		decls:     "Ring[N: u8]: type = struct { buf: [N]u8, k: u8 }\nOuter[K: u8]: type = struct { inner: Ring[K], n: u8 }\n",
		twinDecls: "Ring3: type = struct { buf: [3]u8, k: u8 }\nOuter3: type = struct { inner: Ring3, n: u8 }\n",
		swaps:     [][2]string{{"Outer[3]", "Outer3"}, {"Ring[3]", "Ring3"}},
		instance:  "Outer[3]", field: "n",
		fill: func(p string) []string { return []string{p + ".inner.buf[2] = 7", p + ".n = 9"} },
		read: func(p string) string { return "u32(" + p + ".n) + u32(" + p + ".inner.buf[2])" },
	},
	// A record's value parameter handed on to an array's length.
	{
		name:      "record-to-length",
		decls:     "Buf[N: u8]: type = struct { data: [N]u8, n: u8 }\n",
		twinDecls: "Buf3: type = struct { data: [3]u8, n: u8 }\n",
		swaps:     [][2]string{{"Buf[3]", "Buf3"}},
		instance:  "Buf[3]", field: "n",
		fill: func(p string) []string { return []string{p + ".data[2] = 7", p + ".n = 9"} },
		read: func(p string) string { return "u32(" + p + ".n) + u32(" + p + ".data[2])" },
	},
	// A value parameter handed on to a parameter of a narrower kind.
	{
		name:      "value-to-narrower-kind",
		decls:     "Narrow[N: u8]: type = struct { d: [N]u8, k: u8 }\nWide[M: u16]: type = struct { inner: Narrow[M], n: u8 }\n",
		twinDecls: "Narrow3: type = struct { d: [3]u8, k: u8 }\nWide3: type = struct { inner: Narrow3, n: u8 }\n",
		swaps:     [][2]string{{"Wide[3]", "Wide3"}, {"Narrow[3]", "Narrow3"}},
		instance:  "Wide[3]", field: "n",
		fill: func(p string) []string { return []string{p + ".inner.d[2] = 7", p + ".n = 9"} },
		read: func(p string) string { return "u32(" + p + ".n) + u32(" + p + ".inner.d[2])" },
	},
	// A record's type parameter handed on to a field.
	{
		name:      "record-type-parameter",
		decls:     "Pair[T]: type = struct { a: T, n: u8 }\n",
		twinDecls: "PairU64: type = struct { a: u64, n: u8 }\n",
		swaps:     [][2]string{{"Pair[u64]", "PairU64"}},
		instance:  "Pair[u64]", field: "n",
		fill: func(p string) []string { return []string{p + ".a = 7", p + ".n = 9"} },
		read: func(p string) string { return "u32(" + p + ".n) + u32_trunc_u64(" + p + ".a)" },
	},
	// A record's type parameter handed on to another generic record.
	{
		name:      "record-type-parameter-to-record",
		decls:     "Pair[T]: type = struct { a: T, n: u8 }\nBox[T]: type = struct { inner: Pair[T], k: u8 }\n",
		twinDecls: "PairU64: type = struct { a: u64, n: u8 }\nBoxU64: type = struct { inner: PairU64, k: u8 }\n",
		swaps:     [][2]string{{"Box[u64]", "BoxU64"}, {"Pair[u64]", "PairU64"}},
		instance:  "Box[u64]", field: "k",
		fill: func(p string) []string { return []string{p + ".inner.a = 7", p + ".inner.n = 9"} },
		read: func(p string) string { return "u32(" + p + ".inner.n) + u32_trunc_u64(" + p + ".inner.a)" },
	},
	// A record's type parameter handed on to a generic sum.
	{
		name:      "record-type-parameter-to-sum",
		decls:     "Maybe[T]: type = Some: T | None\nHold[T]: type = struct { m: Maybe[T], n: u8 }\n",
		twinDecls: "MaybeU64: type = Some: u64 | None\nHoldU64: type = struct { m: MaybeU64, n: u8 }\n",
		swaps:     [][2]string{{"Hold[u64]", "HoldU64"}, {"Maybe[u64]", "MaybeU64"}, {"Hold {", "HoldU64 {"}},
		instance:  "Hold[u64]", field: "n", initial: "Hold { m: .Some(7), n: 9 }",
		read: func(p string) string {
			return "u32(" + p + ".n) + (" + p + ".m ? | .Some(v) => u32_trunc_u64(v) | .None => 0)"
		},
	},
	// An instance of a generic sum.
	{
		name:      "sum-type-parameter",
		decls:     "Maybe[T]: type = Some: T | None\n",
		twinDecls: "MaybeU64: type = Some: u64 | None\n",
		swaps:     [][2]string{{"Maybe[u64]", "MaybeU64"}},
		instance:  "Maybe[u64]", initial: ".Some(16)",
		read: func(p string) string { return "(" + p + " ? | .Some(v) => u32_trunc_u64(v) | .None => 0)" },
	},
	// Generic functions: the value parameter handed on to a refinement, a
	// record, a length and a function, and a type parameter handed on.
	{
		name:      "function-to-refinement",
		decls:     under + "make[N: u8]: (v: u64): Under[N] = Under[N](v)\n",
		twinDecls: under41 + "make41: (v: u64): Under41 = Under41(v)\n",
		swaps:     [][2]string{{"make[41]", "make41"}, {"Under[41]", "Under41"}},
		use:       "call", statements: []string{"t: Under[41] = make[41](16)"}, value: "u32_trunc_u64(u64(t))",
	},
	{
		name:      "function-to-record",
		decls:     "Buf[N: u8]: type = struct { data: [N]u8, n: u8 }\npick[N: u8]: (t: Buf[N]): u8 = t.data[2]\n",
		twinDecls: "Buf3: type = struct { data: [3]u8, n: u8 }\npick3: (t: Buf3): u8 = t.data[2]\n",
		swaps:     [][2]string{{"pick[3]", "pick3"}, {"Buf[3]", "Buf3"}},
		use:       "call", statements: []string{"t: Buf[3]", "t.data[2] = 16"}, value: "u32(pick[3](t))",
	},
	{
		name:      "function-to-record-inferred",
		decls:     "Buf[N: u8]: type = struct { data: [N]u8, n: u8 }\npick[N: u8]: (t: Buf[N]): u8 = t.data[2]\n",
		twinDecls: "Buf3: type = struct { data: [3]u8, n: u8 }\npick: (t: Buf3): u8 = t.data[2]\n",
		swaps:     [][2]string{{"Buf[3]", "Buf3"}},
		use:       "call", statements: []string{"t: Buf[3]", "t.data[2] = 16"}, value: "u32(pick(t))",
	},
	{
		library:   true,
		name:      "function-to-record-to-refinement",
		decls:     table + "slot_of[N: u8]: (t: Table[N]): u64 = u64(t.slot)\n",
		twinDecls: table41 + "slot_of41: (t: Table41): u64 = u64(t.slot)\n",
		swaps:     with([][2]string{{"slot_of[41]", "slot_of41"}}, tableSwaps...),
		use:       "call", statements: []string{"t: Table[41]", "t.slot = Under[41](16)"}, value: "u32_trunc_u64(slot_of[41](t))",
	},
	{
		name:      "function-to-length",
		decls:     "head[N: u32]: (v: [N]u32): u32 = v[0]\n",
		twinDecls: "head3: (v: [3]u32): u32 = v[0]\n",
		swaps:     [][2]string{{"head[3]", "head3"}},
		use:       "call", statements: []string{"a: [3]u32", "a[0] = 16"}, value: "head[3](a)",
	},
	{
		name:      "function-to-function",
		decls:     under + "make[N: u8]: (v: u64): Under[N] = Under[N](v)\nouter[N: u8]: (v: u64): Under[N] = make[N](v)\n",
		twinDecls: under41 + "make41: (v: u64): Under41 = Under41(v)\nouter41: (v: u64): Under41 = make41(v)\n",
		swaps:     [][2]string{{"outer[41]", "outer41"}, {"Under[41]", "Under41"}},
		use:       "call", statements: []string{"t: Under[41] = outer[41](16)"}, value: "u32_trunc_u64(u64(t))",
	},
	{
		name:      "function-type-parameter",
		decls:     "same[T]: (x: T): T = x\n",
		twinDecls: "same_u64: (x: u64): u64 = x\n",
		swaps:     [][2]string{{"same[u64]", "same_u64"}},
		use:       "call", statements: []string{"t: u64 = same[u64](16)"}, value: "u32_trunc_u64(t)",
	},
	{
		name:      "function-type-parameter-to-record",
		decls:     "Pair[T]: type = struct { a: T, n: u8 }\nfirst_of[T]: (p: Pair[T]): T = p.a\n",
		twinDecls: "PairU64: type = struct { a: u64, n: u8 }\nfirst_of_u64: (p: PairU64): u64 = p.a\n",
		swaps:     [][2]string{{"first_of[u64]", "first_of_u64"}, {"Pair[u64]", "PairU64"}},
		use:       "call", statements: []string{"p: Pair[u64]", "p.a = 16"}, value: "u32_trunc_u64(first_of[u64](p))",
	},
	{
		name:      "function-asks-the-size-of-its-parameter",
		decls:     "width[T]: (x: T): u32 = size_of[T]()\n",
		twinDecls: "width_u64: (x: u64): u32 = size_of[u64]()\nwidth_u8: (x: u8): u32 = size_of[u8]()\n",
		swaps:     [][2]string{{"width[u64]", "width_u64"}, {"width[u8]", "width_u8"}},
		use:       "call", value: "width[u64](1) + width[u8](1) + u32(7)",
	},
	{
		name:  "function-declared-in-a-body",
		swaps: [][2]string{{"twice[T]: (x: T): T = x", "twice: (x: u64): u64 = x"}, {"twice[u64]", "twice"}},
		use:   "call", statements: []string{"twice[T]: (x: T): T = x", "t: u64 = twice[u64](16)"}, value: "u32_trunc_u64(t)",
	},
	// A list literal where a span is expected: the first check stamps the
	// span's type on the literal, which no program can write.
	{
		library: true,
		name:    "list-under-a-span",
		swaps:   [][2]string{{"t: [*]u8 = [7, 9, 0]", "a: [3]u8 = [7, 9, 0]\n  t: [*]u8 = span(&a)"}},
		use:     "binding", statements: []string{"t: [*]u8 = [7, 9, 0]", "t[2] = t[0] + t[1]"}, value: "u32(t[2])",
	},
	{
		library:   true,
		name:      "list-under-a-span",
		decls:     put,
		twinDecls: put,
		swaps:     [][2]string{{"x := put([7, 0, 9])", "a: [3]u8 = [7, 0, 9]\n  x := put(span(&a))"}},
		use:       "argument", statements: []string{"x := put([7, 0, 9])"}, value: "u32(x)",
	},
	// A constructor written without its type, of a sum whose variants
	// state the instance: the copy a build checks again holds the
	// instances written out as declarations, and the constructor names a
	// variant of each.
	{
		library: true,
		name:    "constructor-without-its-type", decls: indexed, twinDecls: indexed,
		swaps: [][2]string{{"x := .Int(16)", "x: Expr[i64] = .Int(16)"}},
		use:   "one-instance", statements: []string{"x := .Int(16)", "a: u32 = x ? | .Int(n) => (n == 16 ? 16 | 7)"}, value: "a",
	},
	{
		library: true,
		name:    "constructor-without-its-type", decls: indexed, twinDecls: indexed,
		swaps: [][2]string{{"x := .Int(16)", "x: Expr[i64] = .Int(16)"}, {"y := .Flag(true)", "y: Expr[Bool] = .Flag(true)"}},
		use:   "two-instances",
		statements: []string{
			"x := .Int(16)", "y := .Flag(true)",
			"a: u32 = x ? | .Int(n) => (n == 16 ? 14 | 7)",
			"b: u32 = y ? | .Flag(f) => (f ? 2 | 9)",
		},
		value: "a + b",
	},
	// A view of records as their scalars: the first check respells the
	// call without its type.
	{
		library: true,
		name:    "scalar-view-of-records", decls: pairs,
		swaps: [][2]string{
			{"pairs: [2]Pair = [Pair { lo: 1, hi: 2 }, Pair { lo: 6, hi: 7 }]", "flat: [4]u32 = [1, 2, 6, 7]"},
			{"words: []u32 = view_as[u32](view(&pairs))", "words: []u32 = view(&flat)"},
		},
		use: "view",
		statements: []string{
			"pairs: [2]Pair = [Pair { lo: 1, hi: 2 }, Pair { lo: 6, hi: 7 }]",
			"words: []u32 = view_as[u32](view(&pairs))",
		},
		value: "words[0] + words[1] + words[2] + words[3]",
	},
	{
		library: true,
		name:    "scalar-view-of-records", decls: pairs,
		swaps: [][2]string{
			{"pairs: [2]Pair = [Pair { lo: 1, hi: 2 }, Pair { lo: 6, hi: 0 }]", "flat: [4]u32 = [1, 2, 6, 0]"},
			{"words: [*]u32 = span_as[u32](span(&pairs))", "words: [*]u32 = span(&flat)"},
		},
		use: "span",
		statements: []string{
			"pairs: [2]Pair = [Pair { lo: 1, hi: 2 }, Pair { lo: 6, hi: 0 }]",
			"words: [*]u32 = span_as[u32](span(&pairs))",
			"words[3] = 7",
		},
		value: "words[0] + words[1] + words[2] + words[3]",
	},
	// The three forms where a body is read another way: in an instance
	// of a generic function, whose body the first check reads once for
	// each instance and under the instance's own positions, and in a
	// function of a module of the file.
	{
		name:      "list-under-a-span",
		decls:     put + "tail_of[T]: (seed: T): u8 {\n  t: [*]u8 = [1, 2, 0]\n  t[2] = t[0] + t[1]\n  t[2] + put([2, 0, 3])\n}\n",
		twinDecls: put + "tail_of[T]: (seed: T): u8 {\n  a: [3]u8 = [1, 2, 0]\n  t: [*]u8 = span(&a)\n  t[2] = t[0] + t[1]\n  b: [3]u8 = [2, 0, 3]\n  t[2] + put(span(&b))\n}\n",
		use:       "in-a-generic-function", statements: []string{"x := tail_of[u8](1)", "y := tail_of[u16](1)"}, value: "u32(x) + u32(y)",
	},
	{
		name:      "list-under-a-span",
		decls:     moduleOf("pub " + put + "pub total: (): u32 {\n  t: [*]u8 = [1, 2, 0]\n  t[2] = t[0] + t[1]\n  u32(t[2]) + u32(put([7, 0, 6]))\n}\n"),
		twinDecls: moduleOf("pub " + put + "pub total: (): u32 {\n  a: [3]u8 = [1, 2, 0]\n  t: [*]u8 = span(&a)\n  t[2] = t[0] + t[1]\n  b: [3]u8 = [7, 0, 6]\n  u32(t[2]) + u32(put(span(&b)))\n}\n"),
		use:       "in-a-module", statements: []string{"x := " + Imported + ".total()"}, value: "x",
	},
	{
		name:      "constructor-without-its-type",
		decls:     indexed + "pick[T]: (seed: T): u32 {\n  x := .Int(16)\n  y := .Flag(true)\n" + arms("6") + "  a + b\n}\n",
		twinDecls: indexed + "pick[T]: (seed: T): u32 {\n  x: Expr[i64] = .Int(16)\n  y: Expr[Bool] = .Flag(true)\n" + arms("6") + "  a + b\n}\n",
		use:       "in-a-generic-function", statements: []string{"p := pick[u8](1)", "q := pick[u16](1)"}, value: "p + q",
	},
	{
		name:      "constructor-without-its-type",
		decls:     moduleOf("pub " + indexed + "pub pick: (): u32 {\n  x := .Int(16)\n  y := .Flag(true)\n" + arms("14") + "  a + b\n}\n"),
		twinDecls: moduleOf("pub " + indexed + "pub pick: (): u32 {\n  x: Expr[i64] = .Int(16)\n  y: Expr[Bool] = .Flag(true)\n" + arms("14") + "  a + b\n}\n"),
		use:       "in-a-module", statements: []string{"x := " + Imported + ".pick()"}, value: "x",
	},
	{
		name:      "scalar-view-of-records",
		decls:     pairs + "seen[T]: (seed: T): u32 {\n  pairs: [2]Pair = [Pair { lo: 1, hi: 2 }, Pair { lo: 2, hi: 3 }]\n  words: []u32 = view_as[u32](view(&pairs))\n  words[0] + words[1] + words[2] + words[3]\n}\n",
		twinDecls: "seen[T]: (seed: T): u32 {\n  flat: [4]u32 = [1, 2, 2, 3]\n  words: []u32 = view(&flat)\n  words[0] + words[1] + words[2] + words[3]\n}\n",
		use:       "in-a-generic-function", statements: []string{"p := seen[u8](1)", "q := seen[u16](1)"}, value: "p + q",
	},
	// The target of the view is the function's type parameter.
	{
		name:      "scalar-view-of-records",
		decls:     pairs + "first_of[T]: (seed: T): T {\n  pairs: [2]Pair = [Pair { lo: 16, hi: 2 }, Pair { lo: 6, hi: 7 }]\n  words: []T = view_as[T](view(&pairs))\n  words[0]\n}\n",
		twinDecls: "first_of: (seed: u32): u32 {\n  flat: [4]u32 = [16, 2, 6, 7]\n  words: []u32 = view(&flat)\n  words[0]\n}\n",
		swaps:     [][2]string{{"first_of[u32](1)", "first_of(1)"}},
		use:       "under-a-type-parameter", statements: []string{"p := first_of[u32](1)"}, value: "p",
	},
	{
		name:      "scalar-view-of-records",
		decls:     moduleOf("pub " + pairs + "pub seen: (): u32 {\n  pairs: [2]Pair = [Pair { lo: 1, hi: 2 }, Pair { lo: 6, hi: 7 }]\n  words: []u32 = view_as[u32](view(&pairs))\n  words[0] + words[1] + words[2] + words[3]\n}\n"),
		twinDecls: moduleOf("pub seen: (): u32 {\n  flat: [4]u32 = [1, 2, 6, 7]\n  words: []u32 = view(&flat)\n  words[0] + words[1] + words[2] + words[3]\n}\n"),
		use:       "in-a-module", statements: []string{"x := " + Imported + ".seen()"}, value: "x",
	},
}

// put stores into the span it is handed and gives what it stored.
const put = "put: (s: [*]u8): u8 {\n  s[1] = s[0] + s[2]\n  s[1]\n}\n"

// arms reads the two constructors of indexed bound as x and y: a is
// what the first gives, and b is 2.
func arms(first string) string {
	return "  a: u32 = x ? | .Int(n) => (n == 16 ? " + first + " | 7)\n  b: u32 = y ? | .Flag(f) => (f ? 2 | 9)\n"
}

// moduleOf is the declarations, each written with its pub, as the module
// of the file.
func moduleOf(declarations string) string {
	var out strings.Builder
	out.WriteString("module " + Imported + " {\n")
	for _, line := range strings.Split(strings.TrimSuffix(declarations, "\n"), "\n") {
		out.WriteString("  " + line + "\n")
	}
	out.WriteString("}\n")
	return out.String()
}

// held is what a place adds to a program: declarations before the
// function, the statements of the function, and the value it reads.
type held struct {
	before     string
	statements []string
	value      string
	layout     bool
}

// declare is the statements that declare a local of the instance and
// store into it.
func (k kind) declare(name string) []string {
	if k.initial != "" {
		return []string{name + ": " + k.instance + " = " + k.initial}
	}
	return append([]string{name + ": " + k.instance}, k.fill(name)...)
}

// places lists the places an instance of a generic type stands in, in
// the order of the table.
var places = []struct {
	name string
	hold func(k kind) (held, bool)
}{
	{"local", func(k kind) (held, bool) {
		return held{statements: k.declare("t"), value: k.read("t")}, true
	}},
	{"parameter", func(k kind) (held, bool) {
		return held{
			before:     "read: (t: " + k.instance + "): u32 = " + k.read("t") + "\n",
			statements: k.declare("t"), value: "read(t)",
		}, true
	}},
	{"result", func(k kind) (held, bool) {
		return held{
			before:     "make_one: (): " + k.instance + " {\n  " + strings.Join(k.declare("t"), "\n  ") + "\n  t\n}\n",
			statements: []string{"t := make_one()"}, value: k.read("t"),
		}, true
	}},
	{"global", func(k kind) (held, bool) {
		if k.initial != "" {
			return held{}, false
		}
		return held{before: "held: " + k.instance + "\n", statements: k.fill("held"), value: k.read("held")}, true
	}},
	{"field", func(k kind) (held, bool) {
		if k.initial != "" {
			return held{}, false
		}
		return held{
			before:     "Holder: type = struct { inner_at: " + k.instance + ", tail: u8 }\n",
			statements: append([]string{"h: Holder"}, k.fill("h.inner_at")...), value: k.read("h.inner_at"),
		}, true
	}},
	{"element", func(k kind) (held, bool) {
		if k.initial != "" {
			return held{}, false
		}
		return held{statements: append([]string{"a: [2]" + k.instance}, k.fill("a[1]")...), value: k.read("a[1]")}, true
	}},
	{"payload", func(k kind) (held, bool) {
		return held{
			before:     "Carry: type = Full: " + k.instance + " | Empty\n",
			statements: append(k.declare("t"), "c: Carry = .Full(t)"),
			value:      "(c ? | .Full(x) => " + k.read("x") + " | .Empty => 0)",
		}, true
	}},
	{"size-of", func(k kind) (held, bool) {
		terms := []string{"size_of[" + k.instance + "]()", "align_of[" + k.instance + "]()"}
		if k.field != "" {
			terms = append(terms, "offset_of["+k.instance+"]("+k.field+")")
		}
		return held{value: strings.Join(terms, " + "), layout: true}, true
	}},
	{"named-type", func(k kind) (held, bool) {
		return held{
			before: "Short: type = " + k.instance + "\n",
			value:  "size_of[Short]() + align_of[Short]()", layout: true,
		}, true
	}},
}

// function is the function that holds the form: it returns the value and
// what it is handed, 16 and 26.
func function(h held, rewrite string) string {
	var out strings.Builder
	out.WriteString("row: (cap: u32): u32 {\n")
	for _, statement := range h.statements {
		out.WriteString("  " + statement + "\n")
	}
	switch rewrite {
	case "integer-same":
		out.WriteString("  " + h.value + " + cap * u32(1)\n")
	case "bool-same":
		out.WriteString("  (cap >= 0 && true) ? " + h.value + " + cap | 0\n")
	default:
		out.WriteString("  " + h.value + " + cap\n")
	}
	out.WriteString("}\n")
	return out.String()
}

// body is the program below its declarations.
func body(h held, rewrite string) string {
	handed := "26"
	if h.layout {
		handed = "0"
	}
	call := "row(" + handed + ")"
	var out strings.Builder
	out.WriteString("\n")
	if h.before != "" {
		out.WriteString(h.before + "\n")
	}
	out.WriteString(function(h, rewrite) + "\n")
	switch rewrite {
	case "integer-other":
		out.WriteString("other: (x: u32): u32 = x * u32(1)\n\n")
		call = "row(other(" + handed + "))"
	case "bool-other":
		out.WriteString("other: (b: Bool): Bool = b && true\n\n")
	}
	if rewrite == "bool-other" {
		out.WriteString("main: (): i32 = other(true) ? i32_bits_u32(" + call + ") | 7\n")
	} else {
		out.WriteString("main: (): i32 = i32_bits_u32(" + call + ")\n")
	}
	return out.String()
}

// program is one row of a kind at a place.
func program(k kind, place string, h held, rewrite string) Row {
	text := body(h, rewrite)
	twin := text
	header, twinHeader := k.decls, k.twinDecls
	if place == "module" {
		// The declarations stand in a module of the file, and the
		// function names the instance from outside.
		wrap := func(decls string) string {
			var out strings.Builder
			out.WriteString("module " + Imported + " {\n")
			for _, line := range strings.Split(strings.TrimSuffix(decls, "\n"), "\n") {
				out.WriteString("  pub " + line + "\n")
			}
			out.WriteString("}\n")
			return out.String()
		}
		header, twinHeader = wrap(header), wrap(twinHeader)
	}
	for _, swap := range k.swaps {
		twin = strings.ReplaceAll(twin, swap[0], swap[1])
	}
	if place == "package" {
		// The declarations stand in a package of the module, and the
		// function of the root names the instance through the import.
		imported := func(decls string) string {
			var out strings.Builder
			out.WriteString("package " + Imported + "\n\n")
			for _, line := range strings.Split(strings.TrimSuffix(decls, "\n"), "\n") {
				out.WriteString("pub " + line + "\n")
			}
			return out.String()
		}
		root := func(below string) string {
			return "package main\n\nimport(\"" + Module + "/" + Imported + "\")\n" + below
		}
		return Row{
			Name: k.name + "." + place + "." + rewrite, Kind: k.name, Place: place, Rewrite: rewrite,
			Source: root(text), Twin: root(twin), Layout: h.layout,
			Package: imported(k.decls), TwinPackage: imported(k.twinDecls),
		}
	}
	whole := func(declarations, below string) string {
		text := strings.TrimLeft(declarations+below, "\n")
		if rewrite == "library" {
			text = "import(std)\n\n" + text
		}
		return text
	}
	return Row{
		Name: k.name + "." + place + "." + rewrite, Kind: k.name, Place: place, Rewrite: rewrite,
		Source: whole(header, text), Twin: whole(twinHeader, twin), Layout: h.layout,
	}
}

// inModule names the instance from outside the module, or the package,
// that declares it: both are named Imported.
func (k kind) inModule() kind {
	qualify := func(text string) string {
		for _, swap := range k.swaps {
			text = strings.ReplaceAll(text, swap[0], Imported+"."+swap[0])
		}
		return text
	}
	moved := k
	moved.instance = qualify(k.instance)
	if k.initial != "" {
		moved.initial = qualify(k.initial)
	}
	if k.fill != nil {
		moved.fill = func(p string) []string {
			stores := k.fill(p)
			for i := range stores {
				stores[i] = qualify(stores[i])
			}
			return stores
		}
	}
	moved.swaps = make([][2]string, len(k.swaps))
	for i, swap := range k.swaps {
		moved.swaps[i] = [2]string{Imported + "." + swap[0], Imported + "." + swap[1]}
	}
	return moved
}

// Rows returns the table, in a fixed order.
func Rows() []Row {
	var rows []Row
	for _, k := range kinds {
		for _, rewrite := range Rewrites {
			if rewrite == "library" && !k.library {
				continue
			}
			if k.use != "" {
				rows = append(rows, program(k, k.use, held{statements: k.statements, value: k.value}, rewrite))
				continue
			}
			for i, place := range places {
				// The library's row stands at one place of a kind: the
				// library is checked whole in each.
				if rewrite == "library" && i != 0 {
					continue
				}
				if h, stands := place.hold(k); stands {
					rows = append(rows, program(k, place.name, h, rewrite))
				}
			}
			if rewrite != "library" {
				moved := k.inModule()
				h, _ := places[0].hold(moved)
				rows = append(rows, program(moved, "module", h, rewrite))
				rows = append(rows, program(moved, "package", h, rewrite))
			}
		}
	}
	return append(rows, onlyAChecksWrites()...)
}

// onlyAChecksWrites states, as programs, the forms the first check leaves
// in the tree. No program may write them: a list literal under the type
// of a span is no form of the syntax, and a reinterpreted view takes its
// target type.
func onlyAChecksWrites() []Row {
	form := func(name, code, text string) Row {
		return Row{
			Name: name + ".written.none", Kind: name, Place: "written", Rewrite: "none",
			Source: text, Refused: code,
		}
	}
	return []Row{
		form("span-type-on-a-list", "OAK-P1002", fmt.Sprintf(
			"row: (cap: u32): u32 {\n  t: [*]u8 = [*]u8{ 7, 9, 0 }\n  u32(t[0]) + u32(t[1]) + cap\n}\n\nmain: (): i32 = i32_bits_u32(row(%d))\n", Gives-16)),
		form("view-without-its-type", "OAK-T0000", fmt.Sprintf(
			"%s\nrow: (cap: u32): u32 {\n  pairs: [2]Pair = [Pair { lo: 1, hi: 2 }, Pair { lo: 6, hi: 7 }]\n  words: []u32 = view_as(view(&pairs))\n  words[0] + words[1] + words[2] + words[3] + cap\n}\n\nmain: (): i32 = i32_bits_u32(row(%d))\n", pairs, Gives-16)),
	}
}
