// Package rootnames generates the modules that hold one rule of the module
// system (docs/spec/83-modules.md section 3.4): a declaration of the root
// package is the root's. What another package writes means a binding of
// its function, a declaration of its own, a name one of its imports
// binds or a builtin of the language, and never a declaration of the
// package that imports it; and what the text of the standard library
// writes means what the library declares, in every program that imports
// it.
//
// The program the checker reads is one flat tree, in which the members of
// the root stand under the names the program gave them (section 7). The
// elaborator gives an identifier of another package that is spelled like
// a member of the root an internal name, so that it means what its own
// package binds and nothing where it binds nothing. Two kinds of text
// were left out of that:
//
//   - a builtin's name: the name of a builtin type, and the callee of a
//     builtin's call, mean the language's in every package and keep
//     their spelling. The checker asks one question of the whole program
//     before it reads a builtin's call, whether the callee names a
//     refinement, and it reads a record literal, a variant and a pattern
//     by the declaration their name has: so a refinement of the root
//     under `u8` took `u8(x)` in every package of the program, and a
//     struct of the root under `u8` was what `u8 { v: 1 }` made there;
//   - the text of the spliced library (section 9), which no pass
//     elaborates: a type of the root under the name of a parameter or a
//     local of a library function was read as the type in the library's
//     own text.
//
// A row is one module of example.com/d94 and its twin, the same module
// with the root's declaration under a name of its own. What the other
// package means does not depend on what the root declares: the row is
// told what its twin is told, and gives what it gives.
package rootnames

import (
	"regexp"
	"sort"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/typechecker"
)

// Module is the path of the module every row stands in.
const Module = "example.com/d94"

// Manifest is the oak.mod of every row.
const Manifest = "module " + Module + "\noak 0.1.0\n"

// OwnName is the name the root's declaration has in a twin: one that no
// text of a row, of the library or of the language writes.
const OwnName = "Ownname"

// Row is one row of the table.
type Row struct {
	// Part is the part of the table the row belongs to. Name is the name
	// the root declares, Declared the kind of its declaration, Other the
	// package whose text writes the name, and Use what that text does
	// with it.
	Part, Name, Declared, Other, Use string
	// Files are the row's module and Twin the same module with the
	// root's declaration under OwnName.
	Files, Twin map[string]string
	// Alone is the root with its declaration and nothing else: where the
	// root is refused for the declaration itself, the row says nothing
	// about another package.
	Alone map[string]string
	// Emits are names the emitted C of the row's module holds where the
	// module is accepted: the names the compiler makes from the name the
	// program gave the root's declaration (ComposedName).
	Emits []string
}

// sampledNames are the names whose rows of the library's text the table
// runs where it is not asked for all of them: one of each kind of name
// the language means, and four of the names a library function binds.
var sampledNames = map[string]bool{
	"u8": true, "i64": true, "Bool": true,
	"len": true, "u8_trunc_u32": true, "abs": true,
	"Str": true, "c": true,
	"value": true, "item": true, "digits": true, "dst": true,
}

// sampledKinds are the kinds of declaration of that sample.
var sampledKinds = map[string]bool{"refinement-above": true, "struct": true, "binding": true, "generic-refinement": true}

// Sampled reports a row the table runs where it is not asked for every
// row of the library's text: every row of a package's text and of the
// root's own, and of the library's rows the ones of sampledNames under
// the kinds of sampledKinds. A row of the library checks the whole
// spliced text, and there are 846 of them.
func (r Row) Sampled() bool {
	switch r.Part {
	case LibraryBuiltin, LibraryBound:
		return sampledNames[r.Name] && sampledKinds[r.Declared]
	}
	return true
}

// Label is the row's name in the table.
func (r Row) Label() string {
	return strings.Join([]string{r.Part, r.Name, r.Declared, r.Other, r.Use}, "/")
}

// The parts of the table.
const (
	// BuiltinTypeName: the root declares a type or a binding under a builtin type's
	// name, and another package writes the name.
	BuiltinTypeName = "builtin-type-name"
	// CalledBuiltin: the root declares something under the name of a
	// builtin that is called by its name, and another package calls it.
	CalledBuiltin = "called-builtin"
	// BoundName: the root declares something under a name another
	// package binds or labels something of its own with.
	BoundName = "bound-name"
	// LibraryBuiltin: the root declares a type under a builtin's name
	// beside the standard library, whose text writes the name.
	LibraryBuiltin = "library-builtin"
	// LibraryBound: the root declares something under a name the text of
	// the standard library binds.
	LibraryBound = "library-bound-name"
	// RootOwnText: the root declares something under a builtin's name
	// and its own text writes the name. The twin says what the root's
	// text means by the name there: it declares the same thing under a
	// name of its own and writes that name where the root means its
	// declaration, and the builtin's where it means the builtin. A repair
	// that gives the root's declaration another name in the flat program
	// keeps every row of this part as it is.
	RootOwnText = "root-own-text"
	// PackageOwnText: the rows of the root's own text, written in a
	// package the root imports: the package declares something under a
	// builtin's name and its own text writes the name. The twin says
	// what one file means by the name there. A package's files are read
	// by the module pass before the checker reads them, and one file by
	// the checker alone: a row of this part that is not its twin's is a
	// place where the two read a package's own text differently
	// (library request D103). The table counts those rows and does not
	// hold them: keeping the root's declarations to the root does not
	// move what a package means by its own.
	PackageOwnText = "package-own-text"
	// ComposedName: the root declares a type under a name the language
	// means, and its own text puts the type where the compiler makes a
	// name from a type's name: the symbol of an instance of a generic
	// type or function, a derived helper's, a codec's, a method's, the
	// path of an instance of a generic package; where a type's name is
	// data of the program, the text a derived formatter writes; and where
	// the corpus writes a type's name and the uses of RootOwnText do not
	// (renamedUses). The twin declares the type under a name of its own.
	// A made name is made from the name the program gave (Row.Emits), as
	// it was before the root's declaration took an internal spelling in
	// the flat program; and where the argument is a type of the root
	// under a builtin type's name, which only an inferred argument can
	// be, the instance has a name the instance at the builtin type never
	// has.
	ComposedName = "composed-name"
)

// declaration is one kind of declaration of the root, with %N where its
// name stands, %B where the type a refinement is made of stands, %F where
// the type of a record's field stands and %P where the type of a
// variant's payload stands.
type declaration struct {
	kind, text string
	// guard says the declaration is one of the refinements that differ
	// from the first by their guard alone.
	guard bool
	// refinement says a call of the name constructs the declaration in
	// the package that declares it (docs/spec/20-types.md section 12),
	// and function that a call of the name calls it.
	refinement, function bool
}

// typeDeclarations are the kinds of type the root declares: a refinement
// with each of three guards, a type that is another type, a struct and a
// sum type. The literals the rows write are 7, 1.5 and true: the first
// guard takes 7, the second refuses it, and the third takes every value
// of its base.
var typeDeclarations = []declaration{
	{kind: "refinement-above", text: "%N: type = %B where value > 5", refinement: true},
	{kind: "refinement-below", text: "%N: type = %B where value < 5", guard: true, refinement: true},
	{kind: "refinement-of-all", text: "%N: type = %B where value >= 0", guard: true, refinement: true},
	{kind: "another-type", text: "%N: type = %B"},
	{kind: "struct", text: "%N: type = struct { v: %F }"},
	{kind: "sum", text: "%N: type = Left: %P | Right: %P"},
}

// valueDeclarations are a binding and a function of the root.
var valueDeclarations = []declaration{
	{kind: "binding", text: "%N: u32 = 7"},
	{kind: "function", text: "%N: (x: u32): u32 = x + 1", function: true},
}

// everyDeclaration lists the type declarations and the value declarations.
func everyDeclaration() []declaration {
	return append(append([]declaration{}, typeDeclarations...), valueDeclarations...)
}

// parts are the types a declaration of a row is made of: of a refinement,
// of a record's field and of a variant's payload, with a literal of the
// field's type. None is the name the row's root declares, so that the
// declaration names no type of its own name, and a row's twin is made of
// the same.
type parts struct{ base, field, fieldLiteral, payload string }

func partsFor(name string) parts {
	made := parts{base: "u64", field: "Bool", fieldLiteral: "true", payload: "u32"}
	switch name {
	case "u64":
		made.base = "u32"
	case "Bool":
		made.field, made.fieldLiteral = "u8", "42"
	case "u32":
		made.payload = "u16"
	}
	return made
}

func (made parts) write(text string) string {
	return strings.NewReplacer("%B", made.base, "%FL", made.fieldLiteral, "%F", made.field, "%P", made.payload).Replace(text)
}

// declare writes a declaration under a name, made of the parts given.
func (d declaration) declare(name string, made parts) string {
	return made.write(strings.ReplaceAll(d.text, "%N", name)) + "\n"
}

// builtin is a builtin type and what the table writes of it.
type builtin struct {
	name string
	// literal is a literal of the type, "" where the table writes none.
	literal string
	// narrower is a type whose values name(w) converts, with a literal
	// of it; "" where the table converts nothing.
	narrower, narrow string
}

// builtins are the builtin types an identifier can spell. The table's
// test holds the list to the checker's own (typechecker.BuiltinType).
var builtins = []builtin{
	{"i8", "7", "i8", "7"}, {"i16", "7", "i8", "7"}, {"i32", "7", "i8", "7"}, {"i64", "7", "i8", "7"},
	{"u8", "7", "u8", "7"}, {"u16", "7", "u8", "7"}, {"u32", "7", "u8", "7"}, {"u64", "7", "u8", "7"}, {"u128", "7", "u8", "7"},
	{"int", "7", "i8", "7"}, {"uint", "7", "u8", "7"}, {"ptr", "", "", ""}, {"uptr", "7", "u8", "7"},
	{"byte", "7", "u8", "7"}, {"rune", "7", "u8", "7"}, {"Bool", "true", "", ""}, {"string", "", "", ""},
	{"f32", "1.5", "f32", "1.5"}, {"f64", "1.5", "f32", "1.5"},
	{"f16", "", "f32", "1.5"}, {"bf16", "", "f32", "1.5"}, {"f8e4m3", "", "f32", "1.5"}, {"f8e5m2", "", "f32", "1.5"},
	{"never", "", "", ""}, {"any", "", "", ""},
}

// BuiltinNames lists the names of the builtin types of the table.
func BuiltinNames() []string {
	names := make([]string, 0, len(builtins))
	for _, b := range builtins {
		names = append(names, b.name)
	}
	return names
}

// block is a function whose body is the lines given.
func block(header string, lines ...string) string {
	return header + " {\n  " + strings.Join(lines, "\n  ") + "\n}"
}

// use is one thing the other package's text does with a name: its
// declarations, with %N where the name stands, %L where a literal of the
// builtin stands, %W where the narrower type stands and %V where a
// literal of that stands, and the parts of the root's declaration where
// the text makes a value of it. Its function run is `pub run: (): u32`.
type use struct {
	name, text string
	// literal and narrower say the text writes a literal of the builtin,
	// and a value of the narrower type.
	literal, narrower bool
	// called says the text calls the name, so that the guard of a
	// refinement of the root decides what a captured call gives.
	called bool
	// own says the table writes the use in the text of the package that
	// declares the name, the root's and a package's, and in no other: the
	// name stands inside a type, where every other text keeps it as it
	// is written.
	own bool
}

// same gives 42 for a payload of 42.
const same = "same: (a: %P): u32 = a == 42 ? 42 | 1\n"

// foreign declares the two functions of the C library that a text which
// owns or borrows runtime memory calls (docs/spec/92-ffi.md section 2.7).
const foreign = "c_malloc: (n: c.Size): c.Ptr effects { Memory.Allocate } = c.extern(\"malloc\")\nc_free: (p: c.Ptr): () effects { Memory.Allocate } = c.extern(\"free\")\n"

// builtinUses are what a package writes with a builtin type's name. The
// first five mean the builtin where the package declares nothing under
// the name. The last four can only name a declaration, a type's or a
// value's, and the package has none: they are refused, whatever the root
// declares.
var builtinUses = []use{
	{name: "in-a-signature", text: "pub keep: (x: %N): %N = x\npub run: (): u32 = 42"},
	{name: "a-locals-type", literal: true, text: block("pub run: (): u32", "x: %N = %L", "x == %L ? 42 | 1")},
	{name: "size-of", text: "pub run: (): u32 = size_of[%N]()"},
	{name: "calls-it", literal: true, called: true, text: block("pub run: (): u32", "x := %N(%L)", "x == %L ? 42 | 1")},
	{name: "converts-with-it", narrower: true, called: true, text: block("pub run: (): u32", "w: %W = %V", "x := %N(w)", "x == %V ? 42 | 1")},
	{name: "a-record-literal", text: block("pub run: (): u32", "p := %N { v: %FL }", "p.v == %FL ? 42 | 1")},
	{name: "a-variant", text: same + block("pub run: (): u32", "f := %N.Left(42)", "f ? .Left(a) => same(a) | .Right(b) => same(b)")},
	{name: "a-pattern", text: same + block("pub run: (): u32", "f := %N.Left(42)", "f ? %N.Left(a) => same(a) | %N.Right(b) => same(b)")},
	{name: "as-a-value", text: "pub run: (): u32 = %N + 35"},
	{name: "a-type-argument", literal: true, own: true, text: "same[T]: (x: T): T = x\n" + block("pub run: (): u32", "x: %N = %L", "same[%N](x) == %L ? 42 | 1")},
	{name: "in-an-array-type", literal: true, own: true, text: block("pub run: (): u32", "xs: [2]%N = [%L, %L]", "xs[0] == %L ? 42 | 1")},
	{name: "in-a-function-type", literal: true, own: true, text: "keep: (x: %N): %N = x\napply: (f: (%N) -> %N, x: %N): %N = f(x)\n" + block("pub run: (): u32", "apply(keep, %L) == %L ? 42 | 1")},
	{name: "in-a-type-application", literal: true, own: true, text: "Box[T]: type = struct { held: T }\nmake: (x: %N): Box[%N] = Box { held: x }\n" + block("pub run: (): u32", "b := make(%L)", "b.held == %L ? 42 | 1")},
	{name: "a-scalar-view", literal: true, own: true, text: "Row: type = struct { a: %N, b: %N }\n" + block("pub run: (): u32", "cache: [2]Row = [Row { a: %L, b: %L }, Row { a: %L, b: %L }]", "flat: []%N = view_as[%N](view(&cache))", "len(flat) == 4 ? 42 | 1")},
	{name: "a-subscript", own: true, text: block("pub run: (): u32", "xs: [8]u32 = [1, 1, 1, 1, 1, 1, 1, 42]", "xs[%N]")},
	// The bracket of `c.own`, `c.borrow` and `c.borrow_mut` holds the
	// element's type. To the syntax it is a bracket after an expression,
	// as a subscript is, and beside a declaration of the root under the
	// name the element was the declaration: `c.own[u8](p, n)` beside a
	// record `u8` was refused, where one file owns a buffer of bytes.
	//
	// The texts write no call of a builtin type's name: under `u32` such
	// a call would be the row's own subject.
	{name: "the-element-of-an-owned-buffer", own: true, text: foreign + block("pub run: (): u32", "count: u32 = 2", "p: c.Ptr = c_malloc(c.Size(count))", "unsafe {\n    b: Buffer[%N] = c.own[%N](p, count)\n    c_free(c.disown(b))\n  }", "42")},
	{name: "the-element-of-a-borrowed-view", own: true, text: foreign + block("pub run: (): u32", "count: u32 = 2", "p: c.Ptr = c_malloc(c.Size(count))", "n: u32 = 0", "unsafe {\n    v: []%N = c.borrow[%N](p, count)\n    n = len(v)\n    c_free(p)\n  }", "n + 40")},
	{name: "the-element-of-a-borrowed-span", own: true, text: foreign + block("pub run: (): u32", "count: u32 = 2", "p: c.Ptr = c_malloc(c.Size(count))", "n: u32 = 0", "unsafe {\n    v: [*]%N = c.borrow_mut[%N](p, count)\n    n = len(v)\n    c_free(p)\n  }", "n + 40")},
}

// genericRecord is a generic record, which the text that declares it
// applies by its name: the base of an application is the declaration
// (docs/spec/83-modules.md section 7).
var genericRecord = declaration{kind: "generic-record", text: "%N[T]: type = struct { v: T }"}

// anotherType is the declaration of typeDeclarations that is another
// type. Such a type has one variant, under the type's own name, and the
// text that declares it makes and matches a value by that variant.
var anotherType = typeDeclarations[3]

// ownVariant is a text that makes a value of a type that is another type
// by the variant of the type's own name, and matches it.
func ownVariant(name string) string {
	return block("pub run: (): u32", "f := "+name+"."+name+"(42)", "f ? ."+name+"(w) => (w == 42 ? 42 | 1)") + "\n"
}

// applied is a text that applies a generic record of the name given and
// makes a value of it.
func applied(name, argument string) string {
	return "make: (x: " + argument + "): " + name + "[" + argument + "] = " + name + " { v: x }\n" +
		block("pub run: (): u32", "b := make(42)", "b.v == 42 ? 42 | 1") + "\n"
}

// write writes a use's text for a builtin under the name given: the
// builtin's own, or the parameter of a generic package that stands for
// it.
func (u use) write(name string, b builtin) string {
	text := strings.ReplaceAll(u.text, "%N", name)
	text = strings.ReplaceAll(text, "%L", b.literal)
	text = strings.ReplaceAll(text, "%W", b.narrower)
	text = strings.ReplaceAll(text, "%V", b.narrow)
	return partsFor(b.name).write(text) + "\n"
}

// meansTheDeclaration reports whether the text of the package that
// declares d under the builtin type's name given means the declaration
// where the use writes the name, and not the builtin: a name written where a type
// stands, or as a type argument, is the builtin in every file
// (docs/spec/20-types.md section 11.0c); a call of the name constructs a
// refinement and is the builtin's beside any other declaration (section
// 12 of that chapter); the name of a record literal, of a variant's type
// and of a pattern's type, and the name read as a value, are the
// declaration.
func (u use) meansTheDeclaration(d declaration, name string) bool {
	switch u.name {
	case "in-a-signature", "a-locals-type", "size-of", "in-an-array-type", "in-a-function-type", "in-a-type-application",
		"a-type-argument", "a-scalar-view",
		"the-element-of-an-owned-buffer", "the-element-of-a-borrowed-view", "the-element-of-a-borrowed-span":
		// A single bracket after an expression is a type argument and a
		// subscript alike, and the checker tells them apart by what
		// stands before it: after a generic function, a layout query, a
		// reinterpreting cast and the three forms of the C library that
		// take an element's type, the name is the builtin type, beside a
		// value of the name too. After a value that has elements it is
		// the declaration (the use below).
		return false
	case "calls-it", "converts-with-it":
		// `Bool`, `never` and `any` have no constructor: a call of such
		// a name is looked up, and finds the declaration.
		return d.refinement || !typechecker.ConstructorTypeName(name)
	}
	return true
}

// applies reports whether the table writes the use for a builtin.
func (u use) applies(b builtin) bool {
	return (!u.literal || b.literal != "") && (!u.narrower || b.narrower != "")
}

// calledBuiltin is a builtin that is called by its name, and a package's
// text that calls it and gives 42.
type calledBuiltin struct {
	name, text string
	// use names the row where the table writes the builtin a second
	// way; "" is "calls-it".
	use string
	// stepsAside says any binding of the name takes a call of it in its
	// package, a binding that holds no function too
	// (docs/spec/83-modules.md section 3.4), and so does a record's
	// name, which the checker finds where it looks the callee up.
	stepsAside bool
}

// calledBuiltins are one builtin of each kind that is called by its name:
// two with a fixed name, one that takes a value and one that is a
// statement; two layout queries; a conversion; a checked operation; and a
// floating-point intrinsic, which steps aside for a binding of its name
// (docs/spec/20-types.md section 11.3.5).
var calledBuiltins = []calledBuiltin{
	{name: "len", text: block("pub run: (): u32", "xs: [3]u32 = [40, 1, 1]", "len(xs) == 3 ? 42 | 1")},
	// The same call after a dot (docs/spec/10-syntax.md section 13): the
	// label is the callee's name.
	{name: "len", use: "calls-it-after-a-dot", text: block("pub run: (): u32", "xs: [3]u32 = [40, 1, 1]", "xs.len() == 3 ? 42 | 1")},
	{name: "assert", text: block("pub run: (): u32", "assert(1 == 1)", "42")},
	{name: "assert_eq", text: block("pub run: (): u32", "assert_eq(1, 1)", "42")},
	{name: "size_of", text: "pub run: (): u32 = size_of[u16]() == 2 ? 42 | 1"},
	{name: "align_of", text: "pub run: (): u32 = align_of[u16]() == 2 ? 42 | 1"},
	{name: "u8_trunc_u32", text: block("pub run: (): u32", "x: u32 = 298", "u8_trunc_u32(x) == 42 ? 42 | 1")},
	{name: "u32_saturating_add", text: block("pub run: (): u32", "a: u32 = 40", "u32_saturating_add(a, 2) == 42 ? 42 | 1")},
	{name: "abs", stepsAside: true, text: block("pub run: (): u32", "x: f64 = 1.5", "abs(x) == 1.5 ? 42 | 1")},
}

// OtherLanguageNames are names the text of the library writes for the
// language's that are no builtin type and no builtin called by its name:
// the type constructors, an encoding of Str, and a compiler-known
// library, which the testing library names.
var OtherLanguageNames = []string{"Str", "View", "Span", "Buffer", "Atomic", "Utf8", "c"}

// CalledBuiltinNames lists the names of the called builtins of the table.
func CalledBuiltinNames() []string {
	names := make([]string, 0, len(calledBuiltins))
	for _, c := range calledBuiltins {
		if c.use == "" {
			names = append(names, c.name)
		}
	}
	return names
}

// row is the name of the row a called builtin's text is written in.
func (c calledBuiltin) row() string {
	if c.use != "" {
		return c.use
	}
	return "calls-it"
}

// twinOf is the text a twin writes where the declaring package's own
// text calls the name and means its declaration: the call, and the call
// after a dot, of the name of its own.
func (c calledBuiltin) twinOf() string {
	return strings.ReplaceAll(c.text, c.name+"(", OwnName+"(")
}

// plain is the text with the call after a dot written as the plain call
// it stands for (docs/spec/10-syntax.md section 13): `xs.len()` is
// `len(xs)`.
func (c calledBuiltin) plain() string {
	return strings.ReplaceAll(c.text, "xs."+c.name+"()", c.name+"(xs)")
}

// binderUse is one way a package's text holds a name of its own: the
// name, and its declarations, which give 42 whatever the root declares
// under the name.
type binderUse struct{ use, name, text string }

// binderUses are a parameter, a local, an inferred local, the binder of a
// pattern, a field read after a dot and a variant.
var binderUses = []binderUse{
	{"a-parameter", "item", "pick: (item: u32): u32 = item + 2\npub run: (): u32 = pick(40)"},
	{"a-local", "item", block("pub run: (): u32", "item: u32 = 40", "item + 2")},
	{"an-inferred-local", "item", block("pub run: (): u32", "seed: u32 = 40", "item := seed", "item + 2")},
	{"a-patterns-binder", "item", "Fig: type = Circle: u32 | Tri: u32\n" + block("pub run: (): u32", "f: Fig = .Circle(42)", "f ? .Circle(item) => item | .Tri(t) => t")},
	{"a-field-read", "item", "Rec: type = struct { item: u32 }\n" + block("pub run: (): u32", "r := Rec { item: 42 }", "r.item")},
	{"a-variant", "Item", "Fig: type = Item: u32 | Tri: u32\n" + block("pub run: (): u32", "f: Fig = .Item(42)", "f ? .Item(a) => a | .Tri(t) => t")},
}

// builtinBinderUses are the ways a text binds a builtin's name for
// something of its own. A parameter or a local of function type under
// the name of a builtin that is called, and a function declared in a
// body under one, are what a call of the name means in their scope
// (docs/spec/83-modules.md section 3.4), and the compiler holds each
// under an internal name; a value may take the name of a primitive type;
// and a type parameter under one is the parameter in its function.
var builtinBinderUses = []binderUse{
	{"a-parameter-that-holds-a-function", "len", "twice: (x: u32): u32 = x + 2\napply: (len: (u32) -> u32, x: u32): u32 = len(x)\npub run: (): u32 = apply(twice, 40)"},
	{"a-local-that-holds-a-function", "len", "twice: (x: u32): u32 = x + 2\n" + block("pub run: (): u32", "len := twice", "len(40)")},
	{"a-function-declared-in-a-body", "len", block("pub run: (): u32", "len: (x: u32): u32 = x + 2", "len(40)")},
	{"a-parameter", "u8", "pick: (u8: u32): u32 = u8 + 2\npub run: (): u32 = pick(40)"},
	{"a-local", "u8", block("pub run: (): u32", "u8: u32 = 40", "u8 + 2")},
	{"a-type-parameter", "u8", "same[u8]: (x: u8): u8 = x\npub run: (): u32 = same[u32](298) == 298 ? 42 | 1"},
}

// boundWith reports whether a binder of the use, written in the package
// that declares d under the binder's name, is held to the declaration:
// the twin then binds the name of its own, and is told what the row is
// told. A binder of function type under a called builtin's name is held
// under an internal name before anything is checked, and meets only a
// function of the package, which is held under the same; a value binder
// meets what binds its name where values are bound: a refinement, a
// record, a binding.
func (u binderUse) boundWith(d declaration) bool {
	switch u.use {
	case "a-parameter-that-holds-a-function", "a-function-declared-in-a-body":
		return d.function
	case "a-local-that-holds-a-function":
		// The checker learns that the local holds a function after it
		// has declared it, and under the name the program wrote.
		return d.function || d.refinement || d.kind == "struct" || d.kind == "binding"
	case "a-parameter", "a-local":
		return d.refinement || d.kind == "struct" || d.kind == "binding"
	}
	return false
}

// inTwin writes the use's text for a twin of the declaring package's own
// text: the binder and its uses under the name of its own where the
// binder is held to the declaration (boundWith).
func (u binderUse) inTwin(d declaration) string {
	if !u.boundWith(d) {
		return u.text
	}
	return regexp.MustCompile(`\b`+regexp.QuoteMeta(u.name)+`\b`).ReplaceAllString(u.text, OwnName)
}

// The packages whose text writes the name.
const (
	// InPackage is a package of the module that the root imports.
	InPackage = "package"
	// InNested is a module nested in the root's file.
	InNested = "nested"
	// TwoAway is a package the root reaches through another package.
	TwoAway = "two-away"
	// InInstance is an instance of a generic package, whose own text
	// writes the name.
	InInstance = "instance"
	// AtTheBuiltin is an instance of a generic package at the builtin:
	// its text writes its parameter, and the root's import the name.
	AtTheBuiltin = "instance-at-the-builtin"
	// Spliced is the text `import(std)` splices into the program.
	Spliced = "spliced-library"
	// SplicedTesting is the text `import(testing)` splices.
	SplicedTesting = "spliced-testing-library"
	// LibraryPackages are packages of the standard library imported by
	// their paths.
	LibraryPackages = "library-packages"
)

// Others lists the packages of a module that a row's text is placed in.
func Others() []string { return []string{InPackage, InNested, TwoAway, InInstance} }

func path(pkg string) string { return Module + "/" + pkg }

func indent(text string) string {
	lines := strings.Split(strings.TrimRight(text, "\n"), "\n")
	for i, line := range lines {
		if line != "" {
			lines[i] = "  " + line
		}
	}
	return strings.Join(lines, "\n") + "\n"
}

// rootOf is the rest of the root's file: main, which returns what run
// gives, and a theorem that says it gives 42. The root's own text calls
// no builtin type by its name, so that it reads the same whatever the
// root declares: a type written where a type stands is the builtin in
// every file (docs/spec/20-types.md section 11.0c).
func rootOf(run string) string {
	return "main: (): i32 = i32_bits_u32(" + run + ")\n\ngives: theorem () { " + run + " == 42 }\n"
}

// place writes a module: the root with its declaration, and the other
// package with its text. argument is the argument of the root's import
// of a generic package.
func place(where, declared, text, argument string) map[string]string {
	module := map[string]string{"oak.mod": Manifest}
	switch where {
	case InPackage:
		module["p/p.oak"] = "package p\n\n" + text
		module["main.oak"] = "package main\n\nimport(\"" + path("p") + "\")\n\n" + declared + "\n" + rootOf("p.run()")
	case InNested:
		module["main.oak"] = "package main\n\nmodule p {\n" + indent(text) + "}\n\n" + declared + "\n" + rootOf("p.run()")
	case TwoAway:
		module["p/p.oak"] = "package p\n\n" + text
		module["a/a.oak"] = "package a\n\nimport(\"" + path("p") + "\")\n\npub run: (): u32 = p.run()\n"
		module["main.oak"] = "package main\n\nimport(\"" + path("a") + "\")\n\n" + declared + "\n" + rootOf("a.run()")
	case InInstance, AtTheBuiltin:
		module["g/g.oak"] = "package g[T]\n\n" + text
		module["main.oak"] = "package main\n\ninst := import(\"" + path("g") + "\")[" + argument + "]\n\n" + declared + "\n" + rootOf("inst.run()")
	default:
		panic("rootnames: no package " + where)
	}
	return module
}

// InRoot is the root itself, where the text that writes the name is the
// root's own.
const InRoot = "the-root-itself"

// ownText is a root that declares something and whose own text writes a
// name. The function run is private there, a helper of main: a build
// copies a private helper into its caller and names what it copies
// (docs/spec/90-backend.md section 12), so the emitted C of the row is
// what a build writes of the text, the names of an expansion among it. A
// local of the root's text under a name the root gives up carries the
// declaration's internal spelling, and the copy of it was
// `__inl1_l_0own_len` in the C while every row called a function the
// build does not copy.
func ownText(declared, text string) map[string]string {
	text = strings.Replace(text, "pub run: (): u32", "run: (): u32", 1)
	return map[string]string{"oak.mod": Manifest, "main.oak": "package main\n\n" + declared + "\n" + text + "\n" + rootOf("run()")}
}

// InItself is a package the root imports, where the text that writes
// the name is the package's own.
const InItself = "the-package-itself"

// ownTextOfAPackage is a package that declares something and whose own
// text writes a name, and a root that imports it and declares nothing.
func ownTextOfAPackage(declared, text string) map[string]string {
	return map[string]string{
		"oak.mod":  Manifest,
		"p/p.oak":  "package p\n\n" + declared + "\n" + text,
		"main.oak": "package main\n\nimport(\"" + path("p") + "\")\n\n" + rootOf("p.run()"),
	}
}

// alone is the root with its declaration and nothing else.
func alone(declared string) map[string]string {
	return map[string]string{"oak.mod": Manifest, "main.oak": "package main\n\n" + declared + "\nmain: (): i32 = 42\n"}
}

// otherArgument is a builtin type that is not the name: the argument of
// an instance whose own text writes the name.
func otherArgument(name string) string {
	if name == "u16" {
		return "u8"
	}
	return "u16"
}

// Rows is the table.
func Rows() []Row {
	var rows []Row
	add := func(part, name string, d declaration, where, use string, files func(declared string) map[string]string) {
		made := partsFor(name)
		rows = append(rows, Row{
			Part: part, Name: name, Declared: d.kind, Other: where, Use: use,
			Files: files(d.declare(name, made)),
			Twin:  files(d.declare(OwnName, made)),
			Alone: alone(d.declare(name, made)),
		})
	}
	// A type of the root under a builtin type's name, or a binding (a
	// function may not take such a name, in any package: OAK-T1003), and a
	// package whose text writes the name.
	for _, b := range builtins {
		for _, d := range append(append([]declaration{}, typeDeclarations...), valueDeclarations[0]) {
			for _, u := range builtinUses {
				if u.own || !u.applies(b) || (d.guard && !u.called) {
					continue
				}
				for _, where := range Others() {
					text := u.write(b.name, b)
					add(BuiltinTypeName, b.name, d, where, u.name, func(declared string) map[string]string {
						return place(where, declared, text, otherArgument(b.name))
					})
				}
				text := u.write("T", b)
				add(BuiltinTypeName, b.name, d, AtTheBuiltin, u.name, func(declared string) map[string]string {
					return place(AtTheBuiltin, declared, text, b.name)
				})
			}
		}
		// A generic record of the root under the name, and a package
		// that applies the name; and a type of the root that is another
		// type, and a package that writes the variant of its name.
		for _, where := range Others() {
			add(BuiltinTypeName, b.name, genericRecord, where, "the-base-of-an-application", func(declared string) map[string]string {
				return place(where, declared, applied(b.name, otherArgument(b.name)), otherArgument(b.name))
			})
			add(BuiltinTypeName, b.name, anotherType, where, "its-own-variant", func(declared string) map[string]string {
				return place(where, declared, ownVariant(b.name), otherArgument(b.name))
			})
		}
	}
	// A declaration of the root under the name of a builtin that is
	// called by its name, and a package that calls the builtin.
	for _, c := range calledBuiltins {
		for _, d := range everyDeclaration() {
			for _, where := range Others() {
				add(CalledBuiltin, c.name, d, where, c.row(), func(declared string) map[string]string {
					return place(where, declared, c.text+"\n", "u16")
				})
			}
		}
	}
	// A declaration of the root under a name the other package binds, or
	// labels something of its own with: a name of its own choosing, and
	// a builtin's.
	for _, u := range append(append([]binderUse{}, binderUses...), builtinBinderUses...) {
		for _, d := range everyDeclaration() {
			if d.guard {
				continue
			}
			for _, where := range Others() {
				add(BoundName, u.name, d, where, u.use, func(declared string) map[string]string {
					return place(where, declared, u.text+"\n", "u16")
				})
			}
		}
	}
	// The root's own text under a builtin type's name, and under the
	// name of a builtin that is called by its name; and the same text
	// as a package's own.
	own := func(name string, d declaration, use, text, twinText string) {
		made := partsFor(name)
		rows = append(rows, Row{
			Part: RootOwnText, Name: name, Declared: d.kind, Other: InRoot, Use: use,
			Files: ownText(d.declare(name, made), text),
			Twin:  ownText(d.declare(OwnName, made), twinText),
			Alone: alone(d.declare(name, made)),
		}, Row{
			Part: PackageOwnText, Name: name, Declared: d.kind, Other: InItself, Use: use,
			Files: ownTextOfAPackage(d.declare(name, made), text),
			Twin:  ownTextOfAPackage(d.declare(OwnName, made), twinText),
			Alone: alone(d.declare(name, made)),
		})
	}
	for _, b := range builtins {
		for _, d := range append(append([]declaration{}, typeDeclarations...), valueDeclarations[0]) {
			for _, u := range builtinUses {
				if !u.applies(b) || (d.guard && !u.called) {
					continue
				}
				twin := b.name
				if u.meansTheDeclaration(d, b.name) {
					twin = OwnName
				}
				own(b.name, d, u.name, u.write(b.name, b), u.write(twin, b))
			}
		}
		own(b.name, genericRecord, "the-base-of-an-application", applied(b.name, otherArgument(b.name)), applied(OwnName, otherArgument(b.name)))
		own(b.name, anotherType, "its-own-variant", ownVariant(b.name), ownVariant(OwnName))
	}
	for _, c := range calledBuiltins {
		for _, d := range everyDeclaration() {
			// The text calls the builtin by its name. Where the root's
			// declaration is what a call of the name means, a refinement
			// or a function, the twin's text calls that declaration, and
			// both are told what such a call of it is told.
			twin := c.text
			switch {
			case d.refinement || d.function || (c.stepsAside && (d.kind == "binding" || d.kind == "struct")):
				twin = c.twinOf()
			case c.use == "calls-it-after-a-dot" && (d.kind == "binding" || d.kind == "struct"):
				// The form after a dot needs a name visible where it
				// stands, and a record and a binding are visible where
				// values are bound: the call is then the plain call's,
				// which no declaration that is not called takes.
				twin = c.plain()
			}
			own(c.name, d, c.row(), c.text+"\n", twin+"\n")
		}
	}
	// The declaring package's own text binds the name again.
	for _, u := range builtinBinderUses {
		for _, d := range everyDeclaration() {
			if d.guard {
				continue
			}
			own(u.name, d, u.use, u.text+"\n", u.inTwin(d)+"\n")
		}
	}
	rows = append(rows, libraryRows()...)
	rows = append(rows, composedRows()...)
	rows = append(rows, queryRows()...)
	rows = append(rows, labelRows()...)
	rows = append(rows, quantifierRows()...)
	sort.SliceStable(rows, func(i, j int) bool { return rows[i].Label() < rows[j].Label() })
	return rows
}

// shape is a kind of type the root declares, with a text that makes a
// value of it and a condition that holds of that value: %D is the name
// the text means the declaration by, and %X the value.
type shape struct {
	d            declaration
	value, holds string
}

// shapes are a record and a refinement that takes 7.
var shapes = []shape{
	{typeDeclarations[4], "%D { v: %FL }", "%X.v == %FL"},
	{typeDeclarations[0], "%D(7)", "%X == 7"},
}

// composer is one place where the compiler makes a name from a type's
// name, as a text that puts a type of the root there: %D is the name the
// text means the declaration by, %V a value of it, %HX and %HY the
// condition that holds of the values x and y, %N a builtin type and %L a
// literal of it.
type composer struct {
	use, text string
	// emits are the names the emitted C holds: %C is the name the program
	// gave the declaration, %E that name as a package path holds it
	// (modules.Escape) and %N the builtin type.
	emits []string
	// library says the text imports the standard library, and generic is
	// the text of a generic package the root imports at the declaration.
	library bool
	generic string
	// literal says the text writes a literal of the builtin type.
	literal bool
}

// composers put a type of the root where a type annotation names it: in
// an argument of a generic record, of a generic sum type and of a generic
// function, inside an array type that is an argument, as the argument of
// a generic package, under a derived equality, hash and order, and under
// the two codecs. A generic refinement takes integer constants and no
// type (docs/spec/20-types.md section 12), so no type is its argument;
// the other derivations are named by the function that names these
// three, and ask for a field or a library the rows do not have.
var composers = []composer{
	{use: "an-argument-of-a-generic-record",
		text: "Pair[T]: type = struct { a: T, b: u32 }\nmake: (x: %D): Pair[%D] = Pair { a: x, b: 42 }\n" +
			block("pub run: (): u32", "p := make(%V)", "x := p.a", "%HX ? p.b | 1"),
		emits: []string{"oak_Pair_%C"}},
	{use: "an-argument-of-a-generic-sum",
		text: "Opt[T]: type = Some: T | None\npick: (x: %D): Opt[%D] = .Some(x)\n" +
			block("pub run: (): u32", "o := pick(%V)", "o ? .Some(x) => (%HX ? 42 | 1) | .None => 7"),
		emits: []string{"oak_Opt_%C"}},
	{use: "an-argument-of-a-generic-function",
		text: "same[T]: (x: T): T = x\n" +
			block("pub run: (): u32", "x := same(%V)", "y := same[%D](%V)", "(%HX && %HY) ? 42 | 1"),
		emits: []string{"oak_same_%C"}},
	{use: "in-an-array-that-is-an-argument",
		text: "Box[T]: type = struct { inner: T }\n" +
			block("pub run: (): u32", "xs: [2]%D = [%V, %V]", "b: Box[[2]%D] = Box { inner: xs }", "x := b.inner[1]", "%HX ? 42 | 1"),
		emits: []string{"oak_Box_arr_%C_2"}},
	{use: "the-argument-of-a-generic-package",
		generic: "pub Held: type = struct { v: T, n: u32 }\n\npub keep: (x: T, n: u32): Held = Held { v: x, n: n }\n\npub count: (h: Held): u32 = h.n\n",
		text:    block("pub run: (): u32", "h := inst.keep(%V, 42)", "x := h.v", "%HX ? inst.count(h) | 1"),
		emits:   []string{"oak_" + modules.Escape(path("g")+modules.InstanceMark) + "%E__keep"}},
	{use: "under-a-derived-equality",
		text: "alike: (a: %D, b: %D): Bool = derive.equal\n" +
			block("pub run: (): u32", "x := %V", "y := %V", "alike(x, y) ? 42 | 1"),
		emits: []string{"oak___derive_equal_%C"}},
	{use: "under-a-derived-hash",
		text: "hashed: (v: %D): u64 = derive.hash\n" +
			block("pub run: (): u32", "x := %V", "hashed(x) == hashed(x) ? 42 | 1"),
		emits: []string{"oak___derive_hash_%C"}},
	{use: "under-a-derived-order",
		text: "Ordering: type = Less | Equal | Greater\nordered: (a: %D, b: %D): Ordering = derive.compare\n" +
			block("pub run: (): u32", "x := %V", "ordered(x, x) ? .Equal => 42 | .Less => 1 | .Greater => 2"),
		emits: []string{"oak___derive_compare_%C"}},
	{use: "under-the-json-codec", library: true,
		text: "read: (src: []u8): Result[%D, JsonDecodeError] = decode[%D, Json](src)\n" +
			"write: (value: %D, dst: [*]u8): Result[u32, JsonError] = encode[%D, Json](value, dst)\npub run: (): u32 = 42",
		emits: []string{"oak___oak_json_decode_%C", "oak___oak_json_encode_%C"}},
	{use: "under-the-binary-codec", library: true,
		text: "sized: (value: %D): u32 = binary_result_value(encoded_size[%D, Binary](value))\n" +
			"write: (value: %D, dst: [*]u8): Result[u32, BinaryError] = encode[%D, Binary](value, dst)\n" +
			block("pub run: (): u32", "x := %V", "sized(x) == sized(x) ? 42 | 1"),
		emits: []string{"oak___oak_bin_encoded_size_%C", "oak___oak_bin_encode_%C"}},
}

// inferred put a type of the root under a builtin type's name where only
// an inferred argument can: such a name written where a type stands is
// the builtin type (docs/spec/20-types.md section 11.0c). The instance
// at the root's type is another than the instance at the builtin type,
// which a text beside it makes, and is named as no application a program
// writes is.
var inferred = []composer{
	{use: "an-inferred-argument-of-a-generic",
		text: "Box[T]: type = struct { held: T }\nwrap[T]: (x: T): Box[T] = Box { held: x }\n" +
			block("pub run: (): u32", "b := wrap(%V)", "x := b.held", "%HX ? 42 | 1"),
		emits: []string{"oak___oak_spec__Box__root_d%E__", "oak___oak_spec__wrap__root_d%E__"}},
	{use: "an-inferred-argument-beside-the-builtin-types", literal: true,
		text: "Box[T]: type = struct { held: T }\nwrap[T]: (x: T): Box[T] = Box { held: x }\n" +
			block("pub run: (): u32", "a: Box[%N] = Box { held: %L }", "b := wrap(%V)", "x := b.held", "(%HX && a.held == %L) ? 42 | 1"),
		emits: []string{"oak___oak_spec__Box__root_d%E__", "oak___oak_spec__wrap__root_d%E__"}},
}

// annotated is a text that constructs a value of the root's type under a
// builtin type's name and binds it to a local annotated with the name.
// The name written where a type stands is the builtin type
// (docs/spec/20-types.md section 11.0c: "Written alone where a type
// stands, the name is then read as the builtin type, whatever the program
// declares under it"), and the declaration is "what its own constructors
// make": so a program can construct its type and cannot annotate a local
// with it, and the binding is refused (OAK-T1101). The twin writes the
// builtin type's name in the annotation and the name of its own in the
// construction, and is refused the same way. Whether a declaration may
// take such a name at all is road map decision Q74.
var annotated = composer{use: "annotated-with-the-name-it-is-constructed-by",
	text: block("pub run: (): u32", "x: %N = %V", "%HX ? 42 | 1")}

// write writes the composer's text for a declaration of the shape given
// under name, which the text means by d.
func (c composer) write(d string, s shape, name string, b builtin) string {
	text := strings.NewReplacer(
		"%HX", strings.ReplaceAll(s.holds, "%X", "x"),
		"%HY", strings.ReplaceAll(s.holds, "%X", "y"),
		"%V", s.value,
	).Replace(c.text)
	text = strings.NewReplacer("%D", d, "%N", b.name, "%L", b.literal).Replace(text)
	return partsFor(name).write(text) + "\n"
}

// program is the root of a composer's row: its declaration, the text, and
// what the text imports.
func (c composer) program(d, declared, text string) map[string]string {
	module := map[string]string{"oak.mod": Manifest}
	head := "package main\n\n"
	switch {
	case c.library:
		head += "import(std)\n\n"
	case c.generic != "":
		module["g/g.oak"] = "package g[T]\n\n" + c.generic
		head += "inst := import(\"" + path("g") + "\")[" + d + "]\n\n"
	}
	module["main.oak"] = head + declared + "\n" + text + "\n" + rootOf("run()")
	return module
}

// named writes the names a row's C holds for the name the program gave.
func (c composer) named(name string, b builtin) []string {
	names := make([]string, 0, len(c.emits))
	for _, emit := range c.emits {
		names = append(names, strings.NewReplacer("%C", name, "%E", modules.Escape(name), "%N", b.name).Replace(emit))
	}
	return names
}

// besideItsSpelling is a text that applies a generic record of the name
// given beside a declaration under the customary spelling of the
// instance: the instance takes the generated spelling
// (docs/spec/20-types.md section 11.2).
func besideItsSpelling(name, argument string) string {
	return name + "_" + argument + ": type = struct { w: u32 }\n" +
		"make: (x: " + argument + "): " + name + "[" + argument + "] = " + name + " { v: x }\n" +
		block("pub run: (): u32", "b := make(40)", "q := "+name+"_"+argument+" { w: 2 }", "u32(b.v) + q.w") + "\n"
}

// methodOf is a text that declares a method for a sum type of the name
// given and calls it (docs/spec/10-syntax.md section 13): the method's
// symbol holds the type's name and its length (docs/spec/90-backend.md
// section 13).
func methodOf(name string) string {
	return "fn (s: " + name + ") held() -> u32 = 42\n" +
		block("pub run: (): u32", "x: "+name+" = .Left(42)", "x.held()") + "\n"
}

// formatted is a text that formats a value of a type with a derived
// formatter and reads the bytes it wrote (docs/spec/83-modules.md section
// 6.6): the text begins with the name the program gave the type, or its
// variant. It is the one place where a type's name is data of the program:
// the emitted C holds it as the bytes of a literal, which no name of the C
// shows.
func formatted(typ, value, begins string) string {
	checks := make([]string, 0, len(begins))
	for i := 0; i < len(begins); i++ {
		checks = append(checks, "out["+strconv.Itoa(i)+"] == "+strconv.Itoa(int(begins[i])))
	}
	return "shown: (v: " + typ + ", dst: [*]u8): Result[u32, TextError] = derive.format\n" +
		"fill: (dst: [*]u8): Bool = text_result_ok(shown(" + value + ", dst))\n" +
		block("pub run: (): u32", "out: [64]u8", "ok: Bool = fill(span(&out))", "(ok && "+strings.Join(checks, " && ")+") ? 42 | 1") + "\n"
}

// withLibrary is a root that imports the standard library, declares
// something and whose own text writes a name.
func withLibrary(declared, text string) map[string]string {
	return map[string]string{"oak.mod": Manifest, "main.oak": "package main\n\nimport(std)\n\n" + declared + "\n" + text + "\n" + rootOf("run()")}
}

// renamedUses are what the corpus writes with a type's name and the uses
// above do not: found by renaming the first type of every corpus case to
// `len` (mutation_test.go), each a row here. %D is the name the text means
// the declaration by, %V a value of it and %HX the condition that holds of
// the value x.
var renamedUses = []composer{
	// The bracket of a layout query holds a type, and a builtin that is
	// called is none: the name is the declaration.
	{use: "in-a-layout-query",
		text:  "static_assert(size_of[%D]() == size_of[%D]())\n" + block("pub run: (): u32", "x := %V", "(%HX && size_of[%D]() >= align_of[%D]()) ? 42 | 1"),
		emits: []string{"oak_layout_models_disagree_size_of_%C"}},
	// A type parameter of the name is the parameter in its declaration.
	{use: "beside-a-type-parameter-of-its-name",
		text: "first[%D]: (v: %D): %D = v\n" + block("pub run: (): u32", "x := %V", "(%HX && first(u32(42)) == 42) ? 42 | 1")},
	{use: "beside-a-type-parameter-of-a-type-of-its-name",
		text: "Plain[%D, B]: type = Hold: %D | Other: B\n" +
			block("pub run: (): u32", "x := %V", "p: Plain[u32, u8] = .Hold(42)", "%HX ? (p ? .Hold(a) => a | .Other(b) => u32(b)) | 1")},
	// A message that names an instance writes the application, with the
	// argument as the program wrote it.
	{use: "in-a-refusal-that-names-an-instance",
		text: "Box[T]: type = struct { held: T }\ntake: (b: Box[%D]): u32 = 42\n" +
			block("pub run: (): u32", "b: Box[u32] = Box { held: 1 }", "take(b)")},
}

// overARegion is a generic record over a region under a builtin type's
// name, applied at the region of the function that writes it: the base
// of an application is the declaration (docs/spec/83-modules.md section
// 7), at a region as at a type.
func overARegion(name string) string {
	return "open[R]: (buf: View[u8, R]): " + name + "[R] = " + name + " { data: buf, pos: 0 }\n" +
		block("pub run: (): u32", "a: [4]u8 = [40, 2, 3, 4]", "c := open(view(&a))", "u32(c.data[0]) + 2 + u32(c.pos)") + "\n"
}

// regionRecord is the declaration overARegion applies; its second field
// is of the type a variant's payload is in the other declarations
// (partsFor), which is never the declaration's own name.
var regionRecord = declaration{kind: "generic-record-over-a-region", text: "%N[R]: type = struct { data: View[u8, R], pos: %P }"}

// composedRecord is a record composed of two shapes
// (docs/spec/40-records.md section 10): a constraint a generic function
// takes, which the C emitter writes as a sum type of one variant. The
// variant has no label of its own and shares the declaration's
// identifier, and the two C names made of it were written from the
// internal spelling (`oak_len_tag_0own_len`).
var composedRecord = declaration{kind: "composed-record", text: "Labeled: type = { label: u32 }\nAged: type = { age: u32 }\n%N: type = Labeled & Aged"}

// constrainedBy is a text whose generic function takes every record with
// the members of the composed record own, called with a struct that has
// them.
func constrainedBy(own string) string {
	return "Stored: type = struct { label: u32, age: u32 }\n" +
		"age_of[T: " + own + "]: (record: T): u32 = record.age + record.label\n" +
		block("pub run: (): u32", "stored: Stored = Stored { label: 12, age: 30 }", "age_of(stored)") + "\n"
}

// composedRows are the rows of ComposedName.
func composedRows() []Row {
	var rows []Row
	add := func(name string, d declaration, use string, files func(own string) map[string]string, emits []string) {
		rows = append(rows, Row{
			Part: ComposedName, Name: name, Declared: d.kind, Other: InRoot, Use: use,
			Files: files(name), Twin: files(OwnName),
			Alone: alone(d.declare(name, partsFor(name))),
			Emits: emits,
		})
	}
	// A type under the name of a builtin that is called by its name: a
	// type annotation of the name is the declaration.
	for _, name := range CalledBuiltinNames() {
		for _, s := range shapes {
			for _, c := range append(append([]composer{}, composers...), renamedUses...) {
				names := c.named(name, builtin{})
				if s.d.refinement && c.use == "in-a-layout-query" {
					// The size of a refinement is its base's, and the
					// emitted assertion names the base.
					names = nil
				}
				add(name, s.d, c.use, func(own string) map[string]string {
					return c.program(own, s.d.declare(own, partsFor(name)), c.write(own, s, name, builtin{}))
				}, names)
			}
		}
		add(name, genericRecord, "beside-a-declaration-of-its-instances-spelling", func(own string) map[string]string {
			return ownText(genericRecord.declare(own, partsFor(name)), besideItsSpelling(own, "u16"))
		}, []string{"oak_" + modules.Specialization(name, []string{"u16"})})
		sum := typeDeclarations[5]
		add(name, sum, "the-receiver-of-a-method", func(own string) map[string]string {
			return ownText(sum.declare(own, partsFor(name)), methodOf(own))
		}, []string{"oak_" + strconv.Itoa(len(name)) + name + "_held"})
		// The text a derived formatter writes: a record's begins with its
		// name, a type that is another type's with its one variant, which
		// has the type's name, and a sum type's with the variant.
		made := partsFor(name)
		record := typeDeclarations[4]
		add(name, record, "in-the-text-a-formatter-writes", func(own string) map[string]string {
			return withLibrary(record.declare(own, made), formatted(own, made.write(own+" { v: %FL }"), own+" {"))
		}, []string{"oak___derive_format_" + name})
		add(name, anotherType, "in-the-text-a-formatter-writes", func(own string) map[string]string {
			return withLibrary(anotherType.declare(own, made), formatted(own, own+"."+own+"(42)", own+"("))
		}, []string{"oak___derive_format_" + name})
		add(name, sum, "in-the-text-a-formatter-writes", func(own string) map[string]string {
			return withLibrary(sum.declare(own, made), formatted(own, own+".Left(42)", "Left("))
		}, []string{"oak___derive_format_" + name})
		// A composed record's one variant has the type's name: the member
		// of the tag's enumeration ends in it (the type's own C name
		// carries a mark where C has the name for something else, `assert`).
		add(name, composedRecord, "a-constraint-of-a-generic-function", func(own string) map[string]string {
			return ownText(composedRecord.declare(own, made), constrainedBy(own))
		}, []string{"_tag_" + name + "\n"})
	}
	// A type under a builtin type's name: the argument is inferred, and
	// the generic record's own name is the declaration.
	for _, b := range builtins {
		for _, s := range shapes {
			for _, c := range append(append([]composer{}, inferred...), annotated) {
				if c.literal && b.literal == "" {
					continue
				}
				add(b.name, s.d, c.use, func(own string) map[string]string {
					return c.program(own, s.d.declare(own, partsFor(b.name)), c.write(own, s, b.name, b))
				}, c.named(b.name, b))
			}
		}
		argument := otherArgument(b.name)
		add(b.name, genericRecord, "beside-a-declaration-of-its-instances-spelling", func(own string) map[string]string {
			return ownText(genericRecord.declare(own, partsFor(b.name)), besideItsSpelling(own, argument))
		}, []string{"oak_" + modules.Specialization(b.name, []string{argument})})
		add(b.name, regionRecord, "the-base-of-an-application-at-a-region", func(own string) map[string]string {
			return ownText(regionRecord.declare(own, partsFor(b.name)), overARegion(own))
		}, nil)
		// A generic record under the name is named by its application,
		// and a formatter writes the application.
		add(b.name, genericRecord, "in-the-text-a-formatter-writes", func(own string) map[string]string {
			applied := own + "[" + argument + "]"
			text := "make: (x: " + argument + "): " + applied + " = " + own + " { v: x }\n" + formatted(applied, "make(42)", applied+" {")
			return withLibrary(genericRecord.declare(own, partsFor(b.name)), text)
		}, []string{"oak___derive_format_" + b.name + "_" + argument})
	}
	return rows
}

// LibraryNames are names the text of the standard library binds in its
// own functions: `value` is a parameter of ascii_upper and of
// json_u64_size, `digits` and `remaining` are locals json_u64_size
// assigns, and the others are parameters, locals and binders of
// functions the rows do not call. The table's test holds each to the
// library's text.
var LibraryNames = []string{"value", "digits", "remaining", "dst", "item", "key", "found"}

// library is one way a program takes the standard library, with the
// expression its function run returns: a call of two library functions,
// whose own text calls `u8`, `u32` and `u64`, binds `value`, and assigns
// its locals `remaining` and `digits`.
type library struct{ where, imports, run string }

var libraries = []library{
	{Spliced, "import(std)", "ascii_upper(letter) == 65 && json_u64_size(number) == 5 ? 42 | 1"},
	{LibraryPackages, "import(\"strings\")\nimport(\"json\")", "strings.ascii_upper(letter) == 65 && json.json_u64_size(number) == 5 ? 42 | 1"},
	{SplicedTesting, "import(testing)", "letter == 97 && number == 12345 ? 42 | 1"},
}

// program is a root that takes the library and declares one thing.
func (l library) program(declared string) map[string]string {
	text := "package main\n\n" + l.imports + "\n\n" + declared + "\n" +
		block("run: (): u32", "letter: u8 = 97", "number: u64 = 12345", l.run) + "\n\n" + rootOf("run()")
	return map[string]string{"oak.mod": Manifest, "main.oak": text}
}

// libraryRows are the rows whose other package is the standard library.
func libraryRows() []Row {
	var rows []Row
	add := func(part, name string, d declaration, l library) {
		made := partsFor(name)
		rows = append(rows, Row{
			Part: part, Name: name, Declared: d.kind, Other: l.where, Use: "its-own-text",
			Files: l.program(d.declare(name, made)),
			Twin:  l.program(d.declare(OwnName, made)),
			Alone: alone(d.declare(name, made)),
		})
	}
	for _, l := range libraries {
		// A builtin type's name, and a builtin called by its name: the
		// library's text writes them for the builtin.
		for _, name := range append(append(BuiltinNames(), CalledBuiltinNames()...), OtherLanguageNames...) {
			for _, d := range typeDeclarations {
				add(LibraryBuiltin, name, d, l)
			}
		}
		// A name the library's own functions bind.
		for _, name := range LibraryNames {
			for _, d := range everyDeclaration() {
				if d.guard {
					continue
				}
				add(LibraryBound, name, d, l)
			}
		}
	}
	return rows
}

// queryName is a layout query or a reinterpreting cast: a builtin whose
// call is written with a type argument before it, `size_of[T]()` and
// `view_as[U](v)`, with a text that makes the call: its declarations, the
// lines of a body, and a condition that holds where the call is the
// language's.
type queryName struct {
	name, declared string
	lines          []string
	holds          string
}

// queryNames are the layout queries and the reinterpreting casts. The
// table's test holds the list to the checker's own
// (typechecker.LayoutQueryName, typechecker.ReinterpretingCastName).
var queryNames = []queryName{
	{name: "size_of", holds: "size_of[u16]() == 2"},
	{name: "align_of", holds: "align_of[u16]() == 2"},
	{name: "offset_of", declared: "Both: type = struct { a: u32, b: u32 }\n", holds: "offset_of[Both](b) == 4"},
	{name: "view_as", declared: "Pt: type = struct { a: u16, b: u16 }\n",
		lines: []string{"cache: [2]Pt = [Pt { a: 7, b: 7 }, Pt { a: 7, b: 7 }]", "flat: []u16 = view_as[u16](view(&cache))"}, holds: "flat[3] == 7"},
	{name: "span_as", declared: "Pt: type = struct { a: u16, b: u16 }\n",
		lines: []string{"cache: [2]Pt = [Pt { a: 7, b: 7 }, Pt { a: 7, b: 7 }]", "flat: [*]u16 = span_as[u16](span(&cache))"}, holds: "flat[3] == 7"},
}

// QueryNames lists the names of the layout queries and of the
// reinterpreting casts of the table.
func QueryNames() []string {
	names := make([]string, 0, len(queryNames))
	for _, q := range queryNames {
		names = append(names, q.name)
	}
	return names
}

// calling is a text whose function run makes the call of q after the
// lines given, and gives result where the call is the language's.
func (q queryName) calling(lines []string, result string) string {
	body := append(append(append([]string{}, q.lines...), lines...), q.holds+" ? ("+result+") | 1")
	return q.declared + block("pub run: (): u32", body...) + "\n"
}

// arrayValue is a value of the root that has elements: an array that
// holds 42 at index 7, which is the value of the binding the rows declare
// (valueDeclarations).
var arrayValue = declaration{kind: "array", text: "%N: [8]u32 = [1, 1, 1, 1, 1, 1, 1, 42]"}

// genericSum is a generic sum type, which the text that declares it
// applies by its name.
var genericSum = declaration{kind: "generic-sum", text: "%N[T]: type = Some: T | None"}

// genericRefinement is a refinement over an integer constant
// (docs/spec/20-types.md section 12.1): `%N[50]` is the refinement of the
// values below 50. Its base and the kind of its parameter are the type a
// variant's payload is of in the other declarations (partsFor), which is
// never the declaration's own name.
var genericRefinement = declaration{kind: "generic-refinement", text: "%N[K: %P]: type = %P where value < K", refinement: true}

// queryRows are the rows of an index expression that is spelled like a
// layout query or a reinterpreting cast, and of a generic refinement of
// the root, whose applications the checker finds by their spelling before
// it reads any call (typechecker/refinement_templates.go).
//
// A query and a cast are calls. The name before the bracket of the call
// is the query's and the cast's whatever the root declares under it, and
// that bracket holds a type; the same spelling without a call is an index
// expression like any other, the subscript of a value and the application
// of a type, whose bracket is read as any other bracket
// (docs/spec/83-modules.md section 3.4). The rows are written in the root
// alone: what a package's own text is told for them is library request
// D103's.
func queryRows() []Row {
	var rows []Row
	own := func(name string, d declaration, use, text, twinText string) {
		made := partsFor(name)
		rows = append(rows, Row{
			Part: RootOwnText, Name: name, Declared: d.kind, Other: InRoot, Use: use,
			Files: ownText(d.declare(name, made), text),
			Twin:  ownText(d.declare(OwnName, made), twinText),
			Alone: alone(d.declare(name, made)),
		})
	}
	// both is a row whose text means the root's declaration by %D: the
	// twin's text writes the name of its own there.
	both := func(name string, d declaration, use, text string) {
		own(name, d, use, strings.ReplaceAll(text, "%D", name), strings.ReplaceAll(text, "%D", OwnName))
	}
	// other is a row of another package's text beside a declaration of
	// the root.
	other := func(part, name string, d declaration, where, use, text string) {
		made := partsFor(name)
		rows = append(rows, Row{
			Part: part, Name: name, Declared: d.kind, Other: where, Use: use,
			Files: place(where, d.declare(name, made), text, otherArgument(name)),
			Twin:  place(where, d.declare(OwnName, made), text, otherArgument(name)),
			Alone: alone(d.declare(name, made)),
		})
	}
	binding := valueDeclarations[0]
	constructed := block("pub run: (): u32", "x := %D[50](42)", "x == 42 ? 42 | 1") + "\n"
	annotated := block("pub run: (): u32", "x: %D[50] = %D[50](42)", "x == 42 ? 42 | 1") + "\n"
	for _, q := range queryNames {
		// A value of the root under the name, subscripted by a binding of
		// the root under a builtin type's name and under the name of a
		// builtin that is called, and by a type of the root, which is no
		// value: the bracket of a subscript is the declaration. Beside
		// the call of the name, whose bracket is the builtin type.
		array := arrayValue.declare(q.name, parts{})
		subscript := "subscripts-a-value-under-" + q.name
		for _, b := range builtins {
			both(b.name, binding, subscript, array+"pub run: (): u32 = "+q.name+"[%D]\n")
			both(b.name, binding, subscript+"-beside-its-call", array+q.calling(nil, q.name+"[%D]"))
			if sampledNames[b.name] {
				for _, d := range []declaration{typeDeclarations[0], typeDeclarations[3], typeDeclarations[4], typeDeclarations[5]} {
					both(b.name, d, subscript, array+"pub run: (): u32 = "+q.name+"[%D]\n")
				}
			}
		}
		for _, name := range CalledBuiltinNames() {
			if name == q.name {
				continue
			}
			both(name, binding, subscript, array+"pub run: (): u32 = "+q.name+"[%D]\n")
			both(name, binding, subscript+"-beside-its-call", array+q.calling(nil, q.name+"[%D]"))
		}
		// A declaration of the root under the name itself, written without
		// a call: an array subscripted by a literal, and a generic record
		// and a generic sum type applied where a type stands. Beside the
		// call of the name, which stays the query and the cast.
		both(q.name, arrayValue, "subscripted-by-a-literal", "pub run: (): u32 = %D[7]\n")
		both(q.name, arrayValue, "subscripted-by-a-literal-beside-its-call", q.calling(nil, "%D[7]"))
		both(q.name, genericRecord, "applied-where-a-type-stands", block("pub run: (): u32", "b: %D[u32] = %D { v: 42 }", "b.v")+"\n")
		both(q.name, genericRecord, "applied-where-a-type-stands-beside-its-call", q.calling([]string{"b: %D[u32] = %D { v: 42 }"}, "b.v"))
		picks := "pick: (x: u32): %D[u32] = x > 5 ? .Some(x) | .None\n"
		both(q.name, genericSum, "applied-where-a-type-stands", picks+"pub run: (): u32 = pick(42) ? .Some(n) => n | .None => 1\n")
		both(q.name, genericSum, "applied-where-a-type-stands-beside-its-call", picks+q.calling(nil, "pick(42) ? .Some(n) => n | .None => 1"))
		// The call of the name beside each kind of declaration of the root
		// under it: the callee, the name before the bracket of the call,
		// is the query's and the cast's beside every one of them, a
		// refinement too, whose construction is a call without a bracket.
		for _, d := range append(append([]declaration{}, typeDeclarations...), binding, genericRecord, genericSum, genericRefinement) {
			both(q.name, d, "its-call", q.calling(nil, "42"))
		}
		both(q.name, typeDeclarations[0], "its-call-beside-a-construction", q.calling([]string{"x := %D(7)"}, "x == 7 ? 42 | 2"))
		both(q.name, genericRefinement, "its-call-beside-a-construction", q.calling([]string{"x := %D[50](42)"}, "x == 42 ? 42 | 2"))
		// A generic refinement of the root under the name. Its application
		// to an integer literal is the refinement's, called or not: the
		// checker gives it its instance before it reads any call. An
		// application to any other expression is refused as one of the
		// refinement's (OAK-T0602). With a name in the bracket the
		// application is left to the checker, which reads the query or the
		// cast: the twin's text writes the builtin's name there.
		both(q.name, genericRefinement, "constructed-by-its-application", constructed)
		both(q.name, genericRefinement, "annotated-by-its-application", annotated)
		both(q.name, genericRefinement, "constructed-and-broken", block("pub run: (): u32", "x := %D[50](77)", "x == 77 ? 42 | 1")+"\n")
		both(q.name, genericRefinement, "applied-to-a-constant-expression", block("pub run: (): u32", "x := %D[25 + 25](42)", "x == 42 ? 42 | 1")+"\n")
		named := "LIMIT: u32 = 50\n" + block("pub run: (): u32", "x := "+q.name+"[LIMIT](42)", "x == 42 ? 42 | 1") + "\n"
		own(q.name, genericRefinement, "applied-to-a-named-constant", named, named)
		// Another package's cast and query beside the root's generic
		// refinement under the name: the cast and the query, and at a
		// literal the one that is refused, whatever the root declares. A
		// package that declares nothing under `size_of` constructed the
		// root's refinement by `size_of[50](x)` while the root kept the
		// spelling of a type under a layout query's name.
		for _, where := range Others() {
			other(CalledBuiltin, q.name, genericRefinement, where, "its-call", q.calling(nil, "42"))
			other(CalledBuiltin, q.name, genericRefinement, where, "its-call-at-a-literal",
				block("pub run: (): u32", "x: u32 = 42", "y := "+q.name+"[50](x)", "42")+"\n")
		}
		// The call after a dot of a layout query's name is the plain call
		// of the name, which is no query: it names the root's declaration,
		// and is told what a call of that declaration is told.
		if typechecker.LayoutQueryName(q.name) {
			for _, d := range append(append([]declaration{}, typeDeclarations...), binding, valueDeclarations[1], genericRecord, genericSum, genericRefinement) {
				if d.guard {
					continue
				}
				both(q.name, d, "its-call-after-a-dot", block("pub run: (): u32", "xs: [3]u32 = [40, 1, 1]", "xs.%D() == 3 ? 42 | 1")+"\n")
			}
		}
	}
	// A generic refinement of the root under a builtin type's name. The
	// name written alone where a type stands, and in an array type, is the
	// builtin type (docs/spec/20-types.md section 11.0c): the twin's text
	// writes the builtin's name there. A call of the name without a
	// bracket constructs nothing, since a generic refinement has no
	// instance without its arguments, and is the builtin's conversion. The
	// checker's pass takes `[4]u8` for an application of `u8` wherever it
	// finds a generic refinement under the spelling, so another text's
	// array of the builtin, a package's and the library's, is held here
	// too: it is the array, with the builtin's layout.
	for _, b := range builtins {
		both(b.name, genericRefinement, "constructed-by-its-application", constructed)
		both(b.name, genericRefinement, "annotated-by-its-application", annotated)
		arrays := "pub run: (): u32 = size_of[[4]%N]() == 4 * size_of[%N]() ? 42 | 1"
		if b.literal != "" {
			bare := block("pub run: (): u32", "x: %N = %L", "x == %L ? 42 | 1")
			arrayed := block("pub run: (): u32", "xs: [2]%N = [%L, %L]", "xs[1] == %L ? 42 | 1")
			called := block("pub run: (): u32", "x := %N(%L)", "x == %L ? 42 | 1")
			write := strings.NewReplacer("%N", b.name, "%L", b.literal)
			own(b.name, genericRefinement, "its-bare-name-where-a-type-stands", write.Replace(bare)+"\n", write.Replace(bare)+"\n")
			own(b.name, genericRefinement, "an-array-of-its-name", write.Replace(arrayed)+"\n", write.Replace(arrayed)+"\n")
			if typechecker.ConstructorTypeName(b.name) {
				own(b.name, genericRefinement, "a-call-of-its-name-without-a-bracket", write.Replace(called)+"\n", write.Replace(called)+"\n")
			}
			arrays = block("pub run: (): u32", "xs: [4]%N = [%L, %L, %L, %L]", "(xs[3] == %L && size_of[[4]%N]() == 4 * size_of[%N]()) ? 42 | 1")
		}
		text := strings.NewReplacer("%N", b.name, "%L", b.literal).Replace(arrays) + "\n"
		for _, where := range Others() {
			other(BuiltinTypeName, b.name, genericRefinement, where, "an-array-of-the-builtin", text)
		}
		made := partsFor(b.name)
		for _, l := range libraries {
			rows = append(rows, Row{
				Part: LibraryBuiltin, Name: b.name, Declared: genericRefinement.kind, Other: l.where, Use: "its-own-text",
				Files: l.program(genericRefinement.declare(b.name, made)),
				Twin:  l.program(genericRefinement.declare(OwnName, made)),
				Alone: alone(genericRefinement.declare(b.name, made)),
			})
		}
	}
	// A generic refinement of the root under the name of a builtin that is
	// called by its name: the call without a bracket is the builtin's.
	for _, c := range calledBuiltins {
		if c.use != "" || typechecker.LayoutQueryName(c.name) {
			continue
		}
		own(c.name, genericRefinement, "a-call-of-its-name-without-a-bracket", c.text+"\n", c.text+"\n")
		both(c.name, genericRefinement, "constructed-by-its-application", constructed)
	}
	return rows
}

// labelRows are the rows of an identifier of the root's own text that is
// no name in scope (docs/spec/83-modules.md section 3.4), spelled like a
// declaration of the root that stands under an internal name: one that
// gave its name up, and a function under the name of a builtin that is
// called.
//
// The field an offset_of query names, a transition of a protocol with
// its fairness step, and a state of one are read off the syntax and
// never looked up: each keeps the spelling the program wrote, and the
// twin's text writes the same spelling beside the twin's declaration.
// The custody state of an owned buffer is looked up among the
// declarations, to be refused where it names one
// (docs/spec/92-ffi.md section 2.8.5): it names the root's declaration,
// and the twin's text names the twin's.
func labelRows() []Row {
	var rows []Row
	own := func(name string, d declaration, use, text, twinText string) {
		made := partsFor(name)
		rows = append(rows, Row{
			Part: RootOwnText, Name: name, Declared: d.kind, Other: InRoot, Use: use,
			Files: ownText(d.declare(name, made), text),
			Twin:  ownText(d.declare(OwnName, made), twinText),
			Alone: alone(d.declare(name, made)),
		})
	}
	field := func(name string) string {
		return "Rec: type = struct { a: u32, " + name + ": u32 }\npub run: (): u32 = offset_of[Rec](" + name + ") == 4 ? 42 | 1\n"
	}
	custody := func(state string) string {
		return "submit: (b: Buffer[f32, Host]): Buffer[f32, " + state + "] = c.extern(\"mlrt_submit\")\n" +
			"complete: (b: Buffer[f32, " + state + "]): Buffer[f32, Host] = c.extern(\"mlrt_complete\")\npub run: (): u32 = 42\n"
	}
	// machine is a protocol with one transition, a fairness assumption on
	// its step and a liveness property of its state, and a function that
	// takes the step once: the step is the variant of the transition's
	// name with an initial capital. Its data and its payload are one
	// byte, so that the liveness property is decided over 256 states;
	// the byte is spelled apart from the name the row's root declares.
	machine := func(transition, state, name string) string {
		step := strings.ToUpper(transition[:1]) + transition[1:]
		scalar := "u8"
		if name == scalar {
			scalar = "i8"
		}
		return "Gate: protocol = {\n  data { level: " + scalar + " }\n  init { level: " + scalar + "(9) }\n  initial " + state + "\n  " +
			transition + "(to: " + scalar + "): " + state + " -> " + state + " then { data.level = to }\n  fair " + transition + "\n  eventually " + state + "\n}\n" +
			block("pub run: (): u32", "store: [1]GateData", "data: [*]GateData = span(&store)", "data[0] = gate_initial_data()",
				"s: GateState = gate_initial()", "s = gate_next(s, data, ."+step+"("+scalar+"(42)))", "data[0].level == 42 ? 42 | 1") + "\n"
	}
	write := func(name string, declarations []declaration) {
		for _, d := range declarations {
			if d.guard {
				continue
			}
			own(name, d, "the-field-of-an-offset-query", field(name), field(name))
			// A name the checker's first scope holds for itself (`byte`)
			// is a declared type to the look-up whatever the root
			// declares: the twin's state is spelled the same.
			state := OwnName
			if typechecker.ScopeAlias(name) {
				state = name
			}
			own(name, d, "the-custody-state-of-a-buffer", custody(name), custody(state))
			// A state is spelled with an initial capital, and a
			// transition without one.
			if first := name[0]; first >= 'A' && first <= 'Z' {
				own(name, d, "a-state-of-a-protocol", machine("set", name, name), machine("set", name, name))
			} else {
				own(name, d, "a-transition-of-a-protocol", machine(name, "Idle", name), machine(name, "Idle", name))
			}
		}
	}
	for _, b := range builtins {
		write(b.name, append(append([]declaration{}, typeDeclarations...), valueDeclarations[0]))
	}
	for _, name := range CalledBuiltinNames() {
		write(name, everyDeclaration())
	}
	// A type parameter of the name: inside the declaration that has it,
	// the name is the parameter in every use (docs/spec/20-types.md
	// section 11.0b), a callee, a value and the name of a record literal
	// among them, and an instance replaces each with the argument. None
	// of them names the root's declaration. The twin's parameter is
	// spelled like the twin's declaration, as the row's is like the
	// row's: before a dot and a variant of the root's sum type the form
	// is read as that variant before any instance is made, and the
	// instance then says that its argument is no sum type.
	parameterUses := []struct{ use, text string }{
		{"a-type-parameter-called", block("g[%N]: (x: u32): u32", "y := %N(x)", "u32(y) + 35") + "\npub run: (): u32 = g[u32](7)\n"},
		{"a-type-parameter-called-with-what-the-builtin-takes", block("g[%N]: (x: %N): u32", "xs: [3]u32 = [40, 1, 1]", "%N(xs) + 39") + "\npub run: (): u32 = g[u32](7)\n"},
		{"a-type-parameter-read-as-a-value", "g[%N]: (x: u32): u32 = %N + 35\npub run: (): u32 = g[u32](7)\n"},
		{"a-type-parameter-in-a-record-literal", block("g[%N]: (x: u32): u32", "p := %N { v: true }", "42") + "\npub run: (): u32 = g[u32](7)\n"},
		{"a-type-parameter-before-a-dot", block("g[%N]: (x: u32): u32", "f := %N.Left(x)", "42") + "\npub run: (): u32 = g[u32](7)\n"},
		{"a-type-parameter-never-instantiated", block("g[%N]: (x: u32): u32", "y := %N(x)", "p := %N { v: true }", "%N + 35") + "\npub run: (): u32 = 42\n"},
	}
	// The payload of a sum type that applies a record to a parameter
	// spelled like a type in scope is refused (section 11.0b): there the
	// parameter is told from the root's type by nothing, and the twin's
	// parameter is spelled like the twin's type.
	ambiguous := "Box[T]: type = struct { held: T }\nPlain[%D, B]: type = Hold: Box[%D] | Other: B\npub run: (): u32 = 42\n"
	for _, d := range append(append([]declaration{}, typeDeclarations...), valueDeclarations[0]) {
		if d.guard {
			continue
		}
		names := append(BuiltinNames(), CalledBuiltinNames()...)
		for _, name := range names {
			for _, u := range parameterUses {
				own(name, d, u.use, strings.ReplaceAll(u.text, "%N", name), strings.ReplaceAll(u.text, "%N", OwnName))
			}
			if !typechecker.BuiltinType(name) && d.kind != "binding" {
				own(name, d, "a-type-parameter-under-a-record-in-a-payload", strings.ReplaceAll(ambiguous, "%D", name), strings.ReplaceAll(ambiguous, "%D", OwnName))
			}
		}
	}
	// A generic type whose parameter is spelled like the type itself,
	// `u8[u8, B]: type = Hold: u8 | Other: B`: the declaration's name is
	// the declaration, and every other identifier of the spelling inside
	// it is the parameter. Read with the parameter's uses, the name kept
	// the spelling the program wrote while every use of the type took
	// the name the root gives up, and the program one file accepts was
	// refused ("unknown type u8").
	namedLikeItsParameter := declaration{kind: "generic-sum-with-a-parameter-of-its-name", text: "%N[%N, B]: type = Hold: %N | Other: B"}
	applied := "read: (r: %D[u16, i64]): u16 = r ?\n  | .Hold(s) => s\n  | .Other(o) => u16(0)\n" +
		block("pub run: (): u32", "r: %D[u16, i64] = .Hold(300)", "u32(read(r)) == 300 ? 42 | 1") + "\n"
	for _, name := range append(BuiltinNames(), CalledBuiltinNames()...) {
		own(name, namedLikeItsParameter, "applied-at-two-types", strings.ReplaceAll(applied, "%D", name), strings.ReplaceAll(applied, "%D", OwnName))
	}
	// The declaration's own name after a dot, `%D.%D(42)`, is the variant
	// of a type that is another type (ownVariant; the rows of Rows). The
	// form is read as a variant beside every declaration whose one
	// variant stands under its name, a record and a refinement among
	// them, and is then refused, since such a type is no sum type: the
	// twin is told the same of the name of its own.
	for _, d := range append(append([]declaration{}, typeDeclarations...), genericRecord, genericRefinement) {
		if d.guard || d.kind == anotherType.kind {
			continue
		}
		for _, b := range builtins {
			own(b.name, d, "its-own-name-after-a-dot", ownVariant(b.name), ownVariant(OwnName))
		}
		for _, name := range CalledBuiltinNames() {
			own(name, d, "its-own-name-after-a-dot", ownVariant(name), ownVariant(OwnName))
		}
	}
	return rows
}

// quantifierRows are the rows of a quantifier form of a protocol's line
// in the root's own text. The lowering of a protocol reads the form off
// the syntax, in a guard, in an effect and in a side of a liveness
// property: the callee by its spelling, the second argument of the
// two-argument form as the label of a Bool field of the element, and in
// the predicate form a binder and a predicate over it, of which it
// writes a function as text. It looks none of the first two up
// (compiler/unscoped_names.go), so each keeps the spelling the program
// wrote beside any declaration of the root, and the twin's text writes
// the same spelling beside the twin's declaration.
//
// The binder of the predicate form is a binder: it binds its uses in the
// predicate, and beside a declaration of its spelling it is told what a
// local of that spelling is told. The twin binds the name of its own.
// The element's type is a name in scope, which the twin writes as the
// name of its own.
func quantifierRows() []Row {
	var rows []Row
	own := func(name string, d declaration, use, text, twinText string) {
		made := partsFor(name)
		rows = append(rows, Row{
			Part: RootOwnText, Name: name, Declared: d.kind, Other: InRoot, Use: use,
			Files: ownText(d.declare(name, made), text),
			Twin:  ownText(d.declare(OwnName, made), twinText),
			Alone: alone(d.declare(name, made)),
		})
	}
	machine := func(lines ...string) string {
		return "Gate: protocol = {\n  " + strings.Join(lines, "\n  ") + "\n}\n"
	}
	// legal gives 42 where the step `go` is legal in the initial state,
	// and taken gives 42 where the step, once taken, has set data.on.
	legal := "pub run: (): u32 = gate_legal(gate_initial(), gate_initial_data(), .Go) ? 42 | 1\n"
	taken := block("pub run: (): u32", "store: [1]GateData", "data: [*]GateData = span(&store)", "data[0] = gate_initial_data()",
		"s: GateState = gate_initial()", "s = gate_next(s, data, .Go)", "data[0].on ? 42 | 1") + "\n"
	// Each form holds of a field of three Bools that are all set.
	holds := map[string]string{"any": "any(data.acks)", "all": "all(data.acks)", "none": "!none(data.acks)", "count": "count(data.acks) >= 2"}
	places := []struct {
		use  string
		text func(form string) string
	}{
		{"a-quantifier-in-a-guard", func(form string) string {
			return machine("data { acks: [3]Bool }", "init { acks: [3]Bool{ true, true, true } }", "initial Idle", "go: Idle -> Idle when "+form) + legal
		}},
		{"a-quantifier-in-an-effect", func(form string) string {
			return machine("data { acks: [3]Bool, on: Bool }", "init { acks: [3]Bool{ true, true, true }, on: false }", "initial Idle",
				"go: Idle -> Idle then { data.on = "+form+" }") + taken
		}},
		{"a-quantifier-in-a-liveness-side", func(form string) string {
			return machine("data { acks: [3]Bool }", "init { acks: [3]Bool{ true, true, true } }", "initial Idle", "go: Idle -> Idle", "fair go",
				"eventually Idle -> "+form) + legal
		}},
	}
	// The callee of a form beside a value, a function, a record, a
	// refinement, a sum type and a generic refinement of the root under
	// the form's name.
	beside := []declaration{valueDeclarations[0], valueDeclarations[1], typeDeclarations[0], typeDeclarations[4], typeDeclarations[5], genericRefinement}
	for _, form := range QuantifierForms {
		for _, d := range beside {
			for _, place := range places {
				own(form, d, place.use, place.text(holds[form]), place.text(holds[form]))
			}
		}
	}
	// The second argument of the two-argument form, a field's label, the
	// binder of the predicate form, and the element's type, each spelled
	// like a name the root gives up: a builtin type's, a called
	// builtin's, a layout query's and a reinterpreting cast's.
	field := func(label string) string {
		return "Peer: type = struct { " + label + ": Bool }\n" +
			machine("data { peers: [2]Peer }", "init { peers: [2]Peer{ Peer { "+label+": true }, Peer { "+label+": true } } }", "initial Idle",
				"go: Idle -> Idle when all(data.peers, "+label+")") + legal
	}
	binder := func(name string) string {
		return "Peer: type = struct { acked: Bool }\n" +
			machine("data { peers: [2]Peer }", "init { peers: [2]Peer{ Peer { acked: true }, Peer { acked: true } } }", "initial Idle",
				"go: Idle -> Idle when count(data.peers, "+name+", "+name+".acked) >= 2") + legal
	}
	elements := func(name, guard string) string {
		return machine("data { peers: [2]"+name+" }", "init { peers: [2]"+name+"{ "+name+" { v: true }, "+name+" { v: true } } }", "initial Idle",
			"go: Idle -> Idle when "+guard) + legal
	}
	write := func(name string, declarations []declaration) {
		for _, d := range declarations {
			if d.guard {
				continue
			}
			own(name, d, "the-field-of-a-two-argument-quantifier", field(name), field(name))
			// Beside a function of the root under the name of a builtin
			// that is called, the binder is held under the function's
			// internal spelling, which the helper's text then holds: what
			// that program is told is the request about binders'
			// (library request D108), and no row here.
			if !d.function {
				own(name, d, "the-binder-of-a-predicate-quantifier", binder(name), binder(OwnName))
			}
		}
	}
	types := append(append([]declaration{}, typeDeclarations...), genericRefinement)
	for _, b := range builtins {
		write(b.name, append(append([]declaration{}, types...), valueDeclarations[0]))
	}
	called := map[string]bool{}
	for _, name := range append(CalledBuiltinNames(), QueryNames()...) {
		if called[name] {
			continue
		}
		called[name] = true
		write(name, append(append([]declaration{}, types...), valueDeclarations...))
		// An array of a record of the root under the name: where a type
		// stands, the name of a builtin that is called is the root's
		// record, and the helper of a predicate form names it as the
		// type of the element it binds.
		record := typeDeclarations[4]
		own(name, record, "the-elements-of-a-predicate-quantifier", elements(name, "count(data.peers, p, p.v) >= 2"), elements(OwnName, "count(data.peers, p, p.v) >= 2"))
		own(name, record, "the-elements-of-a-two-argument-quantifier", elements(name, "all(data.peers, v)"), elements(OwnName, "all(data.peers, v)"))
	}
	// The same in a text that is not the root's: a package, a module
	// nested in the root's file and a package two imports away write the
	// form, the field and the binder beside a declaration of the root
	// under the name, and mean what they mean beside any root. The
	// binder is the other text's own, and keeps its name in the twin.
	elsewhere := func(part, name string, d declaration, where, use, text string) {
		made := partsFor(name)
		rows = append(rows, Row{
			Part: part, Name: name, Declared: d.kind, Other: where, Use: use,
			Files: place(where, d.declare(name, made), text, otherArgument(name)),
			Twin:  place(where, d.declare(OwnName, made), text, otherArgument(name)),
			Alone: alone(d.declare(name, made)),
		})
	}
	for _, where := range []string{InPackage, InNested, TwoAway} {
		for _, other := range []struct {
			part, name string
			binding    bool
		}{{BuiltinTypeName, "u8", true}, {BuiltinTypeName, "any", true}, {CalledBuiltin, "len", false}, {CalledBuiltin, "size_of", false}} {
			declarations := append([]declaration{}, types...)
			if other.binding {
				declarations = append(declarations, valueDeclarations[0])
			}
			for _, d := range declarations {
				if d.guard {
					continue
				}
				if other.name == "any" {
					elsewhere(other.part, other.name, d, where, "a-quantifier-in-a-guard", places[0].text(holds["any"]))
				}
				elsewhere(other.part, other.name, d, where, "the-field-of-a-two-argument-quantifier", field(other.name))
				elsewhere(other.part, other.name, d, where, "the-binder-of-a-predicate-quantifier", binder(other.name))
			}
		}
	}
	return rows
}
