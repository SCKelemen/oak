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
	"strings"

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
var sampledKinds = map[string]bool{"refinement-above": true, "struct": true, "binding": true}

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
	// place where the two read a package's own text differently. The
	// pass asks one reading for the root and for every other package
	// (compiler/builtin_shadow.go, ownReading; library request D103),
	// and the table holds these rows as it holds the root's.
	PackageOwnText = "package-own-text"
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
		"a-type-argument", "a-scalar-view":
		// A single bracket after an expression is a type argument and a
		// subscript alike, and the checker tells them apart by what
		// stands before it: after a generic function, a layout query and
		// a reinterpreting cast the name is the builtin type, beside a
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
// name.
func ownText(declared, text string) map[string]string {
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
	sort.SliceStable(rows, func(i, j int) bool { return rows[i].Label() < rows[j].Label() })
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
