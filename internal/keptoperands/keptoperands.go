// Package keptoperands generates the programs of the table of source
// rewrites: for each rewrite the optimizer applies to the checked program,
// programs in which the part the rewrite removes is what gave a type to
// something it keeps.
//
// A build rewrites the program after it is checked
// (docs/spec/90-backend.md section 16): it expands calls of small helpers
// (compiler/inline.go), removes Boolean identities (compiler/canonical.go)
// and removes integer identities (compiler/canonical_integer.go). `oak vet`
// runs none of them. Each rewrite puts a part of an expression in the
// place of the whole, and a type in Oak comes from a position as well as
// from the expression (docs/spec/25-type-inference.md section 3a): a
// literal beside `u64(0)` is a u64 because `u64(0)` is, a conditional
// beside it is held to u64 arm by arm, a refined operand under an operator
// is read at its base. A rewrite that keeps such a part and removes what
// typed it leaves another program than the one that was checked.
//
// A row is one operator in one position at one type. Its program states
// the operator twice: in the subject as the rewrite matches it, and in the
// twin with the zero or the one written so that no rewrite matches it and
// its peer is typed as before: read from a binding of the package where
// the subject constructs it, and a difference of literals where the
// subject writes a bare literal. The two are one value by the language,
// so a closed theorem says that they agree, and main returns 42 when they
// do. Rows are numbered inside a program, so that many rows can share one
// build (Source).
package keptoperands

import (
	"fmt"
	"sort"
	"strconv"
	"strings"
)

// Value is what main returns when every row of a program agrees.
const Value = 42

// Row is one line of the table.
type Row struct {
	// Name is Pass, Rule, Form, Kept, Position and Type joined by dots.
	Name string
	// Pass is the rewrite's pass: integer, bool or inline, and float for
	// the operators no pass rewrites.
	Pass string
	// Rule is the rewrite as its pass names it: add-zero, double-not, and
	// for the inliner the way a parameter is bound or a tail is seated.
	Rule string
	// Form says on which side the removed operand stands and how the
	// program writes it.
	Form string
	// Kept is the shape of what the rewrite would keep.
	Kept string
	// Position is where the operator stands.
	Position string
	// Type is the type of the operator, or of the helper's parameter.
	Type string
	// Core marks the rows of the short table, which a test checks by
	// default.
	Core bool
	// Traps says that the row's program stops in Oak's trap: the operand
	// the rewrite keeps, or the one it would remove, divides by zero,
	// leaves a refinement or a range, or reads past an array. Such a
	// program holds its subject alone, so that a trap a rewrite took away
	// shows, and its theorem is one no prover may decide.
	Traps bool
	// Group names the rows a row may share a program with: the rows of
	// its own group. A row that gives a builtin type's name to a
	// refinement changes what that name constructs in the whole program,
	// and the rows with a local named like a machine-sized type are kept
	// together because the lanes do not agree on them.
	Group string

	needs   []string
	params  []param
	result  string
	subject body
	twin    body
}

// param is one parameter of a row's functions, and the argument main and
// the theorem pass for it in each of the two calls.
type param struct {
	name, typ    string
	first, other string
}

// body is one of the two functions of a row: its lines, the last of which
// is its value, and the declarations it needs at the top level.
type body struct {
	lines []string
	top   []string
	// before are statements that stand first in the function.
	before []string
	// generic is the name of the function's type parameter where the
	// function is generic: its first parameter, g, has that type, and
	// the type the row's functions are called at instantiates it.
	generic string
}

// scalar is a type of the table.
type scalar struct {
	name   string
	bits   int
	signed bool
	float  bool
	// top is a literal near the type's largest value: ten more passes the
	// range, or, at u128, the range of a u64.
	top string
	// narrow and wide are a narrower and a wider type of the same
	// signedness, and platform the machine-sized type of the same width;
	// each is empty where there is none.
	narrow, wide, platform string
	// narrowTop is the largest value of narrow.
	narrowTop string
}

var integers = []scalar{
	{name: "u8", bits: 8, top: "250", wide: "u16"},
	{name: "u16", bits: 16, top: "65530", narrow: "u8", narrowTop: "255", wide: "u32"},
	{name: "u32", bits: 32, top: "4294967290", narrow: "u16", narrowTop: "65535", wide: "u64", platform: "uint"},
	{name: "u64", bits: 64, top: "18446744073709551610", narrow: "u32", narrowTop: "4294967295", wide: "u128", platform: "uptr"},
	{name: "u128", bits: 128, top: "18446744073709551610", narrow: "u64", narrowTop: "18446744073709551615"},
	{name: "i8", bits: 8, signed: true, top: "122", wide: "i16"},
	{name: "i16", bits: 16, signed: true, top: "32762", narrow: "i8", narrowTop: "127", wide: "i32"},
	{name: "i32", bits: 32, signed: true, top: "2147483642", narrow: "i16", narrowTop: "32767", wide: "i64", platform: "int"},
	{name: "i64", bits: 64, signed: true, top: "9223372036854775802", narrow: "i32", narrowTop: "2147483647"},
	{name: "int", bits: 32, signed: true, top: "2147483642", narrow: "i16", narrowTop: "32767"},
	{name: "uint", bits: 32, top: "4294967290", narrow: "u16", narrowTop: "65535"},
}

var floats = []scalar{
	{name: "f32", bits: 32, float: true, top: "16777215.5"},
	{name: "f64", bits: 64, float: true, top: "9007199254740991.5"},
}

// constructible reports a type whose constructor over a literal the
// compiled lanes build. `int(0)` and `uint(0)` have no C
// (docs/notes/v1-roadmap-2026-11.md section 6, Q4).
func (t scalar) constructible() bool { return t.name != "int" && t.name != "uint" }

// The declarations rows share, by the name a row asks for them with.
func shared(name string) string {
	kind, typ, _ := strings.Cut(name, ":")
	switch kind {
	case "zero":
		return fmt.Sprintf("z_%s: %s = %s", typ, typ, zeroOf(typ))
	case "one":
		return fmt.Sprintf("o_%s: %s = %s", typ, typ, oneOf(typ))
	case "refined":
		return fmt.Sprintf("S_%s: type = %s where value < 4", typ, typ)
	case "record":
		return fmt.Sprintf("P_%s: type = struct { v: %s }", typ, typ)
	case "above":
		return fmt.Sprintf("B_%s: type = %s where value > 5", typ, typ)
	case "id":
		return fmt.Sprintf("id_%s: (v: %s): %s = v", typ, typ, typ)
	case "keep":
		return fmt.Sprintf("pub keep_%s: (v: %s): %s = v", typ, typ, typ)
	case "generic":
		return "gid[U]: (v: U): U = v"
	case "option":
		return "Opt[U]: type =\n  | Some: U\n  | None"
	case "seven":
		return fmt.Sprintf("seven_%s: (v: %s): %s = v + 7", typ, typ, typ)
	case "inside", "outside":
		// A refinement that takes the name of a builtin type: its
		// construction is a checked call, which holds for the zero and
		// the one inside the predicate and traps for them outside it
		// (docs/spec/20-types.md section 12).
		name, base, _ := strings.Cut(typ, ":")
		if kind == "inside" {
			return fmt.Sprintf("%s: type = %s where value < 4", name, base)
		}
		return fmt.Sprintf("%s: type = %s where value > 5", name, base)
	case "yes":
		return "yes: Bool = true"
	case "no":
		return "no: Bool = false"
	}
	panic("keptoperands: no shared declaration " + name)
}

func zeroOf(typ string) string {
	if typ == "f32" || typ == "f64" {
		return "0.0"
	}
	return "0"
}

func oneOf(typ string) string {
	if typ == "f32" || typ == "f64" {
		return "1.0"
	}
	return "1"
}

// The parameters a row's functions can take, by name, at the type t.
func parameter(name string, t scalar) param {
	switch name {
	case "c":
		return param{"c", "Bool", "true", "false"}
	case "b":
		return param{"b", "Bool", "true", "true"}
	case "d":
		return param{"d", "Bool", "false", "true"}
	case "x":
		return param{"x", t.name, t.top, t.top}
	case "y":
		return param{"y", t.name, three(t), three(t)}
	case "j":
		return param{"j", t.name, oneOf(t.name), oneOf(t.name)}
	case "n":
		return param{"n", t.narrow, t.narrowTop, t.narrowTop}
	case "m":
		return param{"m", t.narrow, "1", "1"}
	case "s":
		return param{"s", "S_" + t.name, "3", "3"}
	case "i":
		return param{"i", t.platform, "7", "7"}
	case "t":
		return param{"t", "[4]" + t.name, fmt.Sprintf("[4]%s{ %s, %s, %s, %s }", t.name, t.top, three(t), oneOf(t.name), zeroOf(t.name)), ""}
	case "p":
		return param{"p", "P_" + t.name, fmt.Sprintf("P_%s{ v: %s }", t.name, t.top), ""}
	case "bt":
		return param{"bt", "[2]Bool", "[2]Bool{ true, false }", ""}
	case "w":
		return param{"w", t.name, zeroOf(t.name), zeroOf(t.name)}
	case "v":
		return param{"v", t.name, strconv.Itoa(t.bits), strconv.Itoa(t.bits)}
	case "h":
		return param{"h", "f64", "3.0", "3.0"}
	case "e":
		return param{"e", "f64", "1.0e30", "1.0e30"}
	}
	panic("keptoperands: no parameter " + name)
}

func three(t scalar) string {
	if t.float {
		return "3.5"
	}
	return "3"
}

// operand is a shape of the operand a rewrite keeps.
type operand struct {
	name string
	// text writes the operand at a type; ok is false where the type has
	// no such operand.
	text func(t scalar) (text string, ok bool)
	// small is the same shape with a value an index or a shift count can
	// take, and empty where the shape has none.
	small func(t scalar) string
	// params and needs are the parameters and the shared declarations the
	// text names.
	params []string
	needs  []string
	// owned says that the operand has the operator's type whatever stands
	// beside it. Such an operand is crossed with the core positions
	// alone, but for the three marked everywhere: where an operator
	// stands matters to an operand that its position types.
	owned, everywhere bool
	// top are declarations of the operand's own, written once for the
	// subject and once for the twin: $FN in them, and in the text, is
	// the tag of the function that holds the operand.
	top []string
	// traps says that the operand stops the program for the row's
	// arguments.
	traps bool
}

func always(format string) func(scalar) (string, bool) {
	return func(t scalar) (string, bool) { return expand(format, t), true }
}

// expand writes a format over a type: $T the type, $A its top literal, $N
// the narrower type, $W the wider one.
func expand(format string, t scalar) string {
	return strings.NewReplacer("$T", t.name, "$A", t.top, "$N", t.narrow, "$W", t.wide).Replace(format)
}

func unsignedOnly(format string) func(scalar) (string, bool) {
	return func(t scalar) (string, bool) { return expand(format, t), !t.signed }
}

func signedOnly(format string) func(scalar) (string, bool) {
	return func(t scalar) (string, bool) { return expand(format, t), t.signed }
}

func withNarrow(format string) func(scalar) (string, bool) {
	return func(t scalar) (string, bool) { return expand(format, t), t.narrow != "" }
}

func withPlatform(format string) func(scalar) (string, bool) {
	return func(t scalar) (string, bool) { return expand(format, t), t.platform != "" }
}

func constructed(format string) func(scalar) (string, bool) {
	return func(t scalar) (string, bool) { return expand(format, t), t.constructible() }
}

// truncated writes the conversion of a float that traps outside the range
// of its type. The machine-sized types have none, and at u128 a compiled
// function traps on every input
// (docs/notes/v1-roadmap-2026-11.md section 6, Q55).
func truncated(format string) func(scalar) (string, bool) {
	return func(t scalar) (string, bool) { return expand(format, t), t.constructible() && t.name != "u128" }
}

func fixed(text string) func(scalar) string { return func(scalar) string { return text } }

// integerOperands are the shapes of an integer operand. The first group
// takes its type from its position, the second has a type of its own, and
// the third has a type of its own that is not the operator's.
var integerOperands = []operand{
	{name: "literal", text: always("$A"), small: fixed("1")},
	{name: "negated-literal", text: signedOnly("-3")},
	{name: "sum-of-literals", text: always("($A + 10)"), small: fixed("(1 + 1)")},
	{name: "difference-of-literals", text: always("(3 - 10)")},
	{name: "complement-of-a-literal", text: unsignedOnly("^3")},
	{name: "conditional-of-literals", text: always("(c ? $A | 3)"), small: fixed("(c ? 1 | 2)"), params: []string{"c"}},
	{name: "conditional-of-sums", text: always("(c ? ($A + 10) | 3)"), params: []string{"c"}},
	{name: "conditional-of-blocks", text: always("(c ? { $A } | { 3 })"), params: []string{"c"}},
	{name: "conditional-literal-and-name", text: always("(c ? $A | y)"), params: []string{"c", "y"}},
	{name: "conditional-name-and-literal", text: always("(c ? x | 3)"), small: fixed("(c ? j | 2)"), params: []string{"c", "x", "j"}},
	{name: "conditional-plus-name", text: always("((c ? $A | 3) + y)"), params: []string{"c", "y"}},
	{name: "negated-conditional", text: always("-(c ? 10 | 3)"), params: []string{"c"}},

	{name: "name", text: always("x"), small: fixed("j"), params: []string{"x", "j"}, owned: true, everywhere: true},
	{name: "name-plus-literal", text: always("(x + 10)"), small: fixed("(j + 1)"), params: []string{"x", "j"}, owned: true},
	{name: "literal-plus-name", text: always("(10 + x)"), params: []string{"x"}, owned: true},
	{name: "name-plus-conditional", text: always("(x + (c ? 10 | 3))"), params: []string{"c", "x"}, owned: true},
	{name: "negated-name", text: always("-x"), params: []string{"x"}, owned: true},
	{name: "conditional-of-names", text: always("(c ? x | y)"), params: []string{"c", "x", "y"}, owned: true, everywhere: true},
	{name: "conditional-of-blocks-of-names", text: always("(c ? { x } | { y })"), params: []string{"c", "x", "y"}, owned: true},
	{name: "constructor", text: constructed("$T($A)"), small: func(t scalar) string { return t.name + "(1)" }, owned: true},
	{name: "identity-inside", text: constructed("($T(0) + x)"), params: []string{"x"}, owned: true},
	{name: "call", text: always("id_$T(x)"), params: []string{"x"}, needs: []string{"id"}, owned: true, everywhere: true},
	{name: "call-of-a-literal", text: always("id_$T($A)"), needs: []string{"id"}, owned: true},
	{name: "exported-call", text: always("keep_$T(x)"), params: []string{"x"}, needs: []string{"keep"}, owned: true},
	{name: "generic-call", text: always("gid(x)"), params: []string{"x"}, needs: []string{"generic"}, owned: true},
	{name: "element", text: always("t[1]"), params: []string{"t"}, owned: true},
	{name: "field", text: always("p.v"), params: []string{"p"}, needs: []string{"record"}, owned: true},

	// Operands that stop the program or change it. An identity keeps its
	// operand once: a trap stays a trap, and a call that counts counts
	// once.
	{name: "quotient", text: always("(x / y)"), params: []string{"x", "y"}, owned: true},
	{name: "quotient-by-zero", text: always("(x / w)"), params: []string{"x", "w"}, owned: true, traps: true},
	{name: "remainder-by-zero", text: always("(x % w)"), params: []string{"x", "w"}, owned: true, traps: true},
	{name: "shift-by-the-width", text: unsignedOnly("(x << v)"), params: []string{"x", "v"}, owned: true, traps: true},
	{name: "element-past-the-array", text: always("t[x]"), params: []string{"t", "x"}, owned: true, traps: true},
	{name: "refinement-construction", text: always("S_$T(y)"), params: []string{"y"}, needs: []string{"refined"}, owned: true},
	{name: "refinement-construction-outside-its-predicate", text: always("S_$T(x)"), params: []string{"x"}, needs: []string{"refined"}, owned: true, traps: true},
	{name: "conversion-of-a-float", text: truncated("$T_trunc_f64(h)"), params: []string{"h"}, owned: true},
	{name: "conversion-of-a-float-past-its-range", text: truncated("$T_trunc_f64(e)"), params: []string{"e"}, owned: true, traps: true},
	{name: "call-with-an-effect", text: always("bump$FN(x)"), params: []string{"x"}, owned: true,
		top: []string{"c$FN: $T = 0", "bump$FN: (v: $T): $T {\n  c$FN = c$FN + 1\n  v + c$FN\n}"}},

	{name: "narrower-name", text: withNarrow("n"), params: []string{"n"}},
	{name: "conditional-of-narrower-names", text: withNarrow("(c ? n | m)"), params: []string{"c", "n", "m"}},
	{name: "conditional-narrower-and-name", text: withNarrow("(c ? n | x)"), params: []string{"c", "n", "x"}},
	{name: "conditional-name-and-narrower", text: withNarrow("(c ? x | n)"), params: []string{"c", "n", "x"}},
	{name: "refined-name", text: always("s"), params: []string{"s"}, needs: []string{"refined"}},
	{name: "conditional-of-refined-names", text: always("(c ? s | s)"), params: []string{"c", "s"}, needs: []string{"refined"}},
	{name: "conditional-refined-and-name", text: always("(c ? s | y)"), params: []string{"c", "s", "y"}, needs: []string{"refined"}},
	{name: "platform-name", text: withPlatform("i"), params: []string{"i"}},
	{name: "conditional-of-platform-names", text: withPlatform("(c ? i | i)"), params: []string{"c", "i"}},
}

// form is one way a rule's operator is written.
type form struct {
	rule string
	// name says which side the removed operand stands on.
	name string
	// write is the operator over the kept operand k and the removed one z.
	write func(k, z string) string
	// one says that the removed operand is a one and not a zero.
	one bool
	// bits says that the operator is defined for unsigned operands of one
	// width alone, and shift that the removed operand is a count.
	bits, shift bool
	// core marks the forms the short table keeps.
	core bool
}

func left(operator string) func(k, z string) string {
	return func(k, z string) string { return z + " " + operator + " " + k }
}

func right(operator string) func(k, z string) string {
	return func(k, z string) string { return k + " " + operator + " " + z }
}

// integerForms are the identities of compiler/canonical_integer.go.
var integerForms = []form{
	{rule: "add-zero", name: "zero-right", write: right("+"), core: true},
	{rule: "add-zero", name: "zero-left", write: left("+"), core: true},
	{rule: "sub-zero", name: "zero-right", write: right("-")},
	{rule: "mul-one", name: "one-right", write: right("*"), one: true, core: true},
	{rule: "mul-one", name: "one-left", write: left("*"), one: true},
	{rule: "div-one", name: "one-right", write: right("/"), one: true},
	{rule: "or-zero", name: "zero-right", write: right("|"), bits: true},
	{rule: "or-zero", name: "zero-left", write: left("|"), bits: true, core: true},
	{rule: "xor-zero", name: "zero-right", write: right("^"), bits: true},
	{rule: "xor-zero", name: "zero-left", write: left("^"), bits: true},
	{rule: "shift-zero", name: "left-shift", write: right("<<"), bits: true, shift: true},
	{rule: "shift-zero", name: "right-shift", write: right(">>"), bits: true, shift: true},
}

// spelling is one way the removed operand is written, and what stands for
// it in the twin.
type spelling struct {
	name string
	// of is the type the removed operand is written at: the operator's,
	// a wider one or a narrower one. Empty where the type has none.
	of func(t scalar) string
	// literal says that the operand is a bare literal.
	literal bool
	core    bool
	// refinement says that the program gives the name the operand is
	// constructed with to a refinement of the operator's type: "inside"
	// where the zero and the one are inside its predicate, "outside"
	// where they are not and the construction traps. The operand is then
	// no constant, whatever it is spelled like.
	refinement string
	// local says that the function declares a local function value
	// under the name the operand is constructed with, which is the
	// machine-sized type of the operator's width. The checker reads the
	// call as the constructor all the same.
	local bool
	// instance says that the subject is a generic function whose type
	// parameter is spelled like a builtin type, the name the operand is
	// constructed with: inside the function the name is the parameter
	// (docs/spec/20-types.md section 11.0b), and the operand is the
	// conversion to whatever instantiates it. The instance is "type", the
	// operator's type; "namesake", the builtin type the parameter is
	// spelled like; "refinement", a refinement of the operator's type
	// with the zero and the one inside its predicate; or "outside", one
	// with them outside it, whose construction traps.
	instance string
}

var spellings = []spelling{
	{name: "literal", of: func(t scalar) string { return t.name }, literal: true, core: true},
	{name: "constructor", of: func(t scalar) string {
		if !t.constructible() {
			return ""
		}
		return t.name
	}, core: true},
	{name: "wider-constructor", of: func(t scalar) string { return t.wide }},
	{name: "narrower-constructor", of: func(t scalar) string { return t.narrow }},
	{name: "refinement-of-a-type-name", of: fixedWidthNarrow, refinement: "inside"},
	{name: "refinement-of-a-type-name-outside-its-predicate", of: fixedWidthNarrow, refinement: "outside"},
	{name: "constructor-under-a-local-of-its-name", of: func(t scalar) string { return t.platform }, local: true},
	{name: "type-parameter-of-a-type-name-at-the-type", of: fixedWidthNarrow, instance: "type"},
	{name: "type-parameter-of-a-type-name-at-its-namesake", of: fixedWidthNarrow, instance: "namesake"},
	{name: "type-parameter-of-a-type-name-at-a-refinement", of: fixedWidthNarrow, instance: "refinement"},
	{name: "type-parameter-of-a-type-name-at-a-refinement-outside-its-predicate", of: fixedWidthNarrow, instance: "outside"},
}

// fixedWidthNarrow is the narrower type of a fixed-width type, whose name
// a refinement of the type can take.
func fixedWidthNarrow(t scalar) string {
	if !t.constructible() {
		return ""
	}
	return t.narrow
}

// special reports a spelling under which the removed operand is no plain
// constant. It is crossed with every identity, over a name and a literal,
// where the operator is bound and where it is the function's value.
func (s spelling) special() bool { return s.refinement != "" || s.local || s.instance != "" }

// stopping reports a spelling under which the removed operand stops the
// program: a construction outside its refinement's predicate.
func (s spelling) stopping() bool { return s.refinement == "outside" || s.instance == "outside" }

var (
	specialOperands  = map[string]bool{"name": true, "literal": true}
	specialPositions = map[string]bool{"inferred-binding": true, "result": true}
	// trapTypes are the types at which the table holds the rows that stop
	// in a trap. Such a row is a program of its own on every lane, and
	// which operand stops does not turn on the width: three unsigned
	// types and three signed ones, in the position where the operator is
	// the function's value.
	trapTypes = map[string]bool{"u8": true, "u32": true, "u64": true, "i8": true, "i32": true, "i64": true}
)

// stops reports whether the table holds a row that stops in a trap at
// this type and position.
func stops(t scalar, p position) bool { return trapTypes[t.name] && p.name == "result" }

// position is a place an operator can stand in.
type position struct {
	name string
	// small says that the operator is an index or a shift count.
	small bool
	// closed says that the place is no function's: the operand can name
	// no parameter.
	closed bool
	// core marks the positions the whole table crosses with every form;
	// the others are crossed with the core forms.
	core bool
	// place writes the functions around the operator e. twin is the same
	// operator as the twin writes it, and tag distinguishes the
	// declarations of the subject from the twin's.
	place func(t scalar, e, twin, tag string) placed
}

// placed is an operator in its position.
type placed struct {
	lines  []string
	top    []string
	params []string
	needs  []string
	// result is the function's result type, the operator's when empty.
	result string
}

func lines(format ...string) func(t scalar, e, twin, tag string) placed {
	return func(t scalar, e, twin, tag string) placed {
		out := make([]string, len(format))
		for i, line := range format {
			out[i] = strings.ReplaceAll(expand(line, t), "$E", e)
		}
		return placed{lines: out}
	}
}

func with(place func(t scalar, e, twin, tag string) placed, edit func(t scalar, p *placed)) func(t scalar, e, twin, tag string) placed {
	return func(t scalar, e, twin, tag string) placed {
		p := place(t, e, twin, tag)
		edit(t, &p)
		return p
	}
}

func using(params ...string) func(t scalar, p *placed) {
	return func(t scalar, p *placed) { p.params = append(p.params, params...) }
}

func needing(needs ...string) func(t scalar, p *placed) {
	return func(t scalar, p *placed) { p.needs = append(p.needs, needs...) }
}

func yielding(result string) func(t scalar, p *placed) {
	return func(t scalar, p *placed) { p.result = expand(result, t) }
}

func both(edits ...func(t scalar, p *placed)) func(t scalar, p *placed) {
	return func(t scalar, p *placed) {
		for _, edit := range edits {
			edit(t, p)
		}
	}
}

// integerPositions are the places an integer operator stands in. The
// value of every function passes the range of a narrower type or wraps in
// its own, so that an operator read at another width gives another value.
var integerPositions = []position{
	{name: "typed-binding", core: true, place: lines("r: $T = $E", "r")},
	{name: "inferred-binding", core: true, place: lines("q := $E", "q + 10")},
	{name: "result", core: true, place: lines("$E")},
	{name: "compared-with-a-name", core: true, place: with(lines("$E > y"), both(using("y"), yielding("Bool")))},
	{name: "negated", core: true, place: lines("-$E")},
	{name: "generic-argument", core: true, place: with(lines("gid($E)"), needing("generic"))},

	{name: "name-compared-with-it", place: with(lines("y < $E"), both(using("y"), yielding("Bool")))},
	{name: "compared-with-a-constructor", place: func(t scalar, e, twin, tag string) placed {
		if !t.constructible() {
			// `int(3)` and `uint(3)` have no C
			// (docs/notes/v1-roadmap-2026-11.md section 6, Q4).
			return placed{}
		}
		return placed{lines: []string{e + " > " + t.name + "(3)"}, result: "Bool"}
	}},
	{name: "compared-with-a-literal", place: with(lines("$E > 3"), yielding("Bool"))},
	{name: "plus-a-name", place: with(lines("$E + y"), using("y"))},
	{name: "name-plus-it", place: with(lines("y + $E"), using("y"))},
	{name: "argument", place: with(lines("id_$T($E)"), needing("id"))},
	{name: "exported-argument", place: with(lines("keep_$T($E)"), needing("keep"))},
	{name: "complemented", place: func(t scalar, e, twin, tag string) placed {
		if t.signed {
			return placed{}
		}
		return placed{lines: []string{"^" + paren(e)}}
	}},
	{name: "constructor-argument", place: func(t scalar, e, twin, tag string) placed {
		if !t.constructible() {
			return placed{}
		}
		return placed{lines: []string{t.name + "(" + e + ")"}}
	}},
	{name: "wider-constructor-argument", place: func(t scalar, e, twin, tag string) placed {
		if t.wide == "" {
			return placed{}
		}
		return placed{lines: []string{t.wide + "(" + e + ")"}, result: t.wide}
	}},
	{name: "wider-result", place: func(t scalar, e, twin, tag string) placed {
		if t.wide == "" {
			return placed{}
		}
		return placed{lines: []string{e}, result: t.wide}
	}},
	{name: "arm-of-a-conditional", place: with(lines("c ? $E | y"), using("c", "y"))},
	{name: "inferred-conditional", place: with(lines("q := c ? $E | y", "q + 10"), using("c", "y"))},
	{name: "condition", place: with(lines("$E > y ? x | y"), using("x", "y"))},
	{name: "assignment", place: with(lines("r: $T = y", "r = $E", "r"), using("y"))},
	{name: "element-of-an-inferred-array", place: with(lines("a := [$E, y]", "a[0] + 10"), using("y"))},
	{name: "element-of-a-typed-array", place: with(lines("a: [2]$T = [2]$T{ $E, y }", "a[0]"), using("y"))},
	{name: "field", place: with(lines("r := P_$T{ v: $E }", "r.v"), needing("record"))},
	{name: "discarded", place: with(lines("_ = $E", "y"), using("y"))},
	{name: "asserted", place: with(lines("assert($E == $E)", "y"), using("y"))},
	{name: "arm-of-a-match", place: with(lines("o: Opt[$T] = .Some(y)", "o ?", "  | .Some(v) => $E", "  | .None => y"), both(using("y"), needing("option")))},
	{name: "index", small: true, place: with(lines("t[$E]"), using("t"))},
	{name: "shift-count", small: true, place: func(t scalar, e, twin, tag string) placed {
		if t.signed || !t.constructible() {
			// A shift of a `uint` by a name has no C either
			// (docs/notes/v1-roadmap-2026-11.md section 6, Q4).
			return placed{}
		}
		return placed{lines: []string{"y << " + paren(e)}, params: []string{"y"}}
	}},
	{name: "package-binding", closed: true, place: func(t scalar, e, twin, tag string) placed {
		return placed{top: []string{"k" + tag + ": " + t.name + " = " + e}, lines: []string{"k" + tag}}
	}},
	{name: "function-of-a-body", place: func(t scalar, e, twin, tag string) placed {
		return placed{lines: []string{"inner: ($INNER): " + t.name + " = " + e, "inner($ARGS)"}}
	}},
	{name: "generic-function", place: func(t scalar, e, twin, tag string) placed {
		return placed{top: []string{"gen" + tag + "[U]: ($WPARAMS): " + t.name + " = " + e}, lines: []string{"gen" + tag + "($WARGS)"}}
	}},
	{name: "theorem", place: func(t scalar, e, twin, tag string) placed {
		if !strings.HasPrefix(tag, "f") {
			return placed{lines: []string{"y"}, params: []string{"y"}}
		}
		return placed{top: []string{"p" + tag + ": theorem ($PARAMS) { " + paren(e) + " == " + paren(twin) + " }"}, lines: []string{"y"}, params: []string{"y"}}
	}},
	{name: "static-assertion", closed: true, place: func(t scalar, e, twin, tag string) placed {
		if !strings.HasPrefix(tag, "f") {
			return placed{lines: []string{"y"}, params: []string{"y"}}
		}
		return placed{top: []string{"static_assert(" + paren(e) + " == " + paren(e) + ")"}, lines: []string{"y"}, params: []string{"y"}}
	}},
}

func paren(e string) string {
	if strings.HasPrefix(e, "(") && strings.HasSuffix(e, ")") && balanced(e[1:len(e)-1]) {
		return e
	}
	return "(" + e + ")"
}

// balanced reports text whose parentheses close in order, so that the
// pair around it is one pair.
func balanced(text string) bool {
	depth := 0
	for _, r := range text {
		switch r {
		case '(':
			depth++
		case ')':
			depth--
			if depth < 0 {
				return false
			}
		}
	}
	return depth == 0
}

// Rows returns the whole table, in a fixed order.
func Rows() []Row {
	var rows []Row
	rows = append(rows, integerRows()...)
	rows = append(rows, floatRows()...)
	rows = append(rows, boolRows()...)
	rows = append(rows, inlineRows()...)
	seen := map[string]bool{}
	for _, row := range rows {
		if seen[row.Name] {
			panic("keptoperands: two rows are named " + row.Name)
		}
		seen[row.Name] = true
	}
	return rows
}

// CoreRows returns the rows of the short table.
func CoreRows() []Row {
	var core []Row
	for _, row := range Rows() {
		if row.Core {
			core = append(core, row)
		}
	}
	return core
}

// integerRows crosses the identities with the operands, the positions and
// the types: every form in the core positions, and the core forms in
// every position. The removed operand is written at another width than
// the operator's beside the sums alone, where the operator widens.
func integerRows() []Row {
	var rows []Row
	for _, t := range integers {
		for _, f := range integerForms {
			if f.bits && t.signed {
				continue
			}
			for _, s := range spellings {
				if !s.core && !s.special() && f.rule != "add-zero" {
					continue
				}
				of := s.of(t)
				if of == "" {
					continue
				}
				for _, p := range integerPositions {
					if !p.core && !(f.core && s.core) {
						continue
					}
					if s.special() && !specialPositions[p.name] {
						continue
					}
					if s.stopping() && !stops(t, p) {
						continue
					}
					for _, k := range integerOperands {
						if !p.core && k.owned && !k.everywhere {
							continue
						}
						if s.special() && !specialOperands[k.name] {
							continue
						}
						if p.name == "asserted" && len(k.top) != 0 {
							// The assertion states the operator twice, and
							// an operand that writes is not the same twice.
							continue
						}
						if k.traps && (!stops(t, p) || !s.core) {
							continue
						}
						row, ok := integerRow(t, f, s, of, p, k)
						if ok {
							rows = append(rows, row)
						}
					}
				}
			}
		}
	}
	return rows
}

// The short table: one identity of each pass and the expansion, in the
// positions that give a type and the one that gives none, at three types.
var (
	shortTypes     = map[string]bool{"u8": true, "u64": true, "i32": true}
	shortForms     = map[string]bool{"zero-left-constructor": true, "zero-right-literal": true}
	shortPositions = map[string]bool{"inferred-binding": true, "result": true, "compared-with-a-name": true}
)

func (row Row) short() bool {
	if row.Pass == "inline" && strings.Contains(row.Kept, "refinement-named-like-its-type") {
		// A literal the inliner binds beside a refinement named like the
		// parameter's type, inside the predicate and outside it.
		return row.Type == "u8" || row.Type == "i32"
	}
	if !shortTypes[row.Type] || !shortPositions[row.Position] {
		return false
	}
	switch row.Pass {
	case "integer":
		if strings.Contains(row.Form, "refinement-of-a-type-name") || strings.Contains(row.Form, "type-parameter-of-a-type-name") {
			// One identity with a zero that is no constant, on each side.
			return row.Rule == "add-zero" && row.Position == "result"
		}
		return row.Rule == "add-zero" && shortForms[row.Form]
	case "bool":
		return row.Type == "u8" && (row.Form == "true-right" || row.Form == "prefix" || row.Form == "equal-true-left")
	case "inline":
		return row.Position != "result"
	}
	return false
}

func integerRow(t scalar, f form, s spelling, of string, p position, k operand) (Row, bool) {
	kept, ok := k.text(t)
	if !ok {
		return Row{}, false
	}
	if p.small {
		if k.small == nil {
			return Row{}, false
		}
		kept = k.small(t)
	}
	if p.closed && len(k.params) != 0 {
		return Row{}, false
	}
	// The twin reads the zero or the one from a binding of the type the
	// removed operand has: the type it is written at, or the operator's
	// where it is the construction of a refinement of that type.
	twinOf := of
	if s.refinement != "" || s.instance != "" && s.instance != "namesake" {
		// At its namesake the parameter is the narrower builtin, and the
		// operand is a zero of that type, as the narrower constructor
		// writes it.
		twinOf = t.name
	}
	removed, twinRemoved := "0", "z_"+twinOf
	needs := []string{"zero:" + twinOf}
	if f.one {
		removed, twinRemoved = "1", "o_"+twinOf
		needs = []string{"one:" + twinOf}
	}
	switch {
	case s.literal:
		// The twin of a bare zero or one is a difference of literals. It
		// is typed as the literal is, by whatever types the literal, so
		// the twin is a program wherever the subject is one; and no
		// identity matches it, since its right operand is no zero.
		twinRemoved, needs = "(1 - 1)", nil
		if f.one {
			twinRemoved = "(2 - 1)"
		}
	case !s.literal:
		removed = of + "(" + removed + ")"
	}
	tagged := func(text, tag string) string { return strings.ReplaceAll(text, "$FN", tag) }
	subject, twin := f.write(tagged(kept, "f§"), removed), f.write(tagged(kept, "g§"), twinRemoved)
	placedSubject := p.place(t, "("+subject+")", "("+twin+")", "f§")
	placedTwin := p.place(t, "("+twin+")", "("+twin+")", "g§")
	if len(placedSubject.lines) == 0 {
		return Row{}, false
	}
	row := Row{
		Pass: "integer", Rule: f.rule, Form: f.name + "-" + s.name, Kept: k.name, Position: p.name, Type: t.name,
		result: placedSubject.result,
		Traps:  k.traps || s.stopping(),
	}
	if row.result == "" {
		row.result = t.name
	}
	names := append(append([]string{}, k.params...), placedSubject.params...)
	if p.small {
		names = without(names, "x")
	} else {
		names = without(names, "j")
	}
	row.params = parameters(t, names)
	for _, need := range append(append(needs, k.needs...), placedSubject.needs...) {
		row.needs = append(row.needs, qualify(need, t))
	}
	row.subject = body{lines: placedSubject.lines, top: placedSubject.top}
	row.twin = body{lines: placedTwin.lines, top: placedTwin.top}
	for _, top := range k.top {
		row.subject.top = append(row.subject.top, tagged(expand(top, t), "f§"))
		row.twin.top = append(row.twin.top, tagged(expand(top, t), "g§"))
	}
	switch {
	case s.refinement != "":
		row.Group = s.refinement + ":" + of + ":" + t.name
		row.needs = append(row.needs, row.Group)
	case s.instance != "":
		// The subject is generic over a parameter spelled like the
		// builtin type the operand is constructed with, and the row's
		// functions are called at the instance: the first parameter of
		// each is of the instance's type, and of the parameter's in the
		// subject.
		instance := param{"g", t.name, "0", "0"}
		switch s.instance {
		case "namesake":
			instance = param{"g", of, "1", "1"}
		case "refinement":
			instance = param{"g", "S_" + t.name, "3", "3"}
			row.needs = append(row.needs, "refined:"+t.name)
		case "outside":
			instance = param{"g", "B_" + t.name, "9", "9"}
			row.needs = append(row.needs, "above:"+t.name)
		}
		row.params = append([]param{instance}, row.params...)
		row.subject.generic = of
	case s.local:
		// A group of their own: the lanes are known not to agree on these
		// rows (the compiled lanes call the local where no rewrite removes
		// the call), and a row that differs is run again alone with every
		// row of its program.
		row.Group = "local:" + of
		row.needs = append(row.needs, "seven:"+t.name)
		row.subject.before = []string{of + ": (" + t.name + ") -> " + t.name + " = seven_" + t.name}
	}
	row.name()
	return row, true
}

func (row *Row) name() {
	row.Name = strings.Join([]string{row.Pass, row.Rule, row.Form, row.Kept, row.Position, row.Type}, ".")
	row.Core = row.short()
	if row.Traps {
		// The twin of a row that stops is its subject: a twin that stopped
		// as well would hide a trap that a rewrite took out of the subject.
		row.twin = row.subject.under("g§", "H§")
	}
}

// under returns the body with its declarations under names of their own,
// as the twin of the same text needs them.
func (b body) under(function, helper string) body {
	own := strings.NewReplacer("f§", function, "h§", helper)
	var out body
	for _, top := range b.top {
		out.top = append(out.top, own.Replace(top))
	}
	for _, line := range b.before {
		out.before = append(out.before, own.Replace(line))
	}
	for _, line := range b.lines {
		out.lines = append(out.lines, own.Replace(line))
	}
	out.generic = b.generic
	return out
}

func without(names []string, name string) []string {
	var out []string
	for _, n := range names {
		if n != name {
			out = append(out, n)
		}
	}
	return out
}

// qualify gives a shared declaration its type where its name states none.
func qualify(need string, t scalar) string {
	if strings.Contains(need, ":") || need == "generic" || need == "option" || need == "yes" || need == "no" {
		return need
	}
	return need + ":" + t.name
}

// parameters orders the parameters a row names, each once.
func parameters(t scalar, names []string) []param {
	order := []string{"c", "b", "d", "x", "y", "j", "w", "v", "n", "m", "s", "i", "t", "p", "bt", "h", "e"}
	wanted := map[string]bool{}
	for _, name := range names {
		wanted[name] = true
	}
	var out []param
	for _, name := range order {
		if wanted[name] {
			out = append(out, parameter(name, t))
		}
	}
	return out
}

// floatRows are the float operators that have the form of an identity and
// are none (x + 0.0 is not x for a negative zero): no pass rewrites them,
// and the table holds that.
func floatRows() []Row {
	operands := []operand{
		{name: "literal", text: always("$A")},
		{name: "conditional-of-literals", text: always("(c ? $A | 3.5)"), params: []string{"c"}},
		{name: "name", text: always("x"), params: []string{"x"}},
		{name: "conditional-of-names", text: always("(c ? x | y)"), params: []string{"c", "x", "y"}},
	}
	forms := []form{
		{rule: "add-zero", name: "zero-right", write: right("+")},
		{rule: "add-zero", name: "zero-left", write: left("+")},
		{rule: "sub-zero", name: "zero-right", write: right("-")},
		{rule: "mul-one", name: "one-right", write: right("*"), one: true},
		{rule: "mul-one", name: "one-left", write: left("*"), one: true},
		{rule: "div-one", name: "one-right", write: right("/"), one: true},
	}
	positions := []position{
		{name: "typed-binding", place: lines("r: $T = $E", "r")},
		{name: "inferred-binding", place: lines("q := $E", "q + 10.0")},
		{name: "result", place: lines("$E")},
		{name: "compared-with-a-name", place: with(lines("$E > y"), both(using("y"), yielding("Bool")))},
		{name: "negated", place: lines("-$E")},
	}
	var rows []Row
	for _, t := range floats {
		for _, f := range forms {
			for _, literal := range []bool{true, false} {
				for _, p := range positions {
					for _, k := range operands {
						kept, _ := k.text(t)
						removed, twinRemoved, need := "0.0", "z_"+t.name, "zero:"+t.name
						if f.one {
							removed, twinRemoved, need = "1.0", "o_"+t.name, "one:"+t.name
						}
						spelled := "literal"
						if !literal {
							removed, spelled = t.name+"("+removed+")", "constructor"
						}
						subject, twin := f.write(kept, removed), f.write(kept, twinRemoved)
						placedSubject := p.place(t, "("+subject+")", "("+twin+")", "f§")
						placedTwin := p.place(t, "("+twin+")", "("+twin+")", "g§")
						row := Row{Pass: "float", Rule: f.rule, Form: f.name + "-" + spelled, Kept: k.name, Position: p.name, Type: t.name, result: placedSubject.result}
						if row.result == "" {
							row.result = t.name
						}
						row.params = parameters(t, append(append([]string{}, k.params...), placedSubject.params...))
						row.needs = []string{need}
						row.subject = body{lines: placedSubject.lines}
						row.twin = body{lines: placedTwin.lines}
						row.name()
						rows = append(rows, row)
					}
				}
			}
		}
	}
	return rows
}

// boolRows are the identities of compiler/canonical.go. The operand a
// Boolean identity keeps is a Bool whatever stands beside it; what its
// parts are typed by is the question, so the operands compare integers at
// every type.
func boolRows() []Row {
	type boolForm struct {
		rule, name string
		write      func(k string) string
		twin       func(k string) string
		needs      []string
	}
	forms := []boolForm{
		{"double-not", "prefix", func(k string) string { return "!!" + k }, func(k string) string { return "!(no || !" + k + ")" }, []string{"no"}},
		{"and-identity", "true-right", func(k string) string { return k + " && true" }, func(k string) string { return k + " && yes" }, []string{"yes"}},
		{"and-identity", "true-left", func(k string) string { return "true && " + k }, func(k string) string { return "yes && " + k }, []string{"yes"}},
		{"or-identity", "false-right", func(k string) string { return k + " || false" }, func(k string) string { return k + " || no" }, []string{"no"}},
		{"or-identity", "false-left", func(k string) string { return "false || " + k }, func(k string) string { return "no || " + k }, []string{"no"}},
		{"compare-bool", "equal-true-right", func(k string) string { return k + " == true" }, func(k string) string { return k + " == yes" }, []string{"yes"}},
		{"compare-bool", "equal-true-left", func(k string) string { return "true == " + k }, func(k string) string { return "yes == " + k }, []string{"yes"}},
		{"compare-bool", "unequal-false-right", func(k string) string { return k + " != false" }, func(k string) string { return k + " != no" }, []string{"no"}},
		{"compare-bool", "unequal-false-left", func(k string) string { return "false != " + k }, func(k string) string { return "no != " + k }, []string{"no"}},
	}
	operands := []operand{
		{name: "name", text: always("b"), params: []string{"b"}},
		{name: "negated-name", text: always("!b"), params: []string{"b"}},
		{name: "conjunction", text: always("(b && d)"), params: []string{"b", "d"}},
		{name: "conditional-of-names", text: always("(c ? b | d)"), params: []string{"c", "b", "d"}},
		{name: "conditional-of-literals", text: always("(c ? true | false)"), params: []string{"c"}},
		{name: "element", text: always("bt[1]"), params: []string{"bt"}},
		{name: "generic-call", text: always("gid(b)"), params: []string{"b"}, needs: []string{"generic"}},
		{name: "comparison-of-names", text: always("(x > y)"), params: []string{"x", "y"}},
		{name: "comparison-of-literals", text: always("($A > 3)")},
		{name: "comparison-literal-and-name", text: always("($A > y)"), params: []string{"y"}},
		{name: "comparison-literal-and-constructor", text: constructed("($A > $T(3))")},
		{name: "comparison-of-sums", text: always("((x + 10) < (y + 10))"), params: []string{"x", "y"}},
		{name: "comparison-of-literal-sums", text: constructed("(($T(0) + $A) > (3 + 10))")},
		{name: "conditional-of-comparisons", text: always("(c ? $A > y | y > x)"), params: []string{"c", "x", "y"}},
		{name: "comparison-of-conditionals", text: always("((c ? x | 3) > (c ? 3 | y))"), params: []string{"c", "x", "y"}},
		{name: "equality-of-refined-names", text: always("(s == s)"), params: []string{"s"}, needs: []string{"refined"}},
		// Operands that stop the program or change it.
		{name: "comparison-of-a-quotient-by-zero", text: always("((x / w) > y)"), params: []string{"x", "w", "y"}, traps: true},
		{name: "call-with-an-effect", text: always("flag$FN(b)"), params: []string{"b"},
			top: []string{"n$FN: u32 = 0", "flag$FN: (v: Bool): Bool {\n  n$FN = n$FN + 1\n  (n$FN & 1) == 1 ? v | !v\n}"}},
	}
	positions := []position{
		{name: "typed-binding", core: true, place: lines("r: Bool = $E", "r")},
		{name: "inferred-binding", core: true, place: lines("q := $E", "q")},
		{name: "result", core: true, place: lines("$E")},
		{name: "condition", core: true, place: with(lines("$E ? y | 3"), using("y"))},
		{name: "negated", place: lines("!$E")},
		{name: "conjunct", place: with(lines("$E && b"), using("b"))},
		{name: "disjunct", place: with(lines("d || $E"), using("d"))},
		{name: "generic-argument", place: with(lines("gid($E)"), needing("generic"))},
		{name: "arm-of-a-conditional", place: with(lines("c ? $E | d"), using("c", "d"))},
		{name: "inferred-conditional", place: with(lines("q := c ? $E | d", "q"), using("c", "d"))},
		{name: "assignment", place: with(lines("r: Bool = d", "r = $E", "r"), using("d"))},
		{name: "element-of-an-inferred-array", place: with(lines("a := [$E, d]", "a[0]"), using("d"))},
		{name: "asserted", place: with(lines("assert($E || !$E)", "d"), using("d"))},
		{name: "compared", place: with(lines("$E == d"), using("d"))},
		{name: "package-binding", closed: true, place: func(t scalar, e, twin, tag string) placed {
			return placed{top: []string{"k" + tag + ": Bool = " + e}, lines: []string{"k" + tag}}
		}},
		{name: "generic-function", place: func(t scalar, e, twin, tag string) placed {
			return placed{top: []string{"gen" + tag + "[U]: ($WPARAMS): Bool = " + e}, lines: []string{"gen" + tag + "($WARGS)"}}
		}},
		// A type parameter may be spelled like a builtin type, and inside
		// the function the name is the parameter: the identity stands
		// among operands of the parameter's type, instantiated at Bool.
		{name: "function-with-a-type-parameter-named-Bool", place: func(t scalar, e, twin, tag string) placed {
			return placed{top: []string{"gen" + tag + "[Bool]: ($PARAMS): Bool = " + e}, lines: []string{"gen" + tag + "($ARGS)"}}
		}},
		{name: "theorem", place: func(t scalar, e, twin, tag string) placed {
			if !strings.HasPrefix(tag, "f") {
				return placed{lines: []string{"d"}, params: []string{"d"}}
			}
			return placed{top: []string{"p" + tag + ": theorem ($PARAMS) { " + paren(e) + " == " + paren(twin) + " }"}, lines: []string{"d"}, params: []string{"d"}}
		}},
	}
	var rows []Row
	for _, t := range integers {
		for _, f := range forms {
			for _, p := range positions {
				for _, k := range operands {
					kept, ok := k.text(t)
					if !ok || p.closed && len(k.params) != 0 || k.traps && !stops(t, p) {
						continue
					}
					if p.name == "function-with-a-type-parameter-named-Bool" && !strings.ContainsAny(strings.Join(k.params, " "), "bcd") {
						// Nothing but a Bool parameter instantiates it.
						continue
					}
					if p.name == "asserted" && len(k.top) != 0 {
						// The assertion states the operator twice, and an
						// operand that writes is not the same twice.
						continue
					}
					// An operand that names no integer is one row, at u8.
					typed := strings.ContainsAny(strings.Join(k.params, ""), "xysw") || strings.Contains(kept, t.top)
					if !typed && t.name != "u8" {
						continue
					}
					tagged := func(text, tag string) string { return strings.ReplaceAll(text, "$FN", tag) }
					subject, twin := f.write(tagged(kept, "f§")), f.twin(tagged(kept, "g§"))
					placedSubject := p.place(t, "("+subject+")", "("+twin+")", "f§")
					placedTwin := p.place(t, "("+twin+")", "("+twin+")", "g§")
					row := Row{Pass: "bool", Rule: f.rule, Form: f.name, Kept: k.name, Position: p.name, Type: t.name, result: "Bool", Traps: k.traps}
					if p.name == "condition" {
						row.result = t.name
					}
					row.params = parameters(t, append(append([]string{}, k.params...), placedSubject.params...))
					for _, need := range append(append(append([]string{}, f.needs...), k.needs...), placedSubject.needs...) {
						row.needs = append(row.needs, qualify(need, t))
					}
					row.subject = body{lines: placedSubject.lines, top: placedSubject.top}
					row.twin = body{lines: placedTwin.lines, top: placedTwin.top}
					for _, top := range k.top {
						row.subject.top = append(row.subject.top, tagged(expand(top, t), "f§"))
						row.twin.top = append(row.twin.top, tagged(expand(top, t), "g§"))
					}
					row.name()
					rows = append(rows, row)
				}
			}
		}
	}
	return rows
}

// inlineRows are the calls compiler/inline.go expands. A call types each
// argument by its parameter and its value by the declared result
// (docs/spec/20-types.md section 3.1); the expansion removes the call. The
// twin calls the same helper declared `pub`, which is never expanded.
func inlineRows() []Row {
	type helper struct {
		rule, name string
		// declare writes the helper under a name, and call the call of it.
		declare func(t scalar, name string) (string, bool)
		call    func(t scalar, name string) string
		params  []string
		needs   []string
		// only names the positions the helper is crossed with, all of
		// them when it is nil; group is the group of rows its program
		// belongs to, for a helper whose program gives a builtin type's
		// name to a refinement; traps says that the call stops the
		// program.
		only  map[string]bool
		group func(t scalar) string
		traps bool
	}
	// constructed is a helper whose parameter is of a builtin type and
	// whose body constructs the refinement the program names like that
	// type: where a type is written the name is the builtin's, and where
	// it is called it is the refinement's construction, which asks the
	// predicate of the value the literal has at the builtin type.
	constructed := func(t scalar, name string) (string, bool) {
		return name + ": (k: " + t.name + "): " + t.wide + " = " + t.name + "(k)", t.wide != "" && t.constructible()
	}
	namedLikeItsType := func(t scalar) string { return "outside:" + t.name + ":" + t.wide }
	unary := func(body string) func(t scalar, name string) (string, bool) {
		return func(t scalar, name string) (string, bool) {
			return name + ": (k: " + t.name + "): " + t.name + " = " + expand(body, t), true
		}
	}
	nullary := func(body string, ok func(scalar) bool) func(t scalar, name string) (string, bool) {
		return func(t scalar, name string) (string, bool) {
			return name + ": (): " + t.name + " = " + expand(body, t), ok == nil || ok(t)
		}
	}
	calling := func(argument string) func(t scalar, name string) string {
		return func(t scalar, name string) string { return name + "(" + expand(argument, t) + ")" }
	}
	unsigned := func(t scalar) bool { return !t.signed }
	signed := func(t scalar) bool { return t.signed }
	narrow := func(t scalar) bool { return t.narrow != "" }
	helpers := []helper{
		// What stands for a parameter: a literal inside the conversion of
		// its type, a typed temporary, or the caller's name.
		{rule: "argument", name: "literal", declare: unary("k"), call: calling("$A")},
		{rule: "argument", name: "negated-literal", declare: func(t scalar, name string) (string, bool) {
			text, _ := unary("k")(t, name)
			return text, t.signed
		}, call: calling("-3")},
		{rule: "argument", name: "sum-of-literals", declare: unary("k"), call: calling("$A + 10")},
		{rule: "argument", name: "complement-of-a-literal", declare: func(t scalar, name string) (string, bool) {
			text, _ := unary("k")(t, name)
			return text, !t.signed
		}, call: calling("^3")},
		{rule: "argument", name: "conditional-of-literals", declare: unary("k"), call: calling("c ? $A | 3"), params: []string{"c"}},
		{rule: "argument", name: "name", declare: unary("k"), call: calling("x"), params: []string{"x"}},
		{rule: "argument", name: "narrower-name", declare: func(t scalar, name string) (string, bool) {
			text, _ := unary("k")(t, name)
			return text, t.narrow != ""
		}, call: calling("n"), params: []string{"n"}},
		{rule: "argument", name: "refined-name", declare: unary("k"), call: calling("s"), params: []string{"s"}, needs: []string{"refined"}},
		// The parameter beside a literal the parameter types.
		{rule: "argument", name: "literal-to-a-sum", declare: unary("k + 10"), call: calling("$A")},
		{rule: "argument", name: "zero-to-a-sum", declare: unary("k + $A"), call: calling("0")},
		{rule: "argument", name: "zero-to-a-sum-on-the-right", declare: unary("$A + k"), call: calling("0")},
		{rule: "argument", name: "one-to-a-product", declare: unary("k * $A"), call: calling("1")},
		{rule: "argument", name: "zero-to-a-sum-of-literals", declare: unary("k + ($A + 10)"), call: calling("0")},
		{rule: "argument", name: "zero-to-a-conditional", declare: func(t scalar, name string) (string, bool) {
			return name + ": (k: " + t.name + ", c: Bool): " + t.name + " = k + (c ? " + t.top + " | 3)", true
		}, call: func(t scalar, name string) string { return name + "(0, c)" }, params: []string{"c"}},
		{rule: "argument", name: "zero-to-a-disjunction", declare: func(t scalar, name string) (string, bool) {
			return name + ": (k: " + t.name + "): " + t.name + " = k | " + t.top, !t.signed
		}, call: calling("0")},
		{rule: "argument", name: "literal-to-an-identity", declare: unary("k + 0"), call: calling("$A")},
		{rule: "argument", name: "name-to-an-identity", declare: unary("k * 1"), call: calling("x"), params: []string{"x"}},
		{rule: "argument", name: "literal-read-twice", declare: unary("k + k"), call: calling("$A")},
		{rule: "argument", name: "literal-to-a-refined-parameter", declare: func(t scalar, name string) (string, bool) {
			return name + ": (k: S_" + t.name + "): " + t.name + " = k + 10", true
		}, call: calling("3"), needs: []string{"refined"}},
		{rule: "argument", name: "literal-through-a-helper", declare: unary("id_$T(k) + 10"), call: calling("$A"), needs: []string{"id"}},
		{rule: "argument", name: "literal-constructed-as-a-refinement-named-like-its-type", declare: constructed, call: calling("100"),
			only: map[string]bool{"wider-result": true, "wider-binding": true}, group: namedLikeItsType},
		{rule: "argument", name: "literal-constructed-as-a-refinement-named-like-its-type-outside-its-predicate", declare: constructed, call: calling("3"),
			only: map[string]bool{"wider-result": true}, group: namedLikeItsType, traps: true},
		// What stands for the call: the helper's tail.
		{rule: "tail", name: "literal", declare: nullary("$A", nil), call: calling("")},
		{rule: "tail", name: "negated-literal", declare: nullary("-3", signed), call: calling("")},
		{rule: "tail", name: "sum-of-literals", declare: nullary("$A + 10", nil), call: calling("")},
		{rule: "tail", name: "complement-of-a-literal", declare: nullary("^3", unsigned), call: calling("")},
		{rule: "tail", name: "conditional-of-literals", declare: func(t scalar, name string) (string, bool) {
			return name + ": (c: Bool): " + t.name + " = c ? " + t.top + " | 3", true
		}, call: func(t scalar, name string) string { return name + "(c)" }, params: []string{"c"}},
		{rule: "tail", name: "conditional-of-blocks", declare: func(t scalar, name string) (string, bool) {
			return name + ": (c: Bool): " + t.name + " = c ? { " + t.top + " } | { 3 }", true
		}, call: func(t scalar, name string) string { return name + "(c)" }, params: []string{"c"}},
		{rule: "tail", name: "narrower-name", declare: func(t scalar, name string) (string, bool) {
			return name + ": (v: " + t.narrow + "): " + t.name + " = v", narrow(t)
		}, call: func(t scalar, name string) string { return name + "(n)" }, params: []string{"n"}},
		{rule: "tail", name: "conditional-of-narrower-names", declare: func(t scalar, name string) (string, bool) {
			return name + ": (c: Bool, v: " + t.narrow + ", w: " + t.narrow + "): " + t.name + " = c ? v | w", narrow(t)
		}, call: func(t scalar, name string) string { return name + "(c, n, m)" }, params: []string{"c", "n", "m"}},
		{rule: "tail", name: "refined-name", declare: func(t scalar, name string) (string, bool) {
			return name + ": (v: S_" + t.name + "): " + t.name + " = v", true
		}, call: func(t scalar, name string) string { return name + "(s)" }, params: []string{"s"}, needs: []string{"refined"}},
		{rule: "tail", name: "identity-over-a-literal", declare: func(t scalar, name string) (string, bool) {
			return name + ": (): " + t.name + " = " + t.name + "(0) + " + t.top, t.constructible()
		}, call: calling("")},
	}
	positions := []position{
		{name: "typed-binding", core: true, place: lines("r: $T = $E", "r")},
		{name: "inferred-binding", core: true, place: lines("q := $E", "q + 10")},
		{name: "result", core: true, place: lines("$E")},
		{name: "compared-with-a-name", core: true, place: with(lines("$E > y"), both(using("y"), yielding("Bool")))},
		{name: "compared-with-a-literal", place: with(lines("$E > 3"), yielding("Bool"))},
		{name: "plus-a-name", place: with(lines("$E + y"), using("y"))},
		{name: "plus-a-literal", place: lines("$E + 10")},
		{name: "negated", place: lines("-$E")},
		{name: "generic-argument", place: with(lines("gid($E)"), needing("generic"))},
		{name: "wider-result", place: func(t scalar, e, twin, tag string) placed {
			if t.wide == "" {
				return placed{}
			}
			return placed{lines: []string{e}, result: t.wide}
		}},
		{name: "wider-binding", place: func(t scalar, e, twin, tag string) placed {
			if t.wide == "" {
				return placed{}
			}
			return placed{lines: []string{"r: " + t.wide + " = " + e, "r + 10"}, result: t.wide}
		}},
		{name: "arm-of-a-conditional", place: with(lines("c ? $E | y"), using("c", "y"))},
		{name: "assignment", place: with(lines("r: $T = y", "r = $E", "r"), using("y"))},
		{name: "element-of-an-inferred-array", place: with(lines("a := [$E, y]", "a[0] + 10"), using("y"))},
		{name: "discarded", place: with(lines("_ = $E", "y"), using("y"))},
		{name: "identity", place: func(t scalar, e, twin, tag string) placed {
			if !t.constructible() {
				return placed{}
			}
			return placed{lines: []string{"q := " + t.name + "(0) + " + e, "q + 10"}}
		}},
		// The call stands in a generic function whose type parameter is
		// spelled like the type of the helper's parameter and of its
		// result, instantiated at the narrower type: inside it the name
		// is the parameter, and a conversion written there by its
		// spelling would be a conversion to the narrower type.
		{name: "function-with-a-type-parameter-named-like-the-type", closed: true, place: func(t scalar, e, twin, tag string) placed {
			if t.narrow == "" || !t.constructible() {
				return placed{}
			}
			return placed{
				top:    []string{"gen" + tag + "[" + t.name + "]: (w: " + t.name + "): Bool = " + e + " > 3"},
				lines:  []string{"gen" + tag + "(z_" + t.narrow + ")"},
				needs:  []string{"zero:" + t.narrow},
				result: "Bool",
			}
		}},
	}
	var rows []Row
	cross := func(types []scalar, helpers []helper, positions []position) {
		for _, t := range types {
			for _, h := range helpers {
				for _, p := range positions {
					declared, ok := h.declare(t, "h§")
					if !ok || p.closed && len(h.params) != 0 {
						continue
					}
					if h.only != nil && !h.only[p.name] || h.traps && !trapTypes[t.name] {
						continue
					}
					exported, _ := h.declare(t, "H§")
					subject, twin := h.call(t, "h§"), h.call(t, "H§")
					placedSubject := p.place(t, subject, twin, "f§")
					placedTwin := p.place(t, twin, twin, "g§")
					if len(placedSubject.lines) == 0 {
						continue
					}
					row := Row{Pass: "inline", Rule: h.rule, Form: "call", Kept: h.name, Position: p.name, Type: t.name, result: placedSubject.result}
					if row.result == "" {
						row.result = t.name
					}
					row.params = parameters(t, append(append([]string{}, h.params...), placedSubject.params...))
					for _, need := range append(append([]string{}, h.needs...), placedSubject.needs...) {
						row.needs = append(row.needs, qualify(need, t))
					}
					row.subject = body{lines: placedSubject.lines, top: append([]string{declared}, placedSubject.top...)}
					row.twin = body{lines: placedTwin.lines, top: append([]string{"pub " + exported}, placedTwin.top...)}
					row.Traps = h.traps
					if h.group != nil {
						row.Group = h.group(t)
						row.needs = append(row.needs, row.Group)
					}
					row.name()
					rows = append(rows, row)
				}
			}
		}
	}
	cross(integers, helpers, positions)

	// The floats: a float literal takes the float type of its position
	// as an integer literal takes an integer type
	// (docs/spec/20-types.md section 11.3.2).
	cross(floats, []helper{
		{rule: "argument", name: "literal", declare: unary("k"), call: calling("$A")},
		{rule: "argument", name: "sum-of-literals", declare: unary("k"), call: calling("$A + 1.5")},
		{rule: "argument", name: "conditional-of-literals", declare: unary("k"), call: calling("c ? $A | 3.5"), params: []string{"c"}},
		{rule: "argument", name: "name", declare: unary("k"), call: calling("x"), params: []string{"x"}},
		{rule: "argument", name: "literal-to-a-sum", declare: unary("k + 1.5"), call: calling("$A")},
		{rule: "tail", name: "literal", declare: nullary("$A", nil), call: calling("")},
		{rule: "tail", name: "sum-of-literals", declare: nullary("$A + 1.5", nil), call: calling("")},
		{rule: "tail", name: "conditional-of-literals", declare: func(t scalar, name string) (string, bool) {
			return name + ": (c: Bool): " + t.name + " = c ? " + t.top + " | 3.5", true
		}, call: func(t scalar, name string) string { return name + "(c)" }, params: []string{"c"}},
	}, []position{
		{name: "typed-binding", place: lines("r: $T = $E", "r")},
		{name: "inferred-binding", place: lines("q := $E", "q + 1.5")},
		{name: "result", place: lines("$E")},
		{name: "compared-with-a-name", place: with(lines("$E > y"), both(using("y"), yielding("Bool")))},
		{name: "plus-a-literal", place: lines("$E + 1.5")},
		{name: "negated", place: lines("-$E")},
	})

	// Bool: a helper over a Bool and one that yields one, whose parts
	// compare integers.
	boolean := func(body string, params ...string) func(t scalar, helper string) (string, bool) {
		return func(t scalar, helper string) (string, bool) {
			var signature []string
			for _, p := range params {
				typ := "Bool"
				if p == "v" || p == "w" {
					typ = t.name
				}
				signature = append(signature, p+": "+typ)
			}
			return helper + ": (" + strings.Join(signature, ", ") + "): Bool = " + expand(body, t), true
		}
	}
	cross([]scalar{integers[0], integers[3], integers[7]}, []helper{
		{rule: "argument", name: "bool-literal", declare: boolean("k", "k"), call: calling("true")},
		{rule: "argument", name: "comparison-of-names", declare: boolean("k", "k"), call: calling("x > y"), params: []string{"x", "y"}},
		{rule: "argument", name: "comparison-of-literals", declare: boolean("k", "k"), call: calling("$A > 3")},
		{rule: "argument", name: "conditional-of-bool-literals", declare: boolean("k", "k"), call: calling("c ? true | false"), params: []string{"c"}},
		{rule: "argument", name: "bool-to-an-identity", declare: boolean("k && true", "k"), call: calling("b"), params: []string{"b"}},
		{rule: "argument", name: "bool-literal-to-an-identity", declare: boolean("k == true", "k"), call: calling("true")},
		{rule: "tail", name: "comparison-of-parameters", declare: boolean("v > w", "v", "w"), call: calling("x, y"), params: []string{"x", "y"}},
		{rule: "tail", name: "comparison-with-a-literal", declare: boolean("v > 3", "v"), call: calling("$A")},
		{rule: "tail", name: "comparison-of-literals", declare: boolean("$A > 3"), call: calling("")},
		{rule: "tail", name: "conditional-of-comparisons", declare: boolean("k ? v > 3 | v < 3", "k", "v"), call: calling("c, $A"), params: []string{"c"}},
	}, []position{
		{name: "typed-binding", place: with(lines("r: Bool = $E", "r"), yielding("Bool"))},
		{name: "inferred-binding", place: with(lines("q := $E", "q"), yielding("Bool"))},
		{name: "result", place: with(lines("$E"), yielding("Bool"))},
		{name: "condition", place: with(lines("$E ? y | 3"), using("y"))},
		{name: "conjunct", place: with(lines("$E && d"), both(using("d"), yielding("Bool")))},
		{name: "negated", place: with(lines("!$E"), yielding("Bool"))},
		{name: "bool-identity", place: with(lines("q := $E && true", "q"), yielding("Bool"))},
	})
	return rows
}

// Source writes one program that holds every given row: the declarations
// they share once, then for the row numbered i (from 1) the subject
// sub<i>, the twin twin<i>, the exported a<i> that says whether they agree
// for its arguments, and the closed theorem t<i> that says they do. main
// returns Value when every row agrees, and otherwise the number of the
// first row that does not.
func Source(rows []Row) string {
	for _, row := range rows[1:] {
		if row.Group != rows[0].Group || row.Traps || rows[0].Traps {
			panic("keptoperands: " + row.Name + " shares no program with " + rows[0].Name)
		}
	}
	var out strings.Builder
	declared := map[string]bool{}
	var needs []string
	for _, row := range rows {
		for _, need := range row.needs {
			if !declared[need] {
				declared[need] = true
				needs = append(needs, need)
			}
		}
	}
	sort.Strings(needs)
	for _, need := range needs {
		out.WriteString(shared(need))
		out.WriteString("\n")
	}
	if len(needs) != 0 {
		out.WriteString("\n")
	}
	var checks []string
	for index, row := range rows {
		number := strconv.Itoa(index + 1)
		var signature, names, first, other, innerSignature []string
		for _, p := range row.params {
			signature = append(signature, p.name+": "+p.typ)
			innerSignature = append(innerSignature, p.name+p.name+": "+p.typ)
			names = append(names, p.name)
			first = append(first, p.first)
			if p.other == "" {
				other = append(other, p.first)
			} else {
				other = append(other, p.other)
			}
		}
		params, args := strings.Join(signature, ", "), strings.Join(names, ", ")
		wide, wideArgs := "w: U", "u8(0)"
		if params != "" {
			wide, wideArgs = wide+", "+params, wideArgs+", "+args
		}
		fill := strings.NewReplacer("§", number, "$WPARAMS", wide, "$WARGS", wideArgs, "$PARAMS", params, "$ARGS", args).Replace
		write := func(name string, b body) {
			for _, top := range b.top {
				out.WriteString(fill(top))
				out.WriteString("\n")
			}
			body := append(append([]string{}, b.before...), b.lines...)
			for i, line := range body {
				if strings.Contains(line, "$INNER") {
					// A function of a body has parameters of its own: the
					// row's, each spelled twice.
					declaration, value, _ := strings.Cut(line, " = ")
					for _, p := range row.params {
						value = renamed(value, p.name, p.name+p.name)
					}
					line = strings.ReplaceAll(declaration, "$INNER", strings.Join(innerSignature, ", ")) + " = " + value
				}
				body[i] = fill(line)
			}
			head, own := name+number, params
			if b.generic != "" {
				// The first parameter is of the function's type parameter.
				head += "[" + b.generic + "]"
				own = strings.Join(append([]string{row.params[0].name + ": " + b.generic}, signature[1:]...), ", ")
			}
			if len(body) == 1 {
				fmt.Fprintf(&out, "%s: (%s): %s = %s\n", head, own, row.result, body[0])
				return
			}
			fmt.Fprintf(&out, "%s: (%s): %s {\n", head, own, row.result)
			for _, line := range body {
				out.WriteString("  ")
				out.WriteString(line)
				out.WriteString("\n")
			}
			out.WriteString("}\n")
		}
		fmt.Fprintf(&out, "// %s\n", row.Name)
		write("sub", row.subject)
		write("twin", row.twin)
		fmt.Fprintf(&out, "pub a%s: (%s): Bool = sub%s(%s) == twin%s(%s)\n", number, params, number, args, number, args)
		check := fmt.Sprintf("a%s(%s)", number, strings.Join(first, ", "))
		if strings.Join(first, ", ") != strings.Join(other, ", ") {
			check += fmt.Sprintf(" && a%s(%s)", number, strings.Join(other, ", "))
		}
		fmt.Fprintf(&out, "t%s: theorem () { %s }\n\n", number, check)
		checks = append(checks, check)
	}
	out.WriteString("main: (): i32 {\n")
	fmt.Fprintf(&out, "  r: i32 = %d\n", Value)
	for index := len(checks) - 1; index >= 0; index-- {
		fmt.Fprintf(&out, "  r = %s ? r | %d\n", checks[index], index+1)
	}
	out.WriteString("  r\n}\n")
	return out.String()
}

// renamed spells every whole word from as to in text.
func renamed(text, from, to string) string {
	var out strings.Builder
	for i := 0; i < len(text); {
		if !word(text[i]) {
			out.WriteByte(text[i])
			i++
			continue
		}
		end := i
		for end < len(text) && word(text[end]) {
			end++
		}
		if text[i:end] == from {
			out.WriteString(to)
		} else {
			out.WriteString(text[i:end])
		}
		i = end
	}
	return out.String()
}

func word(b byte) bool {
	return b == '_' || b >= '0' && b <= '9' || b >= 'a' && b <= 'z' || b >= 'A' && b <= 'Z'
}

// Program is the program of one row.
func (row Row) Program() string { return Source([]Row{row}) }

// Subject is the program of one row without its twin: the operator as the
// rewrite matches it, compared with itself. A row whose subject a check
// accepts and whose program it refuses says something of the twin, and
// nothing of the rewrite.
func (row Row) Subject() string {
	// The twin's declarations take the subject's text under names of
	// their own.
	row.twin = row.subject.under("g§", "H§")
	return Source([]Row{row})
}

// Theorem names the theorem of the row numbered number in a program.
func Theorem(number int) string { return "t" + strconv.Itoa(number) }
