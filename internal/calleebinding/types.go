package calleebinding

import (
	"fmt"
	"strings"
)

// The second table: a type the program declares under the name of a
// builtin type, and each place that holds a value of it.
//
// A function may not take the name of a primitive type (OAK-T1003,
// docs/spec/83-modules.md section 3.4); a type may. A refinement so named
// is what a call of the name constructs, and the builtin is what the name
// means where a type is written. The type of a value is therefore not its
// spelling: the checker knows a value of the refinement `uint` over u64 as
// that refinement, and a stage that spells the type and reads the spelling
// back reads the machine-sized builtin, 32 bits wide. The C backend
// declared an inferred local of such a value that way, every build cut the
// value, and `oak prove` decided a theorem the built program contradicts.
//
// A row is one name, one of the two declarations, one place that holds
// the value, and one of two values: one the builtin's width would cut, and
// one inside it. Its program has a function `row0` that returns 1 when
// the value read back is the one stored, 2 when it is what the builtin's
// width makes of it, and 3 for anything else, and a theorem for each of
// the first two.

// TypeName is one builtin type's name, with a wider type to declare under
// it and the two values.
type TypeName struct {
	Name string
	// base is the type the row declares under the name, and predicate the
	// refinement's.
	base, predicate string
	// top are declarations the values need; big is the value the builtin's
	// width would cut, as an expression of the base, cut what it would be
	// read back as, and small a value inside both. big is "" where no
	// type is wider than the builtin.
	top             []string
	big, cut, small string
	// literal says the values are literals, so that the constructor of
	// the builtin can be applied to them.
	literal bool
}

// TypeNames lists the builtin types a row declares a type under: the
// primitive types, `Bool`, and with them the four whose width is the
// target's (road map decision Q4). The widths are those of a 64-bit
// target: int and uint are 32 bits wide, ptr and uptr 64.
func TypeNames() []TypeName {
	wide := []string{"most@: u128 = 18446744073709551615"}
	integer := func(name, base, big, cut string) TypeName {
		return TypeName{Name: name, base: base, predicate: "value > 5", big: big, cut: cut, small: "7", literal: true}
	}
	beyond := func(name string) TypeName {
		// Twice the largest u64: a value no 64-bit type holds.
		return TypeName{Name: name, base: "u128", predicate: "value > 5", top: wide, big: "most@ + most@", cut: "most@ - 1", small: "7"}
	}
	return []TypeName{
		integer("u8", "u16", "300", "44"),
		integer("u16", "u32", "70007", "4471"),
		integer("u32", "u64", "4294967303", "7"),
		beyond("u64"),
		{Name: "u128", base: "u64", predicate: "value > 5", small: "7", literal: true},
		integer("i8", "i16", "300", "44"),
		integer("i16", "i32", "70007", "4471"),
		integer("i32", "i64", "4294967303", "7"),
		beyond("i64"),
		integer("int", "i64", "4294967303", "7"),
		integer("uint", "u64", "4294967303", "7"),
		beyond("uptr"),
		beyond("ptr"),
		integer("byte", "u16", "300", "44"),
		integer("rune", "u64", "4294967303", "7"),
		// A refinement's base is a machine integer type (OAK-T0602), so
		// the floating-point names are declared over integers too: the
		// value is one the format rounds, or one its carrier cuts.
		integer("f32", "u64", "4294967303", "4294967296"),
		integer("f64", "u64", "9007199254740993", "9007199254740992"),
		integer("f16", "u32", "70007", "4471"),
		integer("bf16", "u32", "70007", "4471"),
		integer("f8e4m3", "u16", "300", "44"),
		integer("f8e5m2", "u16", "300", "44"),
		integer("string", "u16", "300", "44"),
		integer("Bool", "u16", "300", "44"),
	}
}

// BaseCType is the C type the base of the row's declaration is stored as.
func (t TypeName) BaseCType() string { return t.base }

// The declarations of the second table: a refinement and a type that is
// another type, declared under the name, and a type parameter of the
// name, which is its argument at each instance and no declaration of the
// package.
const (
	AsRefinement    = "refinement"
	AsAlias         = "alias"
	AsTypeParameter = "type-parameter"
)

// TypeUses lists the places that hold the value, in the order of the
// table.
func TypeUses() []string {
	return []string{"inferred-local", "annotated-local", "parameter", "result", "generic", "field", "element",
		"inferred-element", "payload", "generic-payload", "package", "inferred-package", "inlined", "try", "sequenced"}
}

// TypeUseDescriptions says what each place is.
var TypeUseDescriptions = map[string]string{
	"inferred-local":   "a local whose type is inferred",
	"annotated-local":  "a local annotated with the name",
	"parameter":        "a parameter annotated with the name",
	"result":           "a result annotated with the name",
	"generic":          "the parameter and the result of an instance of a generic function",
	"field":            "a field of a record annotated with the name",
	"element":          "an element of an array annotated with the name",
	"inferred-element": "an element of an array whose type is inferred",
	"payload":          "a payload of a sum type annotated with the name",
	"generic-payload":  "the payload of an instance of a generic sum type",
	"package":          "a binding of the package annotated with the name",
	"inferred-package": "a binding of the package whose type is inferred",
	"inlined":          "an inferred local of a small helper, which the C compiler is told to inline",
	"try":              "the value of a propagation",
	"sequenced":        "an argument that the backend holds in a temporary, before a call it does not expand",
}

// Written reports the uses that write the name where a type stands. In
// the others the type comes from the value alone, so the program does not
// depend on the name: under another name it is the same program.
func Written(use string) bool {
	switch use {
	case "inferred-local", "generic", "inferred-element", "inferred-package", "inlined", "sequenced":
		return false
	}
	return true
}

// TypeParameterUses lists the places that hold a value of a type
// parameter's type at an instance, in the order of the table. The
// parameter is named like a builtin type and the instance is at a wider
// type, so each place is one the builtin's width would cut.
func TypeParameterUses() []string {
	return []string{"parameter", "annotated-local", "inferred-local", "constructor", "payload", "sequenced"}
}

// TypeParameterUseDescriptions says what each place is.
var TypeParameterUseDescriptions = map[string]string{
	"parameter":       "the parameter and the result of a generic function",
	"annotated-local": "a local of a generic function annotated with the parameter",
	"inferred-local":  "a local of a generic function whose type is inferred",
	"constructor":     "the result of a call of the parameter's name inside a generic function",
	"payload":         "the payload of a generic sum type",
	"sequenced":       "an argument of the parameter's type that the backend holds in a temporary, inside the instance",
}

// TypeRow is one row of the second table.
type TypeRow struct {
	Type     TypeName
	Declared string
	Use      string
	// Cut says the value is the one the builtin's width would cut.
	Cut bool
}

// ID names the row.
func (r TypeRow) ID() string {
	value := "inside"
	if r.Cut {
		value = "cut"
	}
	return r.Type.Name + "/" + r.Declared + "/" + r.Use + "/" + value
}

// TypeRows lists every row of the second table.
func TypeRows() []TypeRow {
	var rows []TypeRow
	for _, typ := range TypeNames() {
		for _, declared := range []string{AsRefinement, AsAlias, AsTypeParameter} {
			uses := TypeUses()
			if declared == AsTypeParameter {
				uses = TypeParameterUses()
			}
			for _, use := range uses {
				for _, cut := range []bool{true, false} {
					if cut && typ.big == "" {
						continue
					}
					rows = append(rows, TypeRow{Type: typ, Declared: declared, Use: use, Cut: cut})
				}
			}
		}
	}
	return rows
}

// loopedIdentity declares a function that returns its argument after a
// loop that runs once, and loopedFirst one that returns the first of its
// two: the source inliner expands neither, so a call of one stays a call.
func loopedIdentity(header, typ string) string {
	return header + ": (v: " + typ + "): " + typ + " {\n  n: u32 = 0\n  while n < 1 {\n    n = n + 1\n  }\n  v\n}"
}

func loopedFirst(header, typ string) string {
	return header + ": (a: " + typ + ", b: " + typ + "): " + typ + " {\n  n: u32 = 0\n  while n < 1 {\n    n = n + 1\n  }\n  a\n}"
}

// SameUnderAnotherName reports the rows whose program does not depend on
// the name: under another name it is the same program, and the function
// that holds the value is compared with that program's. A type parameter
// is such a name wherever it stands.
func (r TypeRow) SameUnderAnotherName() bool {
	return r.Declared == AsTypeParameter || !Written(r.Use)
}

// parameterSource is the program of a row whose name is a type parameter:
// a generic function, or a generic sum type, whose parameter is named so,
// used at the row's wider type.
func (r TypeRow) parameterSource(name string) string {
	t := r.Type
	numbered := func(text string) string { return strings.ReplaceAll(text, "@", "0") }
	var top, body []string
	for _, line := range t.top {
		top = append(top, numbered(line))
	}
	stored, read := numbered(t.small), "false"
	if r.Cut {
		stored = numbered(t.big)
		read = "$V == " + numbered(t.cut)
	}
	// The value: a binding of the package, which no fact of a body
	// bounds, where the value is a literal; the expression itself where
	// it is made of bindings.
	value := stored
	if t.literal || !r.Cut {
		top = append(top, "seed0: "+t.base+" = "+stored)
		value = "seed0"
	}
	code := func(read0 string) string {
		return fmt.Sprintf("%s == %s ? 1 | (%s ? 2 | 3)", read0, stored, strings.ReplaceAll(read, "$V", read0))
	}
	switch r.Use {
	case "parameter":
		top = append(top, "inner0["+name+"]: (p: "+name+"): "+name+" = p")
		body = []string{"y: " + t.base + " = inner0(" + value + ")", code("y")}
	case "annotated-local":
		top = append(top, "inner0["+name+"]: (p: "+name+"): "+name+" {\n  y: "+name+" = p\n  y\n}")
		body = []string{"y: " + t.base + " = inner0(" + value + ")", code("y")}
	case "inferred-local":
		top = append(top, "inner0["+name+"]: (p: "+name+"): "+name+" {\n  y := p\n  y\n}")
		body = []string{"y: " + t.base + " = inner0(" + value + ")", code("y")}
	case "constructor":
		top = append(top, "inner0["+name+"]: (p: "+name+"): "+name+" = "+name+"(p)")
		body = []string{"y: " + t.base + " = inner0(" + value + ")", code("y")}
	case "payload":
		top = append(top, "Maybe0["+name+"]: type = Missing0 | Present0: "+name)
		body = []string{"s: Maybe0[" + t.base + "] = .Present0(" + value + ")", "s ? .Present0(v) => (" + code("v") + ") | .Missing0 => 3"}
	case "sequenced":
		// Inside the instance two arguments each call a function, so the
		// backend holds the first, a value of the parameter's type, in a
		// temporary (docs/spec/90-backend.md section 15). The functions
		// called have a loop that runs once, which keeps them out of the
		// source inliner's reach: an expanded call has no arguments to
		// hold.
		top = append(top, loopedIdentity("keep0[W]", "W"), loopedFirst("first0[W]", "W"),
			"inner0["+name+"]: (p: "+name+"): "+name+" = first0(keep0(p), keep0(p))")
		body = []string{"y: " + t.base + " = inner0(" + value + ")", code("y")}
	}
	declarations := append(top,
		"row0: (): i32 {\n"+indent(body, "  ")+"}",
		"kept0: theorem () { row0() == 1 }",
		"cut0: theorem () { row0() == 2 }")
	return program(declarations, fmt.Sprintf("main: (): i32 = row0() + %d", Alone))
}

// Source is the row's program with its declaration under name: the row's
// own, or another to read the same program without the builtin's name.
// Its main returns Alone plus what the row's function returns.
func (r TypeRow) Source(name string) string {
	if r.Declared == AsTypeParameter {
		return r.parameterSource(name)
	}
	t := r.Type
	stored, read := t.small, "false"
	if r.Cut {
		stored = t.big
	}
	var top, body []string
	numbered := func(text string) string { return strings.ReplaceAll(text, "@", "0") }
	for _, line := range t.top {
		top = append(top, numbered(line))
	}
	stored = numbered(stored)
	if r.Cut {
		read = "$V == " + numbered(t.cut)
	}

	// The value: the construction of the refinement from a binding of the
	// package, which no fact of a body bounds; for the other declaration,
	// under which the name is the builtin's wherever it stands, the
	// builtin's constructor of the literal.
	declaration, made, constant := "", "", ""
	switch r.Declared {
	case AsRefinement:
		declaration = name + ": type = " + t.base + " where " + t.predicate
		top = append(top, "seed0: "+t.base+" = "+t.small)
		// The seed is the small value; the big one is made of it where it
		// is no literal, and stands in the seed where it is.
		if r.Cut && t.literal {
			top[len(top)-1] = "seed0: " + t.base + " = " + stored
		}
		made = name + "(seed0)"
		if r.Cut && !t.literal {
			made = name + "(" + stored + ")"
		}
		constant = name + "(" + stored + ")"
	default:
		declaration = name + ": type = " + t.base
		made = name + "(" + stored + ")"
		constant = made
	}
	// What is read back, through a conversion to the base.
	code := func(value string) string {
		through := t.base + "(" + value + ")"
		return fmt.Sprintf("%s == %s ? 1 | (%s ? 2 | 3)", through, stored, strings.ReplaceAll(read, "$V", through))
	}

	switch r.Use {
	case "inferred-local":
		body = []string{"y := " + made, code("y")}
	case "annotated-local":
		body = []string{"y: " + name + " = " + made, code("y")}
	case "parameter":
		top = append(top, "take0: (p: "+name+"): "+t.base+" = "+t.base+"(p)")
		body = []string{"y: " + t.base + " = take0(" + made + ")", strings.ReplaceAll(code("y"), t.base+"(y)", "y")}
	case "result":
		top = append(top, "make0: (): "+name+" = "+made)
		body = []string{code("make0()")}
	case "generic":
		top = append(top, "keep0[T]: (p: T): T = p")
		body = []string{code("keep0(" + made + ")")}
	case "field":
		top = append(top, "Record0: type = struct { held: "+name+", other: u32 }")
		body = []string{"r: Record0 = Record0 { held: " + made + ", other: 1 }", code("r.held")}
	case "element":
		body = []string{"a: [2]" + name + " = [" + made + ", " + made + "]", code("a[1]")}
	case "inferred-element":
		body = []string{"a := [" + made + ", " + made + "]", code("a[1]")}
	case "payload":
		top = append(top, "Sum0: type = Nothing0 | Holds0: "+name)
		body = []string{"s: Sum0 = .Holds0(" + made + ")", "s ? .Holds0(v) => (" + code("v") + ") | .Nothing0 => 3"}
	case "generic-payload":
		top = append(top, "Maybe0[T]: type = Missing0 | Present0: T")
		body = []string{"s: Maybe0[" + name + "] = .Present0(" + made + ")", "s ? .Present0(v) => (" + code("v") + ") | .Missing0 => 3"}
	case "package":
		top = append(top, "held0: "+name+" = "+constant)
		body = []string{code("held0")}
	case "inferred-package":
		top = append(top, "held0 := "+constant)
		body = []string{code("held0")}
	case "inlined":
		// A small helper with a local of its own. The backend marks it
		// for the C compiler to inline at every level; the source inliner
		// leaves a helper of this shape, so the local is the helper's.
		// (What the source inliner declares when it does expand a call
		// has the written type of a parameter or of a result, which is
		// the builtin wherever the name stands.)
		helper := "get0: (): " + t.base + " {\n  y := " + made + "\n  " + t.base + "(y)\n}"
		top = append(top, helper)
		body = []string{"y: " + t.base + " = get0()", strings.ReplaceAll(code("y"), t.base+"(y)", "y")}
	case "try":
		top = append([]string{"Result[T, E]: type = Ok: T | Err: E"}, top...)
		top = append(top, "step0: (): Result["+name+", u32] = .Ok("+made+")",
			"through0: (): Result[i32, u32] {\n  v := try step0()\n  .Ok("+code("v")+")\n}")
		body = []string{"through0() ? .Ok(n) => n | .Err(e) => 3"}
	case "sequenced":
		// Two arguments that each call a function: the backend holds the
		// first in a temporary so that it is evaluated first
		// (docs/spec/90-backend.md section 15). The functions called have
		// a loop that runs once, which keeps them out of the source
		// inliner's reach: an expanded call has no arguments to hold, and
		// the inliner declares its own with the parameter's written type.
		top = append(top, loopedIdentity("keep0", t.base), loopedFirst("first0", t.base))
		body = []string{"y: " + t.base + " = first0(" + made + ", keep0(" + t.base + "(1)))", strings.ReplaceAll(code("y"), t.base+"(y)", "y")}
	}

	declarations := append([]string{declaration}, top...)
	declarations = append(declarations,
		"row0: (): i32 {\n"+indent(body, "  ")+"}",
		"kept0: theorem () { row0() == 1 }",
		"cut0: theorem () { row0() == 2 }")
	return program(declarations, fmt.Sprintf("main: (): i32 = row0() + %d", Alone))
}
