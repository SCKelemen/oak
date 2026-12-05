// Package builtinnamed generates the table of library request D70: a type
// the program declares under the name of a builtin type, in every position
// a type is written.
//
// A name such as `int` or `u8` is a type of the language without a
// declaration. A program may also declare a type under it: a type that is
// another type (`int: type = i64`), a refinement, a struct or a sum type,
// and a generic declaration may name a type parameter so (docs/spec/
// 20-types.md section 11.0b). Whether a declaration may take such a name is
// not settled (road map decision Q74), and this package settles nothing of
// it. What it holds is narrower: wherever the name is written as a type,
// every stage of the compiler reads the one thing the type checker reads
// there. Where two stages differ, the build stops in the C compiler on a
// program `oak vet` accepts, or a value is stored at another width than the
// one it is checked at.
//
// A row is one kind of declaration, one spelling, one position and one of
// two forms of program:
//
//   - as-declared: the program is written for the declaration. The value in
//     the position is made by the declaration's own constructor and is one
//     that the builtin type of that spelling cannot hold.
//   - as-builtin: the program is written for the builtin type. The value in
//     the position is a plain value of the builtin, and the declaration
//     stands in the program without being used there.
//
// Each row has two programs beside its own, in which the declaration has a
// name of its own, so that each means one thing whatever is decided about
// the builtin's name:
//
//   - the twin, in which the position writes the declaration's own name
//     where the row is written for the declaration, and the builtin where
//     it is written for the builtin;
//   - the reading, which is the row as the type checker reads it today:
//     the builtin where a type is written, the declaration where a value
//     of it is constructed or matched, and the type parameter inside the
//     declaration that has it.
//
// A row is held to its reading: the two are refused alike, or they are
// one program but for the name, for every stage. Where the reading is not
// the twin, the row and its twin are two programs, which is what the open
// question is about and not a fault of a stage.
//
// A stage also gives a type to a name that no annotation writes: the name
// a match binds is declared by the backend from the type of the value it
// is bound to. The rows of the binders (BinderPositions) hold that this
// type is the builtin too, with the value a local, a parameter, the result
// of a call, an element, a field or a global, and a conditional or a local
// without an annotation, whose type the checker alone gives.
package builtinnamed

import (
	"fmt"
	"strings"
)

// Spelling is one name the checker reads as a builtin type without a
// declaration, with what a row declares under it.
type Spelling struct {
	Name string
	// Base is the type a declaration under the name is made of: a type
	// wider than the builtin where there is one, so that a value stored at
	// the builtin's width is not the value read back.
	Base string
	// Big is a value of the base: one the builtin cannot hold where a
	// literal can be written for it (no literal is above the largest
	// u64, so under u64, uptr and ptr it is that value).
	Big string
	// NoConversion says that no call of the name converts to the builtin
	// (Bool, and the storage formats of docs/spec/20-types.md section
	// 11.3.1).
	NoConversion bool
	// Small is an expression of the builtin type that names no type, and
	// Same compares a value of the builtin with it.
	Small string
	Same  func(expression string) string
}

func integer(name, base, big string) Spelling {
	return Spelling{Name: name, Base: base, Big: big, Small: "7", Same: func(e string) string { return e + " == 7" }}
}

func float(name string) Spelling {
	return Spelling{Name: name, Base: "u64", Big: "9007199254740993", Small: "7.0",
		Same: func(e string) string { return e + " == 7.0" }}
}

// format is a storage format: it has no literal, no constructor and no
// comparison, so its value is rounded from an f32 and widened to be read.
func format(name string) Spelling {
	return Spelling{Name: name, Base: "u64", Big: "9007199254740993", Small: name + "_round_f32(7.0)",
		Same: func(e string) string { return "f32(" + e + ") == 7.0" }, NoConversion: true}
}

// Spellings lists the builtin types of the table: the integer widths, the
// floating-point formats, `Bool`, `byte`, `rune` and the four names whose
// width is the target's (road map decision Q4). `string`, `never` and `any`
// are builtin spellings too and hold no scalar; the table leaves them out.
func Spellings() []Spelling {
	return []Spelling{
		integer("u8", "u16", "300"),
		integer("u16", "u32", "70007"),
		integer("u32", "u64", "4294967303"),
		integer("u64", "u128", "18446744073709551615"),
		integer("u128", "u64", "4294967303"),
		integer("i8", "i16", "300"),
		integer("i16", "i32", "70007"),
		integer("i32", "i64", "4294967303"),
		integer("i64", "u128", "18446744073709551615"),
		integer("int", "i64", "4294967303"),
		integer("uint", "u64", "4294967303"),
		integer("uptr", "u128", "18446744073709551615"),
		// A ptr is compared with no literal: the row holds that the value
		// is kept by reading it twice.
		{Name: "ptr", Base: "u128", Big: "18446744073709551615", Small: "7", Same: func(e string) string { return e + " == " + e }},
		integer("byte", "u16", "300"),
		integer("rune", "u64", "4294967303"),
		float("f32"),
		float("f64"),
		format("f16"),
		format("bf16"),
		format("f8e4m3"),
		format("f8e5m2"),
		{Name: "Bool", Base: "u16", Big: "300", Small: "true", Same: func(e string) string { return e }, NoConversion: true},
	}
}

// The kinds of declaration that can take the name.
const (
	// Alias is a type that is another type, `int: type = i64`: a nominal
	// type of one variant, named like the type, whose payload is the base.
	Alias = "alias"
	// Refinement is `u8: type = u16 where value > 5`.
	Refinement = "refinement"
	// Struct is `u8: type = struct { a: u16 }`.
	Struct = "struct"
	// Sum is `u8: type = First | Second: u16`.
	Sum = "sum"
	// Parameter is a type parameter of a generic declaration, which is
	// its argument at each instance and no declaration of the package.
	Parameter = "type-parameter"
)

// Kinds lists the kinds of declaration in the order of the table.
func Kinds() []string { return []string{Alias, Refinement, Struct, Sum, Parameter} }

// The two forms of a row's program.
const (
	AsDeclared = "as-declared"
	AsBuiltin  = "as-builtin"
)

// Positions lists the positions a type is written in, in the order of the
// table.
func Positions() []string {
	return []string{"field", "array-field", "payload", "parameter", "result", "local", "element",
		"type-argument", "record-argument", "conversion", "size-of", "size-of-a-record"}
}

// PositionDescriptions says what each position is.
var PositionDescriptions = map[string]string{
	"field":            "the annotation of a record's field",
	"array-field":      "the element type of an array that is a record's field",
	"payload":          "the payload of a sum type's variant",
	"parameter":        "the annotation of a function's parameter",
	"result":           "the annotation of a function's result",
	"local":            "the annotation of a local",
	"element":          "the element type of a local array",
	"type-argument":    "the type argument of a generic function's call",
	"record-argument":  "the type argument of a generic record",
	"conversion":       "the callee of a conversion",
	"size-of":          "the type argument of size_of",
	"size-of-a-record": "the annotation of a field of a record whose size is asked",
	"size-limit":       "the element type of an array whose size is at the limit of the compiled lanes",

	"field-before-the-declaration":       "the annotation of a field of a record that is declared before the type of the name",
	"array-field-before-the-declaration": "the element type of an array field of such a record",
	"payload-before-the-declaration":     "the payload of a variant of a sum type that is declared before the type of the name",

	"field-of-a-held-record":                "the annotation of a field of a record that the type declared under the name holds by value",
	"field-of-a-held-record-declared-later": "the same, with the record declared after the type that holds it",
	"field-of-a-record-in-a-cycle":          "the annotation of a field of a record that holds itself by value through another record",

	"global":      "the annotation of a global that has an initializer",
	"zero-global": "the annotation of a global that has none, and is zeroed",

	"binder-of-a-local":     "the name a match binds to a local of the type",
	"binder-of-a-parameter": "the name a match binds to a parameter of the type",
	"binder-of-a-result":    "the name a match binds to the result of a call of the type",
	"binder-of-an-element":  "the name a match binds to an element of an array of the type",
	"binder-of-a-field":     "the name a match binds to a record's field of the type",
	"binder-of-a-global":    "the name a match binds to a global of the type",

	"binder-of-a-conditional":     "the name a match binds to a conditional over values of the type",
	"binder-of-an-inferred-local": "the name a match binds to a local of the type that has no annotation",
}

// BinderPositions lists the values a match binds a name to. No annotation
// writes the type of the bound name: the backend declares it from the type
// of the value, so each is a position of its own. The first six are values
// whose type an annotation of the program writes; the type of the last two
// is the checker's alone, written by no annotation: a conditional has none,
// and the annotation of a local without one is the checker's.
func BinderPositions() []string {
	return []string{"binder-of-a-local", "binder-of-a-parameter", "binder-of-a-result",
		"binder-of-an-element", "binder-of-a-field", "binder-of-a-global",
		"binder-of-a-conditional", "binder-of-an-inferred-local"}
}

// Row is one row of the table.
type Row struct {
	Name                           string
	Kind, Spelling, Position, Form string
	// Base is the type the row's declaration is made of.
	Base string
	// Named is the program with the declaration under the builtin's
	// spelling, Twin the same program under a name of its own, and
	// Reading the row as the checker reads it, with the declaration under
	// that name of its own.
	Named, Twin, Reading string
	// Value says that the program's main returns a number to be compared
	// with the twin's (a size), where the other rows return 42 when the
	// value read back is the one stored and 7 when it is not.
	Value bool
}

// Own is the name the twin of a row under spelling declares its type
// under. No program of the table writes it otherwise, and it is as long as
// the spelling, so that a twin's text has its row's lines and columns.
func Own(spelling string) string {
	if len(spelling) < 2 {
		return "O"
	}
	return "O" + strings.Repeat("w", len(spelling)-1)
}

// declaration is the declaration of kind under name over base.
func declaration(kind, name, base string) string {
	switch kind {
	case Alias:
		return fmt.Sprintf("%s: type = %s\n", name, base)
	case Refinement:
		return fmt.Sprintf("%s: type = %s where value > 5\n", name, base)
	case Struct:
		return fmt.Sprintf("%s: type = struct { a: %s }\n", name, base)
	case Sum:
		return fmt.Sprintf("%s: type = First | Second: %s\n", name, base)
	}
	panic("builtinnamed: no declaration of " + kind)
}

// made is a value of the declaration of kind under name that holds value.
func made(kind, name, value string) string {
	switch kind {
	case Alias:
		return fmt.Sprintf("%s.%s(%s)", name, name, value)
	case Refinement:
		return fmt.Sprintf("%s(%s)", name, value)
	case Struct:
		return fmt.Sprintf("%s { a: %s }", name, value)
	case Sum:
		return fmt.Sprintf("%s.Second(%s)", name, value)
	}
	panic("builtinnamed: no value of " + kind)
}

// holds is a Bool expression: the value of the declaration of kind under
// name that expression reads holds value.
func holds(kind, name, expression, value string) string {
	switch kind {
	case Alias:
		return fmt.Sprintf("(%s ? .%s(w) => (w == %s))", expression, name, value)
	case Refinement:
		return fmt.Sprintf("%s == %s", expression, value)
	case Struct:
		return fmt.Sprintf("%s.a == %s", expression, value)
	case Sum:
		return fmt.Sprintf("(%s ? .Second(w) => (w == %s) | .First => false)", expression, value)
	}
	panic("builtinnamed: no reading of " + kind)
}

// program is a row's program. written is the name the position writes,
// make an expression for the value the position holds, and same a Bool
// expression over an expression that reads it back. top holds the
// declarations before the row's own.
func program(spelling, top, position, written, make string, same func(string) string) (text string, value, ok bool) {
	var b strings.Builder
	b.WriteString(top)
	// The record's second field is of a type the row's spelling is not,
	// in the row and in its twin.
	other := "u32"
	if spelling == "u32" {
		other = "u16"
	}
	row := func(body ...string) {
		b.WriteString("row: (): Bool {\n")
		for _, line := range body {
			b.WriteString("  " + line + "\n")
		}
		b.WriteString("}\nkept: theorem () { row() }\nmain: (): i32 = row() ? 42 | 7\n")
	}
	switch position {
	case "field":
		fmt.Fprintf(&b, "Record: type = struct { held: %s, other: %s }\n", written, other)
		row(fmt.Sprintf("r: Record = Record { held: %s, other: 1 }", make), same("r.held"))
	case "array-field":
		fmt.Fprintf(&b, "Record: type = struct { held: [2]%s, other: %s }\n", written, other)
		row(fmt.Sprintf("r: Record = Record { held: [%s, %s], other: 1 }", make, make), same("r.held[1]"))
	case "payload":
		fmt.Fprintf(&b, "Carrier: type = Nothing | Holds: %s\n", written)
		row("s: Carrier = .Holds("+make+")", "s ? .Holds(h) => ("+same("h")+") | .Nothing => false")
	case "parameter":
		// The function is exported, so that a build keeps the call and
		// the parameter: a private one is expanded where it is called
		// (docs/spec/90-backend.md section 12).
		fmt.Fprintf(&b, "pub take: (x: %s): Bool = %s\n", written, same("x"))
		row("take(" + make + ")")
	case "result":
		fmt.Fprintf(&b, "pub give: (): %s = %s\n", written, make)
		row(same("give()"))
	case "local":
		row(fmt.Sprintf("y: %s = %s", written, make), same("y"))
	case "element":
		row(fmt.Sprintf("a: [2]%s = [%s, %s]", written, make, make), same("a[1]"))
	case "type-argument":
		b.WriteString("same[T]: (x: T): T = x\n")
		row(fmt.Sprintf("y := same[%s](%s)", written, make), same("y"))
	case "record-argument":
		fmt.Fprintf(&b, "Box[T]: type = struct { v: T, other: %s }\n", other)
		row(fmt.Sprintf("b: Box[%s] = Box { v: %s, other: 1 }", written, make), same("b.v"))
	case "size-of":
		fmt.Fprintf(&b, "main: (): i32 = i32_bits_u32(size_of[%s]())\n", written)
		return b.String(), true, true
	case "size-of-a-record":
		fmt.Fprintf(&b, "Record: type = struct { held: %s, other: %s }\n", written, other)
		b.WriteString("main: (): i32 = i32_bits_u32(size_of[Record]())\n")
		return b.String(), true, true
	default:
		return "", false, false
	}
	return b.String(), false, true
}

// Rows lists the table.
func Rows() []Row {
	var rows []Row
	add := func(kind string, s Spelling, position, form, named, twin, reading string, value bool) {
		rows = append(rows, Row{
			Name: strings.Join([]string{kind, s.Name, position, form}, "."),
			Kind: kind, Spelling: s.Name, Position: position, Form: form, Base: s.Base, Named: named, Twin: twin, Reading: reading, Value: value,
		})
	}
	for _, kind := range Kinds() {
		for _, s := range Spellings() {
			own := Own(s.Name)
			if kind == Parameter {
				for _, position := range Positions() {
					if named, twin, value, ok := parameterRow(s, position); ok {
						add(kind, s, position, AsDeclared, named, twin, twin, value)
					}
				}
				continue
			}
			for _, position := range Positions() {
				// Written for the declaration. declared is the name the
				// declaration stands under and the values are made by,
				// and written the name the position writes.
				text := func(declared, written string) (string, bool, bool) {
					top := declaration(kind, declared, s.Base)
					same := func(e string) string { return holds(kind, declared, e, s.Big) }
					if position == "conversion" {
						if kind != Refinement {
							// Only a refinement is constructed by a
							// call of its name.
							return "", false, false
						}
						return top + conversion(declared, s.Base, s.Big, same), false, true
					}
					return program(s.Name, top, position, written, made(kind, declared, s.Big), same)
				}
				if named, value, ok := text(s.Name, s.Name); ok {
					twin, _, _ := text(own, own)
					reading, _, _ := text(own, s.Name)
					add(kind, s, position, AsDeclared, named, twin, reading, value)
				}
				// Written for the builtin. The twin renames the
				// declaration alone. A call of a refinement's name is its
				// construction, so there the reading calls the
				// declaration over a value of the builtin.
				builtin := func(declared, callee string) (string, bool, bool) {
					top := declaration(kind, declared, s.Base)
					if position == "conversion" {
						if s.NoConversion {
							return "", false, false
						}
						return top + conversion(callee, s.Name, s.Small, s.Same), false, true
					}
					return program(s.Name, top, position, s.Name, s.Small, s.Same)
				}
				if named, value, ok := builtin(s.Name, s.Name); ok {
					twin, _, _ := builtin(own, s.Name)
					reading := twin
					if position == "conversion" && kind == Refinement {
						reading, _, _ = builtin(own, own)
					}
					add(kind, s, position, AsBuiltin, named, twin, reading, value)
				}
			}
		}
	}
	rows = append(rows, sameSizeRows()...)
	rows = append(rows, limitRows()...)
	rows = append(rows, globalRows()...)
	rows = append(rows, beforeRows()...)
	rows = append(rows, heldRows()...)
	return append(rows, binderRows()...)
}

// heldRows lists the rows of a record that writes the name and is held,
// by value, by the type the program declares under the name: a sum type
// with the record as a payload, a struct with it as a field, a type that
// is the record. The record's field is the builtin, so nothing holds
// itself; a search that followed the field's name to the declaration found
// a cycle that is not there (OAK-T0902). The record is declared before the
// type and after it. A last family holds that a record which does hold
// itself is still refused beside such a declaration. Each is written for
// the builtin, and its twin and reading rename the declaration alone.
func heldRows() []Row {
	var rows []Row
	add := func(kind string, s Spelling, position string, text func(declared string) string) {
		twin := text(Own(s.Name))
		rows = append(rows, Row{
			Name: strings.Join([]string{kind + "-over-a-record", s.Name, position, AsBuiltin}, "."),
			Kind: kind, Spelling: s.Name, Position: position, Form: AsBuiltin, Base: "Rec",
			Named: text(s.Name), Twin: twin, Reading: twin,
		})
	}
	for _, s := range Spellings() {
		// The record's second field is of a type the row's spelling is not.
		other := "u32"
		if s.Name == "u32" {
			other = "u16"
		}
		record := fmt.Sprintf("Rec: type = struct { n: %s, m: %s }\n", s.Name, other)
		body := fmt.Sprintf("row: (): Bool {\n  r: Rec = Rec { n: %s, m: 1 }\n  %s\n}\nkept: theorem () { row() }\nmain: (): i32 = row() ? 42 | 7\n", s.Small, s.Same("r.n"))
		for _, kind := range []string{Alias, Struct, Sum} {
			add(kind, s, "field-of-a-held-record", func(declared string) string {
				return record + declaration(kind, declared, "Rec") + body
			})
			add(kind, s, "field-of-a-held-record-declared-later", func(declared string) string {
				return declaration(kind, declared, "Rec") + record + body
			})
		}
		add(Sum, s, "field-of-a-record-in-a-cycle", func(declared string) string {
			return fmt.Sprintf("Rec: type = struct { n: %s, w: Wrap }\nWrap: type = struct { held: Rec }\n", s.Name) +
				declaration(Sum, declared, "Rec") + "main: (): i32 = 42\n"
		})
	}
	return rows
}

// beforeRows lists the rows of a record and of a sum type that write the
// name before the program declares a type under it. Every other row
// declares the type first. The backend emits a type's definition after
// those of the types it holds by value, and finds what a field holds by
// the name the field is annotated with: a builtin's name holds nothing,
// whatever is declared under it later in the file. Each is written for the
// builtin, and its twin and reading rename the declaration alone.
func beforeRows() []Row {
	var rows []Row
	for _, kind := range []string{Alias, Refinement, Struct, Sum} {
		for _, s := range Spellings() {
			for _, position := range []string{"field", "array-field", "payload"} {
				text := func(declared string) (string, bool) {
					whole, _, ok := program(s.Name, "", position, s.Name, s.Small, s.Same)
					if !ok {
						return "", false
					}
					// The first line is the record or the sum type that
					// writes the name: the declaration goes after it.
					first, rest, _ := strings.Cut(whole, "\n")
					return first + "\n" + declaration(kind, declared, s.Base) + rest, true
				}
				named, ok := text(s.Name)
				if !ok {
					continue
				}
				twin, _ := text(Own(s.Name))
				rows = append(rows, Row{
					Name: strings.Join([]string{kind, s.Name, position + "-before-the-declaration", AsBuiltin}, "."),
					Kind: kind, Spelling: s.Name, Position: position + "-before-the-declaration", Form: AsBuiltin, Base: s.Base,
					Named: named, Twin: twin, Reading: twin,
				})
			}
		}
	}
	return rows
}

// GlobalPositions lists the two forms of a global's annotation.
func GlobalPositions() []string { return []string{"global", "zero-global"} }

// zero is a Bool expression: the expression of the spelling's type holds
// the zero a global without an initializer has.
func (s Spelling) zero(e string) string {
	switch {
	case s.Name == "ptr":
		return e + " == " + e
	case s.Name == "Bool":
		return "!" + e
	case s.Small == "7.0":
		return e + " == 0.0"
	case s.NoConversion:
		return "f32(" + e + ") == 0.0"
	}
	return e + " == 0"
}

// globalRows lists the rows of a global: its annotation is a position a
// type is written in, read by the backend where it chooses the global's
// initializer. Each is written for the builtin, with and without an
// initializer, and its twin and reading rename the declaration alone.
func globalRows() []Row {
	var rows []Row
	for _, kind := range []string{Alias, Refinement, Struct, Sum} {
		for _, s := range Spellings() {
			for _, position := range GlobalPositions() {
				text := func(declared string) string {
					global, check := fmt.Sprintf("g: %s = %s\n", s.Name, s.Small), s.Same("g")
					if position == "zero-global" {
						global, check = fmt.Sprintf("g: %s\n", s.Name), s.zero("g")
					}
					return declaration(kind, declared, s.Base) + global +
						"row: (): Bool {\n  " + check + "\n}\nkept: theorem () { row() }\nmain: (): i32 = row() ? 42 | 7\n"
				}
				twin := text(Own(s.Name))
				rows = append(rows, Row{
					Name: strings.Join([]string{kind, s.Name, position, AsBuiltin}, "."),
					Kind: kind, Spelling: s.Name, Position: position, Form: AsBuiltin, Base: s.Base,
					Named: text(s.Name), Twin: twin, Reading: twin,
				})
			}
		}
	}
	return rows
}

// binder is a builtin type with a declaration that cannot hold one of its
// values: a narrower base where there is one, and the other signedness or
// an integer under a float's name where there is none. A Bool has no such
// declaration, and a storage format of one byte none narrower.
type binder struct {
	name, base string
	// value is an expression of the builtin type that names no type, and
	// checks are what must hold of the name bound to it, each of which
	// fails if the name is declared with the base's type. A ptr is
	// compared with no literal: its bound name is compared with the value
	// read again.
	value  string
	checks []string
}

func binders() []binder {
	narrow := func(name string) binder { return binder{name, "u8", "300", []string{"%s == 300"}} }
	format := func(name string) binder {
		return binder{name, "u8", name + "_round_f32(7.0)", []string{"f32(%s) == 7.0"}}
	}
	return []binder{
		{"u8", "i8", "250", []string{"%s > 5", "u32(%s) == 250"}},
		narrow("u16"), narrow("u32"), narrow("u64"), narrow("u128"),
		{"i8", "u8", "-6", []string{"%s < 0", "i32(%s) == -6"}},
		narrow("i16"), narrow("i32"), narrow("i64"),
		narrow("int"), narrow("uint"), narrow("uptr"),
		{"ptr", "u8", "300", nil},
		{"byte", "i8", "250", []string{"%s > 5", "u32(%s) == 250"}},
		narrow("rune"),
		{"f32", "u32", "1.5", []string{"%s == 1.5"}},
		{"f64", "u64", "1.5", []string{"%s == 1.5"}},
		format("f16"), format("bf16"), format("f8e4m3"), format("f8e5m2"),
		{"Bool", "u8", "true", []string{"%s"}},
	}
}

// binderProgram is the row of a binder without its declaration: a value
// of the builtin type d.name in position, and a match that binds a name to
// it and holds the checks of that name.
func binderProgram(d binder, position string) string {
	arm := func(scrutinee string) string {
		check := "n == " + scrutinee
		if len(d.checks) > 0 {
			var checks []string
			for _, c := range d.checks {
				checks = append(checks, strings.ReplaceAll(c, "%s", "n"))
			}
			check = strings.Join(checks, " && ")
		}
		return fmt.Sprintf("%s ? n => (%s)", scrutinee, check)
	}
	// The record's second field is of a type the row's spelling is not.
	other := "u32"
	if d.name == "u32" {
		other = "u16"
	}
	var b strings.Builder
	row := func(body ...string) string {
		b.WriteString("row: (): Bool {\n")
		for _, line := range body {
			b.WriteString("  " + line + "\n")
		}
		b.WriteString("}\nkept: theorem () { row() }\nmain: (): i32 = row() ? 42 | 7\n")
		return b.String()
	}
	switch position {
	case "binder-of-a-local":
		return row(fmt.Sprintf("k: %s = %s", d.name, d.value), arm("k"))
	case "binder-of-a-parameter":
		// Exported, so that a build keeps the call and the parameter.
		fmt.Fprintf(&b, "pub take: (k: %s): Bool = %s\n", d.name, arm("k"))
		return row("take(" + d.value + ")")
	case "binder-of-a-result":
		fmt.Fprintf(&b, "pub give: (): %s = %s\n", d.name, d.value)
		return row(arm("give()"))
	case "binder-of-an-element":
		return row(fmt.Sprintf("a: [2]%s = [%s, %s]", d.name, d.value, d.value), arm("a[1]"))
	case "binder-of-a-field":
		fmt.Fprintf(&b, "Record: type = struct { held: %s, other: %s }\n", d.name, other)
		return row(fmt.Sprintf("r: Record = Record { held: %s, other: 1 }", d.value), arm("r.held"))
	case "binder-of-a-global":
		fmt.Fprintf(&b, "g: %s = %s\n", d.name, d.value)
		return row(arm("g"))
	case "binder-of-a-conditional":
		// Exported, and the condition a parameter, so that a build keeps
		// the conditional.
		fmt.Fprintf(&b, "pub take: (c: Bool, k: %s): Bool = %s\n", d.name, arm("(c ? k | k)"))
		return row("take(true, " + d.value + ")")
	case "binder-of-an-inferred-local":
		fmt.Fprintf(&b, "pub give: (): %s = %s\n", d.name, d.value)
		return row("k := give()", arm("k"))
	}
	panic("builtinnamed: no binder of " + position)
}

// binderRows lists the rows of the binders: each kind of declaration under
// each spelling, over a base that cannot hold the value where there is
// one, with the value in each position a match reads it from. Each is
// written for the builtin, and its twin and reading rename the
// declaration alone. A type parameter of the name has one row: inside the
// declaration the value is of the parameter, and the bound name is of its
// argument.
func binderRows() []Row {
	var rows []Row
	for _, kind := range []string{Alias, Refinement, Struct, Sum} {
		for _, d := range binders() {
			for _, position := range BinderPositions() {
				text := func(declared string) string {
					return declaration(kind, declared, d.base) + binderProgram(d, position)
				}
				twin := text(Own(d.name))
				rows = append(rows, Row{
					Name: strings.Join([]string{kind + "-over-" + d.base, d.name, position, AsBuiltin}, "."),
					Kind: kind, Spelling: d.name, Position: position, Form: AsBuiltin, Base: d.base,
					Named: text(d.name), Twin: twin, Reading: twin,
				})
			}
		}
	}
	for _, s := range Spellings() {
		// The function yields the bound name, so that no type but the
		// parameter is written inside the declaration: a Bool written
		// there would be the parameter of that name.
		text := func(p string) string {
			return fmt.Sprintf("take[%s]: (k: %s): %s = k ? n => n\nrow: (): Bool {\n  take[%s](%s) == %s\n}\nkept: theorem () { row() }\nmain: (): i32 = row() ? 42 | 7\n",
				p, p, p, s.Base, s.Big, s.Big)
		}
		twin := text(Own(s.Name))
		rows = append(rows, Row{
			Name: strings.Join([]string{Parameter, s.Name, "binder-of-a-parameter", AsDeclared}, "."),
			Kind: Parameter, Spelling: s.Name, Position: "binder-of-a-parameter", Form: AsDeclared, Base: s.Base,
			Named: text(s.Name), Twin: twin, Reading: twin,
		})
	}
	return rows
}

// builtinSizes is the size in bytes each spelling is stored at on a 64-bit
// target (semir.FieldRepresentations, and the fixed width of the four
// names of the target's width).
var builtinSizes = map[string]uint64{
	"u8": 1, "u16": 2, "u32": 4, "u64": 8, "u128": 16,
	"i8": 1, "i16": 2, "i32": 4, "i64": 8,
	"int": 4, "uint": 4, "uptr": 8, "ptr": 8, "byte": 1, "rune": 4,
	"f32": 4, "f64": 8, "f16": 2, "bf16": 2, "f8e4m3": 1, "f8e5m2": 1, "Bool": 4,
}

// limitRows lists the rows of the size limit of the compiled lanes
// (docs/spec/90-backend.md section 6b): a type of 2^60 bytes or more is
// refused wherever it is written. A row writes an array of 2^60 bytes,
// counted with one of two element sizes, as the element of a view that a
// function takes and nothing allocates: beside a refinement over a u128
// the array is under the limit as it is built and over it counted as the
// base, and beside a refinement over a u8 it is over the limit as it is
// built and under it counted as the base.
func limitRows() []Row {
	var rows []Row
	for _, s := range Spellings() {
		size := builtinSizes[s.Name]
		for _, base := range []struct {
			name string
			size uint64
		}{{"u128", 16}, {"u8", 1}} {
			if base.size == size {
				continue
			}
			larger := size
			if base.size > larger {
				larger = base.size
			}
			length := (uint64(1) << 60) / larger
			text := func(declared string) string {
				return declaration(Refinement, declared, base.name) +
					fmt.Sprintf("pub take: (v: [][%d]%s): u32 = len(v)\nmain: (): i32 = 42\n", length, s.Name)
			}
			twin := text(Own(s.Name))
			rows = append(rows, Row{
				Name: strings.Join([]string{Refinement + "-over-" + base.name, s.Name, "size-limit", AsBuiltin}, "."),
				Kind: Refinement, Spelling: s.Name, Position: "size-limit", Form: AsBuiltin, Base: base.name,
				Named: text(s.Name), Twin: twin, Reading: twin, Value: true,
			})
		}
	}
	return rows
}

// sameSize is a declaration that has the size of the builtin type it is
// named like and is of another kind: the other signedness, an integer
// under a float's name, a float under an integer's. The layout agreement
// of a record with such a field holds whichever of the two the field is
// placed as, so nothing stops the build; the rows hold that the value is
// read back as the builtin's all the same.
type sameSize struct {
	name, base string
	// value is an expression of the builtin type that names no type, and
	// checks are what must hold of it read back, each of which fails if
	// the value is read as the base.
	value  string
	checks []string
}

func sameSizes() []sameSize {
	unsigned32 := []string{"%s > 5", "u64(%s) == 4294967290"}
	unsigned64 := []string{"%s > 5", "u128(%s) == 18446744073709551610"}
	signed32 := []string{"%s < 0", "i64(%s) == -6"}
	signed64 := []string{"%s < 0", "%s + 6 == 0"}
	return []sameSize{
		{"u8", "i8", "250", []string{"%s > 5", "u32(%s) == 250"}},
		{"i8", "u8", "-6", []string{"%s < 0", "i32(%s) == -6"}},
		{"u16", "i16", "65530", []string{"%s > 5", "u32(%s) == 65530"}},
		{"i16", "u16", "-6", []string{"%s < 0", "i32(%s) == -6"}},
		{"u32", "i32", "4294967290", unsigned32},
		{"i32", "u32", "-6", signed32},
		{"u64", "i64", "18446744073709551610", unsigned64},
		{"i64", "u64", "-6", signed64},
		{"byte", "i8", "250", []string{"%s > 5", "u32(%s) == 250"}},
		{"rune", "i32", "4294967290", unsigned32},
		{"f32", "u32", "1.5", []string{"%s == 1.5", "u32_bits_f32(%s) == 1069547520"}},
		{"u32", "f32", "4294967290", unsigned32},
		{"f64", "u64", "1.5", []string{"%s == 1.5", "u64_bits_f64(%s) == 4609434218613702656"}},
		{"u64", "f64", "18446744073709551610", unsigned64},
		{"Bool", "u32", "true", []string{"%s"}},
		{"Bool", "i32", "true", []string{"%s"}},
		// The names whose width is the target's, over the type each is
		// stored as on a 64-bit target and over its other signedness.
		{"int", "i32", "-6", signed32},
		{"int", "u32", "-6", signed32},
		{"uint", "u32", "4294967290", unsigned32},
		{"uint", "i32", "4294967290", unsigned32},
		{"ptr", "i64", "-6", signed64},
		{"ptr", "u64", "-6", signed64},
		{"uptr", "u64", "18446744073709551610", []string{"%s > 5"}},
		{"uptr", "i64", "18446744073709551610", []string{"%s > 5"}},
	}
}

// sameSizeRows lists the rows of the declarations of a builtin's size: a
// refinement and a struct of one field, in the positions that are placed
// in a layout. Each is written for the builtin, and its twin and reading
// rename the declaration alone.
func sameSizeRows() []Row {
	var rows []Row
	for _, kind := range []string{Refinement, Struct} {
		for _, d := range sameSizes() {
			own := Own(d.name)
			same := func(e string) string {
				var checks []string
				for _, check := range d.checks {
					checks = append(checks, strings.ReplaceAll(check, "%s", e))
				}
				return strings.Join(checks, " && ")
			}
			for _, position := range []string{"field", "array-field", "payload", "record-argument", "size-of-a-record"} {
				text := func(declared string) (string, bool) {
					program, value, _ := program(d.name, declaration(kind, declared, d.base), position, d.name, d.value, same)
					return program, value
				}
				named, value := text(d.name)
				twin, _ := text(own)
				rows = append(rows, Row{
					Name: strings.Join([]string{kind + "-over-" + d.base, d.name, position, AsBuiltin}, "."),
					Kind: kind, Spelling: d.name, Position: position, Form: AsBuiltin, Base: d.base,
					Named: named, Twin: twin, Reading: twin, Value: value,
				})
			}
		}
	}
	return rows
}

// conversion is the body of a conversion row: a call of name over a value
// of the type from, which holds value.
func conversion(name, from, value string, same func(string) string) string {
	var b strings.Builder
	b.WriteString("row: (): Bool {\n")
	fmt.Fprintf(&b, "  x: %s = %s\n", from, value)
	fmt.Fprintf(&b, "  y := %s(x)\n", name)
	fmt.Fprintf(&b, "  %s\n", same("y"))
	b.WriteString("}\nkept: theorem () { row() }\nmain: (): i32 = row() ? 42 | 7\n")
	return b.String()
}

// parameterRow is the row of a type parameter under the spelling: a
// generic declaration whose parameter is so named, at an instance over the
// base, with a value the builtin cannot hold. Inside the declaration the
// name is the parameter (docs/spec/20-types.md section 11.0b); the twin
// names the parameter otherwise.
func parameterRow(s Spelling, position string) (named, twin string, value, ok bool) {
	text := func(p string) (string, bool, bool) {
		var b strings.Builder
		row := func(top string, body ...string) (string, bool, bool) {
			b.WriteString(top)
			b.WriteString("row: (): Bool {\n")
			for _, line := range body {
				b.WriteString("  " + line + "\n")
			}
			b.WriteString("}\nkept: theorem () { row() }\nmain: (): i32 = row() ? 42 | 7\n")
			return b.String(), false, true
		}
		at := "[" + s.Base + "]"
		big := s.Big
		// A record's second field is of a type the parameter is not
		// spelled like.
		other := "u32"
		if s.Name == "u32" {
			other = "u16"
		}
		switch position {
		case "field":
			return row(fmt.Sprintf("Box[%s]: type = struct { held: %s, other: %s }\n", p, p, other),
				fmt.Sprintf("b: Box%s = Box { held: %s, other: 1 }", at, big), "b.held == "+big)
		case "array-field":
			return row(fmt.Sprintf("Box[%s]: type = struct { held: [2]%s, other: %s }\n", p, p, other),
				fmt.Sprintf("b: Box%s = Box { held: [%s, %s], other: 1 }", at, big, big), "b.held[1] == "+big)
		case "payload":
			return row(fmt.Sprintf("Opt[%s]: type = None | Some: %s\n", p, p),
				fmt.Sprintf("o: Opt%s = .Some(%s)", at, big), "o ? .Some(v) => (v == "+big+") | .None => false")
		case "parameter", "result":
			return row(fmt.Sprintf("same[%s]: (x: %s): %s = x\n", p, p, p), fmt.Sprintf("same%s(%s) == %s", at, big, big))
		case "local":
			return row(fmt.Sprintf("keep[%s]: (x: %s): %s {\n  y: %s = x\n  y\n}\n", p, p, p, p), fmt.Sprintf("keep%s(%s) == %s", at, big, big))
		case "element":
			return row(fmt.Sprintf("pair[%s]: (x: %s): %s {\n  a: [2]%s = [x, x]\n  a[1]\n}\n", p, p, p, p), fmt.Sprintf("pair%s(%s) == %s", at, big, big))
		case "type-argument":
			return row(fmt.Sprintf("same[T]: (x: T): T = x\ntwice[%s]: (x: %s): %s = same[%s](x)\n", p, p, p, p), fmt.Sprintf("twice%s(%s) == %s", at, big, big))
		case "record-argument":
			return row(fmt.Sprintf("Box[T]: type = struct { v: T, other: %s }\nboxed[%s]: (x: %s): %s {\n  b: Box[%s] = Box { v: x, other: 1 }\n  b.v\n}\n", other, p, p, p, p),
				fmt.Sprintf("boxed%s(%s) == %s", at, big, big))
		case "conversion":
			return row(fmt.Sprintf("converted[%s]: (x: %s): %s = %s(x)\n", p, p, p, p), fmt.Sprintf("converted%s(%s) == %s", at, big, big))
		case "size-of":
			if s.Name == "u32" {
				// size_of is a u32, and inside the declaration that
				// name is the parameter: the row cannot be written.
				return "", false, false
			}
			fmt.Fprintf(&b, "width[%s]: (): u32 = size_of[%s]()\nmain: (): i32 = i32_bits_u32(width%s())\n", p, p, at)
			return b.String(), true, true
		case "size-of-a-record":
			fmt.Fprintf(&b, "Box[%s]: type = struct { held: %s, other: %s }\nmain: (): i32 = i32_bits_u32(size_of[Box%s]())\n", p, p, other, at)
			return b.String(), true, true
		}
		return "", false, false
	}
	named, value, ok = text(s.Name)
	if !ok {
		return "", "", false, false
	}
	twin, _, _ = text(Own(s.Name))
	return named, twin, value, true
}
