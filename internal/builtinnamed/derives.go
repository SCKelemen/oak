package builtinnamed

import (
	"fmt"
	"strings"
)

// The derive rows are the table of library request D80: a type the program
// declares under the name of a builtin type, beside a derived function
// (docs/spec/83-modules.md section 6.6) whose request writes the name
// where a type stands. A derive writes a function from the declaration of
// a type, so it asks the program's declarations for the names of the
// request: the request's own type, the member of a record, the payload of
// a variant, the argument of an instance. Each of them is a name written
// alone where a type stands, which the checker reads as the builtin
// (docs/spec/20-types.md section 11.0c), and a row holds that the derive
// reads it so too: the row is refused where its reading is, with the
// reading's code at its place, or is the reading's program but for the
// name.
//
// A derive that asks the declarations first writes a function over the
// declaration's shape for values that are the builtin's. Beside `f32:
// type = struct { }` the equality of a record with an `f32` member
// compared nothing of the member: `oak vet` accepted the program, every
// lane said that two records which differ in the member are equal, and
// the same program without the declaration is refused, since no derive
// compares a float.

// DeriveRow is one row of the derive table.
type DeriveRow struct {
	Name                             string
	Kind, Spelling, Derive, Position string
	// Base is the type the row's declaration is made of.
	Base string
	// Named is the program with the declaration under the builtin's
	// spelling and Reading the same program with the declaration under a
	// name of its own (Own). The position writes the builtin in both, and
	// neither uses the declaration.
	Named, Reading string
}

// Two kinds of declaration that the derive table adds to the four of the
// table of positions.
const (
	// Empty is a struct without fields, `f32: type = struct { }`: a
	// function derived over it reads nothing of what it is given, so the
	// checker accepts it for values of any type.
	Empty = "empty-struct"
	// Reserved is a struct with a field named reserved, the shape that
	// derive.reserved_zero asks a member's own check for.
	Reserved = "reserved-struct"
)

// DeriveKinds lists the kinds of declaration of the derive table.
func DeriveKinds() []string { return []string{Alias, Refinement, Struct, Sum, Empty} }

// DerivePositions lists the places of a derived function's request that a
// type's name is written alone in.
func DerivePositions() []string {
	return []string{"member", "reserved-member", "payload", "instance-argument", "request"}
}

// DerivePositionDescriptions says what each position is.
var DerivePositionDescriptions = map[string]string{
	"member":            "the annotation of a field of the record a function is derived for",
	"reserved-member":   "the annotation of a field named reserved of the record derive.reserved_zero is asked for",
	"payload":           "the payload of a variant of the sum type a function is derived for",
	"instance-argument": "the argument of the instance of a generic record a function is derived for",
	"request":           "the type a function is derived for",
}

// deriveDeclaration is the declaration of kind under name over base.
func deriveDeclaration(kind, name, base string) string {
	switch kind {
	case Empty:
		return fmt.Sprintf("%s: type = struct { }\n", name)
	case Reserved:
		return fmt.Sprintf("%s: type = struct { reserved: %s }\n", name, base)
	}
	return declaration(kind, name, base)
}

// deriveBase is the type a derive row's declaration under name is made of:
// a byte, and the next width under the byte's own names, so that no
// declaration of the table is a type of the builtin's own shape.
func deriveBase(name string) string {
	switch name {
	case "u8", "byte":
		return "u16"
	}
	return "u8"
}

// deriveValues are two values of the builtin under name, the first below
// the second where the builtin is ordered.
func deriveValues(name string) (first, second string) {
	switch name {
	case "Bool":
		return "false", "true"
	case "f32", "f64":
		return "1.25", "1.5"
	case "f16", "bf16", "f8e4m3", "f8e5m2":
		return name + "_round_f32(1.25)", name + "_round_f32(1.5)"
	}
	return "3", "4"
}

// deriveReservedScalars are the builtin types a field named reserved may
// have (docs/spec/83-modules.md section 6.6).
var deriveReservedScalars = map[string]bool{
	"i8": true, "i16": true, "i32": true, "i64": true,
	"u8": true, "u16": true, "u32": true, "u64": true, "u128": true,
	"int": true, "uint": true, "byte": true, "rune": true, "Bool": true,
}

// deriveProgram is a row's program without its declaration, and whether
// the position has a row for the derive and the spelling.
func deriveProgram(derive, position, name string) (string, bool) {
	first, second := deriveValues(name)
	// A record's second field is of a type the row's spelling is not, and
	// one that every derive has a rule for.
	other := "u16"
	if name == "u16" {
		other = "u32"
	}
	less := func(call string) string {
		return "(" + call + " ? | .Less => true | .Equal => false | .Greater => false)"
	}
	level := func(call string) string {
		return "(" + call + " ? | .Less => false | .Equal => true | .Greater => false)"
	}
	var b strings.Builder
	switch position {
	case "member":
		record := fmt.Sprintf("Rec: type = struct { x: %s, n: %s }\n", name, other)
		p := fmt.Sprintf("Rec { x: %s, n: n }", first)
		q := fmt.Sprintf("Rec { x: %s, n: n }", second)
		values := fmt.Sprintf("main: (): i32 {\n  p: Rec = Rec { x: %s, n: 1 }\n  q: Rec = Rec { x: %s, n: 1 }\n", first, second)
		switch derive {
		case "equal":
			b.WriteString(record + "same: (a: Rec, b: Rec): Bool = derive.equal\n")
			fmt.Fprintf(&b, "told_apart: theorem (n: %s) { same(%s, %s) && !same(%s, %s) }\n", other, p, p, p, q)
			b.WriteString(values + "  (same(p, p) && !same(p, q)) ? 42 | 7\n}\n")
		case "hash":
			b.WriteString(record + "hash: (v: Rec): u64 = derive.hash\n")
			fmt.Fprintf(&b, "spread: theorem (n: %s) { hash(%s) == hash(%s) && hash(%s) != hash(%s) }\n", other, p, p, p, q)
			b.WriteString(values + "  (hash(p) == hash(p) && hash(p) != hash(q)) ? 42 | 7\n}\n")
		case "compare":
			b.WriteString("Ordering: type = Less | Equal | Greater\n" + record + "cmp: (a: Rec, b: Rec): Ordering = derive.compare\n")
			fmt.Fprintf(&b, "ordered: theorem (n: %s) { %s && %s }\n", other, less("cmp("+p+", "+q+")"), level("cmp("+p+", "+p+")"))
			b.WriteString(values + "  lower: Bool = " + less("cmp(p, q)") + "\n  level: Bool = " + level("cmp(p, p)") + "\n  (lower && level) ? 42 | 7\n}\n")
		case "format":
			// The text is `Rec { x: ` and the member: the tenth byte is
			// the member's first.
			b.WriteString(record + "show: (v: Rec, dst: [*]u8): Result[u32, TextError] = derive.format\n")
			fmt.Fprintf(&b, "main: (): i32 {\n  out: [64]u8\n  w: Result[u32, TextError] = show(Rec { x: %s, n: 1 }, span(&out))\n", first)
			b.WriteString("  (text_result_ok(w) && out[9] != 0) ? 42 | 7\n}\n")
			return "import(std)\n" + "@" + b.String(), true
		case "reserved_zero":
			fmt.Fprintf(&b, "Rec: type = struct { x: %s, reserved: %s }\n", name, other)
			b.WriteString("clean: (v: Rec): Bool = derive.reserved_zero\n")
			fmt.Fprintf(&b, "checked: theorem (n: %s) { clean(Rec { x: %s, reserved: 0 }) && !clean(Rec { x: %s, reserved: 9 }) }\n", other, first, first)
			fmt.Fprintf(&b, "main: (): i32 = (clean(Rec { x: %s, reserved: 0 }) && !clean(Rec { x: %s, reserved: 9 })) ? 42 | 7\n", first, first)
		default:
			return "", false
		}
	case "reserved-member":
		if derive != "reserved_zero" || !deriveReservedScalars[name] {
			return "", false
		}
		zero, nonzero := "0", "9"
		if name == "Bool" {
			zero, nonzero = "false", "true"
		}
		fmt.Fprintf(&b, "Rec: type = struct { x: %s, reserved: %s }\n", other, name)
		b.WriteString("clean: (v: Rec): Bool = derive.reserved_zero\n")
		fmt.Fprintf(&b, "checked: theorem (n: %s) { clean(Rec { x: n, reserved: %s }) && !clean(Rec { x: n, reserved: %s }) }\n", other, zero, nonzero)
		fmt.Fprintf(&b, "main: (): i32 = (clean(Rec { x: 1, reserved: %s }) && !clean(Rec { x: 1, reserved: %s })) ? 42 | 7\n", zero, nonzero)
	case "payload":
		values := fmt.Sprintf("main: (): i32 {\n  p: Shape = .Line(%s)\n  q: Shape = .Line(%s)\n", first, second)
		fmt.Fprintf(&b, "Shape: type = Dot | Line: %s\n", name)
		switch derive {
		case "equal":
			b.WriteString("same: (a: Shape, b: Shape): Bool = derive.equal\n" + values + "  (same(p, p) && !same(p, q)) ? 42 | 7\n}\n")
		case "hash":
			b.WriteString("hash: (v: Shape): u64 = derive.hash\n" + values + "  (hash(p) == hash(p) && hash(p) != hash(q)) ? 42 | 7\n}\n")
		default:
			return "", false
		}
	case "instance-argument":
		if derive != "equal" {
			return "", false
		}
		b.WriteString("Box[T]: type = struct { v: T }\n")
		fmt.Fprintf(&b, "same: (a: Box[%s], b: Box[%s]): Bool = derive.equal\n", name, name)
		fmt.Fprintf(&b, "main: (): i32 {\n  p: Box[%s] = Box { v: %s }\n  q: Box[%s] = Box { v: %s }\n  (same(p, p) && !same(p, q)) ? 42 | 7\n}\n", name, first, name, second)
	case "request":
		switch derive {
		case "equal":
			fmt.Fprintf(&b, "same: (a: %s, b: %s): Bool = derive.equal\n", name, name)
			fmt.Fprintf(&b, "main: (): i32 = (same(%s, %s) && !same(%s, %s)) ? 42 | 7\n", first, first, first, second)
		case "hash":
			fmt.Fprintf(&b, "hash: (v: %s): u64 = derive.hash\n", name)
			fmt.Fprintf(&b, "main: (): i32 = (hash(%s) == hash(%s) && hash(%s) != hash(%s)) ? 42 | 7\n", first, first, first, second)
		default:
			return "", false
		}
	default:
		panic("builtinnamed: no derive position " + position)
	}
	return "@" + b.String(), true
}

// Derives lists the derived operations of the table. The typed-command
// derives are not among them: they read the payloads of a command type by
// the rule of a protocol's payload (docs/spec/112-protocols.md section 1).
func Derives() []string { return []string{"equal", "hash", "compare", "format", "reserved_zero"} }

// DeriveRows lists the derive table: each kind of declaration under each
// spelling, beside each derived operation whose request writes the
// spelling in each position. Each row is written for the builtin, and its
// reading renames the declaration alone.
func DeriveRows() []DeriveRow {
	var rows []DeriveRow
	for _, position := range DerivePositions() {
		for _, derive := range Derives() {
			for _, s := range Spellings() {
				program, has := deriveProgram(derive, position, s.Name)
				if !has {
					continue
				}
				kinds := DeriveKinds()
				if position == "member" && derive == "reserved_zero" {
					kinds = append(kinds, Reserved)
				}
				base := deriveBase(s.Name)
				for _, kind := range kinds {
					rows = append(rows, DeriveRow{
						Name: strings.Join([]string{kind + "-over-" + base, s.Name, derive, position}, "."),
						Kind: kind, Spelling: s.Name, Derive: derive, Position: position, Base: base,
						Named:   strings.Replace(program, "@", deriveDeclaration(kind, s.Name, base), 1),
						Reading: strings.Replace(program, "@", deriveDeclaration(kind, Own(s.Name), base), 1),
					})
				}
			}
		}
	}
	return rows
}
