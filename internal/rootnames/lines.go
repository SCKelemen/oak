package rootnames

import (
	"fmt"
	"sort"
)

// The lines of a protocol (docs/spec/112-protocols.md section 1) read some
// of what they hold by its spelling and look nothing up: the callee of a
// quantifier form, `count`, `all`, `any` and `none`; the second argument
// of its two-argument form, which is the label of a Bool field; a width
// conversion, `u32(x)`, in a predicate, as a constant index and in a
// guard; and the types of a payload and of an element. The lowering
// writes a function for a predicate form as text, with the form's binder
// and the type of the element it binds.
//
// A declaration of the root under a name the language means stands under
// an internal spelling in the program the checker reads
// (docs/spec/83-modules.md section 3.4), and the identifiers of the
// root's own text that mean it take that spelling. Where one of those
// identifiers stands in a protocol's line, the line read another program
// than the same file reads with no pass before the checker: beside a
// value `any` of the root the guard `any(data.acks)` was a call of the
// value. No case of the corpus writes these forms beside such a
// declaration, so a table of its own holds them: each Line is one file,
// held to what the same file is told and gives where no declaration gives
// its name up (the recorded table of the test).

// Line is one file of the table of a protocol's lines.
type Line struct {
	// Family is the place of the line that reads a spelling, Name the
	// spelling, and Declared what the root declares under it.
	Family, Name, Declared string
	// Source is the file.
	Source string
}

// Label is the line's name in the table.
func (l Line) Label() string { return l.Family + "/" + l.Name + "/" + l.Declared }

// QuantifierForms are the quantifier forms of a protocol's line
// (docs/spec/112-protocols.md section 1). `any` is a builtin type's name
// too, which the root gives up; the other three are names of nothing
// else.
var QuantifierForms = []string{"any", "all", "none", "count"}

// lineKinds are what the root declares under the name: nothing, a value,
// a function, a record, a refinement, a sum type, a generic refinement
// and a generic record.
var lineKinds = []string{"none", "value", "function", "record", "refinement", "sum", "generic-refinement", "generic-record"}

// lineDeclaration writes a declaration of a kind under a name. base is
// the type a refinement is made of.
func lineDeclaration(kind, name, base string) string {
	switch kind {
	case "none":
		return "// no declaration under the name\n"
	case "value":
		return name + ": u32 = 7\n"
	case "function":
		return name + ": (a: u32): u32 = a\n"
	case "record":
		return name + ": type = struct { slot: u32 }\n"
	case "refinement":
		return name + ": type = " + base + " where value < 300\n"
	case "sum":
		return name + ": type = | First | Second\n"
	case "generic-refinement":
		return name + "[N: u32]: type = u32 where value < N\n"
	case "generic-record":
		return name + "[T]: type = struct { slot: T }\n"
	}
	panic("rootnames: no kind of declaration " + kind)
}

// lineMain gives 42 where the step `go` is legal in the initial state.
const lineMain = "main: (): i32 = gate_legal(gate_initial(), gate_initial_data(), .Go) ? 42 | 7\n"

// lineForm is a quantifier form over a field of Bools that are all set,
// written so that it holds.
func lineForm(form, over string) string {
	switch form {
	case "count":
		return "count(" + over + ") >= u32(2)"
	case "none":
		return "!none(" + over + ")"
	}
	return form + "(" + over + ")"
}

// ProtocolLines is the table of a protocol's lines.
func ProtocolLines() []Line {
	var lines []Line
	add := func(family, name, declared, source string) {
		lines = append(lines, Line{Family: family, Name: name, Declared: declared, Source: source})
	}
	conversions := []string{"u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64"}
	// The base of a refinement under a conversion's name is another
	// type than the name.
	over := func(name string) string {
		if name == "u16" {
			return "u32"
		}
		return "u16"
	}
	// The callee of a quantifier form in a guard, in an effect and in a
	// side of a liveness property.
	for _, form := range QuantifierForms {
		for _, kind := range lineKinds {
			declared := lineDeclaration(kind, form, "u32")
			add("callee-in-a-guard", form, kind, declared+
				"Gate: protocol = {\n  data { acks: [3]Bool }\n  init { acks: [3]Bool{ true, true, true } }\n  initial Idle\n  go: Idle -> Idle when "+lineForm(form, "data.acks")+"\n}\n"+lineMain)
			add("callee-in-an-effect", form, kind, declared+
				"Gate: protocol = {\n  data { acks: [3]Bool, on: Bool }\n  init { acks: [3]Bool{ true, true, true }, on: false }\n  initial Idle\n  go: Idle -> Idle then { data.on = "+lineForm(form, "data.acks")+" }\n}\n"+lineMain)
			add("callee-in-a-liveness-side", form, kind, declared+
				"Gate: protocol = {\n  data { acks: [3]Bool }\n  init { acks: [3]Bool{ true, true, true } }\n  initial Idle\n  go: Idle -> Idle\n  eventually Idle -> "+lineForm(form, "data.acks")+"\n}\n"+lineMain)
		}
	}
	// The second argument of the two-argument form: the label of a Bool
	// field of the element, spelled like a builtin type, a builtin that
	// is called, a reinterpreting cast, a layout query, and like nothing
	// of the language.
	for _, name := range []string{"u8", "any", "Bool", "len", "assert", "view_as", "size_of", "u8_trunc_u32", "acked"} {
		for _, kind := range lineKinds {
			add("field-of-a-two-argument-form", name, kind, lineDeclaration(kind, name, "u32")+
				fmt.Sprintf("Peer: type = struct { %[1]s: Bool, term: u32 }\nGate: protocol = {\n  data { peers: [2]Peer }\n  init { peers: [2]Peer{ Peer { %[1]s: true, term: u32(0) }, Peer { %[1]s: true, term: u32(0) } } }\n  initial Idle\n  go: Idle -> Idle when all(data.peers, %[1]s)\n}\n", name)+lineMain)
		}
	}
	// The binder of the predicate form.
	for _, name := range []string{"u8", "any", "Bool", "len", "view_as", "size_of", "p"} {
		for _, kind := range lineKinds {
			add("binder-of-a-predicate-form", name, kind, lineDeclaration(kind, name, "u32")+
				fmt.Sprintf("Peer: type = struct { acked: Bool, term: u32 }\nGate: protocol = {\n  data { peers: [2]Peer }\n  init { peers: [2]Peer{ Peer { acked: true, term: u32(0) }, Peer { acked: true, term: u32(0) } } }\n  initial Idle\n  go: Idle -> Idle when count(data.peers, %[1]s, %[1]s.acked) >= u32(2)\n}\n", name)+lineMain)
		}
	}
	// A width conversion: in a predicate form, as a constant index, and
	// in a guard over a field of another width.
	for _, name := range conversions {
		field := "u8"
		if name == "u8" {
			field = "u16"
		}
		for _, kind := range lineKinds {
			declared := lineDeclaration(kind, name, over(name))
			add("conversion-in-a-predicate", name, kind, declared+
				fmt.Sprintf("Peer: type = struct { acked: Bool, term: u8 }\nGate: protocol = {\n  data { peers: [2]Peer, view: %[1]s }\n  init { peers: [2]Peer{ Peer { acked: true, term: u8(1) }, Peer { acked: true, term: u8(1) } }, view: %[1]s(1) }\n  initial Idle\n  go: Idle -> Idle when count(data.peers, p, p.acked && %[1]s(p.term) == data.view) >= u32(2)\n}\n", name)+lineMain)
			add("conversion-as-an-index", name, kind, declared+
				fmt.Sprintf("Gate: protocol = {\n  data { acks: [3]Bool }\n  init { acks: [3]Bool{ true, true, true } }\n  initial Idle\n  go: Idle -> Idle when data.acks[%s(1)]\n}\n", name)+lineMain)
			// A constant index past the field's last element is refused
			// where the line is read, and a computed one is bounded by
			// the line's guard: which of the two `data.acks[u32(5)]` is
			// is told by the conversion's spelling.
			add("conversion-as-an-index-out-of-range", name, kind, declared+
				fmt.Sprintf("Gate: protocol = {\n  data { acks: [3]Bool }\n  init { acks: [3]Bool{ true, true, true } }\n  initial Idle\n  go: Idle -> Idle when data.acks[%s(5)]\n}\n", name)+lineMain)
			add("conversion-in-a-guard", name, kind, declared+
				fmt.Sprintf("Gate: protocol = {\n  data { level: %[2]s }\n  init { level: 1 }\n  initial Idle\n  go: Idle -> Idle when %[1]s(data.level) < 3\n}\n", name, field)+lineMain)
		}
	}
	// An invariant of the protocol, which the model checker's module
	// states with it: a width conversion in its body and as the step of
	// its counter, and its data under the name. A conversion in a side
	// of a liveness property and in an initial value.
	for _, name := range conversions {
		field := "u8"
		if name == "u8" {
			field = "u16"
		}
		for _, kind := range lineKinds {
			declared := lineDeclaration(kind, name, over(name))
			add("conversion-in-an-invariant", name, kind, declared+
				fmt.Sprintf("Gate: protocol = {\n  data { acks: [3]Bool, level: %[2]s }\n  init { acks: [3]Bool{ true, true, true }, level: 1 }\n  initial Idle\n  go: Idle -> Idle when data.level < 3\n}\n"+
					"low: theorem (s: GateState, d: GateData) {\n  ok: Bool = %[1]s(d.level) < 200\n  i: u32 = 0\n  while i < u32(3) {\n    ok = ok && (d.acks[i] || %[1]s(d.level) < %[1]s(9))\n    i = i + u32(1)\n  }\n  ok\n}\n", name, field)+lineMain)
			add("conversion-in-a-liveness-side", name, kind, declared+
				fmt.Sprintf("Gate: protocol = {\n  data { level: %[2]s }\n  init { level: 1 }\n  initial Idle\n  go: Idle -> Idle when data.level < 3\n  eventually Idle -> %[1]s(data.level) < 3\n}\n", name, field)+lineMain)
			add("conversion-in-an-initial-value", name, kind, declared+
				fmt.Sprintf("Gate: protocol = {\n  data { level: u64 }\n  init { level: u64(%[1]s(1)) }\n  initial Idle\n  go: Idle -> Idle when data.level < 3\n}\n", name)+lineMain)
		}
	}
	for _, name := range []string{"len", "u8", "any", "size_of", "who"} {
		for _, kind := range lineKinds {
			add("data-of-an-invariant", name, kind, lineDeclaration(kind, name, "u32")+
				fmt.Sprintf("Gate: protocol = {\n  data { level: u16 }\n  init { level: 9 }\n  initial Idle\n  go: Idle -> Idle when data.level < 200\n}\nlow: theorem (s: GateState, %[1]s: GateData) { %[1]s.level < 200 }\n", name)+lineMain)
		}
	}
	// A type by its spelling: the scalar of a payload.
	for _, name := range []string{"u8", "u16", "u32", "Bool"} {
		literal, holds := name+"(1)", "u32(x) < u32(3)"
		if name == "Bool" {
			literal, holds = "true", "x"
		}
		for _, kind := range lineKinds {
			add("scalar-of-a-payload", name, kind, lineDeclaration(kind, name, "u32")+
				fmt.Sprintf("Gate: protocol = {\n  initial Idle\n  go(x: %s): Idle -> Idle when %s\n}\nmain: (): i32 = gate_legal(gate_initial(), .Go(%s)) ? 42 | 7\n", name, holds, literal))
		}
	}
	// The element of an array of records: a record of the root under a
	// name, in the two-argument form and in the predicate form, whose
	// helper names the element's type.
	for _, name := range []string{"len", "assert", "view_as", "size_of", "u8", "any", "Peer"} {
		record := fmt.Sprintf("%[1]s: type = struct { acked: Bool, term: u32 }\nGate: protocol = {\n  data { peers: [2]%[1]s }\n  init { peers: [2]%[1]s{ %[1]s { acked: true, term: u32(0) }, %[1]s { acked: true, term: u32(0) } } }\n  initial Idle\n", name)
		add("element-of-a-two-argument-form", name, "record", record+"  go: Idle -> Idle when all(data.peers, acked)\n}\n"+lineMain)
		add("element-of-a-predicate-form", name, "record", record+"  go: Idle -> Idle when count(data.peers, p, p.acked) >= u32(2)\n}\n"+lineMain)
	}
	// A payload under the name: a binder, which the model checker's
	// module prints with the constant of its domain; of a scalar and of
	// a record.
	for _, name := range []string{"len", "u8", "any", "size_of", "who"} {
		for _, kind := range lineKinds {
			declared := lineDeclaration(kind, name, "u32")
			add("payload", name, kind, declared+
				fmt.Sprintf("Gate: protocol = {\n  data { level: u16 }\n  init { level: 9 }\n  initial Idle\n  go(%[1]s: u16): Idle -> Idle when %[1]s < 3 then { data.level = %[1]s }\n}\n", name)+
				"main: (): i32 = gate_legal(gate_initial(), gate_initial_data(), .Go(1)) ? 42 | 7\n")
			add("payload-of-a-record", name, kind, declared+
				fmt.Sprintf("Cmd: type = struct { slot: u8, on: Bool }\nGate: protocol = {\n  data { level: u8 }\n  init { level: 9 }\n  initial Idle\n  go(%[1]s: Cmd): Idle -> Idle when %[1]s.on then { data.level = %[1]s.slot }\n}\n", name)+
				"main: (): i32 = gate_legal(gate_initial(), gate_initial_data(), .Go(Cmd { slot: 1, on: true })) ? 42 | 7\n")
			// The binder of a predicate form is no fresh name where a
			// field of the data has its spelling.
			add("binder-like-a-field-of-the-data", name, kind, declared+
				fmt.Sprintf("Peer: type = struct { acked: Bool }\nGate: protocol = {\n  data { peers: [2]Peer, %[1]s: u32 }\n  init { peers: [2]Peer{ Peer { acked: true }, Peer { acked: true } }, %[1]s: 0 }\n  initial Idle\n  go: Idle -> Idle when count(data.peers, %[1]s, %[1]s.acked) >= u32(2)\n}\n", name)+lineMain)
		}
	}
	// A width conversion of a payload in a machine without data, which
	// is built as a table where its guards can be evaluated for every
	// value of the payload: beside a refinement under the conversion's
	// name that refuses the value the step is taken with.
	for _, name := range conversions {
		for _, kind := range lineKinds {
			declared := lineDeclaration(kind, name, over(name))
			if kind == "refinement" {
				declared = name + ": type = " + over(name) + " where value < 100\n"
			}
			add("conversion-of-a-payload", name, kind, declared+
				fmt.Sprintf("Gate: protocol = {\n  initial Idle\n  go(x: u8): Idle -> Idle when %s(x) < 200\n}\nmain: (): i32 = gate_legal(gate_initial(), .Go(150)) ? 42 | 7\n", name))
		}
	}
	// A payload of a refinement of the root.
	for _, name := range []string{"len", "assert", "u8_trunc_u32", "size_of", "view_as", "Small"} {
		add("refinement-of-a-payload", name, "refinement",
			fmt.Sprintf("%[1]s: type = u8 where value < 4\nGate: protocol = {\n  initial Idle\n  go(x: %[1]s): Idle -> Idle when u32(u8(x)) < u32(3)\n}\nmain: (): i32 = gate_legal(gate_initial(), .Go(%[1]s(1))) ? 42 | 7\n", name))
	}
	sort.SliceStable(lines, func(i, j int) bool { return lines[i].Label() < lines[j].Label() })
	return lines
}
