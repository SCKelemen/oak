package builtinnamed

import (
	"fmt"
	"strings"
)

// The protocol rows are the table of library request D75: a type the
// program declares under the name of a builtin type, beside a protocol
// declaration (docs/spec/112-protocols.md) that writes the name where a
// type stands. A protocol is one fact with several readers: the type
// checker and the lanes read its projection into Oak, `oak prove` explores
// its reachable states, the typed-command derive generates its steps, and
// `oak protocol --tla` writes it as a module for a model checker with a
// configuration beside it. Where a type is written the name is the builtin
// for the first of these (docs/spec/20-types.md section 11.0c), and a row
// holds that it is for each: the module and the configuration of a row are
// those of its reading, in which the declaration has a name of its own.
//
// A module that reads the declaration where the projection reads the
// builtin is a model of another machine. Beside `u8: type = i8 where value
// > 5` a step `set(to: u8)` was given the domain `{value \in -128..127 :
// (value > 5)}`, which holds an invariant that the built program breaks
// and `oak prove` refutes.

// ProtocolRow is one row of the protocol table.
type ProtocolRow struct {
	Name                     string
	Kind, Spelling, Position string
	// Base is the type the row's declaration is made of.
	Base string
	// Named is the program with the declaration under the builtin's
	// spelling and Reading the same program with the declaration under a
	// name of its own (Own). The position writes the builtin in both.
	Named, Reading string
}

// ProtocolName is the name every row declares its protocol under.
const ProtocolName = "Gate"

// ProtocolPositions lists the positions of a protocol declaration, and of
// the records it names, that a type is written in.
func ProtocolPositions() []string {
	return []string{"payload", "payload-field", "data-field", "data-array", "data-record-field", "data-record-array"}
}

// ProtocolPositionDescriptions says what each position is.
var ProtocolPositionDescriptions = map[string]string{
	"payload":           "the annotation of a step's payload",
	"payload-field":     "the annotation of a field of a record that is a step's payload",
	"data-field":        "the annotation of a field of the protocol's data",
	"data-array":        "the element type of an array that is a field of the protocol's data",
	"data-record-field": "the annotation of a field of a record that is a field of the protocol's data",
	"data-record-array": "the annotation of a field of a record that is the element of an array of the protocol's data",
}

// ProtocolKinds lists the kinds of declaration of the protocol table.
func ProtocolKinds() []string { return []string{Alias, Refinement, Struct, Sum} }

// protocolBase is the type a protocol row's declaration under name is made
// of: a byte, which the model checker's module has a range for and which
// no wider builtin's values fit, and the next width under the byte's own
// names.
func protocolBase(name string) string {
	switch name {
	case "u8", "byte":
		return "u16"
	}
	return "u8"
}

// three writes the spelling's small value and its comparison over the
// value 3, which a refinement `where value > 5` excludes: the value the
// row's step stores or sends.
func three(text string) string { return strings.ReplaceAll(text, "7", "3") }

// protocolProgram is a row's program without its declaration: a protocol
// that writes the spelling in position, a theorem over its reachable
// states, and a main that takes the step and returns 42 when the built
// machine did what the projection says.
func protocolProgram(s Spelling, position string) string {
	// A record's second field is of a type the row's spelling is not.
	other := "u8"
	if s.Name == "u8" {
		other = "u16"
	}
	var b strings.Builder
	protocol := func(data, init string, steps ...string) {
		fmt.Fprintf(&b, "%s: protocol = {\n  data { %s }\n  init { %s }\n  initial Idle\n", ProtocolName, data, init)
		for _, step := range steps {
			b.WriteString("  " + step + "\n")
		}
		b.WriteString("}\n")
	}
	main := func(theorem string, body ...string) string {
		fmt.Fprintf(&b, "kept: invariant (s: GateState, d: GateData) { %s }\n", theorem)
		b.WriteString("main: (): i32 {\n  store: [1]GateData\n  data: [*]GateData = span(&store)\n  data[0] = gate_initial_data()\n  s: GateState = gate_initial()\n")
		for _, line := range body {
			b.WriteString("  " + line + "\n")
		}
		b.WriteString("}\n")
		return b.String()
	}
	sent := three(s.Small)
	switch position {
	case "payload":
		// The step notes that it was sent a 3. The theorem says that none
		// was: false of the machine, and true of a model whose payloads
		// are the values of a refinement `where value > 5`.
		protocol("seen: Bool", "seen: false", fmt.Sprintf("set(to: %s): Idle -> Idle then { data.seen = %s }", s.Name, three(s.Same("to"))))
		return main("!d.seen",
			fmt.Sprintf("v: %s = %s", s.Name, sent),
			"!gate_legal(s, data[0], .Set(v)) ? { return 1 }",
			"s = gate_next(s, data, .Set(v))",
			"data[0].seen ? 42 | 7")
	case "payload-field":
		fmt.Fprintf(&b, "Cmd: type = struct { slot: %s, other: %s }\n", s.Name, other)
		protocol("seen: Bool", "seen: false", fmt.Sprintf("load(c: Cmd): Idle -> Idle then { data.seen = %s }", three(s.Same("c.slot"))))
		return main("!d.seen",
			fmt.Sprintf("v: %s = %s", s.Name, sent),
			"!gate_legal(s, data[0], .Load(Cmd { slot: v, other: 0 })) ? { return 1 }",
			"s = gate_next(s, data, .Load(Cmd { slot: v, other: 0 }))",
			"data[0].seen ? 42 | 7")
	case "data-field":
		protocol("held: "+s.Name, "held: "+s.Small, fmt.Sprintf("mark: Idle -> Idle then { data.held = %s }", sent))
		return main(s.Same("d.held"),
			"s = gate_next(s, data, .Mark)",
			three(s.Same("data[0].held"))+" ? 42 | 7")
	case "data-array":
		// The index is a literal: a row calls no type's name, its own
		// spelling least of all (beside a refinement under `u32`,
		// `u32(1)` would construct the refinement).
		protocol(fmt.Sprintf("held: [2]%s", s.Name), fmt.Sprintf("held: [2]%s{ %s, %s }", s.Name, s.Small, s.Small),
			fmt.Sprintf("mark: Idle -> Idle then { data.held[1] = %s }", sent))
		return main(s.Same("d.held[1]"),
			"s = gate_next(s, data, .Mark)",
			three(s.Same("data[0].held[1]"))+" ? 42 | 7")
	case "data-record-field":
		fmt.Fprintf(&b, "Cell: type = struct { v: %s, n: %s }\n", s.Name, other)
		protocol("cell: Cell", fmt.Sprintf("cell: Cell { v: %s, n: 0 }", s.Small), fmt.Sprintf("mark: Idle -> Idle then { data.cell.v = %s }", sent))
		return main(s.Same("d.cell.v"),
			"s = gate_next(s, data, .Mark)",
			three(s.Same("data[0].cell.v"))+" ? 42 | 7")
	case "data-record-array":
		fmt.Fprintf(&b, "Cell: type = struct { v: %s, n: %s }\n", s.Name, other)
		protocol("cells: [2]Cell", fmt.Sprintf("cells: [2]Cell{ Cell { v: %s, n: 0 }, Cell { v: %s, n: 0 } }", s.Small, s.Small),
			fmt.Sprintf("mark: Idle -> Idle then { data.cells[1].v = %s }", sent))
		return main(s.Same("d.cells[1].v"),
			"s = gate_next(s, data, .Mark)",
			three(s.Same("data[0].cells[1].v"))+" ? 42 | 7")
	}
	panic("builtinnamed: no protocol position " + position)
}

// ProtocolRows lists the protocol table: each kind of declaration under
// each spelling, beside a protocol that writes the spelling in each
// position. Each row is written for the builtin, and its reading renames
// the declaration alone.
func ProtocolRows() []ProtocolRow {
	var rows []ProtocolRow
	for _, kind := range ProtocolKinds() {
		for _, s := range Spellings() {
			base := protocolBase(s.Name)
			for _, position := range ProtocolPositions() {
				program := protocolProgram(s, position)
				rows = append(rows, ProtocolRow{
					Name: strings.Join([]string{kind + "-over-" + base, s.Name, position}, "."),
					Kind: kind, Spelling: s.Name, Position: position, Base: base,
					Named:   declaration(kind, s.Name, base) + program,
					Reading: declaration(kind, Own(s.Name), base) + program,
				})
			}
		}
	}
	return rows
}
