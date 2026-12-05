package builtinnamed

import (
	"fmt"
	"strings"
)

// The module rows are the table of library request D85: a type declared
// under the name of a builtin type, and a text that writes the name alone
// where a type stands, placed in a module five ways. Written alone where
// a type stands the name is the builtin type, whatever the program
// declares under it (docs/spec/20-types.md section 11.0c), and a call of
// a refinement's name is the refinement's construction in every scope
// (section 12). The first table holds every stage behind the checker to
// that in one file. In a module the names of a package are rewritten
// before the checker reads them (docs/spec/83-modules.md section 3), and
// a row of this table holds that the rewriting leaves the rule as it is:
// one text means one thing wherever it stands.
//
// The pass that rewrites a package's names took every identifier spelled
// like a declaration of the package, or like a name it imports, for that
// declaration. In a package that is not the root, and in a root that
// imports the name, a field written `u8` beside `u8: type = u16 where
// value > 5` held 300; the same declarations in one file are refused,
// since 300 is no u8.

// ModulePath is the module every row of the module table is written in.
const ModulePath = "example.com/d85"

// The placements of a row's text in a module.
const (
	// SingleFile is the root package as one file that declares the type
	// and writes the name: the reading every other placement is held to.
	SingleFile = "single-file"
	// RootDeclares is the same root beside a second package that writes
	// the builtin's name in a function of its own.
	RootDeclares = "root-declares"
	// InPackage is a package that is not the root, which declares the
	// type and writes the name; the root calls it.
	InPackage = "package"
	// Selective is a root that imports the name from the package that
	// declares the type (`{ u8, one } := import(...)`) and writes it.
	Selective = "selective"
	// Opened is a root that opens that package (`open import(...)`).
	Opened = "open"
)

// Called is the form of a row that calls the name: the construction of a
// refinement, which is the declaration's in every placement.
const Called = "called"

// ModulePlacements lists the placements in the order of the table.
func ModulePlacements() []string {
	return []string{SingleFile, RootDeclares, InPackage, Selective, Opened}
}

// ModulePlacementDescriptions says what each placement is.
var ModulePlacementDescriptions = map[string]string{
	SingleFile:   "the root package, one file, which declares the type and writes the name",
	RootDeclares: "the root package, which declares the type and writes the name, beside a second package that writes the builtin's name",
	InPackage:    "a package that is not the root, which declares the type and writes the name",
	Selective:    "the root package, which imports the name from the package that declares the type and writes it",
	Opened:       "the root package, which opens the package that declares the type and writes the name",
}

// ModulePositions lists the positions of the module table: those of the
// first table, the type of a field of a protocol's data, the domain of a
// bounded quantifier, and the forms of a type that hold another type
// inside them: a function type, the kind of a value parameter, a record
// type written in place, and the signature an import is sealed to.
func ModulePositions() []string {
	return append(Positions(), "protocol-data", "quantifier", "function-type", "value-parameter", "record-in-place", "sealed-signature")
}

// declaredPositions are the positions of the first table that store a
// value: the module table has a row of each written for the declaration
// (AsDeclared) beside its row written for the builtin.
var declaredPositions = map[string]bool{
	"field": true, "array-field": true, "payload": true, "parameter": true, "result": true,
	"local": true, "element": true, "type-argument": true, "record-argument": true,
}

// valueParameterKinds are the spellings that are the integer kind of a
// value parameter after the colon of a type parameter. The list is the
// checker's (typechecker.ConstParameterKind), which the table's test
// holds this one to.
var valueParameterKinds = map[string]bool{
	"u8": true, "u16": true, "u32": true, "u64": true,
	"i8": true, "i16": true, "i32": true, "i64": true,
	"int": true, "uint": true, "ptr": true, "uptr": true, "byte": true, "rune": true,
}

// ValueParameterKind reports whether the table has rows of the position
// value-parameter under the spelling.
func ValueParameterKind(spelling string) bool { return valueParameterKinds[spelling] }

// SealedPath is the package a row of the position sealed-signature
// imports under a signature. It declares nothing under the row's name.
const SealedPath = ModulePath + "/lib"

// ModuleKinds lists the kinds of declaration of the module table.
func ModuleKinds() []string { return []string{Alias, Refinement, Struct, Sum} }

// ModuleRow is one row of the module table.
type ModuleRow struct {
	Name                                      string
	Kind, Spelling, Position, Form, Placement string
	// Base is the type the row's declaration is made of.
	Base string
	// Named is the module with the declaration under the builtin's
	// spelling and Twin the same module with the declaration under a name
	// of its own (Own): a file's path in the module and its text. A row
	// written for the builtin (AsBuiltin) uses the declaration nowhere,
	// and its twin renames the declaration alone; a row that calls the
	// name (Called) is its twin with the name replaced; a row written for
	// the declaration (AsDeclared) stores a value the declaration makes
	// in a position that writes the builtin's name, and its twin makes
	// the value by the declaration under its own name and writes the
	// position as the row does.
	Named, Twin map[string]string
	// Value says that the module's main returns a number (a size), where
	// the other rows return 42 when the value read back is the one stored.
	Value bool
}

// low writes a row's small value as 3, which a refinement `where value >
// 5` leaves out: beside one, a text that means the builtin and a text
// that means the refinement part at the first value the row stores.
func low(text string) string { return strings.ReplaceAll(text, "7", "3") }

// moduleBody is a row's text without its declaration: the declarations
// the position needs, `row`, the theorem over it, and `main`. declared is
// the name the declaration stands under, which a row that calls the name
// writes and no other row does.
func moduleBody(kind string, s Spelling, position, form, declared string) (body string, value, ok bool) {
	if form == Called {
		// Only a refinement is constructed by a call of its name.
		if kind != Refinement || position != "conversion" {
			return "", false, false
		}
		same := func(e string) string { return holds(kind, declared, e, s.Big) }
		return conversion(declared, s.Base, s.Big, same), false, true
	}
	if form == AsDeclared {
		// Written for the declaration: the position writes the name and
		// the value stored is one the declaration makes. The name where
		// a type stands is the builtin, so the text is refused in one
		// file, and its twin with it, which makes the value by the
		// declaration under a name of its own (the first table's
		// reading of such a row). In a package the position was the
		// declaration, and the text was accepted there.
		if !declaredPositions[position] {
			return "", false, false
		}
		same := func(e string) string { return holds(kind, declared, e, s.Big) }
		return program(s.Name, "", position, s.Name, made(kind, declared, s.Big), same)
	}
	same := func(e string) string { return low(s.Same(e)) }
	switch position {
	case "protocol-data":
		// A field of a protocol's data, which the step stores into and
		// main reads back through the projection.
		var b strings.Builder
		fmt.Fprintf(&b, "Gate: protocol = {\n  data { held: %s }\n  init { held: %s }\n  initial Idle\n  mark: Idle -> Idle then { data.held = %s }\n}\n", s.Name, low(s.Small), low(s.Small))
		b.WriteString("row: (): Bool {\n  store: [1]GateData\n  data: [*]GateData = span(&store)\n  data[0] = gate_initial_data()\n  state: GateState = gate_initial()\n  state = gate_next(state, data, .Mark)\n")
		fmt.Fprintf(&b, "  %s\n}\nmain: (): i32 = row() ? 42 | 7\n", same("data[0].held"))
		return b.String(), false, true
	case "quantifier":
		// The domain of a bounded quantifier, for the names whose values
		// can be enumerated (docs/spec/10-syntax.md section 3e).
		some, every := "x == 3", "x > 5 || x < 2"
		switch s.Name {
		case "Bool":
			some, every = "x", "x"
		case "u8", "i8", "u16", "i16", "byte":
		default:
			return "", false, false
		}
		return fmt.Sprintf("row: (): Bool = exists (x: %s) { %s } && !forall (x: %s) { %s }\nkept: theorem () { row() }\nmain: (): i32 = row() ? 42 | 7\n", s.Name, some, s.Name, every), false, true
	}
	// The second type of a row that needs one is a type the row's
	// spelling is not, in the row and in its twin.
	other := "u32"
	if s.Name == "u32" {
		other = "u16"
	}
	closing := "kept: theorem () { row() }\nmain: (): i32 = row() ? 42 | 7\n"
	switch position {
	case "function-type":
		// A function type holds the types of its parameters and its
		// result: here as a parameter's type, a result and a local's.
		var b strings.Builder
		fmt.Fprintf(&b, "pub keep: (x: %s): %s = x\n", s.Name, s.Name)
		fmt.Fprintf(&b, "pub apply: (g: (%s) -> %s, x: %s): %s = g(x)\n", s.Name, s.Name, s.Name, s.Name)
		fmt.Fprintf(&b, "pick: (): (%s) -> %s = keep\n", s.Name, s.Name)
		fmt.Fprintf(&b, "row: (): Bool {\n  h: (%s) -> %s = pick()\n  %s\n}\n", s.Name, s.Name, same("apply(h, "+low(s.Small)+")"))
		return b.String() + closing, false, true
	case "value-parameter":
		// The kind of a value parameter (docs/spec/20-types.md section
		// 11.0): a builtin's name after the colon of a type parameter.
		// A name that is no integer kind is a requirement there, which
		// the checker looks up among the program's declarations, in one
		// file as in a package: the table has no row of it.
		if !valueParameterKinds[s.Name] {
			return "", false, false
		}
		return fmt.Sprintf("pub first[N: %s]: (a: [N]%s): %s = a[0]\nrow: (): Bool {\n  a: [3]%s = [3, 4, 5]\n  first(a) == 3\n}\n", s.Name, other, other, other) + closing, false, true
	case "record-in-place":
		// A record type written in place holds the types of its fields:
		// here the extensible record a parameter takes
		// (docs/spec/40-records.md section 9).
		var b strings.Builder
		fmt.Fprintf(&b, "Record: type = struct { held: %s, other: %s }\n", s.Name, other)
		fmt.Fprintf(&b, "pub held_of: (r: { rest | held: %s }): %s = r.held\n", s.Name, s.Name)
		fmt.Fprintf(&b, "row: (): Bool {\n  x: Record = Record { held: %s, other: 1 }\n  %s\n}\n", low(s.Small), same("held_of(x)"))
		return b.String() + closing, false, true
	case "sealed-signature":
		// The signature an import is sealed to
		// (docs/spec/83-modules.md section 6.3): a record type written in
		// place whose member is a function type. The import is the
		// row's lead (moduleLead).
		return fmt.Sprintf("row: (): Bool = %s\n", same("h.keep("+low(s.Small)+")")) + closing, false, true
	}
	if position == "conversion" {
		// Beside a refinement the call is the construction: the row of
		// the form Called. Beside the other kinds it is the builtin's
		// conversion in one file.
		if s.NoConversion || kind == Refinement {
			return "", false, false
		}
		return conversion(s.Name, s.Name, low(s.Small), same), false, true
	}
	return program(s.Name, "", position, s.Name, low(s.Small), same)
}

// moduleLead is what a position writes before the declarations of the file
// its text stands in, an import, and the files of the package it imports.
// Only a sealed signature has one: imports precede declarations
// (docs/spec/83-modules.md section 3).
func moduleLead(s Spelling, position string) (lead string, files map[string]string) {
	if position != "sealed-signature" {
		return "", nil
	}
	lead = fmt.Sprintf("h: { keep: (%s) -> %s } = import(\"%s\")\n", s.Name, s.Name, SealedPath)
	return lead, map[string]string{"lib/lib.oak": fmt.Sprintf("package lib\n\npub keep: (x: %s): %s = x\n", s.Name, s.Name)}
}

// moduleMain splits a row's text at its last line, `main: (): i32 = ...`.
func moduleMain(body string) (rest, result string) {
	const head = "main: (): i32 = "
	at := strings.LastIndex(body, head)
	if at < 0 {
		panic("builtinnamed: a row without a main")
	}
	return body[:at], strings.TrimSuffix(body[at+len(head):], "\n")
}

// module places a row's text. declared is the name the declaration stands
// under and decl its line; lead is the import the text's file begins with,
// where the position has one, and more the files of the package it names.
func module(placement string, s Spelling, declared, decl, body, lead string, more map[string]string) map[string]string {
	files := map[string]string{"oak.mod": "module " + ModulePath + "\noak 0.1.0\n"}
	for name, text := range more {
		files[name] = text
	}
	rest, result := moduleMain(body)
	// first is the lead as the first lines of a file, and next as a line
	// after the file's own import.
	first, next := "", ""
	if lead != "" {
		first, next = lead+"\n", lead
	}
	switch placement {
	case SingleFile:
		files["main.oak"] = "package main\n\n" + first + decl + body
	case RootDeclares:
		// The second package writes the builtin's name in a signature of
		// its own, and the root sends a value of the builtin through it.
		files["other/other.oak"] = fmt.Sprintf("package other\n\npub echo: (x: %s): %s = x\n", s.Name, s.Name)
		files["main.oak"] = "package main\n\nimport(\"" + ModulePath + "/other\")\n" + next + "\n" + decl + rest +
			"inner: (): i32 = " + result + "\n" +
			fmt.Sprintf("main: (): i32 {\n  v: %s = %s\n  w: %s = other.echo(v)\n  (%s) ? inner() | 9\n}\n", s.Name, low(s.Small), s.Name, low(s.Same("w")))
	case InPackage:
		files["m/m.oak"] = "package m\n\n" + first + "pub " + decl + rest + "pub run: (): i32 = " + result + "\n"
		files["main.oak"] = "package main\n\nimport(\"" + ModulePath + "/m\")\n\nmain: (): i32 = m.run()\n"
	case Selective, Opened:
		files["m/m.oak"] = "package m\n\npub " + decl + "pub one: (): i32 = 1\n"
		imported := "{ " + declared + ", one } := import(\"" + ModulePath + "/m\")"
		if placement == Opened {
			imported = "open import(\"" + ModulePath + "/m\")"
		}
		files["main.oak"] = "package main\n\n" + imported + "\n" + next + "\n" + rest +
			"inner: (): i32 = " + result + "\nmain: (): i32 = one() == 1 ? inner() | 9\n"
	default:
		panic("builtinnamed: no module placement " + placement)
	}
	return files
}

// ModuleRows lists the module table: each kind of declaration under each
// spelling, a text that writes the spelling in each position, written for
// the builtin and, in the positions that store a value, for the
// declaration, and each placement of the text in a module.
func ModuleRows() []ModuleRow {
	var rows []ModuleRow
	for _, placement := range ModulePlacements() {
		for _, kind := range ModuleKinds() {
			for _, s := range Spellings() {
				own := Own(s.Name)
				for _, position := range ModulePositions() {
					for _, form := range []string{AsBuiltin, Called, AsDeclared} {
						named, value, ok := moduleBody(kind, s, position, form, s.Name)
						if !ok {
							continue
						}
						twin, _, _ := moduleBody(kind, s, position, form, own)
						lead, more := moduleLead(s, position)
						rows = append(rows, ModuleRow{
							Name: strings.Join([]string{placement, kind, s.Name, position, form}, "."),
							Kind: kind, Spelling: s.Name, Position: position, Form: form, Placement: placement, Base: s.Base,
							Named: module(placement, s, s.Name, declaration(kind, s.Name, s.Base), named, lead, more),
							Twin:  module(placement, s, own, declaration(kind, own, s.Base), twin, lead, more),
							Value: value,
						})
					}
				}
			}
		}
	}
	return rows
}

// ModuleCycleRows lists the rows of a declaration that reaches its own
// builtin name, in each placement: a refinement that writes its own name
// as its base (`u8: type = u8 where value > 5`), and two refinements
// under each other's names. In one file the search for a type that holds
// itself follows a builtin's name inside a declaration under a builtin's
// name, and refuses both (OAK-T0902; docs/spec/20-types.md section
// 11.0c). A row holds that every placement refuses them so: the twin,
// under names of its own, holds itself by any reading.
func ModuleCycleRows() []ModuleRow {
	var rows []ModuleRow
	const body = "main: (): i32 = 42\n"
	for _, placement := range ModulePlacements() {
		for _, s := range Spellings() {
			other := "u16"
			if s.Name == "u16" {
				other = "u32"
			}
			own, second := Own(s.Name), "Q"+strings.Repeat("w", len(other)-1)
			texts := map[string][2]string{
				"self-base": {
					fmt.Sprintf("%s: type = %s where value > 5\n", s.Name, s.Name),
					fmt.Sprintf("%s: type = %s where value > 5\n", own, own),
				},
				"mutual-base": {
					fmt.Sprintf("%s: type = %s where value > 5\n%s: type = %s where value > 5\n", s.Name, other, other, s.Name),
					fmt.Sprintf("%s: type = %s where value > 5\n%s: type = %s where value > 5\n", own, second, second, own),
				},
			}
			for _, position := range []string{"self-base", "mutual-base"} {
				rows = append(rows, ModuleRow{
					Name: strings.Join([]string{placement, Refinement, s.Name, position, AsDeclared}, "."),
					Kind: Refinement, Spelling: s.Name, Position: position, Form: AsDeclared, Placement: placement, Base: s.Name,
					Named: module(placement, s, s.Name, texts[position][0], body, "", nil),
					Twin:  module(placement, s, own, texts[position][1], body, "", nil),
				})
			}
		}
	}
	return rows
}
