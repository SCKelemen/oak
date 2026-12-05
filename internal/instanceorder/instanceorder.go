// Package instanceorder generates the programs of the table of an
// instance of a generic type under every order of the declarations that
// make it (docs/spec/83-modules.md section 2, docs/spec/20-types.md
// section 12.1).
//
// A package has one scope, and the order of its declarations is free: so
// is the order of its files, which is the order of their names. A program
// that holds an instance of a generic type in a declaration (the holder:
// a record's field, a sum's payload, a named type, an element of an array
// field, a function's parameter or result, a global) names templates that
// may stand above the holder or below it, in the same file or in another.
// A row is one such program in one order of its top-level declarations,
// and a group is the same program in every order: each row stands beside
// all its reordered twins, and every lane says of each what it says of
// the others.
//
// The first check did not. It puts the declaration of each instance of a
// generic refinement it finds where the generic refinement stood, and a
// declaration that stored `Table[41]`, whose field is `Under[M]`, above
// that place read `Under_41` as a name nothing had declared. `oak vet`
// refused the program in exactly the orders in which the holder stood
// above the generic refinement, and a package by the names of its files
// (typechecker/refinement_templates.go, declareWhereNamed).
//
// What this table holds that two others do not, so that the three are not
// merged. internal/checkedagain holds a program beside its twin written
// out without a parameter, with a rewrite, in one order: it is the table
// of the check a build makes again. internal/declorder holds a call of a
// generic function from each place its name is in scope, beside the same
// program with the function declared first. This one holds an instance of
// a generic type under every order of the declarations, and of the files,
// that declare the type.
package instanceorder

import (
	"sort"
	"strconv"
	"strings"
)

// Module is the path of the module of a row that is a package of two
// files.
const Module = "example.com/order"

// Row is one program of the table.
type Row struct {
	// Name is Kind, Place, Mode and Order joined by dots.
	Name string
	// Kind is what the holder names.
	Kind string
	// Place is where the holder names it: field, payload, alias, element,
	// parameter, result, global; module, where the declarations stand in
	// a module of the file; files, where they stand in two files of a
	// package.
	Place string
	// Mode says how the value is made: literal, by a literal, which
	// applies the generic refinement to a literal where the kind has
	// one; novalue, declared without a value, and nothing in the program
	// applies the refinement; elsewhere, as novalue, and another function
	// applies the refinement to a literal.
	Mode string
	// Order has one letter for each top-level declaration, in the order
	// of the file: h for the holder, and the letters of the kind's
	// templates. For a package of two files it is ab, the holder's file
	// read first, or ba.
	Order string
	// Canonical is the order of the group in which every template stands
	// above what names it and the holder stands last.
	Canonical string
	// Files holds the program by path: "main.oak" alone, or "oak.mod" and
	// the two files of the root package of a module.
	Files map[string]string
	// Gives is what main returns: 42, and at a named type the size plus
	// the alignment of the named type.
	Gives int
	// Open names the defect for which both provers leave the row's
	// theorem open where they would decide it, and is "" where they
	// decide it. The table does not hold those rows to a verdict until
	// the defect is closed.
	Open string
}

// Group is the row's program whatever its order: Kind, Place and Mode
// joined by dots.
func (r Row) Group() string { return r.Kind + "." + r.Place + "." + r.Mode }

// HolderFirst reports the order in which the holder stands above every
// template, and the templates in the reverse of the canonical order.
func (r Row) HolderFirst() bool {
	if r.Place == "files" {
		return r.Order == "ab"
	}
	templates := strings.TrimSuffix(r.Canonical, "h")
	reversed := []byte(templates)
	for i, j := 0, len(reversed)-1; i < j; i, j = i+1, j-1 {
		reversed[i], reversed[j] = reversed[j], reversed[i]
	}
	return r.Order == "h"+string(reversed)
}

// template is one generic declaration of a kind, with its letter.
type template struct {
	letter string
	text   string
}

var (
	under = template{"u", "Under[L: u8]: type = u64 where value != L"}
	table = template{"t", "Table[M: u8]: type = struct { slot: Under[M], n: u8 }"}
	wrap  = template{"w", "Wrap[K: u8]: type = struct { inner: Table[K], k: u8 }"}
	buf   = template{"b", "Buf[N: u8]: type = struct { bytes: [N]u8, n: u8 }"}
	pair  = template{"p", "Pair[T]: type = struct { a: T, n: u8 }"}
	maybe = template{"m", "Maybe[T]: type = Some: T | None"}
	box   = template{"b", "Box[T]: type = struct { m: Maybe[T], n: u8 }"}
)

// kind is what a holder names: the templates in the order in which each
// stands above what names it, the instance, a literal of it, how a value
// made by the literal is read (42), how a value declared without one is
// read (0; nil where the kind has no such value), and the size plus the
// alignment of a named type of the instance.
type kind struct {
	name      string
	templates []template
	instance  string
	literal   string
	read      func(place string) string
	zero      func(place string) string
	named     int
	// refines says that the kind holds a generic refinement, and handsOn
	// that it reaches one through a generic record's field alone.
	refines, handsOn bool
}

var kinds = []kind{
	{
		name: "refinement", templates: []template{under}, instance: "Under[41]", literal: "Under[41](42)",
		read:  func(p string) string { return "u32_trunc_u64(u64(" + p + "))" },
		zero:  func(p string) string { return "u32_trunc_u64(u64(" + p + "))" },
		named: 24, refines: true,
	},
	{
		name: "record-to-refinement", templates: []template{under, table}, instance: "Table[41]",
		literal: "Table { slot: Under[41](40), n: 2 }",
		read:    func(p string) string { return "u32(" + p + ".n) + u32_trunc_u64(u64(" + p + ".slot))" },
		zero:    func(p string) string { return "u32(" + p + ".n)" },
		named:   32, refines: true, handsOn: true,
	},
	{
		name: "record-to-record-to-refinement", templates: []template{under, table, wrap}, instance: "Wrap[41]",
		literal: "Wrap { inner: Table { slot: Under[41](38), n: 2 }, k: 2 }",
		read: func(p string) string {
			return "u32(" + p + ".inner.n) + u32_trunc_u64(u64(" + p + ".inner.slot)) + u32(" + p + ".k)"
		},
		zero:  func(p string) string { return "u32(" + p + ".inner.n) + u32(" + p + ".k)" },
		named: 40, refines: true, handsOn: true,
	},
	{
		name: "record-to-length", templates: []template{buf}, instance: "Buf[4]",
		literal: "Buf { bytes: [1, 2, 3, 34], n: 2 }",
		read: func(p string) string {
			return "u32(" + p + ".n) + u32(" + p + ".bytes[0]) + u32(" + p + ".bytes[1]) + u32(" + p + ".bytes[2]) + u32(" + p + ".bytes[3])"
		},
		zero:  func(p string) string { return "u32(" + p + ".n) + u32(" + p + ".bytes[1])" },
		named: 16,
	},
	{
		name: "record-type-parameter", templates: []template{pair}, instance: "Pair[u64]",
		literal: "Pair { a: 40, n: 2 }",
		read:    func(p string) string { return "u32(" + p + ".n) + u32_trunc_u64(" + p + ".a)" },
		zero:    func(p string) string { return "u32(" + p + ".n) + u32_trunc_u64(" + p + ".a)" },
		named:   32,
	},
	{
		name: "record-to-sum", templates: []template{maybe, box}, instance: "Box[u64]",
		literal: "Box { m: .Some(40), n: 2 }",
		read: func(p string) string {
			return "u32(" + p + ".n) + (" + p + ".m ? | .Some(v) => u32_trunc_u64(v) | .None => 0)"
		},
		zero:  func(p string) string { return "u32(" + p + ".n)" },
		named: 40,
	},
	{
		name: "sum", templates: []template{maybe}, instance: "Maybe[u64]", literal: ".Some(42)",
		read:  func(p string) string { return "(" + p + " ? | .Some(v) => u32_trunc_u64(v) | .None => 0)" },
		named: 32,
	},
	{
		name: "sum-of-a-record-to-refinement", templates: []template{under, table, maybe}, instance: "Maybe[Table[41]]",
		literal: ".Some(Table { slot: Under[41](40), n: 2 })",
		read: func(p string) string {
			return "(" + p + " ? | .Some(t) => u32(t.n) + u32_trunc_u64(u64(t.slot)) | .None => 0)"
		},
		named: 40, refines: true, handsOn: true,
	},
	{
		name: "record-of-a-refinement", templates: []template{under, pair}, instance: "Pair[Under[41]]",
		literal: "Pair { a: Under[41](40), n: 2 }",
		read:    func(p string) string { return "u32(" + p + ".n) + u32_trunc_u64(u64(" + p + ".a))" },
		zero:    func(p string) string { return "u32(" + p + ".n)" },
		named:   32, refines: true,
	},
}

// Places lists the places a holder names an instance, in the order of the
// table.
var Places = []string{"field", "payload", "alias", "element", "parameter", "result", "global"}

// Modes lists the modes of a row, in the order of the table.
var Modes = []string{"literal", "novalue", "elsewhere"}

// layout is what a row at a named type reads: the type is one of its own,
// a tag and its target, and the row asks its size and its alignment.
const layout = "size_of[Short]() + align_of[Short]()"

// held is the holder's declaration, the statements of held() and its
// value.
type held struct {
	holder     string
	statements []string
	value      string
}

// hold says how a place holds the kind in a mode, and whether it does.
func (k kind) hold(place, mode string) (held, bool) {
	literal := mode == "literal"
	if !literal && k.zero == nil && place != "payload" && place != "alias" {
		return held{}, false
	}
	switch place {
	case "field":
		holder := "Holder: type = struct { inner: " + k.instance + ", tail: u8 }"
		if literal {
			return held{holder, []string{"h: Holder = Holder { inner: " + k.literal + ", tail: 0 }"}, k.read("h.inner")}, true
		}
		return held{holder, []string{"h: Holder", "h.tail = 42"}, "u32(h.tail) + " + k.zero("h.inner")}, true
	case "payload":
		// The value does not begin with a parenthesis: a line that does
		// continues the statement above it.
		holder := "Carry: type = Full: " + k.instance + " | Empty"
		if literal {
			return held{holder, []string{"c: Carry = .Full(" + k.literal + ")"}, "0 + (c ? | .Full(x) => " + k.read("x") + " | .Empty => 0)"}, true
		}
		return held{holder, []string{"c: Carry = .Empty"}, "0 + (c ? | .Full(x) => 7 | .Empty => 42)"}, true
	case "alias":
		if literal {
			return held{}, false
		}
		return held{"Short: type = " + k.instance, nil, layout}, true
	case "element":
		holder := "Rows: type = struct { cells: [2]" + k.instance + ", tail: u8 }"
		if literal {
			return held{holder, []string{"r: Rows = Rows { cells: [" + k.literal + ", " + k.literal + "], tail: 0 }"}, k.read("r.cells[1]")}, true
		}
		return held{holder, []string{"r: Rows", "r.tail = 42"}, "u32(r.tail) + " + k.zero("r.cells[1]")}, true
	case "parameter":
		if literal {
			return held{"read_it: (t: " + k.instance + "): u32 = " + k.read("t"), []string{"x: " + k.instance + " = " + k.literal}, "read_it(x)"}, true
		}
		return held{"read_it: (t: " + k.instance + "): u32 = " + k.zero("t"), []string{"x: " + k.instance}, "42 + read_it(x)"}, true
	case "result":
		if literal {
			return held{"make_it: (): " + k.instance + " = " + k.literal, []string{"y := make_it()"}, k.read("y")}, true
		}
		return held{"make_it: (): " + k.instance + " {\n  x: " + k.instance + "\n  x\n}", []string{"y := make_it()"}, "42 + " + k.zero("y")}, true
	case "global":
		if k.zero == nil {
			return held{}, false
		}
		holder := "held_at: " + k.instance
		if literal {
			return held{holder, []string{"held_at = " + k.literal}, k.read("held_at")}, true
		}
		return held{holder, nil, "42 + " + k.zero("held_at")}, true
	}
	return held{}, false
}

// function is the function that reads the value, and with it, in the mode
// elsewhere, the function that applies the refinement to a literal.
func function(h held, mode string) []string {
	lines := []string{"held: (): u32 {"}
	for _, statement := range h.statements {
		lines = append(lines, "  "+statement)
	}
	if mode == "elsewhere" {
		return append(lines, "  "+h.value+" + elsewhere()", "}", "", "elsewhere: (): u32 = u32_trunc_u64(u64(Under[41](0)))")
	}
	return append(lines, "  "+h.value, "}")
}

// permutations calls visit with every order of items.
func permutations(items []template, visit func([]template)) {
	var permute func(at int)
	permute = func(at int) {
		if at == len(items) {
			visit(append([]template(nil), items...))
			return
		}
		for i := at; i < len(items); i++ {
			items[at], items[i] = items[i], items[at]
			permute(at + 1)
			items[at], items[i] = items[i], items[at]
		}
	}
	permute(0)
}

// open names the defect for which the provers leave a row's theorem open.
// D99: the interpreter makes no zero value of an instance that reaches a
// generic refinement through a record's field, stores no literal into a
// global of a generic type, and makes no zero value of a global that
// stands above a template of its type.
func open(k kind, place, mode, order string) string {
	const zeroes = "D99"
	switch {
	case place == "global" && mode == "literal":
		return zeroes
	case mode != "literal" && k.handsOn && place != "payload" && place != "alias":
		return zeroes
	case place == "global" && strings.Index(order, "h") < len(order)-1:
		return zeroes
	}
	return ""
}

// text joins lines into a file.
func text(lines ...[]string) string {
	var all []string
	for _, part := range lines {
		all = append(all, part...)
	}
	return strings.Join(all, "\n") + "\n"
}

// Rows returns the table, in a fixed order.
func Rows() []Row {
	var rows []Row
	for _, k := range kinds {
		for _, place := range Places {
			for _, mode := range Modes {
				if mode == "elsewhere" && !k.refines {
					continue
				}
				h, stands := k.hold(place, mode)
				if !stands {
					continue
				}
				gives := 42
				if h.value == layout {
					gives = k.named
				}
				stated := "kept: theorem () { held() == " + strconv.Itoa(gives) + " }"
				reads := function(h, mode)
				items := append(append([]template(nil), k.templates...), template{"h", h.holder})
				canonical := letters(items)
				permutations(items, func(order []template) {
					var declarations []string
					for _, item := range order {
						declarations = append(declarations, item.text)
					}
					source := text(declarations, []string{""}, reads, []string{"", stated, "", "main: (): i32 = i32_bits_u32(held())"})
					rows = append(rows, Row{
						Name: k.name + "." + place + "." + mode + "." + letters(order),
						Kind: k.name, Place: place, Mode: mode, Order: letters(order), Canonical: canonical,
						Files: map[string]string{"main.oak": source}, Gives: gives,
						Open: open(k, place, mode, letters(order)),
					})
				})
			}
		}
		if !k.handsOn {
			continue
		}
		// The kinds the order decided, where the order is not that of a
		// file's lines: inside a module of the file, and in two files of
		// a package, whose order is that of their names.
		h, _ := k.hold("field", "literal")
		reads := function(h, "literal")
		items := append(append([]template(nil), k.templates...), template{"h", h.holder})
		canonical := letters(items)
		permutations(items, func(order []template) {
			lines := []string{"module lib {"}
			for _, item := range order {
				lines = append(lines, "  pub "+item.text)
			}
			for i, line := range reads {
				if i == 0 {
					line = "pub " + line
				}
				lines = append(lines, "  "+line)
			}
			lines = append(lines, "}", "", "kept: theorem () { lib.held() == 42 }", "", "main: (): i32 = i32_bits_u32(lib.held())")
			rows = append(rows, Row{
				Name: k.name + ".module.literal." + letters(order),
				Kind: k.name, Place: "module", Mode: "literal", Order: letters(order), Canonical: canonical,
				Files: map[string]string{"main.oak": text(lines)}, Gives: 42,
			})
		})
		holder := text([]string{"package main", "", h.holder, ""}, reads, []string{"", "kept: theorem () { held() == 42 }", "", "main: (): i32 = i32_bits_u32(held())"})
		templates := func(reversed bool) string {
			lines := []string{"package main", ""}
			for i := range k.templates {
				at := i
				if reversed {
					at = len(k.templates) - 1 - i
				}
				lines = append(lines, k.templates[at].text)
			}
			return text(lines)
		}
		module := "module " + Module + "\noak 0.1.0\n"
		rows = append(rows,
			Row{
				Name: k.name + ".files.literal.ab",
				Kind: k.name, Place: "files", Mode: "literal", Order: "ab", Canonical: "ba",
				Files: map[string]string{"oak.mod": module, "a.oak": holder, "b.oak": templates(true)}, Gives: 42,
			},
			Row{
				Name: k.name + ".files.literal.ba",
				Kind: k.name, Place: "files", Mode: "literal", Order: "ba", Canonical: "ba",
				Files: map[string]string{"oak.mod": module, "a.oak": templates(false), "b.oak": holder}, Gives: 42,
			})
	}
	return rows
}

// Groups returns the rows by group, each group's rows in the order of the
// table, and the groups' names in order.
func Groups(rows []Row) (names []string, groups map[string][]Row) {
	groups = map[string][]Row{}
	for _, row := range rows {
		if _, seen := groups[row.Group()]; !seen {
			names = append(names, row.Group())
		}
		groups[row.Group()] = append(groups[row.Group()], row)
	}
	sort.Strings(names)
	return names, groups
}

func letters(items []template) string {
	var out strings.Builder
	for _, item := range items {
		out.WriteString(item.letter)
	}
	return out.String()
}
