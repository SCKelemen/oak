// Package indexedsums generates programs that hold a value of an indexed
// sum type in every position a value can stand, and match it in every way
// a match can treat the variants the type excludes.
//
// A constructor of an indexed sum type states its result
// (docs/spec/30-adts-patterns.md section 9):
//
//	Expr[T]: type =
//	  | Int: i64   => Expr[i64]
//	  | Flag: Bool => Expr[Bool]
//	  | Id: T      => Expr[T]
//
// No value of Expr[i64] is a Flag. The checker refuses the construction
// and does not ask a match for the arm; every stage behind it is handed
// the instance with that variant marked (ast.ADTVariant.Excluded,
// docs/spec/90-backend.md section 5c). Each program here states what it
// must give, so that a test can hold every lane to it: the value of the
// closed program, and for each theorem whether it is true of every value
// the parameter's type has.
package indexedsums

import (
	"fmt"
	"sort"
	"strings"
)

// Variant is one variant of an instance of an indexed sum type.
type Variant struct {
	Name string
	// Tag is the variant's place in the declaration, which is its tag in
	// every representation.
	Tag int
	// Payload is the payload type at the instance as the source writes
	// it, and empty for a variant without one.
	Payload string
	// Excluded says that no value of the instance is this variant: its
	// result does not unify with the instance.
	Excluded bool
}

// Instance is one instance of an indexed sum type that a program names.
type Instance struct {
	// Type is the instance as the source writes it: Expr[i64].
	Type     string
	Variants []Variant
}

// Theorem is one theorem of a program.
type Theorem struct {
	Name string
	// Holds says that the claim is true of every value the parameters'
	// types have. A prover may leave either kind open; it must never
	// refute one that holds or settle one that does not.
	Holds bool
}

// Program is one generated program.
type Program struct {
	// Name is Shape and Match joined by a dot.
	Name string
	// Shape names the position the value stands in and Match the way it
	// is matched.
	Shape, Match string
	// Files holds the sources by path: "main.oak" alone, or with an
	// "oak.mod" for a program that needs a module directory.
	Files  map[string]string
	Module bool
	// Value is what main returns.
	Value int
	// Theorems are the program's theorems, in source order.
	Theorems []Theorem
	// Instances are the instances of indexed sum types the program names.
	Instances []Instance
}

// Source is the program's one Oak file.
func (p Program) Source() string { return p.Files["main.oak"] }

// The kinds of match.
const (
	// MatchEvery writes an arm for every variant of the declaration, the
	// excluded ones included.
	MatchEvery = "every"
	// MatchOmit writes an arm for each variant the instance has, and none
	// for an excluded one.
	MatchOmit = "omit"
	// MatchExcluded writes the excluded arms first and a wildcard after
	// them, which every value takes.
	MatchExcluded = "excluded"
	// MatchWildcard writes an arm for each variant the instance has and
	// a wildcard after them, which no value takes.
	MatchWildcard = "wildcard"
	// MatchNested writes a pattern inside a payload ahead of the arms of
	// MatchOmit.
	MatchNested = "nested"
)

var matchKinds = []string{MatchEvery, MatchOmit, MatchExcluded, MatchWildcard, MatchNested}

// A declaration of an indexed sum type.
type variantDecl struct {
	name    string
	payload string   // over the parameters; empty for none
	result  []string // the indices of the result; nil for none written
}

type sumDecl struct {
	name     string
	params   []string
	variants []variantDecl
}

func (d sumDecl) text(indent string) string {
	var b strings.Builder
	fmt.Fprintf(&b, "%s%s[%s]: type =\n", indent, d.name, strings.Join(d.params, ", "))
	for _, v := range d.variants {
		fmt.Fprintf(&b, "%s  | %s", indent, v.name)
		if v.payload != "" {
			fmt.Fprintf(&b, ": %s", v.payload)
		}
		if v.result != nil {
			fmt.Fprintf(&b, " => %s[%s]", d.name, strings.Join(v.result, ", "))
		}
		b.WriteString("\n")
	}
	return b.String()
}

// instance is the declaration at arguments. A variant is excluded when its
// result does not unify with the arguments (docs/spec/30-adts-patterns.md
// section 9): an index that is a type must be the argument at its place,
// and a parameter is bound by its first occurrence and must agree at every
// other. The checker also binds, for an index that is a type, the
// parameter the declaration has at that place (typechecker/gadt.go,
// variantIndexBindings), and so does this.
func (d sumDecl) instance(qualifier string, args ...string) Instance {
	isParam := map[string]bool{}
	for _, p := range d.params {
		isParam[p] = true
	}
	inst := Instance{Type: fmt.Sprintf("%s%s[%s]", qualifier, d.name, strings.Join(args, ", "))}
	for tag, v := range d.variants {
		result := v.result
		if result == nil {
			result = d.params
		}
		bound := map[string]string{}
		bind := func(param, arg string) bool {
			if prior, ok := bound[param]; ok {
				return prior == arg
			}
			bound[param] = arg
			return true
		}
		excluded := false
		for i, index := range result {
			if isParam[index] {
				excluded = excluded || !bind(index, args[i])
				continue
			}
			excluded = excluded || index != args[i] || !bind(d.params[i], index)
		}
		payload := v.payload
		if isParam[payload] {
			// An excluded variant is laid out with the payload the
			// arguments give in the declaration's order.
			payload = ""
			if !excluded {
				payload = bound[v.payload]
			}
			if payload == "" {
				for i, p := range d.params {
					if p == v.payload {
						payload = args[i]
					}
				}
			}
		}
		inst.Variants = append(inst.Variants, Variant{Name: v.name, Tag: tag, Payload: payload, Excluded: excluded})
	}
	return inst
}

// The declarations.
var (
	// two has no variant that every index has.
	two = sumDecl{name: "Expr", params: []string{"T"}, variants: []variantDecl{
		{"Int", "i64", []string{"i64"}},
		{"Flag", "Bool", []string{"Bool"}},
	}}
	// three adds one.
	three = sumDecl{name: "Expr", params: []string{"T"}, variants: []variantDecl{
		{"Int", "i64", []string{"i64"}},
		{"Flag", "Bool", []string{"Bool"}},
		{"Id", "T", []string{"T"}},
	}}
	// rel has two indexes. Each result names a parameter at its own
	// place or not at all, so the payload the checker types is the one
	// the instance lays out.
	rel = sumDecl{name: "Rel", params: []string{"A", "B"}, variants: []variantDecl{
		{"Same", "i64", []string{"i64", "i64"}},
		{"Mixed", "Bool", []string{"i64", "Bool"}},
		{"Left", "A", []string{"A", "Bool"}},
		{"Both", "B", nil},
		{"Twice", "A", []string{"A", "A"}},
		{"Turn", "i64", []string{"B", "A"}},
	}}
)

// sample is a value of a payload type, and literal one that a pattern can
// name and sample is not.
func sample(payload string) (value, literal string) {
	switch payload {
	case "i64":
		return "7", "0"
	case "Bool":
		return "true", "false"
	case "u8":
		return "9", "0"
	}
	panic("indexedsums: no sample for " + payload)
}

func constructor(v Variant, payload string) string {
	if v.Payload == "" {
		return "." + v.Name
	}
	return fmt.Sprintf(".%s(%s)", v.Name, payload)
}

// An arm of the generated match, and a value the closed program builds.
type arm struct {
	pattern string
	number  int
}

type built struct {
	constructor string
	number      int
}

// The number a wildcard arm and a nested pattern give. A variant's arm
// gives its tag and one.
const (
	wildcardNumber = 8
	nestedNumber   = 9
)

// cell is one instance under one kind of match.
type cell struct {
	inst  Instance
	kind  string
	arms  []arm
	built []built
}

// pattern is the arm pattern of a variant: its payload bound, or under
// nested, a wildcard, since the code generator does not lower a name bound
// under a nested constructor (docs/spec/90-backend.md section 5a).
func pattern(v Variant, nested bool) string {
	if v.Payload == "" {
		return "." + v.Name
	}
	if nested {
		return fmt.Sprintf(".%s(_)", v.Name)
	}
	return fmt.Sprintf(".%s(p%d)", v.Name, v.Tag)
}

// newCell lays out the arms of one kind over an instance, and the values
// the closed program builds with the number each must give. It reports
// false for a kind the instance has no match of: the excluded arms of an
// instance that excludes nothing, and a nested pattern where no payload
// has a literal.
func newCell(inst Instance, kind string, nested bool) (cell, bool) {
	c := cell{inst: inst, kind: kind}
	var has, lacks []Variant
	for _, v := range inst.Variants {
		if v.Excluded {
			lacks = append(lacks, v)
		} else {
			has = append(has, v)
		}
	}
	add := func(vs []Variant) {
		for _, v := range vs {
			c.arms = append(c.arms, arm{pattern(v, nested), v.Tag + 1})
		}
	}
	number := func(v Variant) int { return v.Tag + 1 }
	switch kind {
	case MatchEvery:
		add(inst.Variants)
	case MatchOmit:
		add(has)
	case MatchExcluded:
		if len(lacks) == 0 {
			return c, false
		}
		add(lacks)
		c.arms = append(c.arms, arm{"_", wildcardNumber})
		number = func(Variant) int { return wildcardNumber }
	case MatchWildcard:
		add(has)
		c.arms = append(c.arms, arm{"_", wildcardNumber})
	case MatchNested:
		if nested {
			return c, false
		}
		found := false
		for _, v := range has {
			if v.Payload != "i64" && v.Payload != "Bool" && v.Payload != "u8" {
				continue
			}
			_, literal := sample(v.Payload)
			c.arms = append(c.arms, arm{fmt.Sprintf(".%s(%s)", v.Name, literal), nestedNumber})
			c.built = append(c.built, built{constructor(v, literal), nestedNumber})
			found = true
			break
		}
		if !found {
			return c, false
		}
		add(has)
	}
	for _, v := range has {
		payload := ""
		if v.Payload != "" {
			payload, _ = sample(v.Payload)
		}
		c.built = append(c.built, built{constructor(v, payload), number(v)})
	}
	return c, true
}

// armLines writes the arms, one a line.
func (c cell) armLines(indent string) string {
	lines := make([]string, len(c.arms))
	for i, a := range c.arms {
		lines[i] = fmt.Sprintf("%s| %s => %d", indent, a.pattern, a.number)
	}
	return strings.Join(lines, "\n")
}

// numbers are the numbers the values of the instance give, with extra
// ones a shape adds, in rising order.
func (c cell) numbers(extra ...int) []int {
	seen := map[int]bool{}
	var out []int
	for _, n := range extra {
		if !seen[n] {
			seen[n] = true
			out = append(out, n)
		}
	}
	for _, b := range c.built {
		if !seen[b.number] {
			seen[b.number] = true
			out = append(out, b.number)
		}
	}
	sort.Ints(out)
	return out
}

// parts is what a shape gives for a cell.
type parts struct {
	// declarations stand ahead of the value function.
	declarations string
	// value is the function that holds the match.
	value string
	// setup binds what the i-th built value needs, and call is the call
	// of the value function on it.
	setup func(i int, b built) string
	call  func(i int, b built) string
	// parameters and subject are a theorem's: the parameters it
	// quantifies and the call it states a claim about.
	parameters, subject string
	// extra are the numbers the value function gives for values that
	// are not of the instance: the other variant of a holder.
	extra []int
	// only limits the built values to the first n when not zero: a shape
	// that can build one variant alone.
	only func(b built) bool
}

type shape struct {
	name   string
	inst   Instance
	nested bool
	module bool
	parts  func(c cell) parts
}

// chain selects the i-th built value by k.
func chain(bs []built) string {
	if len(bs) == 1 {
		return bs[0].constructor
	}
	return fmt.Sprintf("k == u8(%d) ? %s | (%s)", 0, bs[0].constructor, chainFrom(bs[1:], 1))
}

func chainFrom(bs []built, at int) string {
	if len(bs) == 1 {
		return bs[0].constructor
	}
	return fmt.Sprintf("k == u8(%d) ? %s | (%s)", at, bs[0].constructor, chainFrom(bs[1:], at+1))
}

func shapes() []shape {
	exprI64 := three.instance("", "i64")
	typ := exprI64.Type
	direct := func(declarations string) func(c cell) parts {
		return func(c cell) parts {
			return parts{
				declarations: declarations,
				value:        fmt.Sprintf("value: (e: %s): i32 = e ?\n%s\n", c.inst.Type, c.armLines("  ")),
				setup:        func(i int, b built) string { return fmt.Sprintf("  c%d: %s = %s\n", i, c.inst.Type, b.constructor) },
				call:         func(i int, b built) string { return fmt.Sprintf("value(c%d)", i) },
				parameters:   fmt.Sprintf("(e: %s)", c.inst.Type),
				subject:      "value(e)",
			}
		}
	}
	selected := func(value func(c cell) string) func(c cell) parts {
		return func(c cell) parts {
			return parts{
				value:      value(c),
				setup:      func(int, built) string { return "" },
				call:       func(i int, b built) string { return fmt.Sprintf("value(u8(%d))", i) },
				parameters: "(k: u8)",
				subject:    "value(k)",
			}
		}
	}
	return []shape{
		{name: "parameter", inst: exprI64, parts: direct(three.text(""))},
		{name: "parameter-of-two", inst: two.instance("", "i64"), parts: direct(two.text(""))},
		{name: "first-variant-excluded", inst: three.instance("", "Bool"), parts: direct(three.text(""))},
		{name: "every-index", inst: three.instance("", "u8"), parts: direct(three.text(""))},
		{name: "two-indexes", inst: rel.instance("", "i64", "i64"), parts: direct(rel.text(""))},
		{name: "two-indexes-that-differ", inst: rel.instance("", "i64", "Bool"), parts: direct(rel.text(""))},
		{name: "result", inst: exprI64, parts: selected(func(c cell) string {
			return three.text("") + fmt.Sprintf("\nmake: (k: u8): %s = %s\n\nvalue: (k: u8): i32 = make(k) ?\n%s\n", typ, chain(c.built), c.armLines("  "))
		})},
		{name: "local", inst: exprI64, parts: selected(func(c cell) string {
			return three.text("") + fmt.Sprintf("\nvalue: (k: u8): i32 {\n  e: %s = %s\n  e ?\n%s\n}\n", typ, chain(c.built), c.armLines("    "))
		})},
		{name: "field", inst: exprI64, parts: func(c cell) parts {
			return parts{
				declarations: three.text("") + fmt.Sprintf("\nBox: type = struct { e: %s, k: u32 }\n", typ),
				value:        fmt.Sprintf("value: (b: Box): i32 = b.e ?\n%s\n", c.armLines("  ")),
				setup: func(i int, b built) string {
					return fmt.Sprintf("  c%d: Box = Box { e: %s, k: 1 }\n", i, b.constructor)
				},
				call:       func(i int, b built) string { return fmt.Sprintf("value(c%d)", i) },
				parameters: "(b: Box)",
				subject:    "value(b)",
			}
		}},
		{name: "array-element", inst: exprI64, parts: func(c cell) parts {
			return parts{
				declarations: three.text(""),
				value:        fmt.Sprintf("value: (a: [2]%s): i32 = a[1] ?\n%s\n", typ, c.armLines("  ")),
				setup: func(i int, b built) string {
					return fmt.Sprintf("  c%d: [2]%s = [%s, %s]\n", i, typ, c.built[0].constructor, b.constructor)
				},
				call:       func(i int, b built) string { return fmt.Sprintf("value(c%d)", i) },
				parameters: fmt.Sprintf("(a: [2]%s)", typ),
				subject:    "value(a)",
			}
		}},
		{name: "view-element", inst: exprI64, parts: borrowed(typ, "[]", "view", "v")},
		{name: "span-element", inst: exprI64, parts: borrowed(typ, "[*]", "span", "s")},
		{name: "payload", inst: exprI64, parts: func(c cell) parts {
			return parts{
				declarations: three.text("") + fmt.Sprintf("\nHolder: type =\n  | Has: %s\n  | Not\n", typ),
				value:        fmt.Sprintf("value: (h: Holder): i32 = h ?\n  | .Has(e) => (e ?\n%s)\n  | .Not => 0\n", c.armLines("    ")),
				setup:        func(i int, b built) string { return fmt.Sprintf("  c%d: Holder = .Has(%s)\n", i, b.constructor) },
				call:         func(i int, b built) string { return fmt.Sprintf("value(c%d)", i) },
				parameters:   "(h: Holder)",
				subject:      "value(h)",
				extra:        []int{0},
			}
		}},
		{name: "payload-nested-pattern", inst: exprI64, nested: true, parts: func(c cell) parts {
			var lines []string
			wildcard := false
			for _, a := range c.arms {
				if a.pattern == "_" {
					wildcard = true
					continue
				}
				lines = append(lines, fmt.Sprintf("  | .Has(%s) => %d", a.pattern, a.number))
			}
			extra := []int{0}
			if c.kind == MatchExcluded {
				// The wildcard takes the holder's other variant too.
				lines = append(lines, fmt.Sprintf("  | _ => %d", wildcardNumber))
				extra = []int{wildcardNumber}
			} else {
				lines = append(lines, "  | .Not => 0")
				if wildcard {
					lines = append(lines, fmt.Sprintf("  | _ => %d", wildcardNumber))
				}
			}
			return parts{
				declarations: three.text("") + fmt.Sprintf("\nHolder: type =\n  | Has: %s\n  | Not\n", typ),
				value:        fmt.Sprintf("value: (h: Holder): i32 = h ?\n%s\n", strings.Join(lines, "\n")),
				setup:        func(i int, b built) string { return fmt.Sprintf("  c%d: Holder = .Has(%s)\n", i, b.constructor) },
				call:         func(i int, b built) string { return fmt.Sprintf("value(c%d)", i) },
				parameters:   "(h: Holder)",
				subject:      "value(h)",
				extra:        extra,
			}
		}},
		{name: "payload-of-a-generic", inst: exprI64, parts: func(c cell) parts {
			return parts{
				declarations: three.text("") + "\nOpt[U]: type =\n  | Some: U\n  | None\n",
				value:        fmt.Sprintf("value: (o: Opt[%s]): i32 = o ?\n  | .Some(e) => (e ?\n%s)\n  | .None => 0\n", typ, c.armLines("    ")),
				setup:        func(i int, b built) string { return fmt.Sprintf("  c%d: Opt[%s] = .Some(%s)\n", i, typ, b.constructor) },
				call:         func(i int, b built) string { return fmt.Sprintf("value(c%d)", i) },
				parameters:   fmt.Sprintf("(o: Opt[%s])", typ),
				subject:      "value(o)",
				extra:        []int{0},
			}
		}},
		{name: "generic-function-at-an-index", inst: exprI64, parts: func(c cell) parts {
			return parts{
				declarations: three.text(""),
				value:        fmt.Sprintf("value[X]: (e: Expr[X]): i32 = e ?\n%s\n", c.armLines("  ")),
				setup:        func(i int, b built) string { return fmt.Sprintf("  c%d: %s = %s\n", i, typ, b.constructor) },
				call:         func(i int, b built) string { return fmt.Sprintf("value[i64](c%d)", i) },
				parameters:   fmt.Sprintf("(e: %s)", typ),
				subject:      "value[i64](e)",
			}
		}},
		{name: "generic-function-carries-it", inst: exprI64, parts: func(c cell) parts {
			return parts{
				declarations: three.text("") + "\nkeep[U]: (x: U): U = x\n",
				value:        fmt.Sprintf("value: (e: %s): i32 = keep(e) ?\n%s\n", typ, c.armLines("  ")),
				setup:        func(i int, b built) string { return fmt.Sprintf("  c%d: %s = %s\n", i, typ, b.constructor) },
				call:         func(i int, b built) string { return fmt.Sprintf("value(c%d)", i) },
				parameters:   fmt.Sprintf("(e: %s)", typ),
				subject:      "value(e)",
			}
		}},
		{name: "index-is-a-type-parameter", inst: exprI64, parts: func(c cell) parts {
			return parts{
				declarations: three.text(""),
				value:        fmt.Sprintf("value[X]: (x: X): i32 {\n  e: Expr[X] = .Id(x)\n  e ?\n%s\n}\n", c.armLines("    ")),
				setup:        func(i int, b built) string { return fmt.Sprintf("  c%d: i64 = 7\n", i) },
				call:         func(i int, b built) string { return fmt.Sprintf("value(c%d)", i) },
				parameters:   "(x: i64)",
				subject:      "value(x)",
				only:         func(b built) bool { return strings.HasPrefix(b.constructor, ".Id(") && b.number != nestedNumber },
			}
		}},
		{name: "nested-module", inst: three.instance("m.", "i64"), module: true, parts: func(c cell) parts {
			p := direct("module m {\n" + strings.Replace(three.text("  "), "  Expr[T]", "  pub Expr[T]", 1) + "}\n")(c)
			return p
		}},
		{name: "nested-module-holds-the-match", inst: three.instance("m.", "i64"), module: true, parts: func(c cell) parts {
			inner := fmt.Sprintf("  pub value: (e: Expr[i64]): i32 = e ?\n%s\n", c.armLines("    "))
			return parts{
				declarations: "module m {\n" + strings.Replace(three.text("  "), "  Expr[T]", "  pub Expr[T]", 1) + "\n" + inner + "}\n",
				setup:        func(i int, b built) string { return fmt.Sprintf("  c%d: %s = %s\n", i, c.inst.Type, b.constructor) },
				call:         func(i int, b built) string { return fmt.Sprintf("m.value(c%d)", i) },
				parameters:   fmt.Sprintf("(e: %s)", c.inst.Type),
				subject:      "m.value(e)",
			}
		}},
	}
}

// borrowed is the shape of an element read through a view or a span. The
// function reads the second element, and gives the first built value's
// number for a borrow that has none, so that it is total and the theorems
// state a claim about every view.
func borrowed(typ, marker, borrow, name string) func(c cell) parts {
	return func(c cell) parts {
		return parts{
			declarations: three.text(""),
			value: fmt.Sprintf("value: (%s: %s%s): i32 = len(%s) > u32(1) ? (%s[1] ?\n%s) | %d\n",
				name, marker, typ, name, name, c.armLines("  "), c.built[0].number),
			setup: func(i int, b built) string {
				return fmt.Sprintf("  c%d: [2]%s = [%s, %s]\n", i, typ, c.built[0].constructor, b.constructor)
			},
			call:       func(i int, b built) string { return fmt.Sprintf("value(%s(&c%d))", borrow, i) },
			parameters: fmt.Sprintf("(%s: %s%s)", name, marker, typ),
			subject:    fmt.Sprintf("value(%s)", name),
		}
	}
}

const manifest = "module example.com/indexedsums\noak 0.1.0\n"

// Programs returns every generated program, in a fixed order.
func Programs() []Program {
	var out []Program
	for _, s := range shapes() {
		for _, kind := range matchKinds {
			c, ok := newCell(s.inst, kind, s.nested)
			if !ok {
				continue
			}
			out = append(out, s.program(c))
		}
	}
	return out
}

func (s shape) program(c cell) Program {
	p := s.parts(c)
	if p.only != nil {
		var kept []built
		for _, b := range c.built {
			if p.only(b) {
				kept = append(kept, b)
			}
		}
		c.built = kept
	}
	var text strings.Builder
	text.WriteString(p.declarations)
	if p.declarations != "" && p.value != "" {
		text.WriteString("\n")
	}
	text.WriteString(p.value)

	// The closed program: each built value's number at its own place in
	// base sixteen.
	text.WriteString("\nrun: (): i32 {\n")
	var terms []string
	sum, weight := 0, 1
	for i, b := range c.built {
		text.WriteString(p.setup(i, b))
		term := p.call(i, b)
		if weight != 1 {
			term += fmt.Sprintf(" * %d", weight)
		}
		terms = append(terms, term)
		sum += b.number * weight
		weight *= 16
	}
	fmt.Fprintf(&text, "  %s\n}\n\n", strings.Join(terms, " + "))

	numbers := c.numbers(p.extra...)
	claims := make([]string, len(numbers))
	for i, n := range numbers {
		claims[i] = fmt.Sprintf("%s == %d", p.subject, n)
	}
	theorems := []Theorem{{Name: "holds", Holds: true}, {Name: "fails", Holds: false}}
	fmt.Fprintf(&text, "holds: theorem %s { %s }\n", p.parameters, strings.Join(claims, " || "))
	fmt.Fprintf(&text, "fails: theorem %s { %s != %d }\n", p.parameters, p.subject, numbers[0])
	if len(numbers) > 1 {
		fmt.Fprintf(&text, "fails_other: theorem %s { %s == %d }\n", p.parameters, p.subject, numbers[0])
		theorems = append(theorems, Theorem{Name: "fails_other", Holds: false})
	}
	fmt.Fprintf(&text, "closed: theorem () { run() == %d }\n", sum)
	theorems = append(theorems, Theorem{Name: "closed", Holds: true})

	value := 40 + len(c.built)
	fmt.Fprintf(&text, "\nmain: (): i32 = run() == %d ? %d | 1\n", sum, value)

	program := Program{
		Name:      s.name + "." + c.kind,
		Shape:     s.name,
		Match:     c.kind,
		Files:     map[string]string{"main.oak": text.String()},
		Module:    s.module,
		Value:     value,
		Theorems:  theorems,
		Instances: []Instance{c.inst},
	}
	if s.module {
		program.Files["oak.mod"] = manifest
	}
	return program
}
