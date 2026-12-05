// Package bodytemplates generates programs that declare a template inside
// a body, each beside the same program with the template declared at
// package level.
//
// A generic function, and a function with an extensible-record parameter,
// is a template: never checked or emitted as it is declared, with each
// instance a function of its own (docs/spec/20-types.md section 11.2). A
// template of the package is gone from the checked program. One declared
// inside a body stays in the body's statements beside its instances, and a
// stage that walks the body meets it. What the stage makes of the
// declaration must be what it makes of the package's, which it never
// sees: nothing.
//
// Each program holds one thing a stage looks for in a body (a call with
// an effect, a recursion, a loop, an application of a generic type at the
// template's own parameter, a borrow, and so on) in a template that is
// never instantiated, instantiated once, twice at two types, or only from
// another template, and in each place a body can hold a declaration. The
// oracle of a program is its control: the same template at package level,
// in the same state. A program states the value it gives where it builds.
package bodytemplates

import (
	"fmt"
	"strings"
)

// The places a template is declared in. A place names the shape of the
// function that uses the template and where the template stands: in that
// function, or at package level beside it, which is the place's control.
const (
	// PlacePackage declares the template at package level, beside a
	// function whose body uses it: the control of PlaceBody.
	PlacePackage = "package"
	// PlaceBody declares it as a statement of the body that uses it.
	PlaceBody = "body"
	// PlacePackageReads is the control of PlaceBound: the template at
	// package level, calling a function of the package.
	PlacePackageReads = "package-reads"
	// PlaceBound declares it as a statement of the body, calling a
	// function the body declares before it. Its instances are functions
	// of the body (typechecker/local_instances.go), so each is held to
	// PlaceWritten as well: the body with the function written at the
	// type in the template's place, which is no template.
	PlaceBound   = "bound"
	PlaceWritten = "written"
	// PlaceArm declares it in the block of a conditional's arm, and
	// PlacePackageArm is its control: the same conditional, with the
	// template at package level.
	PlacePackageArm = "package-arm"
	PlaceArm        = "arm"
	// PlaceNested declares it in the body of a function that is declared
	// in a body and is no template.
	PlacePackageNested = "package-nested"
	PlaceNested        = "nested"
	// PlaceLiteral declares it in the body of a function literal.
	PlacePackageLiteral = "package-literal"
	PlaceLiteral        = "literal"
)

// place is the shape of the function that uses a template, and where the
// template stands.
type place struct {
	name string
	// shape is the function that holds the uses: "flat" for the body of
	// f, "arm", "nested" or "literal".
	shape string
	// local says the template is declared where it is used, and not at
	// package level.
	local bool
	// reads says the template calls a function declared before it.
	reads bool
	// written says the function is written at the type it is called at,
	// and is no template.
	written bool
	// control names the place this one is held to; a control names
	// itself.
	control string
}

var places = []place{
	{name: PlacePackage, shape: "flat", control: PlacePackage},
	{name: PlaceBody, shape: "flat", local: true, control: PlacePackage},
	{name: PlacePackageReads, shape: "flat", reads: true, control: PlacePackageReads},
	{name: PlaceBound, shape: "flat", local: true, reads: true, control: PlacePackageReads},
	{name: PlaceWritten, shape: "flat", local: true, reads: true, written: true, control: PlaceWritten},
	{name: PlacePackageArm, shape: "arm", control: PlacePackageArm},
	{name: PlaceArm, shape: "arm", local: true, control: PlacePackageArm},
	{name: PlacePackageNested, shape: "nested", control: PlacePackageNested},
	{name: PlaceNested, shape: "nested", local: true, control: PlacePackageNested},
	{name: PlacePackageLiteral, shape: "literal", control: PlacePackageLiteral},
	{name: PlaceLiteral, shape: "literal", local: true, control: PlacePackageLiteral},
}

func placeOf(name string) place {
	for _, p := range places {
		if p.name == name {
			return p
		}
	}
	panic("bodytemplates: no place " + name)
}

// The states of a template.
const (
	// StateNever instantiates nothing.
	StateNever = "never"
	// StateOnce calls the template at u32.
	StateOnce = "once"
	// StateTwice calls it at u32 and at u8.
	StateTwice = "twice"
	// StateVia calls another template, which calls this one.
	StateVia = "via"
	// StateViaNever declares the other template and calls neither.
	StateViaNever = "via-never"
	// StateAbsent declares no template: the program of StateNever without
	// the declaration, which a place that declares the template is held
	// to as well.
	StateAbsent = "absent"
)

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
	// Name is Thing, Place and State joined by dots.
	Name string
	// Thing names what the template's declaration holds.
	Thing string
	// About says it in a sentence.
	About        string
	Place, State string
	// Control names the program this one must agree with on every
	// command: the same thing in the same state, in a function of the
	// same shape, with the template declared at package level. A control
	// names itself.
	Control string
	// Absent names the program without the declaration, which a program
	// that instantiates nothing must agree with as well. It is empty for
	// a program that instantiates the template.
	Absent string
	// Written names the program with the function written at the type in
	// the template's place, which a program whose instance is a function
	// of the body must agree with as well: nothing else differs between a
	// generic function and the same function written at those types
	// (docs/spec/20-types.md section 11.2). It is empty elsewhere.
	Written string
	// Source is the program's one file.
	Source string
	// Value is what main returns where the program builds.
	Value int
	// Instances is the number of instances the program makes of the
	// template, the other template's not counted.
	Instances int
	// Theorems are the program's theorems, in source order.
	Theorems []Theorem
}

// parameter is one parameter of the template after its first.
type parameter struct {
	name string
	// typ is its type; $T stands for the template's type parameter.
	typ string
}

// thing is one thing a template's declaration holds.
type thing struct {
	name, about string
	// prelude are declarations of the package the template needs.
	prelude []string
	// clause is a clause of the function that declares or calls the
	// template, with its leading space.
	clause string
	// generic is the template's type parameter list; "[$T]" when empty.
	// none says the template declares no type parameter: it is one by an
	// extensible-record parameter.
	generic string
	none    bool
	// first is the type of the template's first parameter; "$T" when
	// empty.
	first string
	// parameters are the parameters after the first.
	parameters []parameter
	// result is the template's result type; "$T" when empty.
	result string
	// body is the template's body, a line for each statement, over the
	// first parameter v, the type parameter $T, the parameters, and g,
	// the template's own name.
	body []string
	// around are statements of the function that holds the calls, before
	// them, and value is that function's result over $V, the value of
	// the calls; "$V" when empty.
	around []string
	value  string
	// setup are statements before a call at typ with the argument arg; id
	// keeps their names apart. argument is the call's first argument (arg
	// when nil) and arguments the ones after it.
	setup     func(arg, typ, id string) []string
	argument  func(arg, typ, id string) string
	arguments func(arg, typ, id string) string
	// unwrap is the value of type typ that a call's result gives; the
	// call when nil.
	unwrap func(call, typ string) string
	// counted says that each call of the template adds one to the
	// package's count, which main reads.
	counted bool
	// caller are statements of main before its call of the function that
	// declares or calls the template.
	caller []string
	// states are the states the thing is generated in; every state when
	// nil.
	states []string
	// instance is the type the first parameter takes where the template
	// is called at u32; "u32" when empty.
	instance string
}

func (t thing) instanceType() string {
	if t.instance != "" {
		return t.instance
	}
	return "u32"
}

func (t thing) typeParameters(name string) string {
	if t.none {
		return ""
	}
	generic := t.generic
	if generic == "" {
		generic = "[$T]"
	}
	return strings.ReplaceAll(generic, "$T", name)
}

func (t thing) firstType(name string) string {
	first := t.first
	if first == "" {
		first = "$T"
	}
	return strings.ReplaceAll(first, "$T", name)
}

func (t thing) resultType(name string) string {
	result := t.result
	if result == "" {
		result = "$T"
	}
	return strings.ReplaceAll(result, "$T", name)
}

// template is the declaration of g: its header and its body, indented.
// reads adds a call of a function declared before the template, which
// binds the template to the body that declares both. written writes the
// function at the type it is called at, with no type parameter.
func (t thing) template(indent string, reads, written bool) []string {
	parameter, generic, first := "T", t.typeParameters("T"), t.firstType("T")
	if written {
		parameter, generic = t.instanceType(), ""
		first = t.firstType(parameter)
		if t.none {
			first = parameter
		}
	}
	var b strings.Builder
	fmt.Fprintf(&b, "%sg%s: (v: %s", indent, generic, first)
	for _, p := range t.parameters {
		fmt.Fprintf(&b, ", %s: %s", p.name, strings.ReplaceAll(p.typ, "$T", parameter))
	}
	fmt.Fprintf(&b, "): %s {", t.resultType(parameter))
	lines := []string{b.String()}
	if reads {
		lines = append(lines, indent+"  seen: u32 = known(u32(1))")
	}
	for _, line := range t.body {
		lines = append(lines, indent+"  "+strings.ReplaceAll(line, "$T", parameter))
	}
	return append(lines, indent+"}")
}

// other is the declaration of h, the template that calls g.
func (t thing) other(indent string) []string {
	var b strings.Builder
	fmt.Fprintf(&b, "%sh%s: (w: %s", indent, t.typeParameters("U"), t.firstType("U"))
	call := "g(w"
	for _, p := range t.parameters {
		fmt.Fprintf(&b, ", %s: %s", p.name, strings.ReplaceAll(p.typ, "$T", "U"))
		call += ", " + p.name
	}
	fmt.Fprintf(&b, "): %s = %s)", t.resultType("U"), call)
	return []string{b.String()}
}

// call is a call of the template named callee at typ, with the statements
// that stand before it.
func (t thing) call(callee, arg, typ, id string) (before []string, value string) {
	if t.setup != nil {
		before = t.setup(arg, typ, id)
	}
	first := arg
	if t.argument != nil {
		first = t.argument(arg, typ, id)
	}
	call := callee + "(" + first
	if t.arguments != nil {
		call += t.arguments(arg, typ, id)
	}
	call += ")"
	if t.unwrap != nil {
		call = t.unwrap(call, typ)
	}
	return before, call
}

// uses are the statements that use the template in a state, over the
// variable x of type u32, and the value they give, which is x.
func (t thing) uses(state, x string) (statements []string, value string) {
	switch state {
	case StateNever, StateViaNever, StateAbsent:
		return nil, x
	case StateOnce, StateVia:
		callee := "g"
		if state == StateVia {
			callee = "h"
		}
		return t.call(callee, x, "u32", "a")
	case StateTwice:
		before, first := t.call("g", x, "u32", "a")
		statements = append(statements, before...)
		statements = append(statements, "first: u32 = "+first, "small: u8 = u8(7)")
		before, second := t.call("g", "small", "u8", "b")
		statements = append(statements, before...)
		statements = append(statements, "second: u8 = "+second)
		return statements, "first + u32(second) - u32(7)"
	}
	panic("bodytemplates: no state " + state)
}

func (t thing) instances(state string) int {
	switch state {
	case StateOnce, StateVia:
		return 1
	case StateTwice:
		return 2
	}
	return 0
}

// calls is the number of calls of the template that run.
func (t thing) calls(state string) int { return t.instances(state) }

func indented(indent string, lines []string) []string {
	out := make([]string, len(lines))
	for i, line := range lines {
		out[i] = indent + line
	}
	return out
}

// program writes the thing in a place and a state.
func (t thing) program(at place, state string) Program {
	p := Program{
		Name:      t.name + "." + at.name + "." + state,
		Thing:     t.name,
		About:     t.about,
		Place:     at.name,
		State:     state,
		Value:     42,
		Instances: t.instances(state),
		Theorems:  []Theorem{{"gives", true}, {"holds", true}, {"fails", false}},
	}
	p.Control = t.name + "." + at.control + "." + state
	if state == StateAbsent {
		// The program without the declaration is an oracle, held to none.
		p.Control = p.Name
	}
	if at.local && !at.written && (state == StateNever || state == StateViaNever) {
		p.Absent = t.name + "." + at.name + "." + StateAbsent
	}
	if at.name == PlaceBound && state == StateOnce {
		p.Written = t.name + "." + PlaceWritten + "." + state
	}
	via := state == StateVia || state == StateViaNever
	declared := state != StateAbsent

	var lines []string
	lines = append(lines, t.prelude...)
	if at.reads && !at.local {
		lines = append(lines, "known: (w: u32): u32 = w")
	}
	declare := func(indent string) []string {
		if !declared {
			return nil
		}
		declaration := t.template(indent, at.reads, at.written)
		if via {
			declaration = append(declaration, t.other(indent)...)
		}
		return declaration
	}
	if !at.local {
		lines = append(lines, declare("")...)
	}
	// holder writes the statements of the function that holds the uses,
	// over its parameter.
	holder := func(indent, x string) []string {
		var held []string
		if at.reads && at.local {
			held = append(held, indent+"known: (w: u32): u32 = w")
		}
		if at.local {
			held = append(held, declare(indent)...)
		}
		held = append(held, indented(indent, t.around)...)
		statements, value := t.uses(state, x)
		held = append(held, indented(indent, statements)...)
		if t.value != "" {
			value = strings.ReplaceAll(t.value, "$V", value)
		}
		return append(held, indent+value)
	}
	lines = append(lines, "f: (x: u32): u32"+t.clause+" {")
	switch at.shape {
	case "flat":
		lines = append(lines, holder("  ", "x")...)
	case "arm":
		lines = append(lines, "  x < u32(4096) ? {")
		lines = append(lines, holder("    ", "x")...)
		lines = append(lines, "  } | {", "    x", "  }")
	case "nested":
		lines = append(lines, "  inner: (y: u32): u32 {")
		lines = append(lines, holder("    ", "y")...)
		lines = append(lines, "  }", "  inner(x)")
	case "literal":
		lines = append(lines, "  run: (u32) -> u32 = fn(y: u32): u32 {")
		lines = append(lines, holder("    ", "y")...)
		lines = append(lines, "  }", "  run(x)")
	default:
		panic("bodytemplates: no shape " + at.shape)
	}
	lines = append(lines, "}")
	result := "f(u32(42))"
	if t.counted {
		result = fmt.Sprintf("f(u32(42)) + count - u32(%d)", t.calls(state))
	}
	if t.caller == nil {
		lines = append(lines, "main: (): i32 = i32_bits_u32("+result+")")
	} else {
		lines = append(lines, "main: (): i32 {")
		lines = append(lines, indented("  ", t.caller)...)
		lines = append(lines, "  i32_bits_u32("+result+")", "}")
	}
	lines = append(lines,
		"gives: theorem () { main() == i32(42) }",
		"holds: theorem (x: u8) { f(u32(x)) == u32(x) }",
		"fails: theorem (x: u8) { f(u32(x)) == u32(x) + u32(1) }",
	)
	p.Source = strings.Join(lines, "\n") + "\n"
	return p
}

// convert is the conversion of a u32 expression to typ.
func convert(expression, typ string) string {
	if typ == "u32" {
		return expression
	}
	return typ + "_trunc_u32(" + expression + ")"
}

// widen is the conversion of an expression of typ to u32.
func widen(expression, typ string) string {
	if typ == "u32" {
		return expression
	}
	return "u32(" + expression + ")"
}

var depth = []parameter{{"n", "u32"}}

func twoDeep(arg, typ, id string) string { return ", u32(2)" }

const (
	optionSum = "Opt[A]: type =\n  | Some: A\n  | None"
	boxRecord = "Box[A]: type = struct { held: A }"
)

// things are the things a template's declaration holds. Each is something
// a stage of the compiler looks for when it walks a body.
var things = []thing{
	{
		name: "plain", about: "nothing but its parameter",
		body: []string{"v"},
	},
	{
		name: "effect", about: "a call that performs an effect, under a function that declares none",
		clause: " effects { }",
		body:   []string{"arm64.dmb_ishld()", "v"},
	},
	{
		name: "recursion", about: "a call of itself outside tail position",
		parameters: depth,
		body: []string{
			"n == u32(0) ? { v } | {",
			"  w: $T = g(v, n - u32(1))",
			"  w",
			"}",
		},
		arguments: twoDeep,
	},
	{
		name: "tail", about: "a call of itself in tail position",
		parameters: depth,
		body:       []string{"n == u32(0) ? v | g(v, n - u32(1))"},
		arguments:  twoDeep,
	},
	{
		name: "loop", about: "a loop without an evident bound",
		body: []string{
			"n: u32 = u32(0)",
			"while n != u32(3) {",
			"  n = n + u32(1)",
			"}",
			"v",
		},
	},
	{
		name: "sum-parameter", about: "a generic sum type at its own parameter, in its signature",
		prelude:    []string{optionSum},
		parameters: []parameter{{"o", "Opt[$T]"}},
		body: []string{
			"o ?",
			"  | .Some(w) => w",
			"  | .None => v",
		},
		setup: func(arg, typ, id string) []string {
			return []string{fmt.Sprintf("o_%s: Opt[%s] = .Some(%s)", id, typ, arg)}
		},
		arguments: func(arg, typ, id string) string { return ", o_" + id },
	},
	{
		name: "sum-local", about: "a generic sum type at its own parameter, in a local",
		prelude: []string{optionSum},
		body: []string{
			"o: Opt[$T] = .Some(v)",
			"o ?",
			"  | .Some(w) => w",
			"  | .None => v",
		},
	},
	{
		name: "record-parameter", about: "a generic record at its own parameter, in its signature",
		prelude:    []string{boxRecord},
		parameters: []parameter{{"b", "Box[$T]"}},
		body:       []string{"b.held"},
		setup: func(arg, typ, id string) []string {
			return []string{fmt.Sprintf("b_%s: Box[%s] = Box { held: %s }", id, typ, arg)}
		},
		arguments: func(arg, typ, id string) string { return ", b_" + id },
	},
	{
		name: "record-local", about: "a generic record at its own parameter, in a local",
		prelude: []string{boxRecord},
		body: []string{
			"b: Box[$T] = Box { held: v }",
			"b.held",
		},
	},
	{
		name: "array-parameter", about: "an owned array of its own parameter, in its signature",
		parameters: []parameter{{"a", "[2]$T"}},
		body:       []string{"a[1]"},
		setup: func(arg, typ, id string) []string {
			return []string{fmt.Sprintf("a_%s: [2]%s = [2]%s{ %s, %s }", id, typ, typ, arg, arg)}
		},
		arguments: func(arg, typ, id string) string { return ", a_" + id },
	},
	{
		name: "function-parameter", about: "a function type over its own parameter, in its signature",
		prelude: []string{
			"same_u32: (a: u32): u32 = a",
			"same_u8: (a: u8): u8 = a",
		},
		parameters: []parameter{{"cb", "($T) -> $T"}},
		body:       []string{"cb(v)"},
		arguments:  func(arg, typ, id string) string { return ", same_" + typ },
	},
	{
		name: "borrow", about: "a view of a local array of its own parameter",
		body: []string{
			"a: [2]$T = [2]$T{ v, v }",
			"s: []$T = view(&a)",
			"s[1]",
		},
	},
	{
		name: "try", about: "a propagation",
		prelude: []string{
			"Result[A, E]: type = | Ok: A | Err: E",
			"half: (n: u32): Result[u32, u32] = n % u32(2) == u32(0) ? .Ok(n / u32(2)) | .Err(n)",
		},
		parameters: depth,
		result:     "Result[$T, u32]",
		body: []string{
			"q: u32 = try half(n)",
			".Ok(v)",
		},
		arguments: func(arg, typ, id string) string { return ", u32(4)" },
		unwrap: func(call, typ string) string {
			return fmt.Sprintf("%s ? | .Ok(got) => got | .Err(lost) => %s(0)", call, typ)
		},
	},
	{
		name: "return", about: "an early return",
		parameters: []parameter{{"early", "Bool"}},
		body: []string{
			"early ? { return v }",
			"v",
		},
		arguments: func(arg, typ, id string) string { return ", true" },
	},
	{
		name: "defer", about: "a deferred call that counts",
		prelude: []string{
			"count: u32 = 0",
			"bump: (): () { count = count + u32(1) }",
		},
		body:    []string{"defer bump()", "v"},
		counted: true,
	},
	{
		name: "unsafe", about: "an unsafe block",
		body: []string{
			"kept: $T = v",
			"unsafe {",
			"  kept = v",
			"}",
			"kept",
		},
	},
	{
		name: "library", about: "a call of a member of a compiler-known library",
		parameters: []parameter{{"w", "u32"}},
		body: []string{
			"turned: u32 = arm64.rev32(arm64.rev32(w))",
			"turned == w ? v | v",
		},
		arguments: func(arg, typ, id string) string { return ", u32(1)" },
	},
	{
		name: "extern", about: "a call of a foreign function",
		prelude: []string{`absolute: (n: c.Int): c.Int = c.extern("abs")`},
		body: []string{
			"m: c.Int = absolute(c.Int(i32(-2)))",
			"v",
		},
	},
	{
		name: "indexed", about: "a constructor of an indexed sum type",
		prelude: []string{"Expr[A]: type =\n  | Int: i64   => Expr[i64]\n  | Flag: Bool => Expr[Bool]"},
		body: []string{
			"e: Expr[i64] = .Int(7)",
			"e ?",
			"  | .Int(n) => v",
		},
	},
	{
		name: "indexed-parameter", about: "a constructor of an indexed sum type at its own parameter",
		prelude: []string{"Wrap[A]: type =\n  | Int: i64 => Wrap[i64]\n  | Id: A    => Wrap[A]"},
		body: []string{
			"e: Wrap[$T] = .Id(v)",
			"e ?",
			"  | .Id(w) => w",
		},
	},
	{
		name: "global-store", about: "a store to a binding of the package that bounds a loop of the function around it",
		prelude: []string{"limit: u32 = 3"},
		body:    []string{"limit = u32(3)", "v"},
		// The loop is bounded where the binding is a constant: with `<=`
		// the counter is shown not to wrap by the bound's value.
		around: []string{
			"i: u32 = 0",
			"while i <= limit {",
			"  i = i + u32(1)",
			"}",
		},
		value: "$V + i - u32(4)",
	},
	{
		name: "function-value", about: "a function of the package as a value, which closes a cycle of calls through function values",
		prelude: []string{
			"same: (a: u32): u32 = a",
			"through: (cb: (u32) -> u32, a: u32): u32 = cb(a) + u32(0)",
			"walk: (a: u32): u32 = through(same, a)",
			"step: (a: u32): u32 = walk(a)",
		},
		body: []string{
			"p: (u32) -> u32 = step",
			"v",
		},
	},
	{
		name: "static-assert", about: "a claim about the layout of its own parameter",
		body: []string{
			"static_assert(size_of[$T]() <= u32(8))",
			"v",
		},
	},
	{
		name: "layout-query", about: "a layout query of its own parameter",
		body: []string{
			"size: u32 = size_of[$T]()",
			"size > u32(0) ? v | v",
		},
	},
	{
		name: "nested-pattern", about: "a match that binds under a nested variant, which the compiled lanes do not lower",
		prelude: []string{optionSum},
		// The first local is not spelled `inner`: the placement that
		// declares the template in a function of a body names that
		// function `inner`, and a local may not repeat it (OAK-T1003).
		body: []string{
			"held: Opt[u32] = .Some(u32(1))",
			"outer: Opt[Opt[u32]] = .Some(held)",
			"outer ?",
			"  | .Some(.Some(w)) => v",
			"  | _ => v",
		},
	},
	{
		name: "oversize", about: "a local larger than the largest object of the target",
		body: []string{
			"huge: [1152921504606846976]u8",
			"v",
		},
	},
	{
		name: "long-array", about: "the length of an array of more elements than a u32 counts",
		body: []string{
			"long: [4294967296]u8",
			"len(long) > u32(0) ? v | v",
		},
	},
	{
		name: "literal", about: "a function literal passed to a function",
		prelude:    []string{"apply: (cb: (u32) -> u32, a: u32): u32 = cb(a)"},
		parameters: []parameter{{"w", "u32"}},
		body: []string{
			"k: u32 = apply(fn(a: u32): u32 = a + u32(1), w)",
			"k > w ? v | v",
		},
		arguments: func(arg, typ, id string) string { return ", u32(1)" },
	},
	{
		name: "operator", about: "an operator the program binds to a function",
		prelude: []string{
			"Vec: type = struct { a: u32 }",
			"operator(+) plus: (p: Vec, q: Vec): Vec = Vec { a: p.a + q.a }",
		},
		body: []string{
			"s: Vec = Vec { a: u32(1) } + Vec { a: u32(2) }",
			"s.a == u32(3) ? v | v",
		},
	},
	{
		name: "inner-function", about: "a function declared in its body, which a specialization does not carry",
		body: []string{
			"inside: (w: $T): $T = w",
			"inside(v)",
		},
	},
	{
		name: "inner-type", about: "a type declared in its body, which a specialization does not carry",
		body: []string{
			"Pair: type = struct { a: u32, b: u32 }",
			"p: Pair = Pair { a: u32(1), b: u32(2) }",
			"p.a < p.b ? v | v",
		},
	},
	{
		name: "assertion", about: "an assertion",
		body: []string{
			"assert(size_of[$T]() > u32(0))",
			"v",
		},
	},
	{
		name: "undefined", about: "a name nothing declares",
		body: []string{
			"missing(v)",
		},
	},
	{
		name: "borrow-conflict", about: "a store to an array while a span of it is live",
		body: []string{
			"a: [2]u32 = [2]u32{ u32(1), u32(2) }",
			"s: [*]u32 = span(&a)",
			"a[0] = u32(3)",
			"s[1] == u32(2) ? v | v",
		},
	},
	{
		name: "returns-local-view", about: "a view of a local as its result",
		result: "[]u32",
		body: []string{
			"a: [2]u32 = [2]u32{ u32(1), u32(2) }",
			"view(&a)",
		},
		unwrap: func(call, typ string) string { return convert("len("+call+") * u32(21)", typ) },
		states: []string{StateNever, StateOnce, StateViaNever},
	},
	{
		name: "global-array-store", about: "a store to an array of the package, under a caller that holds a view of the array",
		prelude: []string{"table: [2]u32 = [2]u32{ 1, 2 }"},
		body:    []string{"table[0] = u32(1)", "v"},
		caller:  []string{"held: []u32 = view(&table)"},
		value:   "$V",
	},
	{
		name: "boolean", about: "a comparison with a boolean literal, which the canonical rewrite removes",
		parameters: []parameter{{"flag", "Bool"}},
		body:       []string{"!!flag == true ? v | v"},
		arguments:  func(arg, typ, id string) string { return ", true" },
	},
	{
		name: "effect-row", about: "a function value that performs an effect, bound to a type whose row allows none",
		prelude: []string{"loud: (a: u32): u32 {\n  arm64.dmb_ishld()\n  a\n}"},
		body: []string{
			"quiet: (u32) -> u32 effects { } = loud",
			"v",
		},
	},
	{
		name: "simd", about: "a vector operation, whose helper the C backend emits where the program uses it",
		body: []string{
			"lanes: simd.U8x16 = simd.splat_u8x16(u8(1))",
			"simd.any_u8x16(simd.xor_u8x16(lanes, lanes)) ? v | v",
		},
	},
	{
		name: "atomic", about: "an atomic cell and its operations",
		body: []string{
			"cells: [1]Atomic[u32]",
			"atomic_store_relaxed(cells[0], u32(1))",
			"atomic_load_relaxed(cells[0]) == u32(1) ? v | v",
		},
	},
	{
		name: "string", about: "a string literal, which the C backend interns",
		body: []string{
			`text: string = "templates of bodies"`,
			`text == "templates of bodies" ? v | v`,
		},
	},
	{
		name: "assumption", about: "an unsafe block that makes a device register, whose contract the borrow checker records as assumed",
		body: []string{
			"unsafe {",
			"  reg := arm64.mmio_unsafe_rw_u64(u64(4096))",
			"}",
			"v",
		},
	},
	{
		name: "constraint", about: "a constraint on its parameter, which is checked where it is declared",
		prelude: []string{
			"Shape: type = { held: u32 }",
			"Has: type = struct { held: u32 }",
			"More: type = struct { held: u32, pad: u8 }",
		},
		generic:  "[$T: Shape]",
		instance: "Has",
		result:   "u32",
		body:     []string{"v.held"},
		argument: func(arg, typ, id string) string {
			if typ == "u32" {
				return "Has { held: " + arg + " }"
			}
			return "More { held: u32(" + arg + "), pad: u8(0) }"
		},
		unwrap: func(call, typ string) string { return convert(call, typ) },
	},
	{
		name: "row", about: "an extensible-record parameter, which makes a function a template of that parameter's type",
		prelude: []string{
			"Has: type = struct { held: u32 }",
			"More: type = struct { held: u32, pad: u8 }",
		},
		none:     true,
		instance: "Has",
		first:    "{ r | held: u32 }",
		result:   "u32",
		body:     []string{"arm64.rev32(arm64.rev32(v.held))"},
		argument: func(arg, typ, id string) string {
			if typ == "u32" {
				return "Has { held: " + arg + " }"
			}
			return "More { held: u32(" + arg + "), pad: u8(0) }"
		},
		unwrap: func(call, typ string) string { return convert(call, typ) },
	},
}

// Places are the places a template is declared in, each after its control.
func Places() []string {
	names := make([]string, len(places))
	for i, p := range places {
		names[i] = p.name
	}
	return names
}

// States are the states of a template.
var States = []string{StateNever, StateOnce, StateTwice, StateVia, StateViaNever, StateAbsent}

// statesOf are the states a place is generated in: every state for a
// statement of the body and its control, and the two that differ most for
// the other places. A place that declares the template has its program
// without the declaration besides.
func statesOf(at place) []string {
	var states []string
	switch at.name {
	case PlacePackage, PlaceBody:
		states = []string{StateNever, StateOnce, StateTwice, StateVia, StateViaNever}
	case PlaceWritten:
		return []string{StateOnce}
	default:
		states = []string{StateNever, StateOnce}
	}
	if at.local {
		states = append(states, StateAbsent)
	}
	return states
}

// Programs returns every program, in a fixed order.
func Programs() []Program {
	var programs []Program
	for _, t := range things {
		for _, at := range places {
			for _, state := range statesOf(at) {
				if t.states != nil && state != StateAbsent && !contains(t.states, state) {
					continue
				}
				programs = append(programs, t.program(at, state))
			}
		}
	}
	return programs
}

func contains(list []string, s string) bool {
	for _, have := range list {
		if have == s {
			return true
		}
	}
	return false
}

// Things returns the names of the things, in the order of Programs.
func Things() []string {
	names := make([]string, len(things))
	for i, t := range things {
		names[i] = t.name
	}
	return names
}
