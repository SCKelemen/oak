// Package calleebinding generates programs that call a compiler builtin by
// its name where the program declares something under that name.
//
// A call written `name(...)` means a declaration of the program before it
// means a compiler builtin (docs/spec/83-modules.md section 3.4), and the
// type checker is the stage that decides which: it has the scope. It writes
// what it bound the call to on the call (ast.CallBinding), and every stage
// behind it reads that. A stage that looked at the spelling of the callee
// instead, or at a scope of its own, could read another callee than the
// checker: under a local that holds a function and is named `uint`, the C
// backend called the local where the checker, the interpreter and both
// provers had read the conversion, and `oak prove` decided a theorem that
// the built program contradicts.
//
// A row is one spelling, one kind of declaration that takes it, and one
// position the call stands in. Its program has a function `row<n>` that
// returns 1 when the call gave what the builtin gives, 2 when it gave what
// the declaration gives, and 3 for anything else, and two theorems that
// say so. A test holds the checker's binding, the interpreter and the
// emitted C to each other on these rows; the same rows are written out and
// run through the commands to make the table of the change.
package calleebinding

import (
	"fmt"
	"sort"
	"strings"
)

// A Spelling is one name the checker gives a meaning in a call without a
// declaration of the program, with a call of it that the builtin's own
// rule accepts.
type Spelling struct {
	// Name is the callee as the program writes it. Form is "" for a plain
	// call and "[T]" for a layout query, which is written with a type
	// argument.
	Name, Form string
	// Family is the checker's family of the name: "primitive type",
	// "fixed name", "atomic", "arithmetic", "conversion", "layout query",
	// "float intrinsic".
	Family string

	// top are declarations of the package the call needs and setup the
	// statements of the body before the call; in both, as in every text of
	// a spelling, @ stands for the row's number.
	top, setup []string
	// args is the argument list of the builtin's call.
	args string
	// params and result are those of a function with the shape of the
	// builtin's call, ptypes its parameter types alone, and constant the
	// body of one that gives another value than the builtin. Where no
	// function can take the builtin's arguments the shape is one of a
	// u32, and the call is a wrong call of it.
	params, ptypes, result, constant string
	// isBuiltin and isOther are Bool expressions over $V, the call's
	// value: whether it is what the builtin gives, and what the
	// declaration gives.
	isBuiltin, isOther string
	// unit says the call has no value: it stands as a statement, the
	// declared function counts its calls in a binding of the package, and
	// isBuiltin and isOther read what the call did.
	unit bool
	// identity is the argument list that makes the call the zero of its
	// type; "" where the type has none.
	identity string
	// typeArgument is what a layout query asks about, for Form "[T]".
	typeArgument string
	// dparams, dptypes, dresult and dconstant are the declared function's
	// where it cannot have the builtin's shape; "" for the builtin's.
	dparams, dptypes, dresult, dconstant string
	// inferred says that a local without an annotation may hold the
	// call's value, bound that an annotated local may, and returned that a
	// function may return it.
	inferred, bound, returned bool
	// initializer is the argument list of the call as the initializer of
	// a binding of the package, which reads no local; "" where the call
	// cannot stand there.
	initializer string
	// bindingOnly says the call's value must be bound where it is made: a
	// string view conversion takes an explicit new binding
	// (docs/spec/70-strings.md).
	bindingOnly bool
}

// declared is the shape of the function a row declares under the name.
func (s Spelling) declared() (params, ptypes, result, constant string) {
	if s.dresult != "" {
		return s.dparams, s.dptypes, s.dresult, s.dconstant
	}
	return s.params, s.ptypes, s.result, s.constant
}

// Kind is a kind of declaration that takes a spelling.
type Kind string

// The kinds. The first is no declaration at all: the builtin alone.
const (
	None           Kind = "none"
	LocalFunction  Kind = "local-fn"
	LocalInferred  Kind = "local-inferred"
	LocalLiteral   Kind = "local-literal"
	LocalScalar    Kind = "local-scalar"
	ParamFunction  Kind = "param-fn"
	ParamScalar    Kind = "param-scalar"
	ArmFunction    Kind = "arm-fn"
	ArmScalar      Kind = "arm-scalar"
	BodyFunction   Kind = "body-fn"
	GlobalFunction Kind = "global-fn"
	GlobalScalar   Kind = "global-scalar"
	PackageFn      Kind = "package-fn"
	GenericFn      Kind = "generic-fn"
	ExternFn       Kind = "extern-fn"
	TypeRecord     Kind = "type-record"
	TypeSum        Kind = "type-sum"
	TypeAlias      Kind = "type-alias"
	Refinement     Kind = "refinement"
	RefinementTrap Kind = "refinement-trap"
	Module         Kind = "module"
	TypeParameter  Kind = "type-param"
	Method         Kind = "method"
	Field          Kind = "field"
	Variant        Kind = "variant"
)

// Kinds lists the kinds of declaration in the order of the table.
func Kinds() []Kind {
	return []Kind{None, LocalFunction, LocalInferred, LocalLiteral, LocalScalar, ParamFunction, ParamScalar,
		ArmFunction, ArmScalar, BodyFunction, GlobalFunction, GlobalScalar, PackageFn, GenericFn, ExternFn,
		TypeRecord, TypeSum, TypeAlias, Refinement, RefinementTrap, Module, TypeParameter, Method, Field, Variant}
}

// KindDescriptions says what each kind declares.
var KindDescriptions = map[Kind]string{
	None:           "no declaration: the builtin alone",
	LocalFunction:  "a local annotated with a function type",
	LocalInferred:  "a local whose type is inferred from a function",
	LocalLiteral:   "a local that holds a function literal",
	LocalScalar:    "a local of another type",
	ParamFunction:  "a parameter of function type",
	ParamScalar:    "a parameter of another type",
	ArmFunction:    "the binder of an arm whose payload is a function",
	ArmScalar:      "the binder of an arm whose payload is a scalar",
	BodyFunction:   "a function declared in the body",
	GlobalFunction: "a binding of the package of function type",
	GlobalScalar:   "a binding of the package of another type",
	PackageFn:      "a function of the package",
	GenericFn:      "a generic function of the package",
	ExternFn:       "an extern binding of the package",
	TypeRecord:     "a record type",
	TypeSum:        "a sum type",
	TypeAlias:      "a type declared as another type",
	Refinement:     "a refinement, constructed from a value its predicate holds for",
	RefinementTrap: "a refinement, constructed from a value its predicate fails for",
	Module:         "a nested module",
	TypeParameter:  "a type parameter of the function that holds the call",
	Method:         "a method of a sum type",
	Field:          "a field of a record",
	Variant:        "a variant of a sum type",
}

// PackageLevel reports the kinds whose declaration stands at the top of
// the file, so that two rows of one spelling share it and two spellings
// cannot.
func (k Kind) PackageLevel() bool {
	switch k {
	case GlobalFunction, GlobalScalar, PackageFn, GenericFn, ExternFn, TypeRecord, TypeSum, TypeAlias, Refinement, RefinementTrap, Module:
		return true
	}
	return false
}

// Callable reports the kinds whose declaration is called by its name: for
// these the call may mean the declaration.
func (k Kind) Callable() bool {
	switch k {
	case LocalFunction, LocalInferred, LocalLiteral, ParamFunction, ArmFunction, BodyFunction, GlobalFunction, PackageFn, GenericFn, ExternFn:
		return true
	}
	return false
}

func (k Kind) refinement() bool { return k == Refinement || k == RefinementTrap }

// Position is where the call stands.
type Position string

// The positions.
const (
	Operand     Position = "operand"
	Argument    Position = "argument"
	Result      Position = "result"
	LocalInit   Position = "local-init"
	InferInit   Position = "inferred-init"
	Statement   Position = "statement"
	PackageInit Position = "package-init"
	Identity    Position = "identity"
)

// Positions lists the positions in the order of the table.
func Positions() []Position {
	return []Position{Operand, Argument, Result, LocalInit, InferInit, Statement, PackageInit, Identity}
}

// PositionDescriptions says where each position puts the call.
var PositionDescriptions = map[Position]string{
	Operand:     "an operand of a comparison",
	Argument:    "an argument of a call",
	Result:      "the value of the function",
	LocalInit:   "the initializer of an annotated local",
	InferInit:   "the initializer of a local whose type is inferred",
	Statement:   "a statement of its own",
	PackageInit: "the initializer of a binding of the package",
	Identity:    "the zero beside a `+`, which the optimizer rewrites away",
}

// Row is one row of the table.
type Row struct {
	Spelling Spelling
	Kind     Kind
	Position Position
}

// ID names the row: the spelling, the kind and the position.
func (r Row) ID() string {
	return r.Spelling.Name + r.Spelling.Form + "/" + string(r.Kind) + "/" + string(r.Position)
}

// SharedKey is "" for a row whose declaration is its own, and names the
// declaration of the package that every row of one program must share
// otherwise.
func (r Row) SharedKey() string {
	if !r.Kind.PackageLevel() {
		return ""
	}
	return r.Spelling.Name
}

// Applies reports whether the position exists for the spelling and the
// kind.
func (r Row) Applies() bool {
	s := r.Spelling
	if r.Kind.refinement() {
		// A refinement is constructed from a value of its base, whatever
		// the builtin of its name takes, and its value is read through a
		// conversion to the base.
		switch r.Position {
		case Operand, Argument, InferInit, Statement:
			return true
		}
		return false
	}
	if s.unit {
		return r.Position == Statement
	}
	if s.bindingOnly {
		return r.Kind != TypeParameter && (r.Position == LocalInit && s.bound || r.Position == InferInit && s.inferred)
	}
	if r.Kind == TypeParameter {
		return r.Position == Operand
	}
	switch r.Position {
	case PackageInit:
		// The initializer of a binding of the package reads no local.
		switch r.Kind {
		case None, GlobalFunction, GlobalScalar, PackageFn, GenericFn, ExternFn, TypeRecord, TypeSum, TypeAlias, Module, Method, Field, Variant:
			return s.initializer != ""
		}
		return false
	case Identity:
		return s.identity != ""
	case InferInit:
		return s.inferred
	case LocalInit:
		return s.bound
	case Result:
		return s.returned
	}
	return true
}

// names is how one text of a row spells its two names: the declaration and
// the callee. The row itself spells both as the spelling; its twins spell
// one or both another way.
type names struct{ declared, called string }

// call writes the call of row n: the callee, the type argument of a layout
// query, and the arguments.
func (s Spelling) call(n int, called, args string) string {
	if s.Form == "[T]" {
		return called + "[" + numbered(n, s.typeArgument)[0] + "](" + numbered(n, args)[0] + ")"
	}
	return called + "(" + numbered(n, args)[0] + ")"
}

// text is the text of one row: the declarations of the package it shares
// with the other rows of its spelling and kind, and those of its own.
type text struct {
	shared, own []string
}

func numbered(n int, lines ...string) []string {
	out := make([]string, len(lines))
	for i, line := range lines {
		out[i] = strings.ReplaceAll(line, "@", fmt.Sprint(n))
	}
	return out
}

func indent(lines []string, by string) string {
	var b strings.Builder
	for _, line := range lines {
		for _, part := range strings.Split(line, "\n") {
			b.WriteString(by + part + "\n")
		}
	}
	return b.String()
}

func function(name, params, result, body string) string {
	if strings.HasPrefix(body, "{") {
		return name + ": (" + params + "): " + result + " " + body
	}
	return name + ": (" + params + "): " + result + " = " + body
}

func capitalized(name string) string {
	if name == "" {
		return name
	}
	return strings.ToUpper(name[:1]) + name[1:]
}

// refinementBase is the base of the refinement a row declares under the
// spelling's name: a type that is not the name. The twins of the row
// declare the same type under another name.
func refinementBase(name string) string {
	if name == "u16" {
		return "u32"
	}
	return "u16"
}

// render writes row n with the names given.
func (r Row) render(n int, nm names) text {
	s := r.Spelling
	id := fmt.Sprint(n)
	var t text
	t.own = append(t.own, numbered(n, s.top...)...)
	value := func(v string) string {
		return numbered(n, fmt.Sprintf("%s ? 1 | (%s ? 2 | 3)", strings.ReplaceAll(s.isBuiltin, "$V", v), strings.ReplaceAll(s.isOther, "$V", v)))[0]
	}
	call := s.call(n, nm.called, s.args)
	setup := numbered(n, s.setup...)
	result := s.result
	params, ptypes, dresult, dconstant := s.declared()
	class := "class" + id + ": (v: " + result + "): i32 = " + value("v")

	// The declared function gives a constant. One that is called for
	// nothing counts its calls in a binding of the package, which is how
	// a call in statement position is told from the builtin's.
	other := "other" + id
	constant := numbered(n, dconstant)[0]
	if r.Position == Statement && !s.unit && !r.Kind.refinement() {
		t.own = append(t.own, "hits"+id+": u32 = 0")
		constant = "{\n  hits" + id + " = hits" + id + " + 1\n  " + constant + "\n}"
	}
	declareOther := func() { t.own = append(t.own, function(other, params, dresult, constant)) }

	// The statements that hold the call, ending with the row's value, and
	// the type of that value: i32, or the call's own for a call in result
	// position.
	var core []string
	rowResult, tail := "i32", false
	core = append(core, setup...)
	switch {
	case r.Kind.refinement():
		// The construction of the refinement the row declares, from a
		// binding of the package, which no fact of the body bounds: 30
		// where the predicate holds and 3 where it fails. Its value is
		// read through a conversion to the base, so a lane that reads the
		// builtin's conversion and a lane that constructs the refinement
		// give one value where the predicate holds, and a trap tells them
		// apart where it fails.
		base := refinementBase(s.Name)
		seed := "30"
		if r.Kind == RefinementTrap {
			seed = "3"
		}
		t.own = append(t.own, "seed"+id+": "+base+" = "+seed)
		made := nm.called + "(seed" + id + ")"
		read := func(v string) string { return base + "(" + v + ") == " + seed + " ? 2 | 3" }
		core = nil
		switch r.Position {
		case Operand:
			core = append(core, read(made))
		case Argument:
			t.own = append(t.own, "class"+id+": (v: "+base+"): i32 = v == "+seed+" ? 2 | 3")
			core = append(core, "class"+id+"("+base+"("+made+"))")
		case InferInit:
			core = append(core, "y"+id+" := "+made, read("y"+id))
		case Statement:
			core = append(core, made, "2")
		}
	case r.Position == Operand:
		core = append(core, value(call))
	case r.Position == Argument:
		t.own = append(t.own, class)
		core = append(core, "class"+id+"("+call+")")
	case r.Position == Result:
		rowResult, tail = result, true
		core = append(core, call)
	case r.Position == LocalInit:
		core = append(core, "y"+id+": "+result+" = "+call, value("y"+id))
	case r.Position == InferInit:
		core = append(core, "y"+id+" := "+call, value("y"+id))
	case r.Position == Statement:
		core = append(core, call)
		if s.unit {
			core = append(core, value("0"))
		} else {
			core = append(core, "hits"+id+" == 0 ? 1 | 2")
		}
	case r.Position == PackageInit:
		t.own = append(t.own, "g"+id+": "+result+" = "+s.call(n, nm.called, s.initializer))
		core = []string{value("g" + id)}
	case r.Position == Identity:
		// 30 beside the builtin's zero, and 42 beside the 12 the declared
		// function gives.
		sum := "x" + id + " + " + s.call(n, nm.called, s.identity)
		core = append(core, "x"+id+": "+result+" = 30", fmt.Sprintf("(%s) == 30 ? 1 | ((%s) == 42 ? 2 | 3)", sum, sum))
	}

	// The declaration, and the function that holds the call under it.
	holder := "row" + id
	if tail {
		holder = "tail" + id
	}
	body := func(before ...string) string {
		return "{\n" + indent(append(before, core...), "  ") + "}"
	}
	inner, innerParams, innerArgs := holder, "", ""
	wrap := func(params, args string) {
		// The call stands in a function with a parameter, which the row
		// calls.
		inner, innerParams, innerArgs = "inner"+id, params, args
	}
	var before []string
	arm, generic := "", ""
	switch r.Kind {
	case None:
	case LocalFunction:
		declareOther()
		before = append(before, nm.declared+": ("+ptypes+") -> "+dresult+" = "+other)
	case LocalInferred:
		declareOther()
		before = append(before, nm.declared+" := "+other)
	case LocalLiteral:
		before = append(before, strings.Replace(function(nm.declared, params, dresult, constant), nm.declared+": (", nm.declared+" := fn(", 1))
	case LocalScalar:
		before = append(before, nm.declared+": u32 = 7")
	case ParamFunction:
		declareOther()
		wrap(nm.declared+": ("+ptypes+") -> "+dresult, other)
	case ParamScalar:
		wrap(nm.declared+": u32", "7")
	case ArmFunction:
		declareOther()
		t.own = append(t.own, "Holder"+id+": type = Empty"+id+" | Has"+id+": ("+ptypes+") -> "+dresult)
		wrap("h"+id+": Holder"+id, ".Has"+id+"("+other+")")
		arm = "h" + id + " ? .Has" + id + "(" + nm.declared + ") => %s | .Empty" + id + " => %s"
	case ArmScalar:
		t.own = append(t.own, "Scalar"+id+": type = No"+id+" | Yes"+id+": u32")
		wrap("h"+id+": Scalar"+id, ".Yes"+id+"(7)")
		arm = "h" + id + " ? .Yes" + id + "(" + nm.declared + ") => %s | .No" + id + " => %s"
	case BodyFunction:
		before = append(before, function(nm.declared, params, dresult, constant))
	case GlobalFunction:
		declareOther()
		t.shared = append(t.shared, nm.declared+": ("+ptypes+") -> "+dresult+" = "+other)
	case GlobalScalar:
		t.shared = append(t.shared, nm.declared+": u32 = 7")
	case PackageFn:
		t.shared = append(t.shared, function(nm.declared, params, dresult, constant))
	case GenericFn:
		// The first parameter's type is the function's type parameter.
		generalized := params
		if colon := strings.Index(generalized, ": "); colon >= 0 {
			rest := ""
			if comma := strings.Index(generalized, ", "); comma >= 0 {
				rest = generalized[comma:]
			}
			generalized = generalized[:colon] + ": T" + rest
		}
		t.shared = append(t.shared, strings.Replace(function(nm.declared, generalized, dresult, constant), nm.declared+": (", nm.declared+"[T]: (", 1))
	case ExternFn:
		t.shared = append(t.shared, nm.declared+": (x: c.Int): c.Int = c.extern(\"abs\")")
	case TypeRecord:
		t.shared = append(t.shared, nm.declared+": type = struct { a: u32 }")
	case TypeSum:
		t.shared = append(t.shared, nm.declared+": type = First"+capitalized(nm.declared)+" | Second"+capitalized(nm.declared))
	case TypeAlias:
		t.shared = append(t.shared, nm.declared+": type = "+refinementBase(s.Name))
	case Refinement, RefinementTrap:
		t.shared = append(t.shared, nm.declared+": type = "+refinementBase(s.Name)+" where value > 5")
	case Module:
		t.shared = append(t.shared, "module "+nm.declared+" {\n  pub keep: (v: u32): u32 = v\n}")
	case TypeParameter:
		t.own = append(t.own, "given"+id+": u64 = 1")
		wrap("w"+id+": "+nm.declared, "given"+id)
		generic = "[" + nm.declared + "]"
	case Method:
		t.own = append(t.own, "Receiver"+id+": type = Near"+id+" | Far"+id)
		if strings.HasPrefix(constant, "{") {
			t.own = append(t.own, "fn (m: Receiver"+id+") "+nm.declared+"("+params+") -> "+dresult+" "+constant)
		} else {
			t.own = append(t.own, "fn (m: Receiver"+id+") "+nm.declared+"("+params+") -> "+dresult+" { "+constant+" }")
		}
	case Field:
		t.own = append(t.own, "Record"+id+": type = struct { "+nm.declared+": u32, rest: u32 }")
		before = append(before, "f"+id+": Record"+id+" = Record"+id+" { "+nm.declared+": 7, rest: 8 }")
	case Variant:
		t.own = append(t.own, "Sum"+id+": type = "+nm.declared+": u32 | Rest"+id)
	}

	if arm != "" {
		otherwise := "3"
		if tail {
			otherwise = numbered(n, s.constant)[0]
		}
		t.own = append(t.own, inner+": ("+innerParams+"): "+rowResult+" = "+fmt.Sprintf(arm, body(before...), otherwise))
	} else {
		t.own = append(t.own, inner+generic+": ("+innerParams+"): "+rowResult+" "+body(before...))
	}
	if inner != holder {
		t.own = append(t.own, holder+": (): "+rowResult+" = "+inner+"("+innerArgs+")")
	}
	if tail {
		t.own = append(t.own, class, "row"+id+": (): i32 = class"+id+"(tail"+id+"())")
	}
	t.own = append(t.own,
		"builtin"+id+": theorem () { row"+id+"() == 1 }",
		"declared"+id+": theorem () { row"+id+"() == 2 }")
	return t
}

// Twin is a spelling no program of the table writes.
const Twin = "zq9"

// Reading names the three texts of a row.
type Reading int

// The row as the table has it; the same program with the declaration under
// a name of its own, where the call can only be the builtin's; and the
// same program with the declaration and the callee both under that name,
// where the call can only be the declaration's.
const (
	AsWritten Reading = iota
	BuiltinTwin
	DeclaredTwin
)

func (r Row) names(reading Reading) names {
	name := r.Spelling.Name
	switch reading {
	case BuiltinTwin:
		return names{declared: Twin, called: name}
	case DeclaredTwin:
		return names{declared: Twin, called: Twin}
	}
	return names{declared: name, called: name}
}

// Alone and Together are what the main of a program adds to its result,
// so that no result is an exit status a command gives for its own failure:
// a program of one row returns Alone plus what the row gives, 41, 42 or 43,
// and a program of several Together plus the number of rows that did not
// give the value expected of them, up to 20.
const (
	Alone    = 40
	Together = 50
)

// Source is the program of one row alone, in one of its three readings.
// Its main returns Alone plus what the row's function returns.
func (r Row) Source(reading Reading) string {
	t := r.render(0, r.names(reading))
	return program(append(prelude([]Row{r}), append(t.shared, t.own...)...), fmt.Sprintf("main: (): i32 = row0() + %d", Alone))
}

// prelude is what the checked forms are made of
// (docs/spec/20-types.md section 11.1): the program's Result and Overflow.
func prelude(rows []Row) []string {
	for _, row := range rows {
		if strings.Contains(row.Spelling.result, "Result[") {
			return []string{"Result[T, E]: type = Ok: T | Err: E", "Overflow: type = | Overflow"}
		}
	}
	return nil
}

func program(declarations []string, main string) string {
	return strings.Join(declarations, "\n\n") + "\n\n" + main + "\n"
}

// Program is the program of several rows: each row's function, its two
// theorems, and a main that returns Together plus how many rows did not
// give the value expected of them. The rows that share a declaration of
// the package must share its text: Compatible says whether a row may join
// the others.
func Program(rows []Row, expected []int) string {
	declarations := prelude(rows)
	seen := map[string]bool{}
	for i, row := range rows {
		t := row.render(i, row.names(AsWritten))
		for _, shared := range t.shared {
			if !seen[shared] {
				seen[shared] = true
				declarations = append(declarations, shared)
			}
		}
		declarations = append(declarations, t.own...)
	}
	var main strings.Builder
	main.WriteString("main: (): i32 {\n  bad: i32 = 0\n")
	for i := range rows {
		fmt.Fprintf(&main, "  bad = bad + (row%d() == %d ? 0 | 1)\n", i, expected[i])
	}
	fmt.Fprintf(&main, "  bad > 20 ? %d | bad + %d\n}", Together+20, Together)
	return program(declarations, main.String())
}

// Compatible reports whether row may stand in one program with the others:
// a declaration of the package under one name has one text, and a row that
// reads the builtin of a name needs the name free at the top.
func Compatible(rows []Row, row Row) bool {
	key := row.SharedKey()
	own := strings.Join(row.render(0, row.names(AsWritten)).shared, "\n")
	for _, other := range rows {
		otherKey := other.SharedKey()
		switch {
		case key == "" && otherKey == "":
		case key == "" || otherKey == "":
			// One declares a name at the top and the other declares
			// nothing there: the second must not read the first's.
			return false
		case key != otherKey:
			return false
		case strings.Join(other.render(0, other.names(AsWritten)).shared, "\n") != own:
			return false
		}
	}
	return true
}

// everyPosition names, for the three families whose names are made by a
// grammar, the spellings that stand in every position. The other names of
// those families stand in one: the checker and the emitter read each by
// the grammar, so one position holds the name to it, and the positions
// are held by these.
var everyPosition = map[string]bool{
	"u8_trunc_u32": true, "u8_checked_u32": true, "u8_saturating_u32": true, "u32_bits_i32": true,
	"f32_round_f64": true, "u8_trunc_f32": true, "f16_round_f32": true, "u32_bits_f32": true,
	"u32_checked_add": true, "u32_saturating_add": true, "u32_trapping_add": true, "i8_saturating_mul": true,
	"atomic_load_seq_cst": true, "atomic_store_seq_cst": true, "atomic_fetch_add_seq_cst": true,
	"atomic_exchange_relaxed": true, "atomic_compare_exchange_seq_cst_seq_cst": true, "atomic_fence_seq_cst": true,
}

// Rows lists every row of the table: each spelling under each kind of
// declaration in each position that exists for the two.
func Rows() []Row {
	var rows []Row
	for _, spelling := range Spellings() {
		positions := Positions()
		switch spelling.Family {
		case "conversion", "arithmetic", "atomic":
			if !everyPosition[spelling.Name] {
				positions = []Position{Operand, Statement}
				if !spelling.unit {
					positions = positions[:1]
				}
			}
		}
		for _, kind := range Kinds() {
			for _, position := range positions {
				row := Row{Spelling: spelling, Kind: kind, Position: position}
				if row.Applies() {
					rows = append(rows, row)
				}
			}
		}
	}
	return rows
}

// Families lists the families of the spellings, sorted.
func Families() []string {
	seen := map[string]bool{}
	var families []string
	for _, spelling := range Spellings() {
		if !seen[spelling.Family] {
			seen[spelling.Family] = true
			families = append(families, spelling.Family)
		}
	}
	sort.Strings(families)
	return families
}
