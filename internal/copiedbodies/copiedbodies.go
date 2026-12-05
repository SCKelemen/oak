// Package copiedbodies generates programs in which a small function
// declares something in its body, and what it declares reaches the
// function that calls it: each beside the same program with the
// declaration at package level.
//
// A build copies the body of a private leaf helper into its callers
// before the program is specialized (the source inliner,
// docs/spec/90-backend.md section 12), and `oak vet` reads the program as
// it is written. What the helper's body declares is copied with it: a
// function, a generic function. A declaration that is copied stands in
// another body, and what the checker and the analyses after it say of a
// declaration depends on the body it stands in: an instance of a generic
// function that names the function around it is a function of that body
// (docs/spec/20-types.md section 11.2), and a call cycle through a
// function of a body is not lowered (docs/spec/85-discipline.md section
// 2). So a build must say of each of these programs what `oak vet` says
// of it, and give the value its control gives.
//
// A program is named by what the helper `f` declares, how the declared
// thing `g` reaches the function that calls `f`, what kind of function
// that caller is, and where `g` is declared. The oracle of a program
// with `g` in the body of `f` is its control: the same program with `g`
// at package level, where `f` calls a function of the package and is no
// leaf, so nothing is copied.
package copiedbodies

import (
	"fmt"
	"strings"
)

// What the helper declares.
const (
	// DeclaredFunction is a function that is not generic.
	DeclaredFunction = "function"
	// DeclaredGeneric is a generic function without a constraint.
	DeclaredGeneric = "generic"
	// DeclaredConstrained is a generic function with a constraint.
	DeclaredConstrained = "constrained"
	// DeclaredLiteral is a function literal bound to a local.
	DeclaredLiteral = "literal"
	// DeclaredType is a sum type with a method, which is how a type of
	// a body calls anything.
	DeclaredType = "type"
)

// How the declared thing reaches the function that calls the helper.
const (
	// ReachNone does not reach it: the declared thing calls nothing, and
	// main calls the helper's caller.
	ReachNone = "none"
	// ReachCall calls it outside tail position.
	ReachCall = "call"
	// ReachTail calls it as its last action.
	ReachTail = "tail"
	// ReachThird calls a function of the package that calls it.
	ReachThird = "third"
	// ReachValue is handed it as a function value and calls the value.
	ReachValue = "value"
	// ReachCycle calls into a cycle of two functions of the package,
	// one of which calls it.
	ReachCycle = "cycle"
)

// The function that calls the helper.
const (
	// CallerPackage is a function of the package.
	CallerPackage = "package-function"
	// CallerMethod is a method of a sum type.
	CallerMethod = "method"
	// CallerBody is a function declared in the body of a function of
	// the package, which is the one the declared thing can name.
	CallerBody = "body-function"
	// CallerGeneric is a generic function without a constraint, which
	// is checked as its instances only.
	CallerGeneric = "generic-function"
	// CallerConstrained is a generic function with a constraint, which
	// is checked where it is declared as well.
	CallerConstrained = "constrained-function"
)

// Where the declared thing stands.
const (
	// PlaceBody declares it in the body of the helper.
	PlaceBody = "body"
	// PlacePackage declares it at package level: the control.
	PlacePackage = "package"
)

// Declared, Reaches and Callers are the values of the three dimensions,
// in the order the programs are generated.
var (
	Declared = []string{DeclaredFunction, DeclaredGeneric, DeclaredConstrained, DeclaredLiteral, DeclaredType}
	Reaches  = []string{ReachNone, ReachCall, ReachTail, ReachThird, ReachValue, ReachCycle}
	Callers  = []string{CallerPackage, CallerMethod, CallerBody, CallerGeneric, CallerConstrained}
)

// Program is one generated program.
type Program struct {
	// Name is Declared, Reach, Caller and Place joined by dots.
	Name                           string
	Declared, Reach, Caller, Place string
	// Control names the program this one must agree with on every
	// command: the same program with the declaration at package level. A
	// control names itself.
	Control string
	// Source is the program's one file.
	Source string
	// Value is what main returns where the program builds and its
	// recursion is one the lanes run in bounded stack.
	Value int
	// Depth is the number of steps main's recursion takes, and Small the
	// number the theorem's takes: a lane that keeps a frame for each step
	// of Depth has no stack left, where the cycle is one a build lowers.
	Depth, Small int
	// Entry is a call of the program's function that takes Small steps,
	// and Result what it gives: what an interpreter is asked for.
	Entry  string
	Result int
	// Theorem is the name of the program's theorem, which holds.
	Theorem string
}

// deep and shallow are the depths of main's recursion: deep where every
// call of the cycle is a tail call, so a lane that lowers the cycle runs
// it in one frame and one that does not runs out of stack; shallow where
// a call of the cycle keeps its frame.
const (
	deep    = 5000000
	shallow = 40
	small   = 3
)

// shape is what one program is made of.
type shape struct {
	declared, reach, caller string
	local                   bool
}

// method says that the caller is a method: its receiver is handed along,
// since a method is reached only through one.
func (s shape) method() bool { return s.caller == CallerMethod }

// receiverParameter and receiverArgument are the receiver in a parameter
// list and in an argument list, each with its separator, and nothing
// where the caller is no method.
func (s shape) receiverParameter(name string) string {
	if s.method() {
		return name + ": Mode, "
	}
	return ""
}

func (s shape) receiverArgument(name string) string {
	if s.method() {
		return name + ", "
	}
	return ""
}

// signature is the parameters and the result of every function of the
// package in the cycle, so that the functions of a cycle of tail calls
// share one loop (docs/spec/85-discipline.md section 2).
func (s shape) signature() string {
	return "(" + s.receiverParameter("s") + "p: Has, n: u32, acc: u32): u32"
}

// functionType is the type of a value that holds one of them.
func (s shape) functionType() string {
	if s.method() {
		return "(Mode, Has, u32, u32) -> u32"
	}
	return "(Has, u32, u32) -> u32"
}

// callOfCaller is a call of the function that calls the helper, as the
// function with the receiver named receiver writes it.
func (s shape) callOfCaller(receiver, first, steps, total string) string {
	switch s.caller {
	case CallerMethod:
		return fmt.Sprintf("%s.h(%s, %s, %s)", receiver, first, steps, total)
	case CallerBody:
		return fmt.Sprintf("outer(%s, %s, %s)", first, steps, total)
	}
	return fmt.Sprintf("h(%s, %s, %s)", first, steps, total)
}

// callerAsValue names the function that calls the helper where a value
// stands. A method is no value, so a function of the package that calls
// it stands for it.
func (s shape) callerAsValue() string {
	switch s.caller {
	case CallerMethod:
		return "through"
	case CallerBody:
		return "outer"
	}
	return "h"
}

// callerDeclaration is the function that calls the helper.
func (s shape) callerDeclaration() []string {
	switch s.caller {
	case CallerMethod:
		return []string{"fn (s: Mode) h(p: Has, n: u32, acc: u32): u32 = f(s, p, n, acc + 1)"}
	case CallerBody:
		return []string{
			"outer: (p: Has, n: u32, acc: u32): u32 {",
			"  h: (p2: Has, n2: u32, acc2: u32): u32 = f(p2, n2, acc2 + 1)",
			"  h(p, n, acc)",
			"}",
		}
	case CallerGeneric:
		return []string{"h[U]: (p: U, n: u32, acc: u32): u32 = f(p, n, acc + 1)"}
	case CallerConstrained:
		return []string{
			"h[U: Shape]: (p: U, n: u32, acc: u32): u32 {",
			"  b: Has = Has { v: p.v }",
			"  f(b, n, acc + 1)",
			"}",
		}
	}
	return []string{"h: (p: Has, n: u32, acc: u32): u32 = f(p, n, acc + 1)"}
}

// between are the functions of the package that stand between the
// declared thing and the function that calls the helper.
func (s shape) between() []string {
	var lines []string
	switch s.reach {
	case ReachThird:
		lines = append(lines, "k: "+s.signature()+" = "+s.callOfCaller("s", "p", "n", "acc"))
	case ReachCycle:
		lines = append(lines,
			"k1: "+s.signature()+" = k2("+s.receiverArgument("s")+"p, n, acc)",
			"k2: "+s.signature()+" = n % 2 == 1 ? k1("+s.receiverArgument("s")+"p, n - 1, acc + 1) | "+s.callOfCaller("s", "p", "n", "acc"),
		)
	case ReachValue:
		if s.method() {
			lines = append(lines, "through: "+s.signature()+" = s.h(p, n, acc)")
		}
	}
	return lines
}

// parameters are the parameters of the declared thing: the function
// value it is handed, where it is handed one; the receiver, where the
// caller is a method; and the three of every function of the cycle, the
// first of them of the type first.
func (s shape) parameters(first string) string {
	var b strings.Builder
	if s.reach == ReachValue {
		b.WriteString("via: " + s.functionType() + ", ")
	}
	b.WriteString(s.receiverParameter("r"))
	b.WriteString("q: " + first + ", m: u32, total: u32")
	return b.String()
}

// body is the body of the declared thing: it gives total when no step
// is left, and reaches the function that calls the helper with one step
// fewer.
func (s shape) body() string {
	receiver := s.receiverArgument("r")
	next := ""
	switch s.reach {
	case ReachNone:
		return "total + m"
	case ReachCall:
		next = "u32(1) + " + s.callOfCaller("r", "Has { v: 0 }", "m - 1", "total")
	case ReachTail:
		next = s.callOfCaller("r", "Has { v: 0 }", "m - 1", "total")
	case ReachThird:
		next = "k(" + receiver + "Has { v: 0 }, m - 1, total)"
	case ReachValue:
		next = "via(" + receiver + "Has { v: 0 }, m - 1, total)"
	case ReachCycle:
		next = "k1(" + receiver + "Has { v: 0 }, m - 1, total)"
	}
	return "m == 0 ? total | " + next
}

// declaration is the declaration of g, and call the callee of a call of
// it.
func (s shape) declaration(indent string) (lines []string, call string) {
	body := s.body()
	switch s.declared {
	case DeclaredGeneric:
		return []string{indent + "g[T]: (" + s.parameters("T") + "): u32 = " + body}, "g"
	case DeclaredConstrained:
		return []string{indent + "g[T: Shape]: (" + s.parameters("T") + "): u32 = " + body}, "g"
	case DeclaredLiteral:
		// A binding of the package that holds a literal is no constant
		// initializer for the compiled lanes (docs/spec/90-backend.md
		// section 5b), so the control of a literal is the function.
		if s.local {
			return []string{indent + "g := fn(" + s.parameters("Has") + "): u32 = " + body}, "g"
		}
	case DeclaredType:
		return []string{
			indent + "Step: type = Go | Stop",
			indent + "fn (st: Step) g(" + s.parameters("Has") + "): u32 = " + body,
		}, "Step.Go.g"
	}
	return []string{indent + "g: (" + s.parameters("Has") + "): u32 = " + body}, "g"
}

// entry is a call of the helper that takes steps steps. Where the
// declared thing does not reach the helper's caller, nothing else calls
// that caller, so the entry is a call of it. The counts are written at
// their type: a method call does not give a literal its parameter's.
func (s shape) entry(steps int) string {
	count := fmt.Sprintf("u32(%d)", steps)
	if s.reach == ReachNone {
		return s.callOfCaller("Mode.On", "Has { v: 0 }", count, "u32(0)")
	}
	receiver := ""
	if s.method() {
		receiver = "Mode.On, "
	}
	return fmt.Sprintf("f(%sHas { v: 0 }, %s, u32(0))", receiver, count)
}

// result is what the entry gives after steps steps: one for each step
// in the caller, and one more for each where the declared thing adds it
// after the call. Where nothing recurs, the caller adds one and the
// declared thing the steps.
func (s shape) result(steps int) int {
	switch s.reach {
	case ReachNone:
		return steps + 1
	case ReachCall:
		return 2 * steps
	}
	return steps
}

func (s shape) depth() int {
	switch s.reach {
	case ReachNone, ReachCall:
		return shallow
	}
	return deep
}

func (s shape) name() string {
	place := PlacePackage
	if s.local {
		place = PlaceBody
	}
	return strings.Join([]string{s.declared, s.reach, s.caller, place}, ".")
}

func (s shape) source() string {
	lines := []string{
		"Shape: type = { v: u32 }",
		"Has: type = struct { v: u32 }",
	}
	if s.method() {
		lines = append(lines, "Mode: type = On | Off")
	}
	lines = append(lines, s.callerDeclaration()...)
	lines = append(lines, s.between()...)
	declaration, callee := s.declaration("")
	if !s.local {
		lines = append(lines, declaration...)
	}
	lines = append(lines, "f: "+s.signature()+" {")
	if s.local {
		local, _ := s.declaration("  ")
		lines = append(lines, local...)
	}
	arguments := s.receiverArgument("s") + "p, n, acc"
	if s.reach == ReachValue {
		arguments = s.callerAsValue() + ", " + arguments
	}
	lines = append(lines,
		"  "+callee+"("+arguments+")",
		"}",
		"check: (): u32 = "+s.entry(small),
		fmt.Sprintf("holds: theorem () { check() == u32(%d) }", s.result(small)),
		fmt.Sprintf("main: (): i32 = %s == u32(%d) ? 42 | 1", s.entry(s.depth()), s.result(s.depth())),
	)
	return strings.Join(lines, "\n") + "\n"
}

func (s shape) program() Program {
	control := s
	control.local = false
	return Program{
		Name:     s.name(),
		Declared: s.declared,
		Reach:    s.reach,
		Caller:   s.caller,
		Place:    map[bool]string{true: PlaceBody, false: PlacePackage}[s.local],
		Control:  control.name(),
		Source:   s.source(),
		Value:    42,
		Depth:    s.depth(),
		Small:    small,
		Entry:    "check()",
		Result:   s.result(small),
		Theorem:  "holds",
	}
}

// Programs returns every program: each thing a helper declares, reaching
// the helper's caller each way, for each kind of caller, in the body and
// at package level.
func Programs() []Program {
	var programs []Program
	for _, declared := range Declared {
		for _, reach := range Reaches {
			for _, caller := range Callers {
				for _, local := range []bool{true, false} {
					programs = append(programs, shape{declared: declared, reach: reach, caller: caller, local: local}.program())
				}
			}
		}
	}
	return programs
}
