// Package ruledout generates programs with an arm that the pattern
// analysis rules out, each beside the same program with the arm's body in
// an arm the analysis keeps.
//
// An arm of a match is ruled out when earlier arms cover every value its
// pattern matches (OAK-T0202), or when the scrutinee's refinement makes
// the pattern impossible (OAK-T0203): an enclosing arm has narrowed the
// scrutinee to another constructor, or the scrutinee is an instance of an
// indexed sum type that excludes the variant
// (docs/spec/35-pattern-analysis.md sections 4 and 5,
// docs/spec/30-adts-patterns.md section 9.1). Such an arm is semantically
// never and its type stays out of the join. What stands in it is still an
// expression of the program, and every lane writes it: it is checked as
// any other arm's.
//
// Each program holds one body in one place. A body is refused where it
// is checked, with one code, or it is well typed and gives a value; the
// oracle of a program is its control, the same body in an arm the
// analysis keeps. A well-typed body names the form the emitted C has for
// it when the checker has read it, so a program whose arm was left
// unread, or whose body an earlier pass took apart, does not pass for one
// that was checked.
package ruledout

import (
	"fmt"
	"strings"
)

// The places a body stands in.
const (
	// PlaceChecked is the control: an arm the analysis keeps. Its body
	// runs.
	PlaceChecked = "checked"
	// PlaceNarrowed is an arm for another constructor than the one an
	// enclosing arm narrowed the scrutinee to.
	PlaceNarrowed = "narrowed"
	// PlaceBinder is PlaceNarrowed with a payload: the body reads the
	// binder of the arm that is ruled out.
	PlaceBinder = "binder"
	// PlaceCovered is an arm that the arms before it cover.
	PlaceCovered = "covered"
	// PlaceExcluded is an arm for a variant that the scrutinee's instance
	// of an indexed sum type excludes.
	PlaceExcluded = "excluded"
)

// place is the function a body stands in.
type place struct {
	name string
	// warning is the code the analysis reports the arm with; none for
	// the control.
	warning string
	// types are the declarations the function needs.
	types string
	// function is the declaration of f, with the effects clause and the
	// body where the two verbs stand.
	function string
	// kept is the argument list that reaches an arm the analysis keeps,
	// for which f gives 42, and body the one that reaches the body in
	// the control.
	kept, body string
}

const opt = "Opt: type = None | Some: u32\n"

var places = []place{
	{name: PlaceChecked, types: opt,
		function: "f: (o: Opt, k: u32): u32 %s= o ? .Some(j) => j + 2 | .None => %s",
		kept:     ".Some(40), 40", body: ".None, 40"},
	{name: PlaceNarrowed, warning: "OAK-T0203", types: opt,
		function: "f: (o: Opt, k: u32): u32 %s= o ? .Some(i) => (o ? .Some(j) => j + 2 | .None => %s) | .None => u32(7)",
		kept:     ".Some(40), 40"},
	{name: PlaceBinder, warning: "OAK-T0203", types: "Two: type = A: u32 | B: u32\n",
		function: "f: (o: Two, n: u32): u32 %s= o ? .A(i) => (o ? .A(j) => j + 2 | .B(k) => %s) | .B(i) => i + n",
		kept:     ".A(40), 40"},
	{name: PlaceCovered, warning: "OAK-T0202", types: opt,
		function: "f: (o: Opt, k: u32): u32 %s= o ? .Some(j) => j + 2 | .None => u32(7) | .None => %s",
		kept:     ".Some(40), 40"},
	{name: PlaceExcluded, warning: "OAK-T0203",
		types:    "Expr[T]: type =\n  | Int: u32   => Expr[u32]\n  | Flag: Bool => Expr[Bool]\n  | Id: T      => Expr[T]\n",
		function: "f: (e: Expr[u32], k: u32): u32 %s= e ? .Int(j) => j + 2 | .Id(j) => j | .Flag(flag) => %s",
		kept:     ".Int(40), 40"},
}

// body is one expression of type u32 that reads k, a u32.
type body struct {
	name, about string
	// prelude declares what the expression names.
	prelude string
	// effects is the clause f declares, with a space after it.
	effects string
	text    string
	// refused is the code the expression is refused with where it is
	// checked. A body without one is well typed: value is what it gives
	// for k = 40, and holds is text the C emitted for f holds once the
	// checker has read the expression.
	refused string
	value   int
	holds   string
}

// steps declares its effects, so the source inliner leaves every call of
// it a call (compiler/inline.go).
const steps = "steps: (n: u32): u32 effects { } = n + 2\n"

const result = "Result[A, E]: type = | Ok: A | Err: E\nhalf: (n: u32): Result[u32, u32] = n % u32(2) == u32(0) ? .Ok(n / u32(2)) | .Err(n)\n"

var bodies = []body{
	// What is an error in any arm.
	{name: "undeclared", about: "a name that nothing declares", refused: "OAK-T1001",
		text: "nothing_declares_this(k) + 2"},
	{name: "arity", about: "a call with an argument too many", refused: "OAK-T1201", prelude: steps,
		text: "steps(k, k)"},
	{name: "operands", about: "an operator between a u32 and a string", refused: "OAK-T1103",
		text: `k + "text"`},
	{name: "wider", about: "a u64 where the match gives a u32", refused: "OAK-T1101",
		text: "u64(k)"},
	{name: "view-store", about: "a store through a read-only view", refused: "OAK-T0000",
		text: "{ a: [4]u8 = [4]u8{ 1, 2, 3, 4 }; v: []u8 = view(&a); v[0] = 77; u32(a[0]) + k }"},
	{name: "span", about: "a view handed to a parameter that is a span", refused: "OAK-T1101",
		prelude: "poke: (s: [*]u8): u32 {\n  s[0] = 77\n  u32(s[0])\n}\n",
		text:    "{ a: [4]u8 = [4]u8{ 1, 2, 3, 4 }; v: []u8 = view(&a); poke(v) + k }"},
	{name: "non-exhaustive", about: "a match that is not exhaustive", refused: "OAK-T0201",
		text: "(k ? 1 => u32(3))"},
	{name: "try", about: "a try in a function that does not propagate", refused: "OAK-M0401", prelude: result,
		text: "{ q: u32 = try half(k); q }"},
	{name: "effect", about: "an effect the function declares it does not have", refused: "OAK-E0107", effects: "effects { } ",
		text: "{ arm64.dmb_ishld(); k }"},
	{name: "borrow", about: "a view of a block's local as the block's value", refused: "OAK-B0109",
		text: "{ s: []u8 = (k > 1 ? { a: [4]u8 = [4]u8{ 1, 2, 3, 4 }; view(&a) } | { b: [4]u8 = [4]u8{ 5, 6, 7, 8 }; view(&b) }); u32(s[1]) + k }"},
	// What is well typed, and written by the checker's records.
	{name: "call", about: "a call of a function of the package", prelude: steps, value: 42, holds: "oak_steps(",
		text: "steps(k)"},
	{name: "divide", about: "a division, which traps on a zero divisor", value: 8, holds: "oak_div_u32(",
		text: "k / (k - 35)"},
	{name: "remainder", about: "a remainder, which traps on a zero divisor", value: 5, holds: "oak_rem_u32(",
		text: "k % (k - 33)"},
	{name: "signed", about: "a signed sum, which wraps", value: 42, holds: "oak_add_i32(",
		text: "u32_bits_i32(i32_bits_u32(k) + i32(2))"},
	{name: "shift", about: "a shift, which traps past the width", value: 80, holds: "oak_shl_u32(",
		text: "k << (k - 39)"},
	{name: "generic", about: "a call of a generic function", prelude: "same[T]: (x: T): T = x\n", value: 42, holds: "same_u32(",
		text: "same(k) + 2"},
	{name: "library", about: "a member of a library", value: 42, holds: "oak_arm64_rev32(",
		text: "arm64.rev32(arm64.rev32(k)) + 2"},
	{name: "refinement", about: "the construction of a refinement", prelude: "Above: type = u32 where value > 5\n", value: 40, holds: "oak_refine_oak_Above(",
		text: "u32(Above(k))"},
	{name: "length", about: "the length of an array", value: 42, holds: "oak_add_u32( 4, k )",
		text: "{ a: [4]u8 = [4]u8{ 1, 2, 3, 4 }; len(a) + k - 2 }"},
	{name: "local", about: "a binding whose type is inferred", value: 82, holds: "oak_mul_u32(",
		text: "{ x := k + 1; x * 2 }"},
}

// Theorem is a claim a program makes about f, and whether it holds.
type Theorem struct {
	Name  string `json:"name"`
	Holds bool   `json:"holds"`
}

// Program is one generated program.
type Program struct {
	// Name is the body and the place, with a dot between them.
	Name, Body, About, Place string
	Source                   string
	// Control names the program with the same body in an arm the
	// analysis keeps. A control names itself.
	Control string
	// Warning is the code the analysis reports the arm with; none for a
	// control.
	Warning string
	// Refused is the code the body is refused with where it is checked;
	// none for a body that is well typed.
	Refused string
	// Value is the exit status of the program where it builds: what the
	// body gives in a control, and 42 where the arm is ruled out.
	Value int
	// Holds is text the C emitted for f holds once the checker has read
	// the body; none where the body has no form of its own.
	Holds    string
	Theorems []Theorem
}

// Programs returns every body in every place.
func Programs() []Program {
	var programs []Program
	for _, b := range bodies {
		for _, at := range places {
			p := Program{
				Name: b.name + "." + at.name, Body: b.name, About: b.about, Place: at.name,
				Control: b.name + "." + PlaceChecked, Warning: at.warning, Refused: b.refused, Value: 42, Holds: b.holds,
			}
			var source strings.Builder
			source.WriteString(b.prelude)
			source.WriteString(at.types)
			fmt.Fprintf(&source, at.function+"\n", b.effects, b.text)
			fmt.Fprintf(&source, "gives: theorem () { f(%s) == 42 }\n", at.kept)
			fmt.Fprintf(&source, "fails: theorem () { f(%s) == 43 }\n", at.kept)
			p.Theorems = []Theorem{{Name: "gives", Holds: true}, {Name: "fails", Holds: false}}
			reached := at.kept
			if at.name == PlaceChecked {
				reached = at.body
				p.Value = b.value
				if b.refused == "" {
					fmt.Fprintf(&source, "runs: theorem () { f(%s) == %d }\n", at.body, b.value)
					p.Theorems = append(p.Theorems, Theorem{Name: "runs", Holds: true})
				}
			}
			fmt.Fprintf(&source, "main: (): i32 = i32(u8_trunc_u32(f(%s)))\n", reached)
			p.Source = source.String()
			programs = append(programs, p)
		}
	}
	return programs
}
