// Package valueargs generates the programs that hold one rule of the type
// system (docs/spec/20-types.md section 11.0): a value parameter is
// declared with an integer kind, and an argument for it is an integer
// constant within that kind, wherever the argument is given.
//
// A generic function asked its kind at a call. A generic type did not ask
// at all: `Buf[N: u8]` applied as `Buf[300]` was a type whose size is 300.
// The name of a generic function as a value did not ask either, so a
// function over `Buf[N]` with `N: u8` read 300 through it. And the call's
// own question was put to the low 64 bits of the literal, read as signed:
// a literal of 2^63 and above was its two's complement, which a signed
// kind takes and `u64` refuses.
//
// A row is one program: a place where an argument is given, the kind of
// the parameter that takes it, and a value. Where the value fits the kind
// the program is accepted and its main gives 42, which says that the
// parameter was read as the number the program wrote. Where it does not
// fit, the program is refused where the argument is given, with the code
// and the words a call has (OAK-T1501).
package valueargs

import (
	"fmt"
	"math/big"
	"strings"
)

// Gives is what main returns in every row that is accepted.
const Gives = 42

// Kind is the kind of a value parameter with its bounds.
type Kind struct {
	Name     string
	Min, Max *big.Int
}

func bound(text string) *big.Int {
	value, ok := new(big.Int).SetString(text, 10)
	if !ok {
		panic("valueargs: " + text + " is no integer")
	}
	return value
}

// Kinds lists the fourteen kinds a value parameter is declared with
// (docs/spec/20-types.md section 11.0), in the order of the table. The
// widths of `int` and `uint`, and of `ptr` and `uptr`, are the target's
// (section 11): intBits and ptrBits, each 32 or 64.
func Kinds(intBits, ptrBits int) []Kind {
	unsigned := func(name string, bits int) Kind {
		max := new(big.Int).Lsh(big.NewInt(1), uint(bits))
		return Kind{Name: name, Min: big.NewInt(0), Max: max.Sub(max, big.NewInt(1))}
	}
	signed := func(name string, bits int) Kind {
		half := new(big.Int).Lsh(big.NewInt(1), uint(bits-1))
		return Kind{Name: name, Min: new(big.Int).Neg(half), Max: new(big.Int).Sub(half, big.NewInt(1))}
	}
	return []Kind{
		unsigned("u8", 8),
		unsigned("u16", 16),
		unsigned("u32", 32),
		unsigned("u64", 64),
		signed("i8", 8),
		signed("i16", 16),
		signed("i32", 32),
		signed("i64", 64),
		signed("int", intBits),
		unsigned("uint", intBits),
		signed("ptr", ptrBits),
		unsigned("uptr", ptrBits),
		unsigned("byte", 8),
		unsigned("rune", 32),
	}
}

// Fits reports whether value is within the kind.
func (k Kind) Fits(value *big.Int) bool {
	return value.Cmp(k.Min) >= 0 && value.Cmp(k.Max) <= 0
}

// Value is one argument: what it is among the values of the table, and the
// number.
type Value struct {
	What   string
	Number *big.Int
}

var (
	two63 = bound("9223372036854775808")
	two64 = bound("18446744073709551616")
)

// Values lists the arguments a kind is tried at: a value in range, zero,
// each bound, one past each bound, minus one, and the two ends of the
// literals above the signed 64-bit range. A number is listed once, under
// the first name it has.
func (k Kind) Values() []Value {
	one := big.NewInt(1)
	candidates := []Value{
		{"in range", big.NewInt(41)},
		{"zero", big.NewInt(0)},
		{"the low bound", k.Min},
		{"the high bound", k.Max},
		{"one past the high bound", new(big.Int).Add(k.Max, one)},
		{"one below the low bound", new(big.Int).Sub(k.Min, one)},
		{"minus one", big.NewInt(-1)},
		{"2^63", two63},
		{"2^64-1", new(big.Int).Sub(two64, one)},
	}
	var values []Value
	seen := map[string]bool{}
	for _, candidate := range candidates {
		if text := candidate.Number.String(); !seen[text] {
			seen[text] = true
			values = append(values, candidate)
		}
	}
	return values
}

// The groups of places.
const (
	// TypeApplication is an application of a generic type that gives its
	// value parameter the argument.
	TypeApplication = "type"
	// Call is a call of a generic function that gives its value parameter
	// the argument, written or inferred.
	Call = "call"
	// FunctionValue is the name of a generic function where a value
	// stands: the position's type gives the argument.
	FunctionValue = "value"
	// Refinement is an application of a generic refinement.
	Refinement = "refinement"
)

// Place is one place where a value parameter is given an argument.
type Place struct {
	// Name is the place's name in the table, and Group what gives the
	// argument there.
	Name, Group string
	// Source is the program, with {K} for the kind under test, {V} for
	// the argument as the program writes it, {H} for a kind that holds
	// the argument (the kind of every other value parameter the program
	// declares, and the type the program compares the parameter at), and
	// {E} for the argument as an expression of that type.
	Source string
	// Length says that the argument is also the length of an owned array
	// the program declares, so the place is tried at lengths a program
	// can hold on a stack.
	Length bool
	// Code is the code a refusal at this place has.
	Code string
	// CheckOnly says that no compiled lane takes the place, whatever the
	// argument (a type declared in a body, OAK-C0303; a method whose
	// receiver is no declared sum type, OAK-C0304): a check that
	// generates no code takes it, `oak prove` and a session, and the
	// place is tried as they try it (docs/spec/90-backend.md section 5b).
	CheckOnly bool
}

const (
	tagged = "Tag[N: {K}]: type = struct { x: u8 }\n"
	holder = "Tag[M: {H}]: type = struct { x: u8 }\n"
	under  = "Under[L: {K}]: type = u64 where value != L\n"
)

// Places lists the places of the table.
func Places() []Place {
	typed := func(name, source string) Place {
		return Place{Name: name, Group: TypeApplication, Source: tagged + source, Code: "OAK-T1501"}
	}
	called := func(name, source string, length bool) Place {
		return Place{Name: name, Group: Call, Source: source, Length: length, Code: "OAK-T1501"}
	}
	valued := func(name, source string, length bool) Place {
		return Place{Name: name, Group: FunctionValue, Source: source, Length: length, Code: "OAK-T1501"}
	}
	refined := func(name, source string) Place {
		return Place{Name: name, Group: Refinement, Source: under + source, Code: "OAK-T0602"}
	}
	lengthOf := "len_of[N: {K}]: (v: [N]u8): {H} = {H}(N)\n"
	tagOf := holder + "tag_of[N: {K}]: (t: Tag[N]): {H} = {H}(N)\n"
	return []Place{
		typed("a local", "tag_of[M: {H}]: (t: Tag[M]): {H} = M\nmain: (): i32 {\n  t: Tag[{V}]\n  tag_of(t) == {E} ? 42 | 7\n}\n"),
		typed("a local with a value", "main: (): i32 {\n  t: Tag[{V}] = Tag { x: 42 }\n  i32(t.x)\n}\n"),
		typed("a global", "g: Tag[{V}]\nmain: (): i32 = i32(g.x) + 42\n"),
		typed("a parameter", "read: (t: Tag[{V}]): u8 = t.x\nmain: (): i32 = 42\n"),
		typed("a result", "make: (): Tag[{V}] = Tag { x: 42 }\nmain: (): i32 = i32(make().x)\n"),
		typed("a field", "Holder: type = struct { t: Tag[{V}] }\nmain: (): i32 {\n  h: Holder\n  i32(h.t.x) + 42\n}\n"),
		typed("a payload", "Either: type =\n  | Left: Tag[{V}]\n  | Right\nmain: (): i32 {\n  e: Either = .Right\n  e ? | .Left(t) => i32(t.x) | .Right => 42\n}\n"),
		typed("an element of an array", "main: (): i32 {\n  ts: [2]Tag[{V}]\n  i32(ts[1].x) + 42\n}\n"),
		typed("an element of a view", "first: (ts: []Tag[{V}]): u8 = ts[0].x\nmain: (): i32 = 42\n"),
		typed("an element of a span", "first: (ts: [*]Tag[{V}]): u8 = ts[0].x\nmain: (): i32 = 42\n"),
		typed("size_of", "main: (): i32 = i32_bits_u32(size_of[Tag[{V}]]()) + 41\n"),
		typed("align_of", "main: (): i32 = i32_bits_u32(align_of[Tag[{V}]]()) + 41\n"),
		typed("offset_of", "main: (): i32 = i32_bits_u32(offset_of[Tag[{V}]](x)) + 42\n"),
		typed("an argument of another application", "Box[T]: type = struct { v: T }\nmain: (): i32 {\n  b: Box[Tag[{V}]]\n  i32(b.v.x) + 42\n}\n"),
		typed("handed on by a type", "Outer[M: {H}]: type = struct { inner: Tag[M] }\nmain: (): i32 {\n  o: Outer[{V}]\n  i32(o.inner.x) + 42\n}\n"),
		typed("handed on by a function", "size[M: {H}]: (): u32 = size_of[Tag[M]]()\nmain: (): i32 = i32_bits_u32(size[{V}]()) + 41\n"),
		typed("the target of an alias", "Named: type = Tag[{V}]\nmain: (): i32 = 42\n"),
		typed("a type argument of a call", "sz[T]: (): u32 = size_of[T]()\nmain: (): i32 = i32_bits_u32(sz[Tag[{V}]]()) + 41\n"),
		typed("a function type", "read: (t: Tag[{V}]): u8 = t.x\nmain: (): i32 {\n  f: (Tag[{V}]) -> u8 = read\n  42\n}\n"),
		typed("a parameter of a theorem", "holds: theorem (t: Tag[{V}]) { t.x == t.x }\nmain: (): i32 = 42\n"),
		typed("a parameter of a function literal", "main: (): i32 {\n  f := fn(t: Tag[{V}]): u8 = t.x\n  42\n}\n"),
		{Name: "a type declared in a body", Group: TypeApplication, Code: "OAK-T1501", CheckOnly: true,
			Source: "main: (): i32 {\n  Tag[N: {K}]: type = struct { x: u8 }\n  t: Tag[{V}] = Tag { x: 42 }\n  i32(t.x)\n}\n"},
		{Name: "the receiver of a method", Group: TypeApplication, Code: "OAK-T1501", CheckOnly: true,
			Source: tagged + "fn (t: Tag[{V}]) get() -> u8 = t.x\nmain: (): i32 = 42\n"},

		called("a call", "count[N: {K}]: (): {H} = {H}(N)\nmain: (): i32 = count[{V}]() == {E} ? 42 | 7\n", false),
		called("a call, returned at the kind", "count[N: {K}]: (): {K} = N\nmain: (): i32 {\n  n := count[{V}]()\n  42\n}\n", false),
		called("a call, from a length", lengthOf+"main: (): i32 {\n  a: [{V}]u8\n  len_of(a) == {E} ? 42 | 7\n}\n", true),
		called("a call, from an instance", tagOf+"main: (): i32 {\n  t: Tag[{V}]\n  tag_of(t) == {E} ? 42 | 7\n}\n", false),
		called("a call, handed on by a function", "count[N: {K}]: (): {H} = {H}(N)\nouter[M: {H}]: (): {H} = count[M]()\nmain: (): i32 = outer[{V}]() == {E} ? 42 | 7\n", false),
		called("a call after a dot", tagOf+"main: (): i32 {\n  t: Tag[{V}]\n  t.tag_of() == {E} ? 42 | 7\n}\n", false),
		called("a call in a pipeline", tagOf+"main: (): i32 {\n  t: Tag[{V}]\n  n: {H} = t |> tag_of\n  n == {E} ? 42 | 7\n}\n", false),
		called("a call of a function of a body", "main: (): i32 {\n  count[N: {K}]: (): {H} = {H}(N)\n  count[{V}]() == {E} ? 42 | 7\n}\n", false),

		valued("a value, from a length", lengthOf+"main: (): i32 {\n  f: ([{V}]u8) -> {H} = len_of\n  a: [{V}]u8\n  f(a) == {E} ? 42 | 7\n}\n", true),
		valued("a value, from an instance", tagOf+"main: (): i32 {\n  f: (Tag[{V}]) -> {H} = tag_of\n  t: Tag[{V}]\n  f(t) == {E} ? 42 | 7\n}\n", false),
		valued("a value, returned at the kind", holder+"tag_of[N: {K}]: (t: Tag[N]): {K} = N\nmain: (): i32 {\n  f: (Tag[{V}]) -> {K} = tag_of\n  42\n}\n", false),
		valued("a value as an argument", tagOf+"apply: (f: (Tag[{V}]) -> {H}, t: Tag[{V}]): {H} = f(t)\nmain: (): i32 {\n  t: Tag[{V}]\n  apply(tag_of, t) == {E} ? 42 | 7\n}\n", false),
		valued("a value as a result", tagOf+"pick: (): (Tag[{V}]) -> {H} = tag_of\nmain: (): i32 {\n  t: Tag[{V}]\n  pick()(t) == {E} ? 42 | 7\n}\n", false),

		refined("a refinement", "main: (): i32 {\n  x: Under[{V}] = Under[{V}](u64(42))\n  i32(u8_trunc_u64(x))\n}\n"),
		refined("a refinement, handed on by a type", "Table[M: {H}]: type = struct { slot: Under[M] }\nmain: (): i32 {\n  t: Table[{V}] = Table { slot: Under[{V}](u64(42)) }\n  i32(u8_trunc_u64(t.slot))\n}\n"),
		refined("a refinement, handed on by a function", "make[M: {H}]: (v: u64): Under[M] = Under[M](v)\nmain: (): i32 = i32(u8_trunc_u64(make[{V}](u64(42))))\n"),
	}
}

// Row is one row of the table.
type Row struct {
	Place Place
	Kind  Kind
	Value Value
	// Source is the row's program.
	Source string
	// Fits says that the value is within the kind: the program is
	// accepted and gives 42. Otherwise it is refused with the place's
	// code where the argument is given.
	Fits bool
	// Unwritten says why the program cannot give the argument: no place
	// takes a negative argument, since an argument is a literal
	// (docs/spec/20-types.md section 11.0a), and no literal is above
	// 2^64-1. Such a row is refused whatever the kind.
	Unwritten string
}

// Name is the row's name in the table.
func (r Row) Name() string {
	return r.Place.Name + " / " + r.Kind.Name + " / " + r.Value.What
}

// holding is a kind that holds the number, for every other value parameter
// of the program and for the comparison: i64, and u64 for the literals
// above it.
func holding(number *big.Int) string {
	if number.Cmp(two63) >= 0 {
		return "u64"
	}
	return "i64"
}

// program writes a place's source for a kind and a number.
func program(place Place, kind string, number *big.Int) string {
	holds := holding(number)
	written := number.String()
	expression := holds + "(" + written + ")"
	return strings.NewReplacer("{K}", kind, "{V}", written, "{H}", holds, "{E}", expression).Replace(place.Source)
}

// maxLength is the longest owned array a row declares.
var maxLength = big.NewInt(65536)

// Control is the place's program at a value every kind holds, under a kind
// that holds every value: a place whose control is not accepted takes no
// value argument at all, and its rows say nothing of the kind.
func Control(place Place) string {
	return program(place, "i64", big.NewInt(41))
}

// Rows lists the table: every place, at every kind, at every value of the
// kind, for a target whose `int` is intBits wide and whose `ptr` ptrBits.
func Rows(intBits, ptrBits int) []Row {
	var rows []Row
	for _, place := range Places() {
		for _, kind := range Kinds(intBits, ptrBits) {
			for _, value := range kind.Values() {
				row := Row{Place: place, Kind: kind, Value: value, Fits: kind.Fits(value.Number)}
				switch {
				case value.Number.Sign() < 0:
					row.Unwritten = "a negative argument"
				case value.Number.Cmp(two64) >= 0:
					row.Unwritten = "a literal above 2^64-1"
				case place.Length && (value.Number.Sign() == 0 || value.Number.Cmp(maxLength) > 0):
					// An array of no elements has no placement, and one
					// of 2^31 elements no stack to stand on.
					continue
				}
				row.Source = program(place, kind.Name, value.Number)
				rows = append(rows, row)
			}
		}
	}
	return rows
}

// Form is one way an argument is written that is not a decimal literal.
type Form struct {
	// Name is the form's name, and Place where it is tried.
	Name, Place string
	// Source is the program at kind u8, and Fits whether the number it
	// writes is within u8. Taken says whether the place takes the form at
	// all: a form it does not take is refused whatever its value.
	Source string
	Fits   bool
	Taken  bool
}

// Forms lists the other ways an argument is written, each at a type
// application and at a call, at a number u8 holds and at one it does not.
func Forms() []Form {
	type spelling struct {
		name, in, past string
		taken          bool
		declares       string
	}
	spellings := []spelling{
		{name: "a hexadecimal literal", in: "0x29", past: "0x12C", taken: true},
		{name: "a binary literal", in: "0b101001", past: "0b100101100", taken: true},
		{name: "a literal with separators", in: "4_1", past: "3_00", taken: true},
		{name: "a negative literal", in: "-41", past: "-300"},
		{name: "a sum of literals", in: "40 + 1", past: "150 + 150"},
		{name: "a constant of the program", in: "IN", past: "PAST", declares: "IN: u32 = 41\nPAST: u32 = 300\n"},
	}
	var forms []Form
	for _, s := range spellings {
		for _, at := range []struct {
			written string
			fits    bool
		}{{s.in, true}, {s.past, false}} {
			forms = append(forms,
				Form{Name: s.name, Place: "a local", Taken: s.taken, Fits: at.fits,
					Source: s.declares + fmt.Sprintf("Tag[N: u8]: type = struct { x: u8 }\nmain: (): i32 {\n  t: Tag[%s]\n  i32(t.x) + 42\n}\n", at.written)},
				Form{Name: s.name, Place: "a call", Taken: s.taken, Fits: at.fits,
					Source: s.declares + fmt.Sprintf("count[N: u8]: (): i64 = i64(N)\nmain: (): i32 = count[%s]() == i64(%s) ? 42 | 7\n", at.written, at.written)},
			)
		}
	}
	return forms
}

// Pair is a program that gives a value parameter two arguments, or one
// argument written two ways.
type Pair struct {
	Name, Source string
	// Accepted says that the program is accepted and gives 42; otherwise
	// it hands a value of one instance where another stands and is
	// refused.
	Accepted bool
}

// Pairs lists the programs that hold an instance to its argument: one
// number is one instance however it is written, two numbers are two
// instances, and each has a name of its own that a C compiler takes
// (docs/spec/20-types.md section 11.0: an instance is a distinct nominal
// type). The instance at 18446744073709551615 was named by the literal's
// low 64 bits read as signed, `Tag_-1`.
func Pairs() []Pair {
	const (
		byteTag = "Tag[N: u8]: type = struct { x: u8 }\n"
		wideTag = "Tag[N: u64]: type = struct { x: u8 }\n"
		top     = "18446744073709551615"
		half    = "9223372036854775808"
	)
	return []Pair{
		{Name: "one number in two bases", Accepted: true,
			Source: byteTag + "read: (t: Tag[255]): u8 = t.x\nmain: (): i32 {\n  a: Tag[0xFF] = Tag { x: 42 }\n  i32(read(a))\n}\n"},
		{Name: "one number of 2^63 and above in two bases", Accepted: true,
			Source: wideTag + "read: (t: Tag[" + top + "]): u8 = t.x\nmain: (): i32 {\n  a: Tag[0xFFFFFFFFFFFFFFFF] = Tag { x: 42 }\n  i32(read(a))\n}\n"},
		{Name: "two numbers of 2^63 and above, each its own instance", Accepted: true,
			Source: wideTag + "first: (t: Tag[" + top + "]): u8 = t.x\nsecond: (t: Tag[" + half + "]): u8 = t.x\nmain: (): i32 {\n  a: Tag[" + top + "] = Tag { x: 40 }\n  b: Tag[" + half + "] = Tag { x: 2 }\n  i32(first(a)) + i32(second(b))\n}\n"},
		{Name: "two numbers of 2^63 and above, one where the other stands", Accepted: false,
			Source: wideTag + "read: (t: Tag[" + half + "]): u8 = t.x\nmain: (): i32 {\n  a: Tag[" + top + "] = Tag { x: 42 }\n  i32(read(a))\n}\n"},
		{Name: "2^64-1 and one, one where the other stands", Accepted: false,
			Source: wideTag + "read: (t: Tag[1]): u8 = t.x\nmain: (): i32 {\n  a: Tag[" + top + "] = Tag { x: 42 }\n  i32(read(a))\n}\n"},
		{Name: "two instances of a function at 2^63 and above", Accepted: true,
			Source: "count[N: u64]: (): u64 = N\nmain: (): i32 = count[" + top + "]() - count[" + half + "]() == u64(9223372036854775807) ? 42 | 7\n"},
	}
}
