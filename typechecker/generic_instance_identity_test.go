package typechecker

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// An instance of a generic type has one identity (docs/spec/20-types.md
// §11.2: the template and its ordered arguments). The review found a
// generic function rejected at such an instance with "expected Box_u8, got
// Box_u8" (compiler-pipeline F3): the type argument was substituted as an
// identifier spelled with the instance's symbol, which resolved to a
// different type.

func checkedSource(t *testing.T, input string) *TypeChecker {
	t.Helper()
	tc := setupTypeChecker(input)
	tc.CheckProgram(parseProgram(input))
	return tc
}

func TestGenericFunctionChecksAtInstanceOfGenericType(t *testing.T) {
	for name, input := range map[string]string{
		"inferred": `
Box[A]: type = struct { a: A }
keep[T]: (x: T): T = x
main: (): i32 { p: Box[u8]; p.a = u8(1); k: Box[u8] = keep(p); i32(k.a) }
`,
		"explicit": `
Box[A]: type = struct { a: A }
keep[T]: (x: T): T = x
main: (): i32 { p: Box[u8]; p.a = u8(1); k: Box[u8] = keep[Box[u8]](p); i32(k.a) }
`,
		"size of": `
Box[A]: type = struct { a: A }
f1[T]: (x: T): u32 = size_of[T]()
main: (): i32 { p: Box[u8]; p.a = u8(1); r: u32 = f1(p); r == u32(1) ? i32(0) | i32(1) }
`,
		"nested instance": `
Box[A]: type = struct { a: A }
keep[T]: (x: T): T = x
main: (): i32 { p: Box[u8]; p.a = u8(1); q: Box[Box[u8]]; q.a = p; k: Box[Box[u8]] = keep(q); i32(k.a.a) }
`,
		"field of a nested instance": `
Box[A]: type = struct { a: A }
main: (): i32 { p: Box[u8]; p.a = u8(1); q: Box[Box[u8]]; q.a = p; i32(q.a.a) }
`,
		"two instances": `
Box[A]: type = struct { a: A }
keep[T]: (x: T): T = x
main: (): i32 { p: Box[u8]; q: Box[u16]; a: Box[u8] = keep(p); b: Box[u16] = keep(q); i32(a.a) + i32(b.a) }
`,
		"argument of an instance": `
Box[A]: type = struct { a: A }
unbox[T]: (b: Box[T]): T = b.a
main: (): i32 { p: Box[u8]; q: Box[Box[u8]]; q.a = p; inner: Box[u8] = unbox(q); i32(unbox(inner)) }
`,
		"sum argument of an instance": `
Box[A]: type = struct { a: A }
Maybe[T]: type = Just: T | Nothing
unbox[T]: (b: Box[T]): T = b.a
main: (): i32 { p: Box[Maybe[u8]]; p.a = .Just(u8(1)); m: Maybe[u8] = unbox(p); m ? | .Just(n) => i32(n) | .Nothing => 0 }
`,
		"sum of an instance": `
Box[A]: type = struct { a: A }
Maybe[T]: type = Just: T | Nothing
keep[T]: (x: T): T = x
main: (): i32 { p: Box[u8]; o: Maybe[Box[u8]] = .Just(p); k: Maybe[Box[u8]] = keep(o); k ? | .Just(b) => i32(b.a) | .Nothing => 0 }
`,
		"field accessor": `
Box[A]: type = struct { a: A }
project[T, U]: (f: (T) -> U, x: T): U = f(x)
main: (): i32 { p: Box[u8]; q: Box[Box[u8]]; q.a = p; inner: Box[u8] = project(.a, q); i32(project(.a, inner)) }
`,
		"constrained": `
HasA: type = { a: u8 }
Box[A]: type = struct { a: A }
fn [T: HasA] field_a(p: T) -> u8 { p.a }
main: (): i32 { p: Box[u8]; i32(field_a(p)) }
`,
		"open record parameter": `
Box[A]: type = struct { a: A }
field_a: (r: { rest | a: u8 }): u8 = r.a
main: (): i32 { p: Box[u8]; i32(field_a(p)) }
`,
		"instance of a record shape": `
Shape[A]: type = { a: A }
keep[T]: (x: T): T = x
main: (): i32 { d: Shape[u8]; k: Shape[u8] = keep(d); i32(k.a) }
`,
		"uniform call": `
Box[A]: type = struct { a: A }
get[T]: (b: Box[T]): T = b.a
main: (): i32 { p: Box[u8]; q: Box[Box[u8]]; q.a = p; i32(q.get().get()) }
`,
		"size of at two types": `
f1[T]: (x: T): u32 = size_of[T]()
main: (): i32 { static_assert(size_of[u8]() == u32(1)); f1(u8(1)) + f1(u16(2)) == u32(3) ? i32(0) | i32(1) }
`,
		"static assert in a template at two types": `
fits[T]: (x: T): T { static_assert(size_of[T]() <= u32(8)); x }
main: (): i32 { a: u8 = fits(u8(1)); b: u16 = fits(u16(2)); i32(a) + i32(b) }
`,
	} {
		t.Run(name, func(t *testing.T) {
			if errors := checkedSource(t, input).Errors(); len(errors) != 0 {
				t.Fatalf("unexpected errors:\n%s", strings.Join(errors, "\n"))
			}
		})
	}
}

// The specialization's parameter has the argument's own type: one record
// type per instance, however the call reaches it.
func TestSpecializationParameterIsTheInstance(t *testing.T) {
	tc := checkedSource(t, `
Box[A]: type = struct { a: A }
keep[T]: (x: T): T = x
main: (): i32 { p: Box[u8]; a: Box[u8] = keep(p); b: Box[u8] = keep[Box[u8]](p); i32(a.a) + i32(b.a) }
`)
	if errors := tc.Errors(); len(errors) != 0 {
		t.Fatalf("unexpected errors:\n%s", strings.Join(errors, "\n"))
	}
	instances := tc.InstantiatedFunctions()
	if len(instances) != 1 || instances[0].Name.Value != ast.InstanceName("keep_Box_u8") {
		t.Fatalf("want the one specialization keep_Box_u8, got %d", len(instances))
	}
	instance := tc.recordInstantiationCache["Box_u8"]
	if instance == nil {
		t.Fatal("Box[u8] was not instantiated")
	}
	parameter := tc.parseTypeExpression(instances[0].Parameters[0].Type)
	if parameter != Type(instance) {
		t.Fatalf("the parameter's type %s is not the instance Box[u8]", parameter)
	}
	if result := tc.parseTypeExpression(instances[0].ReturnType); result != Type(instance) {
		t.Fatalf("the result's type %s is not the instance Box[u8]", result)
	}
}

// A substituted type argument is resolved again by the checker, so an
// instance is spelled as its application and resolves to itself. The
// exported spelling, which a backend reads, keeps the symbol.
func TestInstanceArgumentRetainsItsApplication(t *testing.T) {
	tc := checkedSource(t, `
Box[A]: type = struct { a: A }
Pair[A, B]: type = struct { a: A, b: B }
Maybe[T]: type = Just: T | Nothing
Ring[T, N: u32]: type = struct { buffer: [N]T }
a: Box[u8]
b: Box[Box[u8]]
c: Pair[Box[u8], u16]
d: Maybe[Box[u8]]
e: Ring[Box[u8], 4]
f: Box[Maybe[u8]]
`)
	if errors := tc.Errors(); len(errors) != 0 {
		t.Fatalf("unexpected errors:\n%s", strings.Join(errors, "\n"))
	}
	for name, want := range map[string]string{
		"a": "Box[u8]",
		"b": "Box[Box[u8]]",
		"c": "Pair[Box[u8], u16]",
		"d": "Maybe[Box[u8]]",
		"e": "Ring[Box[u8], 4]",
		"f": "Box[Maybe[u8]]",
	} {
		typ, ok := tc.env.GetType(name)
		if !ok {
			t.Fatalf("%s is not declared", name)
		}
		spelling, ok := tc.argumentSpelling(typ)
		if !ok {
			t.Fatalf("%s: %s has no spelling", name, typ)
		}
		if got := spelling.String(); got != want {
			t.Errorf("%s: spelled %s, want %s", name, got, want)
		}
		if again := tc.parseTypeExpression(spelling); again == nil || !latticeAtomIdentical(again, typ) {
			t.Errorf("%s: %s resolves to %v, not to the type it spells", name, spelling, again)
		}
	}
	boxed, _ := tc.env.GetType("a")
	symbol, ok := ArgumentSpelling(boxed)
	if identifier, isIdentifier := symbol.(*ast.Identifier); !ok || !isIdentifier || identifier.Value != "Box_u8" {
		t.Fatalf("the exported spelling of Box[u8] is %v, want the symbol Box_u8", symbol)
	}
}

// A mismatch between two instances names both; their symbols differ.
func TestMismatchedInstancesAreNamedApart(t *testing.T) {
	tc := checkedSource(t, `
Box[A]: type = struct { a: A }
take: (x: Box[u8]): u8 = x.a
main: (): i32 { q: Box[u16]; i32(take(q)) }
`)
	d := findDiagnosticByCode(tc, CodeTypeMismatch)
	if d == nil {
		t.Fatalf("want %s, got %v", CodeTypeMismatch, tc.Errors())
	}
	if want := "argument 1: expected Box_u8, got Box_u16"; !strings.Contains(d.Message, want) {
		t.Fatalf("message %q lacks %q", d.Message, want)
	}
}

// Two different types that are spelled alike are never printed as one
// spelling (docs/spec/15-diagnostics.md §4). A type position that writes
// an instance's symbol where nothing declares that name is not the
// instance.
func TestTypesSpelledAlikeAreQualified(t *testing.T) {
	for name, tt := range map[string]struct{ input, want string }{
		"argument": {`
Box[A]: type = struct { a: A }
take: (x: Box_u8): u8 = u8(0)
main: (): i32 { p: Box[u8]; i32(take(p)) }
`, "argument 1: expected Box_u8 (a type name with no declaration), got Box_u8 (the instance Box[u8])"},
		"binding": {`
Box[A]: type = struct { a: A }
make: (): Box[u8] { p: Box[u8]; p }
main: (): i32 { q: Box_u8 = make(); 0 }
`, "variable q: expected type Box_u8 (a type name with no declaration), got Box_u8 (the instance Box[u8])"},
		"nested instance": {`
Box[A]: type = struct { a: A }
take: (x: Box_Box_u8): u8 = u8(0)
main: (): i32 { p: Box[Box[u8]]; i32(take(p)) }
`, "argument 1: expected Box_Box_u8 (a type name with no declaration), got Box_Box_u8 (the instance Box[Box[u8]])"},
		"element": {`
Box[A]: type = struct { a: A }
take: (xs: [2]Box_u8): u8 = u8(0)
main: (): i32 { ps: [2]Box[u8]; i32(take(ps)) }
`, "argument 1: expected [2]Box_u8 (Box_u8 is a type name with no declaration), got [2]Box_u8 (Box_u8 is the instance Box[u8])"},
	} {
		t.Run(name, func(t *testing.T) {
			tc := checkedSource(t, tt.input)
			for _, message := range tc.Errors() {
				if strings.Contains(message, tt.want) {
					return
				}
			}
			t.Fatalf("want %q among:\n%s", tt.want, strings.Join(tc.Errors(), "\n"))
		})
	}
}

// The diagnostics that format their own text name their two types the
// same way: the exact signature judgment (docs/spec/83-modules.md §6.3)
// and the note of an unsatisfied constraint.
func TestFormattedDiagnosticsSpellTypesApart(t *testing.T) {
	for _, shared := range []bool{false, true} {
		tc := setupTypeChecker("")
		tc.env.SetType("Actual", &RecordType{Open: true})
		tc.env.SetType("Expected", &RecordType{})
		node := &ast.Identifier{Value: "Expected"}
		tc.CheckSignatureObligations([]SignatureObligation{{Internal: "Actual", Member: "member", Type: node, Node: node, TypeMember: shared}})
		d := findDiagnosticByCode(tc, CodeSignatureType)
		if d == nil {
			t.Fatalf("shared=%v: want %s, got %v", shared, CodeSignatureType, tc.Errors())
		}
		for _, want := range []string{"struct{} (type 1 of the 2 spelled this way)", "struct{} (type 2 of the 2 spelled this way)"} {
			if !strings.Contains(d.Message, want) {
				t.Errorf("shared=%v: message %q lacks %q", shared, d.Message, want)
			}
		}
	}

	tc := checkedSource(t, `
Box[A]: type = struct { a: A }
HasBox: type = { b: Box_u8 }
Holder: type = struct { b: Box[u8] }
fn [T: HasBox] held(p: T) -> u8 { u8(0) }
h: Holder
r: u8 = held(h)
`)
	d := findDiagnosticByCode(tc, CodeConstraintUnsatisfied)
	if d == nil {
		t.Fatalf("want %s, got %v", CodeConstraintUnsatisfied, tc.Errors())
	}
	want := "requires `b: Box_u8 (a type name with no declaration)`, but the inferred type provides `b: Box_u8 (the instance Box[u8])`"
	for _, advice := range d.Advice {
		if strings.Contains(advice.Message, want) {
			return
		}
	}
	t.Fatalf("no note says %q: %#v", want, d.Advice)
}

// Over a pool of types, one diagnostic never gives two different types the
// same spelling, and never tells one type apart from itself.
func TestDiagnosticSpellingsAreInjective(t *testing.T) {
	tc := checkedSource(t, `
Box[A]: type = struct { a: A }
Shape[A]: type = { a: A }
Color: type = Red | Green
Point: type = struct { x: u8 }
a: Box[u8]
b: Box[u16]
c: Box[Box[u8]]
d: Shape[u8]
`)
	if errors := tc.Errors(); len(errors) != 0 {
		t.Fatalf("unexpected errors:\n%s", strings.Join(errors, "\n"))
	}
	declared := func(name string) Type {
		typ, ok := tc.env.GetType(name)
		if !ok {
			t.Fatalf("%s is not declared", name)
		}
		return typ
	}
	u8 := &PrimitiveType{Name: "u8"}
	leaves := []Type{
		declared("a"), declared("b"), declared("c"), declared("d"), declared("Point"),
		&ADTType{Name: "Box_u8"}, &ADTType{Name: "Box_Box_u8"}, &ADTType{Name: "Color"}, &ADTType{Name: "Point"},
		u8, &PrimitiveType{Name: "byte"}, &PrimitiveType{Name: "u8", Refinement: "Small"},
		&TypeVar{Name: "T"}, &TypeVar{Name: "T"}, &TypeVar{Name: "U"},
		&RecordType{Fields: map[string]Type{"a": u8}},
		&RecordType{Fields: map[string]Type{"a": u8}, Open: true},
		&InterfaceType{Name: "Color"},
		&StringType{}, &StringType{Encoding: "Utf16"}, &BoolType{}, &UnitType{},
	}
	pool := append([]Type(nil), leaves...)
	for _, leaf := range leaves {
		pool = append(pool,
			&ArrayType{Length: 2, ElementType: leaf},
			&ArrayType{Length: -1, IsSlice: true, ElementType: leaf},
			&GenericType{Name: "Maybe", TypeArgs: []Type{leaf}},
			&FunctionType{Parameters: []Type{leaf}, ReturnType: u8},
			&FunctionType{Parameters: []Type{leaf}, ReturnType: u8, Variadic: true},
		)
	}
	for i, left := range pool {
		for _, right := range pool[i:] {
			first, second := tc.spellPair(left, right)
			identical := latticeAtomIdentical(left, right)
			if !identical && first == second {
				t.Errorf("two different types are both spelled %q", first)
			}
			if identical && (first != left.String() || second != right.String()) {
				t.Errorf("one type is spelled %q and %q", first, second)
			}
			// What tells two types apart is added to the plain spelling,
			// which a reader still finds first.
			if !strings.HasPrefix(first, left.String()) || !strings.HasPrefix(second, right.String()) {
				t.Errorf("%q and %q do not start with %q and %q", first, second, left, right)
			}
		}
	}
	// Types that are identical, or spelled apart, print as they always did.
	for _, pair := range [][2]Type{
		{declared("a"), declared("a")},
		{declared("a"), declared("b")},
		{u8, &PrimitiveType{Name: "byte"}},
		{&ADTType{Name: "Color"}, &ADTType{Name: "Color"}},
	} {
		first, second := tc.spellPair(pair[0], pair[1])
		if first != pair[0].String() || second != pair[1].String() {
			t.Errorf("%s and %s are spelled %q and %q", pair[0], pair[1], first, second)
		}
	}
	// With nothing nameable to tell them apart, the message still says
	// that the two are different types.
	first, second := tc.spellPair(&TypeVar{Name: "T"}, &TypeVar{Name: "T"})
	if first != "T (type 1 of the 2 spelled this way)" || second != "T (type 2 of the 2 spelled this way)" {
		t.Errorf("two type variables named T are spelled %q and %q", first, second)
	}
}
