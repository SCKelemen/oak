package typechecker

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// What a generic body may hold, at the checker (genericfn.go; the compiled
// lanes and the commands are held in compiler/e2e_generic_bodies_test.go
// and generic_bodies_cli_test.go).

func checkedGeneric(t *testing.T, source string) *TypeChecker {
	t.Helper()
	tc := setupTypeChecker(source)
	tc.CheckProgram(parseSyntaxSpec(t, source))
	return tc
}

// A function literal and a quantifier are part of the specialization, with
// the type parameter replaced where they name it.
func TestSpecializationHoldsItsLiteralAndItsQuantifier(t *testing.T) {
	const source = "apply2[A]: (f: (A) -> A, v: A): A = f(v)\n" +
		"dbl[T]: (v: T): T = apply2[T](fn(n: T): T = n + n, v)\n" +
		"refl[T]: (x: T): Bool = forall (v: T) { v == v }\n" +
		"main: (): i32 = refl[u8](dbl[u8](u8(21))) ? 42 | 1\n"
	tc := checkedGeneric(t, source)
	if errors := tc.Errors(); len(errors) != 0 {
		t.Fatalf("the program is refused: %v", errors)
	}
	bodies := map[string]string{}
	for _, instance := range tc.InstantiatedFunctions() {
		bodies[ast.SourceSpelling(instance.Name.Value)] = instance.Body.String()
	}
	if body := bodies["dbl_u8"]; !strings.Contains(body, "fn(n: u8): u8") || strings.Contains(body, "T") {
		t.Errorf("the literal of dbl[u8] is %q, want its parameter and result at u8", body)
	}
	if body := bodies["refl_u8"]; !strings.Contains(body, "forall (v: u8)") {
		t.Errorf("the quantifier of refl[u8] is %q, want its binder at u8", body)
	}
	// The literal dbl is written with, and its copy in dbl[u8].
	if len(tc.genericLiterals) != 2 {
		t.Errorf("%d literals of generic functions are recorded, want the template's and the one of dbl[u8]", len(tc.genericLiterals))
	}
}

// A capture of a binding the template declares with a type parameter has
// no storage in a specialization, and the diagnostic says that. A capture
// of any other binding is the ordinary rejection, which the compiler's
// capture pass takes away before the checker runs when the shape is the
// justified one (compiler/closures.go; this test runs the checker alone).
func TestSpecializedLiteralCapture(t *testing.T) {
	const apply = "apply: (f: (u32) -> u32, v: u32): u32 = f(v)\n"
	codes := func(tc *TypeChecker) (codes []string, titles []string) {
		for _, d := range tc.Diagnostics() {
			codes = append(codes, d.Code)
			titles = append(titles, d.Title)
		}
		return codes, titles
	}
	t.Run("a parameter of the type parameter, in two specializations", func(t *testing.T) {
		tc := checkedGeneric(t, apply+"addx[T]: (x: T, v: u32): u32 = apply(fn(n: u32): u32 = n + u32(x), v)\n"+
			"main: (): i32 = i32_bits_u32(addx[u8](u8(2), u32(20)) + addx[u16](u16(2), u32(18)))\n")
		got, titles := codes(tc)
		// One for each specialization, in the same words: the gate of the
		// phase says a line of the template once (compiler/diagnostic_once.go).
		if len(got) != 2 || got[0] != CodeNotSpecialized || got[1] != CodeNotSpecialized || titles[0] != titles[1] {
			t.Fatalf("diagnostics %v %q, want OAK-T1007 for each specialization in the same words", got, titles)
		}
		if want := "the function literal captures x: T, which the generic function addx declares with a type parameter: a specialization has no storage for that capture"; titles[0] != want {
			t.Errorf("the diagnostic says %q, want %q", titles[0], want)
		}
	})
	t.Run("a local of an array of the type parameter", func(t *testing.T) {
		tc := checkedGeneric(t, apply+"first[T]: (x: T, v: u32): u32 { xs: [2]T = [x, x]; apply(fn(n: u32): u32 = n + u32(xs[0]), v) }\n"+
			"main: (): i32 = i32_bits_u32(first[u8](u8(2), u32(40)))\n")
		got, titles := codes(tc)
		if len(got) != 1 || got[0] != CodeNotSpecialized || !strings.Contains(titles[0], "captures xs: [2]T") {
			t.Fatalf("diagnostics %v %q, want OAK-T1007 naming xs: [2]T", got, titles)
		}
	})
	t.Run("a local of a type that names no type parameter", func(t *testing.T) {
		tc := checkedGeneric(t, apply+"scale[T]: (x: T, v: u32): u32 { k: u32 = 2; apply(fn(n: u32): u32 = n * k, v) }\n"+
			"main: (): i32 = i32_bits_u32(scale[u8](u8(1), u32(21)))\n")
		got, titles := codes(tc)
		if len(got) != 1 || got[0] != CodeClosureCaptureStorage || !strings.Contains(titles[0], "closure captures [k]") {
			t.Fatalf("diagnostics %v %q, want the ordinary rejection of the capture of k", got, titles)
		}
	})
	t.Run("both", func(t *testing.T) {
		tc := checkedGeneric(t, apply+"both[T]: (x: T, v: u32): u32 { k: u32 = 2; apply(fn(n: u32): u32 = n * k + u32(x), v) }\n"+
			"main: (): i32 = i32_bits_u32(both[u8](u8(2), u32(20)))\n")
		got, titles := codes(tc)
		if len(got) != 1 || got[0] != CodeNotSpecialized || !strings.Contains(titles[0], "captures x: T,") || strings.Contains(titles[0], "k:") {
			t.Fatalf("diagnostics %v %q, want OAK-T1007 naming x: T alone", got, titles)
		}
	})
	t.Run("the same literal in a function that is not generic", func(t *testing.T) {
		tc := checkedGeneric(t, apply+"addx: (x: u8, v: u32): u32 = apply(fn(n: u32): u32 = n + u32(x), v)\n"+
			"main: (): i32 = i32_bits_u32(addx(u8(2), u32(40)))\n")
		got, _ := codes(tc)
		if len(got) != 1 || got[0] != CodeClosureCaptureStorage {
			t.Fatalf("diagnostics %v, want the ordinary rejection", got)
		}
	})
}

// Every reason a generic function has no specialization has its own
// sentence, placed where the reason is: at the construct for what the
// function holds, at the call for what the call gives.
func TestNotSpecializedSaysWhy(t *testing.T) {
	for _, tt := range []struct {
		name, source string
		line, column int
		says         string
	}{
		{"function declared inside the body", "outer[T]: (x: T, v: u32): u32 { inner: (n: u32): u32 = n * 2; inner(v) }\nmain: (): i32 = i32_bits_u32(outer[u8](u8(1), u32(21)))\n", 1, 33,
			"the generic function outer is not specialized: the function inner is declared inside its body, and a specialization does not carry a declaration"},
		{"local with the name of the type parameter", "f[T]: (x: T): u8 { T: u8 = 42; T }\nmain: (): i32 = i32(f[u8](u8(1)))\n", 1, 20,
			"the generic function f is not specialized: the local T has the name of its type parameter T, which a specialization would read as the type"},
		{"type argument without a name", "id[T]: (x: T): T = x\nmain: (): i32 { a: [4]u8 = [1, 2, 3, 4]; b: [4]u8 = id(a); i32(b[0]) }\n", 2, 55,
			"the generic function id is not specialized: its type parameter T is [4]u8 here, and a specialization is named by its type arguments: an array type has no name"},
		{"record constructor at an applied argument", "Box[A]: type = struct { v: A }\nmk[T]: (v: u8): T = T { v: v }\nmain: (): i32 { b: Box[u8] = mk[Box[u8]](u8(42)); i32(b.v) }\n", 2, 21,
			"the generic function mk is not specialized: T is Box[u8] here, and the constructor of a record literal is written as one name"},
	} {
		t.Run(tt.name, func(t *testing.T) {
			tc := checkedGeneric(t, tt.source)
			reported := 0
			for _, d := range tc.Diagnostics() {
				if d.Code != CodeNotSpecialized {
					continue
				}
				reported++
				if d.Title != tt.says || int(d.Range.Start.Line)+1 != tt.line || int(d.Range.Start.Character)+1 != tt.column {
					t.Errorf("%d:%d %s\nwant %d:%d %s", d.Range.Start.Line+1, d.Range.Start.Character+1, d.Title, tt.line, tt.column, tt.says)
				}
			}
			if reported != 1 {
				t.Errorf("%d OAK-T1007, want one: %v", reported, tc.Errors())
			}
			for _, message := range tc.Errors() {
				if strings.Contains(message, "mangleable") {
					t.Errorf("the old sentence is still printed: %s", message)
				}
			}
		})
	}
}

// What no function written at the arguments would be accepted with is a
// mistake of the call and not a limit of specialization: it is reported at
// the call as an ordinary error and says what the mistake is.
func TestMistakeOfTheCallIsNotALimitOfSpecialization(t *testing.T) {
	tc := checkedGeneric(t, "g[N: u32]: (v: [N]u32): [N-4]u32 { out: [N-4]u32; out }\nmain: (): i32 { v: [2]u32; g(v); 0 }\n")
	diagnostics := tc.Diagnostics()
	if len(diagnostics) != 1 {
		t.Fatalf("%d diagnostics, want one: %v", len(diagnostics), tc.Errors())
	}
	d := diagnostics[0]
	if d.Code == CodeNotSpecialized || !strings.Contains(d.Title, "cannot instantiate g: the length N - 4 of [N - 4]u32 is 2 - 4 here, which is not a length") {
		t.Errorf("%s %s, want the mistake under the fallback code", d.Code, d.Title)
	}
	if d.Range.Start.Line+1 != 2 {
		t.Errorf("reported at line %d, want the call on line 2", d.Range.Start.Line+1)
	}
	for _, arg := range []struct {
		typ   Type
		kind  string
		taken bool
	}{
		{&ArrayType{ElementType: &BoolType{}, Length: 4}, "an array type", true},
		{&ArrayType{ElementType: &BoolType{}, Length: -1, IsSlice: true}, "a view", true},
		{&ArrayType{ElementType: &BoolType{}, Length: -1, IsSpan: true}, "a span", true},
		{&FunctionType{}, "a function type", true},
		{&RecordType{}, "a record shape that no declaration names", true},
		{&GenericType{Name: "Opt", TypeArgs: []Type{&ArrayType{ElementType: &BoolType{}, Length: 4}}}, "a type applied to an array type", true},
		{&BufferType{Element: &BoolType{}}, "", false},
		{&GenericType{Name: "Opt", TypeArgs: []Type{&BufferType{Element: &BoolType{}}}}, "", false},
	} {
		if kind, taken := unnamedArgument(arg.typ); kind != arg.kind || taken != arg.taken {
			t.Errorf("%s: %q, taken %v; want %q, %v", arg.typ, kind, taken, arg.kind, arg.taken)
		}
	}
}
