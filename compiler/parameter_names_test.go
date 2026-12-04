package compiler

import (
	"reflect"
	"sort"
	"strings"
	"testing"
)

// A type parameter may be spelled like a builtin type or like a type the
// program declares, and inside its declaration the name is the parameter
// (typechecker/sum_instances.go, templateParameter). So a program says
// one thing whatever its parameters are called: each pair here is one
// text with a type parameter under such a spelling and under a name of
// its own, and the checker answers both alike.
//
// The pairs are the judgments about a type that look into its arguments
// (does a value hold a borrow, has it a zero value, is it a value type,
// has it a size), at each place the table of D59 has a parameter: a sum
// type, a sum type whose result moves the parameter, a generic record, a
// generic function. Three of the judgments read the payloads a sum type's
// declaration records, which were resolved by the name alone: for those
// pairs the first program was accepted and built where the second is
// refused.

// parameterSpellings are the names the checker reads as a builtin type
// without a declaration (parseTypeExpression), and four kinds of type a
// program declares, each with its declaration.
var parameterSpellings = []struct{ name, declaration string }{
	{"i8", ""}, {"i16", ""}, {"i32", ""}, {"i64", ""},
	{"u8", ""}, {"u16", ""}, {"u32", ""}, {"u64", ""}, {"u128", ""},
	{"f16", ""}, {"f32", ""}, {"f64", ""}, {"bf16", ""}, {"f8e4m3", ""}, {"f8e5m2", ""},
	{"int", ""}, {"uint", ""}, {"ptr", ""}, {"uptr", ""},
	{"byte", ""}, {"rune", ""}, {"string", ""}, {"Bool", ""}, {"never", ""}, {"any", ""},
	{"Taken", "Taken: type = struct { x: u32 }\n"},
	{"Taken", "Taken: type = u8 where value >= u8(1)\n"},
	{"Taken", "Taken: type = u32\n"},
	{"Taken", "Taken: type =\n  | Yes\n  | No\n"},
}

// parameterPlaces are the declarations of a sum type over the parameter
// %P%: the instance at X holds an X in the payload of %K%.
var parameterPlaces = []struct {
	name, declaration, constructor string
	instance                       func(x string) string
}{
	{"sum", "Plain[%P%, B]: type =\n  | Hold: %P%\n", "Hold", func(x string) string { return "Plain[" + x + ", u32]" }},
	{"indexed", "One[%P%, B]: type =\n  | Swap: %P% => One[B, %P%]\n", "Swap", func(x string) string { return "One[u32, " + x + "]" }},
}

// parameterJudgments are programs over an instance %T% of such a sum type
// at the argument x, each with the one code every command refuses it
// with, or none where it is accepted.
var parameterJudgments = []struct{ name, x, want, extra, body string }{
	{"a view returned", "[]u16", "OAK-B0109", "", `
leak: (): %T% {
  a: [4]u16 = [1, 2, 3, 4]
  r: %T% = .%K%(view(&a))
  r
}

main: (): i32 {
  r: %T% = leak()
  r ?
    | .%K%(v) => (v[0] == u16(1) ? 42 | 1)
}
`},
	{"a view in a local aggregate", "[]u16", "OAK-B0109", "", `
main: (): i32 {
  a: [4]u16 = [1, 2, 3, 4]
  r: %T% = .%K%(view(&a))
  r ?
    | .%K%(v) => (v[0] == u16(1) ? 42 | 1)
}
`},
	{"a span in a local aggregate", "[*]u16", "OAK-B0109", "", `
main: (): i32 {
  a: [4]u16 = [1, 2, 3, 4]
  r: %T% = .%K%(span(&a))
  r ?
    | .%K%(s) => (s[0] == u16(1) ? 42 | 1)
}
`},
	{"a record with a view returned", "Held", "OAK-B0109", "Held: type = struct { v: []u16, n: u32 }\n", `
leak: (): %T% {
  a: [4]u16 = [1, 2, 3, 4]
  r: %T% = .%K%(Held { v: view(&a), n: 4 })
  r
}

main: (): i32 {
  r: %T% = leak()
  r ?
    | .%K%(h) => (h.v[0] == u16(1) ? 42 | 1)
}
`},
	{"a view read through a parameter", "[]u16", "OAK-B0109", "", `
first: (r: %T%): u16 = r ?
  | .%K%(v) => v[0]

main: (): i32 = 42
`},
	{"a zero payload outside its refinement", "Pos", "OAK-T0602", "Pos: type = u8 where value >= u8(1)\n", `
main: (): i32 {
  r: %T%
  0
}
`},
	{"a function in storage without a value", "(u32) -> u32", "OAK-T0801", "", `
main: (): i32 {
  r: %T%
  0
}
`},
	{"a function in a binding of the package", "(u32) -> u32", "OAK-T0801", "", `
kept: %T%

main: (): i32 = 42
`},
	{"an argument that is no value type", "any", "OAK-T0901", "", `
take: (r: %T%): i32 = 7

main: (): i32 = 42
`},
	{"a struct that contains itself", "Node", "OAK-T0902", "", `
Node: type = struct { next: %T%, k: u32 }

main: (): i32 = 42
`},
	{"a value past a byte", "u16", "", "", `
read: (r: %T%): u16 = r ?
  | .%K%(s) => s

main: (): i32 {
  r: %T% = .%K%(300)
  read(r) == u16(300) ? 42 | 1
}
`},
	{"the zero payload read", "[4]u16", "", "", `
count: (r: %T%): u32 = r ?
  | .%K%(s) => len(s) + u32(s[3])

main: (): i32 {
  r: %T%
  count(r) == u32(4) ? 42 | 1
}
`},
}

// parameterPrograms are whole programs over the parameter %P% at the
// other places a type parameter is declared, each with its one code. The
// declaration that has the parameter writes no builtin type: under the
// parameter's spelling that would be the parameter too, and another
// program.
var parameterPrograms = []struct{ name, want, text string }{
	{"record: a view returned", "OAK-B0109", `Box[%P%]: type = struct { v: %P% }

leak: (): Box[[]u16] {
  a: [4]u16 = [1, 2, 3, 4]
  b: Box[[]u16] = Box { v: view(&a) }
  b
}

main: (): i32 {
  b: Box[[]u16] = leak()
  b.v[0] == u16(1) ? 42 | 1
}
`},
	{"record: a zero field outside its refinement", "OAK-T0602", `Pos: type = u8 where value >= u8(1)
Box[%P%]: type = struct { v: %P% }

main: (): i32 {
  b: Box[Pos]
  0
}
`},
	{"record: a value past a byte", "", `Box[%P%]: type = struct { v: %P% }

main: (): i32 {
  b: Box[u16] = Box { v: 300 }
  b.v == u16(300) ? 42 | 1
}
`},
	{"function: a record with a view returned", "OAK-B0109", `Held: type = struct { v: []u16, n: u32 }
same[%P%]: (x: %P%): %P% = x

leak: (): Held {
  a: [4]u16 = [1, 2, 3, 4]
  h: Held = Held { v: view(&a), n: 4 }
  same(h)
}

main: (): i32 {
  h: Held = leak()
  h.v[0] == u16(1) ? 42 | 1
}
`},
	{"function: a value past a byte", "", `same[%P%]: (x: %P%): %P% = x

main: (): i32 = same(u16(300)) == u16(300) ? 42 | 1
`},
	{"function: a record applied to the parameter in the signature", "", `Box[Q]: type = struct { v: Q }

wrap[%P%]: (x: %P%): Box[%P%] = Box { v: x }

main: (): i32 {
  b: Box[u16] = wrap(u16(300))
  b.v == u16(300) ? 42 | 1
}
`},
	{"function: a body checked against a constraint", "", `HasSide: type = { side: u32 }

Square: type = struct { side: u32 }

Area: type = struct { n: u32 }

area[%P%: HasSide]: (s: %P%): Area = Area { n: s.side * s.side }

main: (): i32 = area(Square { side: 6 }).n == u32(36) ? 42 | 1
`},
}

// refusalCodesOf are the codes `oak vet` refuses source with, each once
// and in order, and nil for a program it accepts.
func refusalCodesOf(t *testing.T, source string) []string {
	t.Helper()
	err := New().WithSource("main.oak", source).WithCodegenChecks().Check().Err()
	if err == nil {
		return nil
	}
	failure, isDiagnostics := err.(*DiagnosticError)
	if !isDiagnostics {
		t.Fatalf("no diagnostics: %v\n%s", err, source)
	}
	seen := map[string]bool{}
	var codes []string
	for _, d := range failure.Diagnostics {
		if !seen[d.Code] {
			seen[d.Code] = true
			codes = append(codes, d.Code)
		}
	}
	sort.Strings(codes)
	return codes
}

func TestTypeParameterIsTheParameterWhateverItIsSpelledLike(t *testing.T) {
	type pair struct{ name, want, text string }
	var pairs []pair
	for _, place := range parameterPlaces {
		for _, judgment := range parameterJudgments {
			text := judgment.extra + place.declaration + judgment.body
			text = strings.ReplaceAll(text, "%T%", place.instance(judgment.x))
			text = strings.ReplaceAll(text, "%K%", place.constructor)
			pairs = append(pairs, pair{place.name + ": " + judgment.name, judgment.want, text})
		}
	}
	for _, program := range parameterPrograms {
		pairs = append(pairs, pair{program.name, program.want, program.text})
	}
	checked := 0
	for _, p := range pairs {
		var want []string
		if p.want != "" {
			want = []string{p.want}
		}
		for _, spelling := range parameterSpellings {
			control := spelling.declaration + strings.ReplaceAll(p.text, "%P%", "Own")
			named := spelling.declaration + strings.ReplaceAll(p.text, "%P%", spelling.name)
			if got := refusalCodesOf(t, control); !reflect.DeepEqual(got, want) {
				t.Errorf("%s, the parameter under a name of its own: codes %v, want %v\n%s", p.name, got, want, control)
				continue
			}
			if got := refusalCodesOf(t, named); !reflect.DeepEqual(got, want) {
				kind := "spelled " + spelling.name
				if spelling.declaration != "" {
					kind = "spelled like the declared " + strings.TrimSpace(strings.SplitN(spelling.declaration, "\n", 2)[0])
				}
				t.Errorf("%s, the parameter %s: codes %v, where the same text with a name of its own gives %v\n%s", p.name, kind, got, want, named)
			}
			checked++
		}
	}
	t.Logf("%d pairs of programs, each with one verdict: %d texts under %d spellings", checked, len(pairs), len(parameterSpellings))
}

// A name written in a declaration that has no such parameter keeps its
// meaning beside one that has: a payload `u8` of a sum type whose
// parameters are A and B is the byte, in a file where another sum type's
// parameter is spelled `u8`; a record template that a payload applies
// resolves its own fields; and a function over such a type reads `u8` as
// the byte.
func TestBuiltinTypeBesideAParameterSpelledLikeItIsTheBuiltinType(t *testing.T) {
	programs := []struct{ name, text string }{
		{"a sibling declaration", `Other[u8]: type =
  | Keep: u8

Plain[A, B]: type =
  | Hold: u8
  | Rest: A

main: (): i32 {
  r: Plain[u16, u32] = .Hold(%V%)
  o: Other[u16] = .Keep(300)
  r ?
    | .Hold(s) => i32(s)
    | .Rest(a) => 0
}
`},
		{"a record template's own field", `Box[Q]: type = struct { v: Q, tag: u8 }

Other[u8]: type =
  | Wrap: Box[u16]
  | Keep: u8

main: (): i32 {
  o: Other[u32] = .Wrap(Box { v: 300, tag: %V% })
  o ?
    | .Wrap(b) => i32(b.tag)
    | .Keep(k) => 0
}
`},
		{"a function over the type", `Plain[u8, B]: type =
  | Hold: u8
  | Rest: B

read: (r: Plain[u16, u32]): u16 {
  low: u8 = %V%
  r ?
    | .Hold(s) => s + u16(low)
    | .Rest(b) => u16(0)
}

main: (): i32 {
  r: Plain[u16, u32] = .Hold(300)
  i32(read(r))
}
`},
	}
	for _, program := range programs {
		if got := refusalCodesOf(t, strings.ReplaceAll(program.text, "%V%", "200")); got != nil {
			t.Errorf("%s, with 200 in the byte: codes %v, want none", program.name, got)
		}
		if got := refusalCodesOf(t, strings.ReplaceAll(program.text, "%V%", "300")); len(got) == 0 {
			t.Errorf("%s, with 300 in the byte: accepted, and a byte holds no 300", program.name)
		}
	}
}
