package typechecker

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/lsp"
)

// checkValueTypes checks one program as a compilation that generates code
// does (`oak vet`, `oak build`), with the restrictions of the compiled
// lanes on, and returns its error diagnostics. It also holds the program
// to the two parts of the judgment (requireRefusalsKeptApart).
func checkValueTypes(t *testing.T, source string) []*diagnostic.Diagnostic {
	t.Helper()
	requireRefusalsKeptApart(t, source)
	return checkValueTypesWith(t, source, true)
}

// checkValueTypesWith checks one program with the restrictions of the
// compiled lanes on or off (SetCompiledLaneChecks).
func checkValueTypesWith(t *testing.T, source string, compiledLaneChecks bool) []*diagnostic.Diagnostic {
	t.Helper()
	errors, _ := checkValueTypesBy(t, source, compiledLaneChecks)
	return errors
}

// checkValueTypesBy is checkValueTypesWith, and returns the checker, which
// knows which of the errors are restrictions of the compiled lanes.
func checkValueTypesBy(t *testing.T, source string, compiledLaneChecks bool) ([]*diagnostic.Diagnostic, *TypeChecker) {
	t.Helper()
	tc := setupTypeChecker(source)
	tc.SetCompiledLaneChecks(compiledLaneChecks)
	tc.CheckProgram(parseSyntaxSpec(t, source))
	var errors []*diagnostic.Diagnostic
	for _, d := range tc.Diagnostics() {
		if d.Severity == diagnostic.SeverityError {
			errors = append(errors, d)
		}
	}
	return errors, tc
}

// requireRefusalsKeptApart holds one program to what the compilation relies
// on when it reports the compiled lanes' restrictions as a phase of their
// own (compiler/value_types.go): with the restrictions off the checker
// marks nothing, and with them on every error it does not mark is one the
// language makes, an error the same program receives with them off. A
// restriction therefore never leaves an unmarked error behind it, which
// would be reported as the language's.
func requireRefusalsKeptApart(t *testing.T, source string) {
	t.Helper()
	type site struct {
		code, title string
		at          lsp.Range
	}
	language := map[site]bool{}
	off, checker := checkValueTypesBy(t, source, false)
	for _, d := range off {
		if checker.CompiledLaneRefusal(d) {
			t.Errorf("with the compiled-lane checks off, %s is marked as their refusal: %s\n%s", d.Code, d.Title, source)
		}
		language[site{d.Code, d.Title, d.Range}] = true
	}
	on, checker := checkValueTypesBy(t, source, true)
	for _, d := range on {
		if checker.CompiledLaneRefusal(d) || language[site{d.Code, d.Title, d.Range}] {
			continue
		}
		t.Errorf("with the compiled-lane checks on, %s is not marked as their refusal and the language does not make it: %s\n%s\nwith the checks off:\n%s", d.Code, d.Title, source, diagnosticTexts(off))
	}
}

func diagnosticTexts(diagnostics []*diagnostic.Diagnostic) string {
	var out strings.Builder
	for _, d := range diagnostics {
		out.WriteString(d.PlainText())
		out.WriteString("\n")
	}
	return out.String()
}

// A type with no runtime representation is refused where it is written as
// the type of a value (docs/spec/20-types.md section 3.2): a binding, a
// parameter, a result, a field, an element, a payload, a type argument that
// the declaration stores, and a construction. The review found each of these
// accepted and then refused by the C compiler (type-system F8 and F9,
// adt-patterns-records F8).
func TestTypesWithoutRepresentationAreNotValueTypes(t *testing.T) {
	const structs = "A: type = struct { x: u8 }\nB: type = struct { y: u8 }\n"
	const composed = "Point2: type = struct { x: i32, y: i32 }\nPoint3: type = Point2 & { z: i32 }\n"
	const marker = "Marker: type = struct { }\n"
	const option = "Option[T]: type = | Some: T | None\n"
	tests := []struct {
		name   string
		source string
		want   string
	}{
		// any: docs/spec/20-types.md section 2.
		{"any binding", "main: (): i32 = { x: any; 0 }\n", "variable x: any is not a value type"},
		{"any global", "g: any\nmain: (): i32 = 0\n", "variable g: any is not a value type"},
		{"any parameter", "f: (x: any): u32 = 1\n", "parameter x of f: any is not a value type"},
		{"any result", "f: (): any = f()\n", "function f: result: any is not a value type"},
		{"any struct field", "Box: type = struct { v: any }\n", "record type Box field v: any is not a value type"},
		{"any shape field", "Box: type = { v: any }\n", "record type Box field v: any is not a value type"},
		{"any element", "main: (): i32 = { xs: [4]any; 0 }\n", "variable xs: any (in [4]any) is not a value type"},
		{"any view element", "f: (v: []any): u32 = 1\n", "parameter v of f: any (in []any) is not a value type"},
		{"any span element", "f: (v: [*]any): u32 = 1\n", "parameter v of f: any (in [*]any) is not a value type"},
		{"any payload", "T: type = | A: any | B\n", "ADT T variant A: payload: any is not a value type"},
		{"any sum argument", option + "main: (): i32 = { o: Option[any] = .None; 0 }\n", "variable o: any (in Option[any]) is not a value type"},
		{"any record argument", "Box[T]: type = struct { v: T }\nmain: (): i32 = { b: Box[any]; 0 }\n", "type argument 1 of Box: any is not a value type"},
		{"any function argument", "keep[T]: (x: T): u32 = 1\nstop: (): never = stop()\nmain: (): i32 = { n: u32 = keep[any](stop()); 0 }\n", "type argument 1 of keep: any is not a value type"},
		{"any function type parameter", "apply: (g: (any) -> u32): u32 = 1\n", "parameter g of apply: any (in fn(any) -> u32) is not a value type"},
		{"any alias", "Top: type = any\n", "ADT Top variant Top: payload: any is not a value type"},

		// never: docs/spec/20-types.md section 2.
		{"never parameter", "f: (n: never): u32 = 1\n", "parameter n of f: never is not a value type"},
		{"never field", "S: type = struct { n: never, k: u8 }\n", "record type S field n: never is not a value type"},
		{"never element", "f: (xs: [4]never): u32 = 1\n", "parameter xs of f: never (in [4]never) is not a value type"},
		{"never view element", "f: (xs: []never): u32 = 1\n", "parameter xs of f: never (in []never) is not a value type"},
		{"never payload", "T: type = | A: never | B\n", "ADT T variant A: payload: never is not a value type"},
		{"never sum argument", option + "main: (): i32 = { o: Option[never] = .None; 0 }\n", "variable o: never (in Option[never]) is not a value type"},
		{"never function type parameter", "apply: (g: (never) -> u32): u32 = 1\n", "parameter g of apply: never (in fn(never) -> u32) is not a value type"},

		// An intersection and an interface: docs/spec/20-types.md sections 3.1, 7 and 8.
		{"intersection binding", structs + "main: (): i32 = { v: A & B; 0 }\n", "variable v: A & B is not a value type"},
		{"intersection parameter", structs + "f: (v: A & B): u8 = 1\n", "parameter v of f: A & B is not a value type"},
		{"intersection field", structs + "S: type = struct { v: A & B, n: u8 }\n", "record type S field v: A & B is not a value type"},
		{"interface binding", "Reader: interface = fn (self) read() -> u32\nmain: (): i32 = { r: Reader; 0 }\n", "variable r: Reader is not a value type"},
		{"interface parameter", "Reader: interface = fn (self) read() -> u32\nuse: (r: Reader): u32 = 1\n", "parameter r of use: Reader is not a value type"},

		// A record shape that no declaration names: docs/spec/40-records.md sections 1 and 15.
		{"anonymous shape binding", "main: (): i32 = { x: { a: u8 } = { a: 1 }; i32(x.a) }\n", "variable x: the record shape { a: u8 } is not a value type"},
		{"anonymous shape inferred", "main: (): i32 = { x := { a: u8(1) }; i32(x.a) }\n", "variable x: the record shape { a: u8 } is not a value type"},
		{"anonymous shape parameter", "f: (v: { a: u8, b: u8 }): u8 = v.a + v.b\n", "parameter v of f: the record shape { a: u8, b: u8 } is not a value type"},
		{"anonymous shape field", "S: type = struct { p: { a: u8 }, n: u8 }\n", "record type S field p: the record shape { a: u8 } is not a value type"},
		{"anonymous shape element", "main: (): i32 = { xs: [2]{ a: u8 }; 0 }\n", "variable xs: the record shape { a: u8 } (in [2]{ a: u8 }) is not a value type"},
		{"anonymous shape payload", "T: type = | A: { a: u8 } | B\n", "ADT T variant A: payload: the record shape { a: u8 } is not a value type"},
		{"anonymous shape temporary", "main: (): i32 = i32({ a: u8(5) }.a)\n", "record literal: the record shape { a: u8 } is not a value type"},
		{"extensible record binding", "S: type = struct { a: u8 }\nmain: (): i32 = { s: S = S { a: 1 }; x: { r | a: u8 } = s; i32(x.a) }\n", "variable x: the extensible record { r | a: u8 } is not a value type"},

		// A composed record: docs/spec/40-records.md section 10.
		{"composed binding", composed + "main: (): i32 = { p: Point3 = Point3 { x: 1, y: 2, z: 3 }; p.x + p.y + p.z }\n", "variable p: Point3 is not a value type"},
		{"composed construction", composed + "main: (): i32 = { p := Point3 { x: 1, y: 2, z: 3 }; 0 }\n", "record literal Point3: Point3 is not a value type"},
		{"composed temporary", composed + "main: (): i32 = Point3 { x: 1, y: 2, z: 3 }.z\n", "record literal Point3: Point3 is not a value type"},
		{"composed parameter", composed + "f: (p: Point3): i32 = p.x\n", "parameter p of f: Point3 is not a value type"},
		{"composed field", composed + "Holder: type = struct { p: Point3, n: u8 }\n", "record type Holder field p: Point3 is not a value type"},
		{"composed sum argument", composed + option + "main: (): i32 = { o: Option[Point3] = .None; 5 }\n", "variable o: Point3 (in Option[Point3]) is not a value type"},
		{"composed shapes", "Named: type = { label: u32 }\nAged: type = { age: i32 }\nPerson: type = Named & Aged\nmain: (): i32 = { p: Person = { label: 7, age: 30 }; p.age }\n", "variable p: Person is not a value type"},

		// A record with no fields: docs/spec/40-records.md section 11.
		{"empty struct binding", marker + "main: (): i32 = { m: Marker; 0 }\n", "variable m: Marker is not a value type"},
		{"empty struct parameter", marker + "f: (m: Marker): i32 = 1\n", "parameter m of f: Marker is not a value type"},
		{"empty struct result", marker + "g: (): () = {}\nmk: (): Marker = g()\n", "function mk: result: Marker is not a value type"},
		// A zero-sized field (docs/spec/40-records.md section 6): the
		// record that holds one has no layout on a compiled lane.
		{"empty struct field", marker + "S: type = struct { m: Marker, n: u8 }\nn_of: (s: S): u8 = s.n\n", "record type S field m: Marker is not a value type"},
		{"empty struct field of a shape", marker + "S: type = { m: Marker, n: u8 }\n", "record type S field m: Marker is not a value type"},
		{"empty struct field of a template", marker + "Box[T]: type = struct { v: T, n: u8 }\nn_of: (b: Box[Marker]): u8 = b.n\n", "type argument 1 of Box: Marker is not a value type"},
		{"anonymous shape record argument", "Box[T]: type = struct { v: T, n: u8 }\nn_of: (b: Box[{ a: u8 }]): u8 = b.n\n", "type argument 1 of Box: the record shape { a: u8 } is not a value type"},
		{"composed record argument", composed + "Box[T]: type = struct { v: T, n: u8 }\nn_of: (b: Box[Point3]): u8 = b.n\n", "type argument 1 of Box: Point3 is not a value type"},
		{"empty struct element field", marker + "S: type = struct { ms: [2]Marker, n: u8 }\n", "record type S field ms: Marker (in [2]Marker) is not a value type"},
		{"empty struct element", marker + "main: (): i32 = { xs: [4]Marker; 7 }\n", "variable xs: Marker (in [4]Marker) is not a value type"},
		{"empty struct payload", marker + "T: type = | A: Marker | B\n", "ADT T variant A: payload: Marker is not a value type"},
		{"empty struct stored argument", marker + option + "main: (): i32 = { o: Option[Marker] = .None; 7 }\n", "variable o: Marker (in Option[Marker]) is not a value type"},
		{"empty struct stored record argument", marker + "Row[T]: type = struct { vs: [2]T }\nmain: (): i32 = { r: Row[Marker]; 7 }\n", "type argument 1 of Row: Marker is not a value type"},
		{"empty struct through a nested application", marker + "Box[T]: type = struct { v: T, n: u8 }\nOuter[T]: type = struct { b: Box[T] }\nn_of: (o: Outer[Marker]): u8 = o.b.n\n", "type argument 1 of Outer: Marker is not a value type"},
		{"empty struct function argument", marker + "keep[T]: (x: T, n: u32): u32 = n\nmk: (): Marker = Marker { }\nmain: (): i32 = i32_bits_u32(keep(mk(), 7))\n", "Marker is not a value type"},
		{"composed function argument", composed + "x_of[T]: (p: T, n: i32): i32 = n\nmain: (): i32 = { p: Point3 = Point3 { x: 1, y: 2, z: 3 }; x_of(p, 4) }\n", "Point3 is not a value type"},
		{"empty struct construction", marker + "main: (): i32 = { Marker { }; 7 }\n", "record literal Marker: Marker is not a value type"},
		{"empty shape binding", "E: type = { }\nmain: (): i32 = { e: E; 0 }\n", "variable e: E is not a value type"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			errors := checkValueTypes(t, tt.source)
			found := false
			for _, d := range errors {
				if d.Code != CodeNotValueType {
					continue
				}
				if !strings.Contains(d.Title, tt.want) {
					t.Errorf("%s reports %q, want it to say %q", CodeNotValueType, d.Title, tt.want)
				}
				hasHelp := false
				for _, advice := range d.Advice {
					hasHelp = hasHelp || advice.Kind == diagnostic.AdviceHelp
				}
				if !hasHelp {
					t.Errorf("%q does not say what to write instead", d.Title)
				}
				found = true
			}
			if !found {
				t.Fatalf("no %s for\n%s\ngot:\n%s", CodeNotValueType, tt.source, diagnosticTexts(errors))
			}
		})
	}
}

// The rule refuses nothing that has a representation, and nothing that is
// not the type of a value: a result of type never, a binding that a
// computation which does not return initializes, a declared semantic record
// used as itself, a shape or a composed record used as a constraint, an
// extensible record as a function's parameter, a contextual record literal,
// and a record with no fields used as a phantom type argument.
func TestValueTypesAdmitted(t *testing.T) {
	tests := []struct {
		name   string
		source string
	}{
		{"never result", "stop: (): never = stop()\nmain: (): i32 = true ? 7 | stop()\n"},
		{"never initialized binding", "stop: (): never = stop()\nmain: (): i32 = { x: never = stop(); 0 }\n"},
		{"never inferred binding", "stop: (): never = stop()\nmain: (): i32 = { x := stop(); 0 }\n"},
		{"never function type result", "stop: (): never = stop()\napply: (g: () -> never): i32 = 7\nmain: (): i32 = apply(stop)\n"},
		{"unit binding", "g: (): () = {}\nmain: (): i32 = { x: () = g(); 0 }\n"},
		{"declared shape as itself", "A: type = { x: u8, y: u32 }\nf: (a: A): u32 = a.y\nmain: (): i32 = { a: A = A { x: 1, y: 7 }; b: A = a; xs: [2]A; i32_bits_u32(f(b)) }\n"},
		{"contextual literal", "A: type = { x: u8, y: u32 }\nf: (a: A): u32 = a.y\nmain: (): i32 = { a: A = { x: 2, y: 9 }; i32_bits_u32(f({ x: 2, y: 9 })) + i32(a.x) }\n"},
		{"shape constraint", "u8_ab: type = { a, b: u8 }\nAB: type = struct { a: u8, b: u8 }\nBA: type = struct { b: u8, a: u8 }\nsum[T: u8_ab]: (v: T): u8 = v.a + v.b\nmain: (): i32 = { x: AB = AB { a: 1, b: 2 }; y: BA = BA { b: 4, a: 3 }; i32(sum(x)) + i32(sum(y)) }\n"},
		{"composed constraint", "Named: type = { label: u32 }\nAged: type = { age: i32 }\nPerson: type = Named & Aged\nStored: type = struct { label: u32, age: i32 }\nlabel_of[T: Person]: (r: T): u32 = r.label\nmain: (): i32 = { s: Stored = Stored { label: 7, age: 30 }; i32_bits_u32(label_of(s)) }\n"},
		{"composed declaration alone", "Point2: type = struct { x: i32, y: i32 }\nPoint3: type = Point2 & { z: i32 }\nmain: (): i32 = 5\n"},
		{"extensible record parameter", "AB: type = struct { a: u8, b: u8 }\nf: (v: { r | a: u8 }): u8 = v.a\nmain: (): i32 = { x: AB = AB { a: 5, b: 2 }; i32(f(x)) }\n"},
		{"phantom record argument", "Fresh: type = struct { }\nSealed: type = struct { }\nSegment[S]: type = struct { id: u32 }\nseal: (s: Segment[Fresh]): Segment[Sealed] = Segment { id: s.id }\nmain: (): i32 = { s: Segment[Fresh] = Segment { id: 7 }; t: Segment[Sealed] = seal(s); i32_bits_u32(t.id) }\n"},
		{"phantom sum argument", "Fresh: type = struct { }\nTagged[S]: type = | Val: u32 | Empty\nmain: (): i32 = { t: Tagged[Fresh] = .Val(7); t ? | .Val(v) => i32_bits_u32(v) | .Empty => 1 }\n"},
		{"phantom function argument", "Fresh: type = struct { }\nSegment[S]: type = struct { id: u32 }\nmake[S]: (id: u32): Segment[S] = Segment { id: id }\nmain: (): i32 = { s: Segment[Fresh] = make[Fresh](7); i32_bits_u32(s.id) }\n"},
		{"phantom through a nested application", "Fresh: type = struct { }\nIdx[S]: type = struct { raw: u32 }\nOption[T]: type = | Some: T | None\nmain: (): i32 = { o: Option[Idx[Fresh]] = .None; 0 }\n"},
		{"empty declaration alone", "Marker: type = struct { }\nE: type = { }\nmain: (): i32 = 7\n"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			if errors := checkValueTypes(t, tt.source); len(errors) != 0 {
				t.Fatalf("rejected:\n%s\n%s", tt.source, diagnosticTexts(errors))
			}
		})
	}
}

// The compiled lanes refuse a record value at a position of another
// declared record, and `==` between two declared records
// (docs/spec/90-backend.md section 5b, docs/spec/20-types.md section 5.1).
// The review found a struct accepted where a declared shape was expected,
// and one declared shape where another was, in every position; the C
// compiler then refused the two different structs. Each position reports
// the flow in its own words, the report is marked as the lanes', and the
// language admits the program: the interpreter runs it.
func TestDeclaredRecordsDoNotInterchange(t *testing.T) {
	const decls = "A: type = { x: u8, y: u32 }\nS: type = struct { x: u8, y: u32 }\n"
	tests := []struct {
		name   string
		source string
		want   string
	}{
		{"argument", "u8_ab: type = { a, b: u8 }\nAB: type = struct { a: u8, b: u8 }\nsum: (v: u8_ab): u8 = v.a + v.b\nmain: (): i32 = { x: AB = AB { a: 1, b: 2 }; i32(sum(x)) }\n", "argument 1: expected u8_ab, got AB"},
		{"shape to shape", "Meters: type = { v: u32 }\nFeet: type = { v: u32 }\nalt: (m: Meters): u32 = m.v\nmain: (): i32 = { f: Feet = Feet { v: 3 }; i32_bits_u32(alt(f)) }\n", "argument 1: expected Meters, got Feet"},
		{"binding", decls + "main: (): i32 = { s: S = S { x: 1, y: 7 }; a: A = s; i32(a.x) }\n", "variable a: expected type A, got S"},
		{"typed literal", decls + "main: (): i32 = { a: A = S { x: 4, y: 7 }; i32(a.x) }\n", "variable a: expected type A, got S"},
		{"assignment", decls + "main: (): i32 = { s: S = S { x: 4, y: 7 }; a: A = A { x: 1, y: 2 }; a = s; i32(a.x) }\n", "variable a has type A, cannot assign S"},
		{"result", decls + "conv: (s: S): A = s\n", "function conv: expected return type A, got S"},
		{"field", decls + "Outer: type = struct { inner: A }\nmain: (): i32 = { s: S = S { x: 1, y: 7 }; o: Outer = Outer { inner: s }; i32(o.inner.x) }\n", "field inner expects A, got S"},
		{"element", decls + "main: (): i32 = { s: S = S { x: 1, y: 7 }; xs: [2]A = [s, s]; i32(xs[1].x) }\n", "array element 0: expected type A, got S"},
		{"payload", decls + "Opt: type = | Some: A | None\nmain: (): i32 = { s: S = S { x: 1, y: 7 }; o: Opt = .Some(s); 0 }\n", "A"},
		{"arm", decls + "main: (): i32 = { s: S = S { x: 4, y: 7 }; a: A = A { x: 1, y: 2 }; b: A = true ? s | a; i32(b.x) }\n", "expected type A, got S"},
		{"match arm", decls + "Pick: type = | L | R\nchoose: (p: Pick, s: S, a: A): A = p ? | .L => s | .R => a\n", "match arm: expected type A, got S"},
		{"global", decls + "g: A = S { x: 4, y: 7 }\nmain: (): i32 = i32(g.x)\n", "expected type A, got S"},
		{"field assignment", decls + "Outer: type = struct { inner: A, n: u8 }\nmain: (): i32 = { o: Outer = Outer { inner: A { x: 1, y: 2 }, n: 0 }; o.inner = S { x: 5, y: 2 }; i32(o.inner.x) }\n", "cannot assign S to field inner of type A"},
		{"element assignment", decls + "main: (): i32 = { xs: [2]A = [A { x: 1, y: 2 }, A { x: 3, y: 4 }]; xs[0] = S { x: 6, y: 2 }; i32(xs[0].x) }\n", "cannot assign S to element type A"},
		{"template field", decls + "Box[T]: type = struct { v: T }\nmain: (): i32 = { b: Box[A] = Box { v: S { x: 9, y: 2 } }; i32(b.v.x) }\n", "field v expects A, got S"},
		{"inferred type argument", decls + "id[T]: (x: T): T = x\nuse: (a: A): u8 = a.x\nmain: (): i32 = i32(use(id(S { x: 4, y: 2 })))\n", "argument 1: expected A, got S"},
		{"explicit type argument", decls + "id[T]: (x: T): T = x\nmain: (): i32 = i32(id[A](S { x: 4, y: 2 }).x)\n", "expected A, got S"},
		{"receiver", decls + "x_of: (a: A): u8 = a.x\nmain: (): i32 = { s: S = S { x: 4, y: 2 }; i32(s.x_of()) }\n", "expected A, got S"},
		{"pipeline", decls + "x_of: (a: A): u8 = a.x\nmain: (): i32 = { s: S = S { x: 4, y: 2 }; i32(s |> x_of()) }\n", "expected A, got S"},
		{"bound operator operand", decls + "operator(+) add: (l: A, r: A): u8 = l.x + r.x\nmain: (): i32 = { s: S = S { x: 1, y: 2 }; a: A = A { x: 3, y: 4 }; i32(a + s) }\n", "right operand S does not match A"},
		{"function literal result", decls + "main: (): i32 = { g := fn(s: S): A = s; i32(g(S { x: 4, y: 2 }).x) }\n", "expected return type A, got S"},
		{"function literal argument", decls + "apply: (g: (A) -> u8, a: A): u8 = g(a)\nmain: (): i32 = i32(apply(fn(a: A): u8 = a.x, S { x: 4, y: 2 }))\n", "argument 2: expected A, got S"},
		{"method argument", decls + "Pick: type = | L | R\nfn (p: Pick) x_of(a: A): u8 = a.x\nmain: (): i32 = { p: Pick = .L; i32(p.x_of(S { x: 4, y: 2 })) }\n", "expected A, got S"},
		{"equality", decls + "main: (): i32 = { s: S = S { x: 1, y: 2 }; a: A = A { x: 1, y: 2 }; s == a ? 1 | 0 }\n", "operator == requires operands of one declared record, got S and A"},
		{"inequality", "Meters: type = { v: u8 }\nFeet: type = { v: u8 }\nmain: (): i32 = { m: Meters = Meters { v: 1 }; f: Feet = Feet { v: 1 }; m != f ? 1 | 0 }\n", "operator != requires operands of one declared record, got Meters and Feet"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			errors, checker := checkValueTypesBy(t, tt.source, true)
			text := diagnosticTexts(errors)
			if len(errors) == 0 || !strings.Contains(text, tt.want) {
				t.Fatalf("want a mismatch that says %q for\n%s\ngot:\n%s", tt.want, tt.source, text)
			}
			// The flow is the compiled lanes' to refuse, in every position:
			// each error is marked as theirs, and the language admits the
			// program.
			for _, d := range errors {
				if !checker.CompiledLaneRefusal(d) {
					t.Errorf("%s is not marked as a refusal of the compiled lanes: %s", d.Code, d.Title)
				}
			}
			if admitted := checkValueTypesWith(t, tt.source, false); len(admitted) != 0 {
				t.Errorf("refused with the compiled-lane checks off:\n%s\n%s", tt.source, diagnosticTexts(admitted))
			}
		})
	}

	// The mismatch says what to write instead: the constraint form, which
	// is the position a shape is satisfied in.
	errors := checkValueTypes(t, tests[0].source)
	text := diagnosticTexts(errors)
	if !strings.Contains(text, "[T: u8_ab]") || !strings.Contains(text, "u8_ab { ... }") {
		t.Fatalf("the refused flow does not say what to write instead:\n%s", text)
	}
	for _, d := range errors {
		if d.Code != CodeTypeMismatch {
			t.Fatalf("a refused record flow is a type mismatch (%s), got %s: %s", CodeTypeMismatch, d.Code, d.Title)
		}
	}
}

// A named struct with no fields is a nominal type of its own, not Unit and
// not another empty struct (docs/spec/40-records.md section 11): as a
// phantom argument it keeps two instances of one template apart. The review
// found it canonicalized to Unit, so that a template could not be
// instantiated with it at all (type-system F9).
func TestEmptyStructsKeepTheirIdentity(t *testing.T) {
	source := "Thread: type = struct { }\nTimer: type = struct { }\nIdx[T]: type = struct { raw: u32 }\n" +
		"use_thread: (i: Idx[Thread]): u32 = i.raw\n" +
		"main: (): i32 = { t: Idx[Timer] = Idx { raw: 4 }; i32_bits_u32(use_thread(t)) }\n"
	errors := checkValueTypes(t, source)
	text := diagnosticTexts(errors)
	if len(errors) != 1 || errors[0].Code != CodeTypeMismatch || !strings.Contains(text, "argument 1: expected Idx_Thread, got Idx_Timer") {
		t.Fatalf("want one mismatch between the two instances, got:\n%s", text)
	}
}

// A record literal that is refused keeps its type, so the expression
// around it is checked as written and the refusal is the only error. A
// field read of an untyped literal used to leave its expression without a
// type, and a theorem whose body was that comparison was reported a second
// time, without a position, for not returning Bool.
func TestRefusedRecordLiteralIsTheOnlyError(t *testing.T) {
	const composed = "Point2: type = struct { x: i32, y: i32 }\nPoint3: type = Point2 & { z: i32 }\n"
	for _, source := range []string{
		"anon: theorem (x: u8) { { code: 42 }.code == 42 }\n",
		"main: (): i32 = i32({ a: u8(5) }.a)\n",
		composed + "main: (): i32 = Point3 { x: 1, y: 2, z: 3 }.z\n",
		composed + "main: (): i32 = { p := Point3 { x: 1, y: 2, z: 3 }; p.x + p.y + p.z }\n",
		"Marker: type = struct { }\nmain: (): i32 = { m := Marker { }; 7 }\n",
	} {
		errors := checkValueTypes(t, source)
		if len(errors) != 1 || errors[0].Code != CodeNotValueType {
			t.Errorf("want %s alone for\n%s\ngot:\n%s", CodeNotValueType, source, diagnosticTexts(errors))
		}
	}
}

// The judgment has two parts (docs/spec/20-types.md section 3.2). What the
// language rules out is refused whatever the switch says. What has a
// meaning and no compiled representation is refused while the switch is
// on, which is how the compilation sets it for `oak vet` and for a build,
// and admitted with it off, as the checker admitted it before the
// restriction existed: that is how the interpreter behind `oak prove` and
// the REPL runs these programs.
func TestCompiledLaneChecksAreOneSwitch(t *testing.T) {
	const shapes = "u8_ab: type = { a, b: u8 }\nAB: type = struct { a: u8, b: u8 }\nBA: type = struct { b: u8, a: u8 }\nsum: (v: u8_ab): u8 = v.a + v.b\n"
	const composed = "Point2: type = struct { x: u8, y: u8 }\nPoint3: type = Point2 & { z: u8 }\n"
	const marker = "Marker: type = struct { }\n"
	compiledLanes := []struct {
		name, source, code string
	}{
		{"struct at a declared shape", shapes + "sums_ab: theorem (x: u8) { sum(AB { a: 40, b: 2 }) == u8(42) }\nsums_ba: theorem (x: u8) { sum(BA { b: 2, a: 40 }) == u8(42) }\n", CodeTypeMismatch},
		{"declared shape at another", "Meters: type = { v: u8 }\nFeet: type = { v: u8 }\nalt: (m: Meters): u8 = m.v\nfeet: theorem (x: u8) { alt(Feet { v: x }) == x }\n", CodeTypeMismatch},
		{"struct bound to a declared shape", shapes + "main: (): i32 = { x: AB = AB { a: 1, b: 2 }; v: u8_ab = x; i32(v.a) }\n", CodeTypeMismatch},
		{"anonymous record literal", "anon: theorem (x: u8) { { code: 42 }.code == 42 }\n", CodeNotValueType},
		{"anonymous record binding", "anon: theorem (x: u8) {\n  r := { code: x }\n  r.code == x\n}\n", CodeNotValueType},
		{"anonymous record annotation", "main: (): i32 = { r: { code: i32 } = { code: 200 }; r.code }\n", CodeNotValueType},
		{"extensible record binding", "S: type = struct { a: u8 }\next: theorem (x: u8) {\n  s: S = S { a: x }\n  e: { r | a: u8 } = s\n  e.a == x\n}\n", CodeNotValueType},
		{"composed record value", composed + "made: theorem (v: u8) {\n  p: Point3 = Point3 { x: v, y: 2, z: 3 }\n  p.x == v\n}\n", CodeNotValueType},
		{"composed record construction", composed + "main: (): i32 = i32(Point3 { x: 1, y: 2, z: 3 }.z)\n", CodeNotValueType},
		{"zero-sized binding", marker + "zero: theorem (x: u8) {\n  m: Marker\n  x == x\n}\n", CodeNotValueType},
		{"zero-sized parameter and construction", marker + "keep: (m: Marker, x: u8): u8 = x\nmade: theorem (x: u8) { keep(Marker { }, x) == x }\n", CodeNotValueType},
	}
	for _, tt := range compiledLanes {
		t.Run(tt.name, func(t *testing.T) {
			refused := checkValueTypesWith(t, tt.source, true)
			if len(refused) == 0 {
				t.Fatalf("accepted with the compiled-lane checks on:\n%s", tt.source)
			}
			for _, d := range refused {
				if d.Code != tt.code {
					t.Errorf("with the checks on: want %s alone, got %s: %s", tt.code, d.Code, d.Title)
				}
			}
			if admitted := checkValueTypesWith(t, tt.source, false); len(admitted) != 0 {
				t.Fatalf("refused with the compiled-lane checks off:\n%s\n%s", tt.source, diagnosticTexts(admitted))
			}
		})
	}

	language := []struct {
		name, source string
	}{
		{"any", "top: theorem (x: u8) {\n  t: any\n  x == x\n}\n"},
		{"never parameter", "f: (n: never): u32 = 1\n"},
		{"meet in an annotation", "A: type = struct { x: u8 }\nB: type = struct { y: u8 }\nmain: (): i32 = { v: A & B; 0 }\n"},
		{"interface", "Reader: interface = fn (self) read() -> u32\nmain: (): i32 = { r: Reader; 0 }\n"},
		// Nominal identity is the language as well (section 5.1): a struct
		// position takes its own declaration, and an empty struct is
		// neither Unit nor another empty struct (docs/spec/40-records.md
		// section 11).
		{"declared shape at a struct", shapes + "main: (): i32 = { v: u8_ab = { a: 1, b: 2 }; x: AB = v; i32(x.a) }\n"},
		{"unit at an empty struct", marker + "g: (): () = {}\nmain: (): i32 = { m: Marker = g(); 0 }\n"},
		{"one empty struct at another", marker + "Other: type = struct { }\nf: (m: Marker): i32 = 1\nmain: (): i32 = { o: Other; f(o) }\n"},
	}
	for _, tt := range language {
		t.Run(tt.name, func(t *testing.T) {
			for _, on := range []bool{true, false} {
				if errors := checkValueTypesWith(t, tt.source, on); len(errors) == 0 {
					t.Fatalf("accepted with the compiled-lane checks on=%v:\n%s", on, tt.source)
				}
			}
		})
	}

	// The message for a flow that only the compiled lanes refuse says so.
	// A mismatch that the language makes does not.
	text := diagnosticTexts(checkValueTypesWith(t, compiledLanes[2].source, true))
	if !strings.Contains(text, "the C backend converts neither to the other") || !strings.Contains(text, "[T: u8_ab]") {
		t.Fatalf("a flow the compiled lanes refuse is not explained:\n%s", text)
	}
	text = diagnosticTexts(checkValueTypesWith(t, language[4].source, true))
	if strings.Contains(text, "the C backend converts") || !strings.Contains(text, "expected type AB, got u8_ab") {
		t.Fatalf("a nominal mismatch is explained as a restriction of the compiled lanes:\n%s", text)
	}
}
