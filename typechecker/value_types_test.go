package typechecker

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// checkValueTypes checks one program and returns its error diagnostics.
func checkValueTypes(t *testing.T, source string) []*diagnostic.Diagnostic {
	t.Helper()
	tc := setupTypeChecker(source)
	tc.CheckProgram(parseSyntaxSpec(t, source))
	var errors []*diagnostic.Diagnostic
	for _, d := range tc.Diagnostics() {
		if d.Severity == diagnostic.SeverityError {
			errors = append(errors, d)
		}
	}
	return errors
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
		{"empty struct element field", marker + "S: type = struct { ms: [2]Marker, n: u8 }\n", "record type S field ms: Marker (in [2]Marker) is not a value type"},
		{"empty struct element", marker + "main: (): i32 = { xs: [4]Marker; 7 }\n", "variable xs: Marker (in [4]Marker) is not a value type"},
		{"empty struct payload", marker + "T: type = | A: Marker | B\n", "ADT T variant A: payload: Marker is not a value type"},
		{"empty struct stored argument", marker + option + "main: (): i32 = { o: Option[Marker] = .None; 7 }\n", "variable o: Marker (in Option[Marker]) is not a value type"},
		{"empty struct stored record argument", marker + "Row[T]: type = struct { vs: [2]T }\nmain: (): i32 = { r: Row[Marker]; 7 }\n", "record type Row field vs: Marker (in [2]Marker) is not a value type"},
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
		// A zero-sized field (docs/spec/40-records.md section 6).
		{"empty struct field", "Marker: type = struct { }\nS: type = struct { m: Marker, n: u8 }\nn_of: (s: S): u8 = s.n\n"},
		{"empty struct field of a template", "Marker: type = struct { }\nBox[T]: type = struct { v: T, n: u8 }\nn_of: (b: Box[Marker]): u8 = b.n\n"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			if errors := checkValueTypes(t, tt.source); len(errors) != 0 {
				t.Fatalf("rejected:\n%s\n%s", tt.source, diagnosticTexts(errors))
			}
		})
	}
}

// A record value flows only to a position of its own declared type
// (docs/spec/20-types.md sections 5 and 5.1). The review found a struct
// accepted where a declared shape was expected, and one declared shape where
// another was, in every position; the C compiler then refused the two
// different structs.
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
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			errors := checkValueTypes(t, tt.source)
			text := diagnosticTexts(errors)
			if len(errors) == 0 || !strings.Contains(text, tt.want) {
				t.Fatalf("want a mismatch that says %q for\n%s\ngot:\n%s", tt.want, tt.source, text)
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

	// A layout query has no storage to describe.
	errors = checkValueTypes(t, "Marker: type = struct { }\nmain: (): i32 = i32_bits_u32(size_of[Marker]())\n")
	if text := diagnosticTexts(errors); !strings.Contains(text, "Marker has no fields and is not a value type") {
		t.Fatalf("size_of of a record with no fields: got:\n%s", text)
	}
}
