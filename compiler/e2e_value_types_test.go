package compiler

import (
	"errors"
	"strings"
	"testing"
)

// Value types (docs/spec/20-types.md section 3.2, docs/spec/90-backend.md
// section 5b): a type with no runtime representation is refused by the
// checker where it is written, so the check that `oak vet` runs and the
// build agree on it. Each program here is one the review found accepted by
// the checker and then refused by the C compiler (type-system F8 and F9,
// adt-patterns-records F8); none may reach C emission. What the language
// rules out fails the typecheck phase. What only the compiled lanes refuse
// fails the values phase, unless the program has an error of the
// language's as well, which is then the phase and lists both.
func TestTypesWithoutRepresentationStopBeforeC(t *testing.T) {
	cases := []struct {
		name, phase, code, source string
		line, column              int    // 1-based position of the primary range
		message                   string // a fragment of the current wording
	}{
		{"shape parameter takes a struct", "values", "OAK-T1101",
			"u8_ab: type = { a, b: u8 }\nAB: type = struct { a: u8, b: u8 }\nBA: type = struct { b: u8, a: u8 }\nsum: (v: u8_ab): u8 = v.a + v.b\nmain: (): i32 = { x: AB = AB { a: 1, b: 2 }; y: BA = BA { b: 4, a: 3 }; (sum(x) == 3 && sum(y) == 7) ? 0 | 1 }\n",
			5, 78, "argument 1: expected u8_ab, got AB"},
		{"declared shapes interchange", "values", "OAK-T1101",
			"Meters: type = { v: u32 }\nFeet: type = { v: u32 }\nalt: (m: Meters): u32 = m.v\nmain: (): i32 = { f: Feet = Feet { v: 3 }; i32_bits_u32(alt(f)) }\n",
			4, 61, "argument 1: expected Meters, got Feet"},
		{"declared records compared", "values", "OAK-T1103",
			"u8_ab: type = { a, b: u8 }\nAB: type = struct { a: u8, b: u8 }\nmain: (): i32 = { s: AB = AB { a: 1, b: 2 }; v: u8_ab = u8_ab { a: 1, b: 2 }; s == v ? 0 | 1 }\n",
			3, 81, "operator == requires operands of one declared record, got AB and u8_ab"},
		{"composed record", "values", "OAK-T0901",
			"Point2: type = { x: i32, y: i32 }\nPoint3: type = Point2 & { z: i32 }\nmain: (): i32 = { q: Point3 = Point3 { x: 1, y: 2, z: 3 }; (q.x + q.y + q.z == 6) ? 0 | 1 }\n",
			3, 22, "variable q: Point3 is not a value type"},
		{"composed record construction", "values", "OAK-T0901",
			"Point2: type = struct { x: i32, y: i32 }\nPoint3: type = Point2 & { z: i32 }\nmain: (): i32 = Point3 { x: 1, y: 2, z: 3 }.z\n",
			3, 24, "record literal Point3: Point3 is not a value type"},
		{"anonymous record", "values", "OAK-T0901",
			"main: (): i32 = { r: { code: i32 } = { code: 200 }; r.code }\n",
			1, 22, "variable r: the record shape { code: i32 } is not a value type"},
		{"extensible record binding", "values", "OAK-T0901",
			"S: type = struct { a: u8 }\nmain: (): i32 = { s: S = S { a: 7 }; e: { r | a: u8 } = s; i32(e.a) }\n",
			2, 41, "variable e: the extensible record { r | a: u8 } is not a value type"},
		{"empty struct", "values", "OAK-T0901",
			"Marker: type = struct { }\nkeep: (m: Marker, x: i32): i32 = x\nmain: (): i32 = {\n  m: Marker\n  keep(m, 7)\n}\n",
			2, 11, "parameter m of keep: Marker is not a value type"},
		{"any binding", "typecheck", "OAK-T0901",
			"main: (): i32 = { x: any; 0 }\n",
			1, 22, "variable x: any is not a value type"},
		{"any field", "typecheck", "OAK-T0901",
			"Box: type = struct { v: any }\nmain: (): i32 = { b: Box; 0 }\n",
			1, 25, "record type Box field v: any is not a value type"},
		{"any element", "typecheck", "OAK-T0901",
			"main: (): i32 = { xs: [4]any; 0 }\n",
			1, 26, "variable xs: any (in [4]any) is not a value type"},
		{"any type argument", "typecheck", "OAK-T0901",
			"Option[T]: type =\n  | Some: T\n  | None\nmain: (): i32 = { o: Option[any] = .None; 0 }\n",
			4, 32, "variable o: any (in Option[any]) is not a value type"},
		{"never parameter", "typecheck", "OAK-T0901",
			"f: (n: never): u32 = 1\nmain: (): i32 = 0\n",
			1, 8, "parameter n of f: never is not a value type"},
		{"intersection of structs", "typecheck", "OAK-T0901",
			"A: type = struct { x: u8 }\nB: type = struct { y: u8 }\nmain: (): i32 = { v: A & B; 0 }\n",
			3, 24, "variable v: A & B is not a value type"},
		{"interface binding", "typecheck", "OAK-T0901",
			"Reader: interface = fn (self) read() -> u32\nmain: (): i32 = { r: Reader; 0 }\n",
			2, 22, "variable r: Reader is not a value type"},
		// Two empty structs are two types (docs/spec/40-records.md section
		// 11), which is the language's: the phase is typecheck, and the
		// list has the compiled lanes' refusals of the two values as well.
		{"empty structs are distinct", "typecheck", "OAK-T0901",
			"Marker: type = struct { }\nOther: type = struct { }\nf: (m: Marker): i32 = 1\nmain: (): i32 = {\n  o: Other\n  f(o)\n}\n",
			3, 8, "parameter m of f: Marker is not a value type"},
		{"empty structs are distinct", "typecheck", "OAK-T1101",
			"Marker: type = struct { }\nOther: type = struct { }\nf: (m: Marker): i32 = 1\nmain: (): i32 = {\n  o: Other\n  f(o)\n}\n",
			6, 5, "argument 1: expected Marker, got Other"},
		// A layout builtin is the layout model's to answer
		// (docs/spec/40-records.md section 6b): it has no layout for a
		// record with no fields, and says so in its own code, where the
		// layout queries of a program are decided.
		{"layout of an empty struct", "static_assert", "OAK-R0303",
			"Marker: type = struct { }\nmain: (): i32 = i32_bits_u32(size_of[Marker]())\n",
			2, 45, "record Marker has no fields, and so no layout"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			// EmitC is the pipeline of a build: the rejection must come from
			// the checker, before any C exists.
			_, err := New().WithSource("value_types.oak", tc.source).EmitC().Get()
			var rejected *DiagnosticError
			if !errors.As(err, &rejected) {
				t.Fatalf("want a diagnostic rejection, got %v", err)
			}
			if rejected.Phase != tc.phase {
				t.Fatalf("rejected by the %s phase, want %s:\n%v", rejected.Phase, tc.phase, err)
			}
			for _, d := range rejected.Diagnostics {
				if string(d.Code) != tc.code || !strings.Contains(d.Message, tc.message) {
					continue
				}
				if d.Range.Start.Line+1 != tc.line || d.Range.Start.Character+1 != tc.column {
					t.Fatalf("%s at %d:%d, want %d:%d: %s", tc.code, d.Range.Start.Line+1, d.Range.Start.Character+1, tc.line, tc.column, d.Message)
				}
				return
			}
			t.Fatalf("no %s saying %q among:\n%v", tc.code, tc.message, err)
		})
	}
}

// A refused record literal is the only error of its program: the literal
// keeps its type, so a theorem whose body compares a field of one is not
// reported a second time for returning nothing.
func TestRefusedRecordLiteralStopsWithOneDiagnostic(t *testing.T) {
	for _, source := range []string{
		"anon: theorem (x: u8) { { code: 42 }.code == 42 }\nmain: (): i32 = 0\n",
		"Point2: type = struct { x: i32, y: i32 }\nPoint3: type = Point2 & { z: i32 }\nmain: (): i32 = Point3 { x: 1, y: 2, z: 3 }.z\n",
	} {
		_, err := New().WithSource("value_types.oak", source).WithCodegenChecks().Check().Get()
		var rejected *DiagnosticError
		if !errors.As(err, &rejected) {
			t.Fatalf("want a diagnostic rejection, got %v for\n%s", err, source)
		}
		if len(rejected.Diagnostics) != 1 || string(rejected.Diagnostics[0].Code) != "OAK-T0901" {
			t.Errorf("want OAK-T0901 alone for\n%s\ngot:\n%v", source, err)
		}
	}
}

// The restriction of the compiled lanes follows the compilation
// (docs/spec/90-backend.md section 5b). A compilation that generates code,
// and one that asks to be held to it as `oak vet` does, refuses each of
// these values in the values phase, with the restriction's diagnostic and
// no other. A compilation that only checks admits the program, and the
// interpreter runs it: that is `oak prove` and the REPL.
func TestCompiledLaneRestrictionsFollowTheCompilation(t *testing.T) {
	held := []struct {
		name string
		run  func(Compilation) error
	}{
		{"WithCodegenChecks", func(comp Compilation) error { _, err := comp.WithCodegenChecks().Check().Get(); return err }},
		{"Lower", func(comp Compilation) error { _, err := comp.Lower().Get(); return err }},
		{"EmitC", func(comp Compilation) error { _, err := comp.EmitC().Get(); return err }},
	}
	for _, tc := range []struct {
		name, code, source string
		refusals           int   // how many diagnostics the restriction makes
		want               int64 // what main returns in the interpreter
	}{
		{"struct at a declared shape", "OAK-T1101",
			"u8_ab: type = { a, b: u8 }\nAB: type = struct { a: u8, b: u8 }\nBA: type = struct { b: u8, a: u8 }\nsum: (v: u8_ab): u8 = v.a + v.b\nmain: (): i32 = { x: AB = AB { a: 1, b: 2 }; y: BA = BA { b: 4, a: 3 }; i32(sum(x)) + i32(sum(y)) }\n",
			2, 10},
		{"declared shape at another", "OAK-T1101",
			"Meters: type = { v: u32 }\nFeet: type = { v: u32 }\nalt: (m: Meters): u32 = m.v\nmain: (): i32 = { f: Feet = Feet { v: 3 }; i32_bits_u32(alt(f)) }\n",
			1, 3},
		{"declared records compared", "OAK-T1103",
			"u8_ab: type = { a, b: u8 }\nAB: type = struct { a: u8, b: u8 }\nmain: (): i32 = { s: AB = AB { a: 1, b: 2 }; v: u8_ab = u8_ab { a: 1, b: 2 }; s == v ? 5 | 1 }\n",
			1, 5},
		{"anonymous record binding", "OAK-T0901",
			"main: (): i32 = { r: { code: i32 } = { code: 200 }; r.code }\n",
			1, 200},
		{"anonymous record literal", "OAK-T0901",
			"main: (): i32 = i32({ a: u8(5) }.a)\n",
			1, 5},
		{"extensible record binding", "OAK-T0901",
			"S: type = struct { a: u8 }\nmain: (): i32 = { s: S = S { a: 7 }; e: { r | a: u8 } = s; i32(e.a) }\n",
			1, 7},
		{"composed record value", "OAK-T0901",
			"Point2: type = struct { x: i32, y: i32 }\nPoint3: type = Point2 & { z: i32 }\nmain: (): i32 = { p: Point3 = Point3 { x: 1, y: 2, z: 3 }; p.x + p.y + p.z }\n",
			1, 6},
		{"zero-sized binding and parameter", "OAK-T0901",
			"Marker: type = struct { }\nkeep: (m: Marker, x: i32): i32 = x\nmain: (): i32 = {\n  m: Marker\n  keep(m, 7)\n}\n",
			2, 7},
		{"zero-sized construction", "OAK-T0901",
			"Marker: type = struct { }\nmain: (): i32 = { Marker { }; 9 }\n",
			1, 9},
	} {
		t.Run(tc.name, func(t *testing.T) {
			comp := New().WithSource("value_types.oak", tc.source)
			for _, stage := range held {
				var rejected *DiagnosticError
				if err := stage.run(comp); !errors.As(err, &rejected) || rejected.Phase != "values" {
					t.Fatalf("%s: want a rejection by the values phase, got %v", stage.name, err)
				}
				if len(rejected.Diagnostics) != tc.refusals {
					t.Errorf("%s: %d diagnostics, want %d:\n%v", stage.name, len(rejected.Diagnostics), tc.refusals, rejected)
				}
				for _, d := range rejected.Diagnostics {
					if string(d.Code) != tc.code || !d.HasPosition() {
						t.Errorf("%s: want %s with a position, got %s", stage.name, tc.code, d.PlainText())
					}
				}
			}
			if _, err := comp.Check().Get(); err != nil {
				t.Fatalf("a compilation that only checks refuses the program: %v", err)
			}
			if got := interpretChecked(t, tc.source); got != tc.want {
				t.Fatalf("the interpreter gives %d, want %d", got, tc.want)
			}
		})
	}
}

// What the language rules out is refused by every compilation, in the
// typecheck phase, whether or not it generates code.
func TestTypesTheLanguageRulesOutAreRefusedByEveryCompilation(t *testing.T) {
	stages := []struct {
		name string
		run  func(Compilation) error
	}{
		{"Check", func(comp Compilation) error { _, err := comp.Check().Get(); return err }},
		{"WithCodegenChecks", func(comp Compilation) error { _, err := comp.WithCodegenChecks().Check().Get(); return err }},
		{"EmitC", func(comp Compilation) error { _, err := comp.EmitC().Get(); return err }},
	}
	for _, tc := range []struct{ name, source string }{
		{"any", "main: (): i32 = { x: any; 0 }\n"},
		{"never parameter", "f: (n: never): u32 = 1\nmain: (): i32 = 0\n"},
		{"meet in an annotation", "A: type = struct { x: u8 }\nB: type = struct { y: u8 }\nmain: (): i32 = { v: A & B; 0 }\n"},
		{"interface", "Reader: interface = fn (self) read() -> u32\nmain: (): i32 = { r: Reader; 0 }\n"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			for _, stage := range stages {
				var rejected *DiagnosticError
				if err := stage.run(New().WithSource("value_types.oak", tc.source)); !errors.As(err, &rejected) || rejected.Phase != "typecheck" {
					t.Fatalf("%s: want a rejection by the typecheck phase, got %v", stage.name, err)
				}
				if len(rejected.Diagnostics) != 1 || string(rejected.Diagnostics[0].Code) != "OAK-T0901" {
					t.Errorf("%s: want OAK-T0901 alone, got:\n%v", stage.name, rejected)
				}
			}
		})
	}
}

// A program the language refuses fails the typecheck phase for every
// compilation. One that is held to the code generator lists the compiled
// lanes' refusals in the same rejection, in the order the checker found
// them, so one run names every cause; one that only checks lists the
// language's error alone.
func TestLanguageErrorsComeBeforeCompiledLaneRestrictions(t *testing.T) {
	const source = "main: (): i32 = {\n  r: { code: i32 } = { code: 200 }\n  n: u8 = true\n  r.code\n}\n"
	comp := New().WithSource("value_types.oak", source)
	codes := func(err error) (string, []string) {
		var rejected *DiagnosticError
		if !errors.As(err, &rejected) {
			t.Fatalf("want a diagnostic rejection, got %v", err)
		}
		var found []string
		for _, d := range rejected.Diagnostics {
			found = append(found, string(d.Code))
		}
		return rejected.Phase, found
	}
	_, err := comp.WithCodegenChecks().Check().Get()
	if phase, found := codes(err); phase != "typecheck" || strings.Join(found, " ") != "OAK-T0901 OAK-T1101" {
		t.Errorf("held to the code generator: phase %s with %v, want typecheck with OAK-T0901 then OAK-T1101:\n%v", phase, found, err)
	}
	_, err = comp.Check().Get()
	if phase, found := codes(err); phase != "typecheck" || strings.Join(found, " ") != "OAK-T1101" {
		t.Errorf("checking only: phase %s with %v, want typecheck with OAK-T1101 alone:\n%v", phase, found, err)
	}
}

// What the rule and the restriction leave is lowered: a shape and a
// composed record as constraints, and a struct with no fields as a phantom
// type argument, for which the C backend emits nothing
// (docs/spec/40-records.md section 11).
// The review found the phantom form refused by the checker, and the
// declaration of an empty struct refused by the C compiler on its own.
func TestConstraintsAndPhantomMarkersBuildAndRun(t *testing.T) {
	cases := []struct {
		name, source string
		want         int
	}{
		{"shape_constraint",
			"u8_ab: type = { a, b: u8 }\nAB: type = struct { a: u8, b: u8 }\nBA: type = struct { b: u8, a: u8 }\nsum[T: u8_ab]: (v: T): u8 = v.a + v.b\nmain: (): i32 = { x: AB = AB { a: 1, b: 2 }; y: BA = BA { b: 4, a: 3 }; i32(sum(x)) + i32(sum(y)) }\n",
			10},
		{"composed_constraint",
			"Named: type = { label: u32 }\nAged: type = { age: i32 }\nPerson: type = Named & Aged\nStored: type = struct { label: u32, age: i32 }\nage_of[T: Person]: (record: T): i32 = record.age + i32_bits_u32(record.label)\nmain: (): i32 = { stored: Stored = Stored { label: 7, age: 30 }; age_of(stored) }\n",
			37},
		{"phantom_record_argument",
			"Fresh: type = struct { }\nSealed: type = struct { }\nSegment[S]: type = struct { id: u32 }\nseal: (s: Segment[Fresh]): Segment[Sealed] = Segment { id: s.id + 35 }\nmain: (): i32 = { s: Segment[Fresh] = Segment { id: 7 }; t: Segment[Sealed] = seal(s); i32_bits_u32(t.id) }\n",
			42},
		{"phantom_sum_argument",
			"Fresh: type = struct { }\nTagged[S]: type = | Val: u32 | Empty\nmain: (): i32 = { t: Tagged[Fresh] = .Val(7); t ? | .Val(v) => i32_bits_u32(v) | .Empty => 1 }\n",
			7},
		{"phantom_function_argument",
			"Fresh: type = struct { }\nSegment[S]: type = struct { id: u32 }\nmake[S]: (id: u32): Segment[S] = Segment { id: id }\nmain: (): i32 = { s: Segment[Fresh] = make[Fresh](9); i32_bits_u32(s.id) }\n",
			9},
		{"empty_declarations_alone",
			"Marker: type = struct { }\nE: type = { }\nmain: (): i32 = 7\n",
			7},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if code, abnormal := buildAndRun(t, tc.name, tc.source); abnormal || code != tc.want {
				t.Fatalf("exit=(%d, abnormal=%v), want %d", code, abnormal, tc.want)
			}
			if result := interpretChecked(t, tc.source); result != int64(tc.want) {
				t.Fatalf("interpreter: got %d, want %d", result, tc.want)
			}
		})
	}
}
