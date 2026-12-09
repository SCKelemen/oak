package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// Five kinds of value have a meaning that the interpreter runs and no
// compiled representation (docs/spec/90-backend.md §5b, 20-types.md §3.2).
// `oak vet` accepted each, and `oak build` then stopped in the C compiler
// (review: type-system F8 and F9, adt-patterns-records F8). The checker now
// refuses them for a compilation that generates code and for `oak vet`,
// which is held to the same rule: every one of those commands prints the
// same rejection, by the values phase, before any backend runs. `oak prove`
// generates no code and still decides the theorems.
func TestCompiledLaneRestrictionIsReportedByVetAsByBuild(t *testing.T) {
	for _, tc := range []struct {
		name, source string
		want         []string // each diagnostic, as every command prints it
		decided      string   // the last line of `oak prove`
	}{
		{
			name: "struct_at_a_declared_shape",
			source: `u8_ab: type = { a, b: u8 }
AB: type = struct { a: u8, b: u8 }
BA: type = struct { b: u8, a: u8 }
sum: (v: u8_ab): u8 = v.a + v.b
sums_ab: theorem (x: u8) { sum(AB { a: 40, b: 2 }) == u8(42) }
sums_ba: theorem (x: u8) { sum(BA { b: 2, a: 40 }) == u8(42) }
`,
			want: []string{
				"error[OAK-T1101]: 5:35: [type error] argument 1: expected u8_ab, got AB\n  = note: AB and u8_ab are separate declared records, and the C backend converts neither to the other: the flow is refused for every command held to the code generator, until the language decides it (docs/spec/90-backend.md section 5b)\n  = help: build the u8_ab from the fields, `u8_ab { ... }`, or accept every record with those fields through a constraint on a type parameter, [T: u8_ab]\n",
				"error[OAK-T1101]: 6:35: [type error] argument 1: expected u8_ab, got BA\n",
			},
			decided: "oak prove: 2 decided",
		},
		{
			name: "declared_shape_at_another",
			source: `Meters: type = { v: u8 }
Feet: type = { v: u8 }
alt: (m: Meters): u8 = m.v
feet: theorem (x: u8) { alt(Feet { v: x }) == x }
`,
			want:    []string{"error[OAK-T1101]: 4:34: [type error] argument 1: expected Meters, got Feet\n  = note: Feet and Meters are separate declared records, and the C backend converts neither to the other"},
			decided: "oak prove: 1 decided",
		},
		{
			name: "declared_records_compared",
			source: `u8_ab: type = { a, b: u8 }
AB: type = struct { a: u8, b: u8 }
same: theorem (x: u8) {
  s: AB = AB { a: x, b: 2 }
  v: u8_ab = u8_ab { a: x, b: 2 }
  s == v
}
`,
			want:    []string{"error[OAK-T1103]: 6:5: [type error] operator == requires operands of one declared record, got AB and u8_ab\n  = note: AB and u8_ab are separate declared records, and no compiled lane compares one with the other"},
			decided: "oak prove: 1 decided",
		},
		{
			name:    "anonymous_record_literal",
			source:  "anon: theorem (x: u8) { { code: 42 }.code == 42 }\n",
			want:    []string{"error[OAK-T0901]: 1:25: record literal: the record shape { code: int } is not a value type: no compiled lane lays out a shape that no declaration names (docs/spec/90-backend.md section 5b)\n"},
			decided: "oak prove: 1 decided",
		},
		{
			name: "anonymous_record_binding",
			source: `bound: theorem (x: u8) {
  r := { code: x }
  r.code == x
}
`,
			want:    []string{"error[OAK-T0901]: 2:8: variable r: the record shape { code: u8 } is not a value type: no compiled lane lays out a shape that no declaration names (docs/spec/90-backend.md section 5b)\n"},
			decided: "oak prove: 1 decided",
		},
		{
			name: "extensible_record_binding",
			source: `S: type = struct { a: u8 }
ext: theorem (x: u8) {
  s: S = S { a: x }
  e: { r | a: u8 } = s
  e.a == x
}
`,
			want:    []string{"error[OAK-T0901]: 4:6: variable e: the extensible record { r | a: u8 } is not a value type: no compiled lane stores an extensible record; it constrains the parameter of a function declaration (docs/spec/90-backend.md section 5b)\n"},
			decided: "oak prove: 1 decided",
		},
		{
			name: "composed_record_value",
			source: `Point2: type = struct { x: u8, y: u8 }
Point3: type = Point2 & { z: u8 }
made: theorem (v: u8) {
  p: Point3 = Point3 { x: v, y: 2, z: 3 }
  p.x == v
}
`,
			want:    []string{"error[OAK-T0901]: 4:6: variable p: Point3 is not a value type: it is a record composition, which selects no representation, and no compiled lane stores one (docs/spec/90-backend.md section 5b)\n"},
			decided: "oak prove: 1 decided",
		},
		{
			name: "zero_sized_value",
			source: `Marker: type = struct { }
zero: theorem (x: u8) {
  m: Marker
  x == x
}
`,
			want:    []string{"error[OAK-T0901]: 3:6: variable m: Marker is not a value type: it has no fields, and no compiled lane represents a zero-sized value (docs/spec/90-backend.md section 5b)\n"},
			decided: "oak prove: 1 decided",
		},
	} {
		t.Run(tc.name, func(t *testing.T) {
			file := filepath.Join(writeTree(t, map[string]string{"values.oak": tc.source}), "values.oak")
			out := t.TempDir()
			written := []string{filepath.Join(out, "program"), filepath.Join(out, "program.c"), filepath.Join(out, "native")}
			var first string
			for _, command := range []struct {
				name string
				args []string
			}{
				{"vet", []string{"vet", file}},
				{"build", []string{"build", "-o", written[0], file}},
				{"build --emit-c", []string{"build", "--emit-c", "-o", written[1], file}},
				{"build --native", []string{"build", "--native", "-o", written[2], file}},
				{"run", []string{"run", file}},
			} {
				status, log := oak(t, command.args...)
				if status != 1 || !strings.HasPrefix(log, "values failed:\n") || strings.Count(log, "error[") != len(tc.want) {
					t.Fatalf("oak %s: exit %d, want 1 and a rejection by the values phase with %d diagnostic(s):\n%s", command.name, status, len(tc.want), log)
				}
				for _, want := range tc.want {
					if want = placed(want, file); !strings.Contains(log, want) {
						t.Errorf("oak %s: missing %q:\n%s", command.name, want, log)
					}
				}
				// No backend ran.
				for _, raw := range []string{"codegen:", "program.c", "C compilation", "native backend", "Built "} {
					if strings.Contains(log, raw) {
						t.Errorf("oak %s: a backend ran (%q):\n%s", command.name, raw, log)
					}
				}
				// Every command prints the same lines.
				if first == "" {
					first = log
				} else if log != first {
					t.Errorf("oak %s prints\n%s\nand oak vet prints\n%s", command.name, log, first)
				}
			}
			for _, leftover := range written {
				if _, err := os.Stat(leftover); err == nil {
					t.Errorf("%s was written by a refused build", leftover)
				}
			}
			if status, log := oak(t, "prove", file); status != 0 || !strings.HasSuffix(strings.TrimSpace(log), tc.decided) {
				t.Errorf("oak prove: exit %d, want 0 and %q:\n%s", status, tc.decided, log)
			}
		})
	}
}

// What the language rules out is not a restriction of the compiled lanes
// (docs/spec/20-types.md §3.2): `any`, `never` outside a result, a meet in
// an annotation and an interface are refused by the typecheck phase of
// every command, `oak prove` among them.
// A function declaration binds code, not storage: the compiled lanes emit
// its name as a C function designator, so `plus = minus` is invalid C. The
// `-o .c` path used to exit 0 and leave that C behind; it is now refused
// before emission, in every profile, while a binding that holds a function
// value stays assignable.
func TestAssignmentToDeclaredFunctionIsRefusedBeforeCEmission(t *testing.T) {
	shadowAssign := `package main

plus: (a: u32, b: u32): u32 = a + b
minus: (a: u32, b: u32): u32 = a - b

main: (): i32 = {
  plus = minus
  0
}
`
	for _, profile := range []string{"default", "strict"} {
		t.Run(profile, func(t *testing.T) {
			file := filepath.Join(writeTree(t, map[string]string{"shadow_assign.oak": shadowAssign}), "shadow_assign.oak")
			emitted := filepath.Join(t.TempDir(), "shadow_assign.c")
			status, log := oak(t, "build", "--profile", profile, "-o", emitted, file)
			if status != 1 || !strings.Contains(log, "error[OAK-T1009]") {
				t.Fatalf("oak build --profile %s -o .c: exit %d, want 1 and OAK-T1009:\n%s", profile, status, log)
			}
			if _, err := os.Stat(emitted); err == nil {
				t.Errorf("a refused build wrote %s", emitted)
			}
		})
	}

	t.Run("verified", func(t *testing.T) {
		file := filepath.Join(writeTree(t, map[string]string{"shadow_assign.oak": shadowAssign}), "shadow_assign.oak")
		built := filepath.Join(t.TempDir(), "shadow_assign")
		status, log := oak(t, "build", "--verified", "-o", built, file)
		if status != 1 || !strings.Contains(log, "error[OAK-T1009]") {
			t.Fatalf("oak build --verified: exit %d, want 1 and OAK-T1009:\n%s", status, log)
		}
		if _, err := os.Stat(built); err == nil {
			t.Errorf("a refused build wrote %s", built)
		}
	})

	t.Run("function value variable remains assignable", func(t *testing.T) {
		file := filepath.Join(writeTree(t, map[string]string{"control.oak": `package main

plus: (a: u32, b: u32): u32 = a + b
minus: (a: u32, b: u32): u32 = a - b

main: (): i32 = {
  f := plus
  f = minus
  i32_bits_u32(f(40, 2)) - 42
}
`}), "control.oak")
		emitted := filepath.Join(t.TempDir(), "control.c")
		status, log := oak(t, "build", "-o", emitted, file)
		if status != 0 {
			t.Fatalf("oak build -o .c: exit %d, want 0:\n%s", status, log)
		}
		if _, err := os.Stat(emitted); err != nil {
			t.Errorf("a successful build wrote no C: %v", err)
		}
	})
}

func TestTypesTheLanguageRulesOutAreRefusedByEveryCommand(t *testing.T) {
	for _, tc := range []struct{ name, source, want string }{
		{"any", "top: theorem (x: u8) {\n  t: any\n  x == x\n}\n",
			"error[OAK-T0901]: 2:6: variable t: any is not a value type: it has no runtime representation (docs/spec/20-types.md section 2)\n"},
		{"never_parameter", "f: (n: never): u32 = 1\nsame: theorem (x: u8) { x == x }\n",
			"error[OAK-T0901]: 1:8: parameter n of f: never is not a value type: it has no values: it is the type of a result that is never produced (docs/spec/20-types.md section 2)\n"},
		{"meet_in_an_annotation", "A: type = struct { x: u8 }\nB: type = struct { y: u8 }\nboth: theorem (x: u8) {\n  v: A & B\n  x == x\n}\n",
			"error[OAK-T0901]: 4:8: variable v: A & B is not a value type: an intersection joins constraints or composes records in a type declaration, and no value has it (docs/spec/20-types.md sections 3.1 and 7)\n"},
		{"interface", "Reader: interface = fn (self) read() -> u32\nheld: theorem (x: u8) {\n  r: Reader\n  x == x\n}\n",
			"error[OAK-T0901]: 3:6: variable r: Reader is not a value type: an interface is a constraint on a type, and no value has it (docs/spec/20-types.md section 8)\n"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			file := filepath.Join(writeTree(t, map[string]string{"values.oak": tc.source}), "values.oak")
			out := t.TempDir()
			for _, command := range []struct {
				name   string
				args   []string
				status int
			}{
				{"vet", []string{"vet", file}, 1},
				{"build", []string{"build", "-o", filepath.Join(out, "program"), file}, 1},
				{"build --emit-c", []string{"build", "--emit-c", "-o", filepath.Join(out, "program.c"), file}, 1},
				{"build --native", []string{"build", "--native", "-o", filepath.Join(out, "native"), file}, 1},
				{"run", []string{"run", file}, 1},
				{"prove", []string{"prove", file}, 2},
			} {
				status, log := oak(t, command.args...)
				if status != command.status || !strings.Contains(log, "typecheck failed:\n") || strings.Count(log, "error[") != 1 || !strings.Contains(log, placed(tc.want, file)) {
					t.Errorf("oak %s: exit %d, want %d and the typecheck phase with exactly %q:\n%s", command.name, status, command.status, placed(tc.want, file), log)
				}
			}
		})
	}
}
