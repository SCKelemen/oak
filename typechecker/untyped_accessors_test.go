package typechecker

import (
	"strings"
	"testing"
)

// untypedAccessorDeclarations are the lines every case below starts with.
// A case's own source starts on line 3.
const untypedAccessorDeclarations = "R: type = struct { n: u32 }\n" +
	"apply: (f: (R) -> u32, r: R): u32 = f(r)\n"

// untypedAccessorCases are the places a value that no position types
// ends, each with a field accessor there. `oak vet` accepted every one and
// a build stopped in the C compiler on the emitter's marker
// (docs/spec/10-syntax.md section 12, library request D50).
var untypedAccessorCases = []struct {
	name, source string
	line, column int // 1-based
	subject      string
}{
	{"statement", "main: (): i32 {\n  .n\n  0\n}\n", 4, 3, "expression statement"},
	{"discard", "main: (): i32 {\n  _ = .n\n  0\n}\n", 4, 7, "expression statement"},
	{"field of a statement", "main: (): i32 {\n  { q: .n }\n  0\n}\n", 4, 3, "expression statement"},
	{"arm of a statement", "main: (): i32 {\n  c := true\n  c ? { .n } | { .n }\n  0\n}\n", 5, 9, "expression statement"},
	{"value a match inspects", "main: (): i32 = .n ? | _ => 0\n", 3, 17, "match scrutinee"},
	{"binding inferred from an array", "main: (): i32 {\n  fs := [.n, .n]\n  0\n}\n", 4, 3, "variable fs"},
	{"global binding inferred from an array", "FS := [.n, .n]\nmain: (): i32 = 0\n", 3, 1, "variable FS"},
}

// TestUntypedAccessorIsRefusedForTheCompiledLanes holds each place to one
// diagnostic that names the accessor, marked as a restriction of the
// compiled lanes, and to nothing on a check that generates no code.
func TestUntypedAccessorIsRefusedForTheCompiledLanes(t *testing.T) {
	for _, tt := range untypedAccessorCases {
		t.Run(tt.name, func(t *testing.T) {
			tc := checkInferredArgumentSource(t, untypedAccessorDeclarations+tt.source, true)
			var found int
			for _, d := range diagnosticsWithCode(tc, CodeUndeterminedTypeParameter) {
				if !strings.HasPrefix(d.Title, tt.subject+": the field accessor .n is given no function type") {
					continue
				}
				found++
				if !tc.CompiledLaneRefusal(d) {
					t.Errorf("%q is not marked as a restriction of the compiled lanes", d.Title)
				}
				if found == 1 {
					if line, column := int(d.Range.Start.Line)+1, int(d.Range.Start.Character)+1; line != tt.line || column != tt.column {
						t.Errorf("reported at %d:%d, want %d:%d", line, column, tt.line, tt.column)
					}
				}
			}
			if found == 0 {
				t.Fatalf("the accessor is accepted: %v", tc.Errors())
			}
			free := checkInferredArgumentSource(t, untypedAccessorDeclarations+tt.source, false)
			if errors := free.Errors(); len(errors) != 0 {
				t.Errorf("a check that generates no code refuses the accessor: %v", errors)
			}
		})
	}
}

// TestInferredAccessorBindingHasItsCode holds the one place the
// specification names, a binding inferred from an accessor alone, to its
// code and its words on every command.
func TestInferredAccessorBindingHasItsCode(t *testing.T) {
	for _, held := range []bool{true, false} {
		tc := checkInferredArgumentSource(t, untypedAccessorDeclarations+"main: (): i32 {\n  get := .n\n  0\n}\n", held)
		found := diagnosticsWithCode(tc, CodeUndeterminedTypeParameter)
		if len(found) != 1 || !strings.Contains(found[0].Title, "field accessor .n needs an explicit function type or a contextual function argument") {
			t.Fatalf("held %v: want the one error of the inferred binding, got %v", held, tc.Errors())
		}
		if tc.CompiledLaneRefusal(found[0]) {
			t.Errorf("held %v: the binding is refused for every command, and is marked as a restriction of the compiled lanes", held)
		}
	}
}

// TestTypedAccessorIsAccepted holds the judgment to the accessors that a
// position types: a call, a pipeline, a binding, a parameter, a result, a
// field and an element of a function type.
func TestTypedAccessorIsAccepted(t *testing.T) {
	cases := []struct{ name, source string }{
		{"call", "main: (): i32 = i32_bits_u32(.n(R { n: 1 }))\n"},
		{"pipeline", "main: (): i32 = i32_bits_u32(R { n: 1 } |> .n)\n"},
		{"annotated binding", "main: (): i32 {\n  get: (R) -> u32 = .n\n  i32_bits_u32(get(R { n: 1 }))\n}\n"},
		{"argument", "main: (): i32 = i32_bits_u32(apply(.n, R { n: 1 }))\n"},
		{"result", "make: (): (R) -> u32 = .n\nmain: (): i32 = i32_bits_u32(make()(R { n: 1 }))\n"},
		{"elements", "main: (): i32 {\n  fs: [2](R) -> u32 = [.n, .n]\n  i32_bits_u32(fs[0](R { n: 1 }))\n}\n"},
		{"arms", "main: (): i32 {\n  c := true\n  get: (R) -> u32 = c ? .n | .n\n  i32_bits_u32(get(R { n: 1 }))\n}\n"},
	}
	for _, tt := range cases {
		tc := checkInferredArgumentSource(t, untypedAccessorDeclarations+tt.source, true)
		if errors := tc.Errors(); len(errors) != 0 {
			t.Errorf("%s: a typed accessor is refused: %v", tt.name, errors)
		}
	}
}
