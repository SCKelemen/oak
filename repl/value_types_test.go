package repl

import (
	"strings"
	"testing"
)

// The REPL generates no code, so it is not held to what the compiled lanes
// represent (docs/spec/90-backend.md §5b): it evaluates the values that
// `oak vet` and `oak build` refuse, as it did before the restriction
// existed. What the language rules out it refuses like every command
// (docs/spec/20-types.md §3.2).
func TestSessionEvaluatesValuesNoCompiledLaneRepresents(t *testing.T) {
	session := NewSession(t.TempDir())
	submit := func(input string) Outcome {
		t.Helper()
		outcome, err := session.Submit(input)
		if err != nil {
			t.Fatalf("%s: %v", input, err)
		}
		return outcome
	}
	value := func(input, want string) {
		t.Helper()
		if outcome := submit(input); outcome.Value == nil || outcome.Value.Inspect() != want {
			t.Fatalf("%s: %+v, want the value %s", input, outcome, want)
		}
	}

	// An anonymous record value.
	if outcome := submit("r := { code: 200 }"); !outcome.Committed || outcome.Type == nil || outcome.Type.String() != "struct{ code: int }" {
		t.Fatalf("r := { code: 200 }: %+v", outcome)
	}
	value("r.code", "200")

	// A struct at a position of a declared shape, and the two compared.
	submit("u8_ab: type = { a, b: u8 }")
	submit("AB: type = struct { a: u8, b: u8 }")
	submit("sum: (v: u8_ab): u8 = v.a + v.b")
	value("sum(AB { a: 40, b: 2 })", "42")
	value("AB { a: 1, b: 2 } == u8_ab { a: 1, b: 2 }", "true")

	// A composed record as a value.
	submit("Point2: type = struct { x: u8, y: u8 }")
	submit("Point3: type = Point2 & { z: u8 }")
	submit("p := Point3 { x: 1, y: 2, z: 3 }")
	value("p.z", "3")

	// An extensible record as the type of a binding.
	submit("s := AB { a: 7, b: 2 }")
	submit("e: { r | a: u8 } = s")
	value("e.a", "7")

	// A zero-sized value.
	submit("Marker: type = struct { }")
	submit("keep: (m: Marker, x: u8): u8 = x")
	value("keep(Marker { }, u8(9))", "9")

	// The language's part of the judgment is the REPL's as well.
	for _, input := range []string{"t: any", "f: (n: never): u32 = 1"} {
		if _, err := session.Submit(input); err == nil || !strings.Contains(err.Error(), "OAK-T0901") {
			t.Fatalf("%s: want OAK-T0901, got %v", input, err)
		}
	}
}
