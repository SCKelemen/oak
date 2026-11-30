package repl

import "testing"

// The REPL generates no code, so it is not held to what the compiled lanes
// store (docs/spec/90-backend.md §5b): it binds the unit value, which
// `oak vet` and `oak build` refuse with OAK-C0302.
func TestSessionBindsTheUnitValue(t *testing.T) {
	session := NewSession(t.TempDir())
	submit := func(input string) Outcome {
		t.Helper()
		outcome, err := session.Submit(input)
		if err != nil {
			t.Fatalf("%s: %v", input, err)
		}
		return outcome
	}
	submit("nothing: (n: u8): () = {}")
	for _, input := range []string{"x := nothing(u8(1))", "y: () = nothing(u8(2))"} {
		if outcome := submit(input); !outcome.Committed || outcome.Type == nil || outcome.Type.String() != "()" {
			t.Fatalf("%s: %+v, want a committed binding of type ()", input, outcome)
		}
	}
	if outcome := submit("u8(40) + u8(2)"); outcome.Value == nil || outcome.Value.Inspect() != "42" {
		t.Fatalf("the session after the bindings: %+v, want 42", outcome)
	}
}
