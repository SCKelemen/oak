package repl

import "testing"

// A session expression that builds an instance of a generic sum type
// evaluates to a value of the declaration (docs/spec/30-adts-patterns.md
// section 1a). The session installs the checker in the interpreter as
// `oak prove` does, and the checker names the instantiation a constructor
// was checked against by a symbol; handed the symbol alone, every such
// expression answered `unknown ADT type: Option_u32`.
func TestSessionEvaluatesGenericSumInstances(t *testing.T) {
	session := NewSession(t.TempDir())
	declare := func(input string) {
		t.Helper()
		if outcome, err := session.Submit(input); err != nil || !outcome.Committed {
			t.Fatalf("%s: %+v %v", input, outcome, err)
		}
	}
	evaluate := func(expression, want string) {
		t.Helper()
		outcome, err := session.Submit(expression)
		if err != nil || outcome.Value == nil || outcome.Value.Inspect() != want {
			t.Errorf("%s: %+v %v, want %s", expression, outcome, err, want)
		}
	}
	declare("import(std)")
	declare(`find: (x: u8): Option[u32] = x < u8(128) ? .Some(u32(x)) | .None

Pair[T]: type = Both: T | Neither

narrow: (x: u8): Pair[u8] = x == u8(0) ? .Neither | .Both(x)`)
	evaluate("find(u8(7))", "Option.Some(7)")
	evaluate("find(u8(200))", "Option.None")
	evaluate("narrow(u8(3))", "Pair.Both(3)")
	// The session now declares a Pair_u8 of its own, so the checker gives
	// Pair[u8] another symbol (docs/spec/20-types.md section 11.2): the
	// same expression is the same value, and the declared type keeps its
	// name.
	declare(`Pair_u8: type = Local | Other

local: (): Pair_u8 = .Local

nested: (x: u8): Pair[Pair[u8]] = .Both(narrow(x))`)
	evaluate("narrow(u8(3))", "Pair.Both(3)")
	evaluate("local()", "Pair_u8.Local")
	evaluate("nested(u8(5))", "Pair.Both(Pair.Both(5))")
}
