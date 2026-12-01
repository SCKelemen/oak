package repl

import "testing"

// A session evaluates its expressions with the checker's types
// (docs/spec/30-adts-patterns.md section 2): a shorthand constructor is a
// value of the sum type the checker resolved it to. That holds where the
// instantiation has no symbol, as `Opt[{ v: u8 }]` has none, and where its
// symbol comes from the spelling of an argument that has no name, as that
// of `Opt[[2]u8]` does, while a second sum type of the session has a
// variant of the same name; such a call used to answer "ERROR: cannot
// infer unique type for variant: .Some".
func TestSessionBuildsShorthandOfTheCheckedType(t *testing.T) {
	session := NewSession(t.TempDir())
	for _, declaration := range []string{
		"Opt[T]: type = Some: T | None",
		"Gate: type = Some | Shut",
		"pair: (a: u8): Opt[[2]u8] = a < u8(128) ? .Some([2]u8{ a, a }) | .None",
		"shaped: (a: u8): Opt[{ v: u8 }] = a < u8(128) ? .Some({ v: a }) | .None",
		"gate: (open: Bool): Gate = open ? .Some | .Shut",
	} {
		if outcome, err := session.Submit(declaration); err != nil || !outcome.Committed {
			t.Fatalf("%s: %+v %v", declaration, outcome, err)
		}
	}
	for _, call := range []struct{ expression, want string }{
		{"pair(u8(7))", "Opt.Some([7, 7])"},
		{"pair(u8(200))", "Opt.None"},
		{"shaped(u8(7))", "Opt.Some({v: 7})"},
		{"gate(true)", "Gate.Some"},
	} {
		outcome, err := session.Submit(call.expression)
		if err != nil || outcome.Value == nil || outcome.Value.Inspect() != call.want {
			t.Fatalf("%s: %+v %v, want %s", call.expression, outcome, err, call.want)
		}
	}
}
