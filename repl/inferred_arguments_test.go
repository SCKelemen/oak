package repl

import (
	"strings"
	"testing"
)

// A session checks without the restrictions of the compiled lanes
// (docs/spec/90-backend.md section 5b). A constructor of a generic sum type
// that no position types is a value of its declaration, which the
// interpreter builds (docs/spec/30-adts-patterns.md sections 1a and 2), and
// a sum type declared with a const parameter is used through such
// constructors. `oak vet` and a build refuse both; the session keeps them.
//
// An application that gives the const parameter an argument is not a type
// for any command (docs/spec/20-types.md section 11.0), and neither is a
// view whose region is a type (docs/spec/50-borrowing.md section 8c). The
// session read the first as an array, `[8]Slot`, and took the second for a
// binding that nothing could use. A view that the instance of a generic
// declaration makes of its own parameter is the compiled lanes' to refuse,
// and the session keeps it.
func TestSessionKeepsConstructorsThatNoPositionTypes(t *testing.T) {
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
	refuse := func(input, code, message string) {
		t.Helper()
		_, err := session.Submit(input)
		if err == nil || !strings.Contains(err.Error(), code) || !strings.Contains(err.Error(), message) {
			t.Errorf("%s: want %s saying %q, got %v", input, code, message, err)
		}
	}
	declare("Maybe[T]: type = Some: T | None")
	declare("x := Maybe.None")
	evaluate("x", "Maybe.None")
	evaluate("x ? | .Some(v) => 1 | .None => 7", "7")
	declare("pair := [Maybe.None, Maybe.None]")
	evaluate("pair[1]", "Maybe.None")

	declare("Slot[N: u32]: type = Full: [N]u8 | Empty")
	declare("s := Slot.Empty")
	evaluate("s", "Slot.Empty")
	refuse("t: Slot[8]", "OAK-T1006", "Slot[8]: const parameter N of the sum type Slot takes no argument")
	refuse("u: Slot[8] = .Empty", "OAK-T1006", "Slot[8]: const parameter N of the sum type Slot takes no argument")

	refuse("v: View[u8, u32]", "OAK-T1004", "View[u8, u32]: u32 is a type")

	// The instance of a sum type whose payload applies View to the sum
	// type's own parameter is used through its other variant, as before.
	declare("Msg[R]: type = Data: View[u8, R] | End")
	declare("m: Msg[u8] = .End")
	evaluate("m", "Msg.End")
}
