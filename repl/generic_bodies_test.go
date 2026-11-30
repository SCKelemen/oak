package repl

import (
	"strings"
	"testing"
)

// A generic function whose body holds a function literal, a quantifier or
// a variant of its type parameter is specialized in a session as it is in
// a build (docs/spec/20-types.md §11.2). The session refused each call:
// `cannot instantiate twice: type arguments must be mangleable concrete
// types`, and `undefined variable: Status` for the variant.
func TestSessionSpecializesWhatAGenericBodyHolds(t *testing.T) {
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
	declare("apply: (f: (u32) -> u32, v: u32): u32 = f(v)")
	declare("twice[T]: (x: T, v: u32): u32 = apply(fn(n: u32): u32 = n * 2, v)")
	evaluate("twice[u8](u8(1), u32(21))", "42")
	evaluate("twice(u16(1), u32(4))", "8")

	declare("refl[T]: (x: T): Bool = forall (v: T) { v == v }")
	evaluate("refl[u8](u8(1))", "true")
	evaluate("refl(false)", "true")
	declare("found[T]: (x: T): Bool = exists (v: T) { v == x }")
	evaluate("found[u8](u8(200))", "true")

	declare("Status: type = Ok: u8 | Bad")
	declare("make[T]: (v: u8): T = T.Ok(v)")
	declare("s: Status = make[Status](u8(42))")
	evaluate("s ? | .Ok(v) => v | .Bad => u8(1)", "42")

	// What a specialization does not carry is refused with what is in the
	// way: here a function declared inside the body.
	declare("outer[T]: (x: T, v: u32): u32 { inner: (n: u32): u32 = n * 2; inner(v) }")
	if _, err := session.Submit("outer[u8](u8(1), u32(21))"); err == nil || !strings.Contains(err.Error(), "OAK-T1007") || !strings.Contains(err.Error(), "the function inner is declared inside its body") {
		t.Errorf("a function declared inside a generic body: want OAK-T1007 naming it, got %v", err)
	}
}
