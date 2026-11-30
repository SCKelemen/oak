package repl

import "testing"

// A session calls a generic function as a build does: on the instance the
// checker makes for the call (docs/spec/83-modules.md section 10). The
// checker appends an instance after the statements that call it, and the
// interpreter ran statements in order, so every such call answered
// `identifier not found: plus_u8` (compiler-pipeline F6).
func TestSessionCallsGenericFunctions(t *testing.T) {
	session := NewSession(t.TempDir())
	printed(t, session,
		"plus[T]: (a: T, b: T): T { a + b }",
		"import(std)",
	)
	for _, tc := range []struct{ expression, want string }{
		{"plus[u8](u8(255), u8(1))", "0"},
		{"plus[u64](u64(18446744073709551615), u64(2))", "1"},
		{"plus[i32](i32(40), i32(2))", "42"},
		{"option_or[u8](.None, u8(9))", "9"},
		{"option_or[u8](.Some(u8(7)), u8(9))", "7"},
		{"plus[u8](plus[u8](u8(1), u8(2)), u8(3))", "6"},
	} {
		if got := printed(t, session, tc.expression); got != tc.want {
			t.Errorf("%s prints %s, want %s", tc.expression, got, tc.want)
		}
	}
	// A declaration of the session calls one too, and so does a function
	// that is itself an instance.
	printed(t, session, "twice[T]: (a: T): T { plus[T](a, a) }", "wrapped: (v: u8): u8 = twice[u8](v)")
	if got := printed(t, session, "wrapped(u8(200))"); got != "144" {
		t.Errorf("wrapped(u8(200)) prints %s, want 144", got)
	}
}

// A package's functions do not depend on their order, in a session as in a
// build: a statement of the session calls a function the session declared
// after it.
func TestSessionFunctionsDoNotDependOnTheirOrder(t *testing.T) {
	session := NewSession(t.TempDir())
	printed(t, session,
		"total: u32 = 0",
		"first: (): u32 = second() + 1\n\nsecond: (): u32 = 41",
		"total = first()",
	)
	if got := printed(t, session, "total"); got != "42" {
		t.Errorf("total prints %s, want 42", got)
	}
}
