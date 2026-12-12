package repl

import (
	"strconv"
	"strings"
	"testing"
)

// printed submits each input to a session and returns what the session
// prints for the last one.
func printed(t *testing.T, session *Session, inputs ...string) string {
	t.Helper()
	var outcome Outcome
	for _, input := range inputs {
		var err error
		if outcome, err = session.Submit(input); err != nil {
			t.Fatalf("%s: %v", input, err)
		}
	}
	return outcome.Text
}

// A value is printed as its type reads it, wherever in the value an integer
// stands (docs/spec/115-tooling.md section 1, "The session"). The
// interpreter keeps 64 bits without a type, and a session printed them
// signed: a `u64` of all ones was `-1` at the top of a value until
// `ccef6c3a`, and stayed `-1` in a record, an array and a variant
// (cli-dx finding 7, compiler-pipeline F6).
func TestSessionPrintsUnsignedValuesWhereverTheyStand(t *testing.T) {
	session := NewSession(t.TempDir())
	printed(t, session,
		"P: type = struct { a: u64, b: u8 }",
		"Maybe: type = Some: u64 | None",
		"Wrap: type = struct { inner: P, list: [2]u32, tag: Maybe }",
		"q: P = P { a: 18446744073709551615, b: 255 }",
		"widen: (n: u64): u128 = n",
		"Wide: type = struct { w: u128 }",
		"MaybeWide: type = Full: u128 | Empty",
	)
	for _, tc := range []struct{ expression, want string }{
		// At the top of a value.
		{"u64(18446744073709551615)", "18446744073709551615"},
		{"u64(0) - u64(1)", "18446744073709551615"},
		{"u32(0) - u32(1)", "4294967295"},
		{"u16(0) - u16(1)", "65535"},
		{"u8(0) - u8(1)", "255"},
		{"i64(0) - i64(1)", "-1"},
		{"i8(-128) - i8(1)", "127"},
		// Inside a value.
		{"q", "{a: 18446744073709551615, b: 255}"},
		{"q.a", "18446744073709551615"},
		{"[2]u64{18446744073709551615, 1}", "[18446744073709551615, 1]"},
		{"[3]u8{255, 128, 1}", "[255, 128, 1]"},
		{"[2]i8{-1, 1}", "[-1, 1]"},
		{"Maybe.Some(18446744073709551615)", "Maybe.Some(18446744073709551615)"},
		{"Wrap { inner: q, list: [2]u32{4294967295, 7}, tag: Maybe.Some(9223372036854775808) }", "{inner: {a: 18446744073709551615, b: 255}, list: [4294967295, 7], tag: Maybe.Some(9223372036854775808)}"},
		{"[2]P{q, P { a: 1, b: 2 }}", "[{a: 18446744073709551615, b: 255}, {a: 1, b: 2}]"},
		// The foreign integers (docs/spec/92-ffi.md section 2.1).
		{"c.UInt64(18446744073709551615)", "18446744073709551615"},
		{"c.UInt8(255)", "255"},
		{"c.Int8(i8(-1))", "-1"},
		// The 128-bit integer has an object of its own.
		{"u128(0) - u128(1)", "340282366920938463463374607431768211455"},
		{"u128(18446744073709551615) * u128(18446744073709551615)", "340282366920938463426481119284349108225"},
		// A u64 that widened into a u128 is still the interpreter's 64
		// bits, and they are the value: until 2026-12-04 one of 2^63 or
		// more was printed as a negative number, at the top of a value and
		// inside it, where the built program and both provers have the
		// value.
		{"widen(18446744073709551610)", "18446744073709551610"},
		{"widen(9223372036854775808)", "9223372036854775808"},
		{"widen(9223372036854775807)", "9223372036854775807"},
		{"[2]u128{widen(18446744073709551615), 1}", "[18446744073709551615, 1]"},
		{"Wide { w: widen(18446744073709551610) }", "{w: 18446744073709551610}"},
		{"MaybeWide.Full(widen(18446744073709551610))", "MaybeWide.Full(18446744073709551610)"},
		{"widen(18446744073709551615) + u128(1)", "18446744073709551616"},
	} {
		if got := printed(t, session, tc.expression); got != tc.want {
			t.Errorf("%s prints %s, want %s", tc.expression, got, tc.want)
		}
	}
}

// The machine-sized integers are read at the session's data model
// (docs/spec/90-backend.md section 2a): `uint` and `uptr` are unsigned at
// the width `:intsize` and `:ptrsize` give them.
func TestSessionPrintsTheMachineSizedIntegersAtTheirWidth(t *testing.T) {
	for _, tc := range []struct {
		intSize, ptrSize int
		uint, uptr, int  string
	}{
		{32, 64, "4294967295", "18446744073709551615", "-2147483648"},
		{64, 32, "18446744073709551615", "4294967295", "-9223372036854775808"},
	} {
		session := NewSession(t.TempDir())
		session.IntSize, session.PtrSize = tc.intSize, tc.ptrSize
		printed(t, session, "zero: uint = 0", "base: uptr = 0", "last := "+strconv.FormatInt(int64(1)<<(tc.intSize-1)-1, 10))
		for expression, want := range map[string]string{"zero - 1": tc.uint, "base - 1": tc.uptr, "last + 1": tc.int} {
			if got := printed(t, session, expression); got != want {
				t.Errorf("int %d, ptr %d: %s prints %s, want %s", tc.intSize, tc.ptrSize, expression, got, want)
			}
		}
	}
}

// Arithmetic on an unsigned 64-bit value above the signed range is
// unsigned: the comparison, the quotient, the remainder and the shift are
// the built program's, and so is the wrap. The least `i64` is reached by
// arithmetic (its literal does not fit, in a session and in a build) and
// wraps where the built program's does.
func TestSessionArithmeticAtTheEndsOfTheRange(t *testing.T) {
	session := NewSession(t.TempDir())
	printed(t, session, "top: u64 = 18446744073709551615", "least: i64 = i64(-9223372036854775807) - i64(1)")
	for _, tc := range []struct{ expression, want string }{
		{"top + 1", "0"},
		{"top * 2", "18446744073709551614"},
		{"top / 3", "6148914691236517205"},
		{"top % 10", "5"},
		{"top >> 63", "1"},
		{"top << (top >> 58)", "9223372036854775808"},
		{"top > u64(1)", "true"},
		{"u64(9223372036854775808) < u64(9223372036854775807)", "false"},
		{"least", "-9223372036854775808"},
		{"-least", "-9223372036854775808"},
		{"least - 1", "9223372036854775807"},
		{"least / -1", "-9223372036854775808"},
		{"least % -1", "0"},
	} {
		if got := printed(t, session, tc.expression); got != tc.want {
			t.Errorf("%s prints %s, want %s", tc.expression, got, tc.want)
		}
	}
	// What traps in the built program is an error in the session.
	for expression, message := range map[string]string{
		"top / (top - top)":            "division by zero",
		"top % (top - top)":            "modulo by zero",
		"top << (top >> 57)":           "shift count out of range: 127",
		"top << (top - top + u64(64))": "shift count out of range: 64",
	} {
		if _, err := session.Submit(expression); err == nil || err.Error() != "ERROR: "+message {
			t.Errorf("%s: %v, want %s", expression, err, message)
		}
	}
}

// A float is printed in the shortest digits that read back to it, in the
// spelling the built program's `float_format` writes (stdlib/float.oak):
// Go's 'g' format, at the width of the float's type.
func TestSessionSpellsFloatsAsFloatFormatDoes(t *testing.T) {
	session := NewSession(t.TempDir())
	// spelling is the text float_format writes, in a buffer the session
	// prints as its bytes.
	printed(t, session, "import(std)", `spelling: (value: f64): [32]u8 {
  text: [32]u8
  _ = float_format(span(&text), value)
  text
}`)
	written := func(literal string) string {
		var text []byte
		for _, field := range strings.Split(strings.Trim(printed(t, session, "spelling("+literal+")"), "[]"), ", ") {
			b, err := strconv.ParseUint(field, 10, 8)
			if err != nil {
				t.Fatalf("spelling(%s) is not a buffer of bytes: %v", literal, err)
			}
			if b != 0 {
				text = append(text, byte(b))
			}
		}
		return string(text)
	}
	for _, literal := range []string{"0.1 + 0.2", "1.5e-05", "1e21", "1e20", "100000.0", "1000000.0", "1.0", "0.0001", "0.00001", "1.0 / 3.0", "-0.0", "5e-324", "1.7976931348623157e308"} {
		if shown, text := printed(t, session, literal), written(literal); shown != text {
			t.Errorf("%s prints %s, and float_format writes %s", literal, shown, text)
		}
	}
	for expression, want := range map[string]string{
		"0.1 + 0.2":   "0.30000000000000004",
		"1e21":        "1e+21",
		"1000000.0":   "1e+06",
		"100000.0":    "100000",
		"-0.0":        "-0",
		"f32(0.1)":    "0.1",
		"1.0 / 3.0":   "0.3333333333333333",
		"f32(16.25)":  "16.25",
		"f32(1.0e10)": "1e+10",
	} {
		if got := printed(t, session, expression); got != want {
			t.Errorf("%s prints %s, want %s", expression, got, want)
		}
	}
}

// A failed assert_eq or assert_ne names both values, an integer in decimal
// in its own signedness (docs/spec/85-discipline.md section 5), and the
// interpreter with the same message as the built program. The interpreter
// named its 64 bits as a signed number whatever the type: a `u64` of 2^63
// or more, and a `u128` that holds one, were negative in the message of a
// session, where the built program names 18446744073709551610.
func TestSessionNamesAnUnsignedOperandOfAFailedAssertion(t *testing.T) {
	session := NewSession(t.TempDir())
	printed(t, session, "widen: (n: u64): u128 = n")
	for _, tc := range []struct{ assertion, want string }{
		{"assert_eq(u64(18446744073709551610), u64(5))", "assertion failed: got 18446744073709551610, want 5"},
		{"assert_eq(u64(5), u64(9223372036854775808))", "assertion failed: got 5, want 9223372036854775808"},
		{"assert_ne(u64(18446744073709551615), u64(0) - u64(1))", "assertion failed: got 18446744073709551615, want anything but 18446744073709551615"},
		{"assert_eq(u32(4294967290), u32(5))", "assertion failed: got 4294967290, want 5"},
		{"assert_eq(u8(250), u8(5))", "assertion failed: got 250, want 5"},
		{"assert_eq(widen(18446744073709551610), u128(5))", "assertion failed: got 18446744073709551610, want 5"},
		{"assert_eq(u128(0) - u128(1), widen(18446744073709551610))", "assertion failed: got 340282366920938463463374607431768211455, want 18446744073709551610"},
		{"assert_ne(u128(0) - u128(1), u128(0) - u128(1))", "assertion failed: got 340282366920938463463374607431768211455, want anything but 340282366920938463463374607431768211455"},
		// The machine-sized types. The checker records the fixed-width name
		// of the operands' type at the call (typechecker.assertOperandName):
		// `uptr` is recorded as u64 on this target and `uint` as u32, `byte`
		// as u8 and `rune` as u32, so the name that reaches the interpreter
		// is never one of theirs, and object.UnsignedWidth has no case for
		// them.
		{"assert_eq(uptr(18446744073709551610), uptr(5))", "assertion failed: got 18446744073709551610, want 5"},
		{"assert_eq(uint(4294967290), uint(5))", "assertion failed: got 4294967290, want 5"},
		{"assert_eq(byte(250), byte(5))", "assertion failed: got 250, want 5"},
		// A signed operand is named as it was.
		{"assert_eq(i64(-6), i64(5))", "assertion failed: got -6, want 5"},
		{"assert_eq(i8(-128), i8(127))", "assertion failed: got -128, want 127"},
	} {
		_, err := session.Submit(tc.assertion)
		if err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("%s says %v, want %q", tc.assertion, err, tc.want)
		}
	}
}
