package compiler

import (
	"errors"
	"strings"
	"testing"
)

// Statement forms the front end read wrongly (label D40 of
// docs/notes/library-language-requests-2026-11.md): a return in a block
// statement, and a record literal that names no type standing as a
// statement. Each program is run by the interpreter, which a session and
// `oak prove` use, and as a built program, and both must give what the
// source says.

// statementFormLanes holds a program to its value in the interpreter and
// as a built program.
func statementFormLanes(t *testing.T, name, program string, want int64) {
	t.Helper()
	if got := interpretChecked(t, program); got != want {
		t.Fatalf("interpreter: %d, want %d", got, want)
	}
	exit, abnormal := buildAndRun(t, "statement_forms_"+strings.NewReplacer(" ", "_", ",", "").Replace(name), program)
	if abnormal || int64(exit) != want {
		t.Fatalf("built program: exit %d, abnormal %v, want %d", exit, abnormal, want)
	}
}

// `return e` leaves the function with the value e from anywhere in its
// body (docs/spec/10-syntax.md section 2e): from a bare block, which is a
// statement and a scope of its own (section 4c), and from an unsafe block
// (section 10). Every program below was refused on every lane, "function
// f: expected return type u32, got ()": the lowering left the block that
// held the return a statement, and a statement has no value.
func TestReturnInABlockStatementLeavesTheFunction(t *testing.T) {
	cases := []struct {
		name    string
		program string
		want    int64
	}{
		{"at the end of the body", `
f: (x: u32): u32 {
  {
    return x + u32(1)
  }
}
main: (): i32 = i32_bits_u32(f(u32(41)))
`, 42},
		{"in the middle of the body", `
f: (x: u32): u32 {
  y: u32 = x + u32(1)
  {
    return y
  }
  u32(0)
}
main: (): i32 = i32_bits_u32(f(u32(41)))
`, 42},
		{"a guard in a block, and a tail after it", `
f: (x: u32): u32 {
  {
    x > u32(40) ? { return x + u32(1) }
  }
  u32(3)
}
main: (): i32 = i32_bits_u32(f(u32(41)) + f(u32(1)))
`, 45},
		{"two blocks deep, with statements after each", `
f: (x: u32): u32 {
  y: u32 = u32(1)
  {
    y = y + u32(1)
    {
      x > u32(40) ? { return x + u32(1) }
      y = y + u32(1)
    }
    y = y + u32(0)
  }
  y
}
main: (): i32 = i32_bits_u32(f(u32(41)) + f(u32(1)))
`, 45},
		// The blocks are scopes: two of them and the body after them each
		// declare `y`, and the rest of the body is threaded into the second.
		{"sibling blocks that reuse a name", `
f: (x: u32): u32 {
  t: u32 = u32(0)
  {
    y: u32 = u32(5)
    t = t + y
  }
  {
    y: u32 = x + u32(1)
    x > u32(40) ? { return y + t }
    t = t + y
  }
  y: u32 = u32(3)
  t + y
}
main: (): i32 = i32_bits_u32(f(u32(41)) + f(u32(3)))
`, 59},
		{"in the arm of a conditional that is an operand", `
f: (x: u32): u32 {
  y: u32 = x > u32(40) ? { { return x + u32(1) } } | { u32(3) }
  y
}
main: (): i32 = i32_bits_u32(f(u32(41)) + f(u32(1)))
`, 45},
		{"in an argument of a call", `
add: (a: u32, b: u32): u32 = a + b
f: (x: u32): u32 {
  add(u32(1), x > u32(40) ? { { return x + u32(1) } } | { u32(3) })
}
main: (): i32 = i32_bits_u32(f(u32(41)) + f(u32(1)))
`, 46},
		{"in a loop body", `
f: (x: u32): u32 {
  i: u32 = u32(0)
  while i < u32(10) {
    {
      i == x ? { return i + u32(40) }
    }
    i = i + u32(1)
  }
  u32(0)
}
main: (): i32 = i32_bits_u32(f(u32(7)) + f(u32(99)))
`, 47},
		{"in the arm of a match", `
Opt: type = Some: u32 | None
f: (o: Opt): u32 {
  o ?
    | .Some(v) => { { return v + u32(1) } }
    | .None => { }
  u32(7)
}
main: (): i32 = i32_bits_u32(f(.Some(u32(41))) + f(.None))
`, 49},
		{"in the arm of a match that is the body's value", `
Opt: type = Some: u32 | None
f: (o: Opt): u32 {
  o ?
    | .Some(v) => { { return v + u32(1) } }
    | .None => { u32(7) }
}
main: (): i32 = i32_bits_u32(f(.Some(u32(41))) + f(.None))
`, 49},
		{"in a function that yields nothing", `
g: (t: [*]u32, x: u32) {
  {
    x > u32(5) ? { t[0] = t[0] + x; return }
    t[0] = t[0] + u32(1)
  }
  t[0] = t[0] + u32(10)
}
main: (): i32 {
  t: [1]u32 = [u32(0)]
  g(span(&t), u32(7))
  g(span(&t), u32(1))
  i32_bits_u32(t[0])
}
`, 18},
		{"in a function literal", `
main: (): i32 {
  h := fn(x: u32): u32 {
    {
      return x + u32(1)
    }
  }
  i32_bits_u32(h(u32(41)))
}
`, 42},
		{"in a generic function", `
same[T]: (x: T): T {
  {
    return x
  }
}
main: (): i32 = i32_bits_u32(same(u32(42)))
`, 42},
		{"in a method", `
Side: type = Left | Right
fn (s: Side) next(x: u32): u32 {
  {
    return x + u32(1)
  }
}
main: (): i32 {
  s: Side = .Left
  i32_bits_u32(s.next(u32(41)))
}
`, 42},
		// The deferred statement runs after the value is computed
		// (section 4b): f returns 42 and leaves 5 in the cell.
		{"in a block that defers", `
note: (t: [*]u32, v: u32) { t[0] = t[0] + v }
f: (t: [*]u32, x: u32): u32 {
  {
    defer note(t, u32(5))
    return x + t[0] + u32(1)
  }
}
main: (): i32 {
  t: [1]u32 = [u32(0)]
  r: u32 = f(span(&t), u32(41))
  i32_bits_u32(r + t[0])
}
`, 47},
		{"in a body that defers", `
note: (t: [*]u32, v: u32) { t[0] = t[0] + v }
f: (t: [*]u32, x: u32): u32 {
  defer note(t, u32(5))
  {
    return x + t[0] + u32(1)
  }
}
main: (): i32 {
  t: [1]u32 = [u32(0)]
  r: u32 = f(span(&t), u32(41))
  i32_bits_u32(r + t[0])
}
`, 47},
		// The result has no zero value, so no cell could hold it: the
		// return is lowered by nesting.
		{"of a function value", `
inc: (x: u32): u32 = x + u32(1)
dec: (x: u32): u32 = x - u32(1)
pick: (up: Bool): (u32) -> u32 {
  {
    up ? { return inc }
  }
  dec
}
main: (): i32 {
  f: (u32) -> u32 = pick(true)
  g: (u32) -> u32 = pick(false)
  i32_bits_u32(f(u32(41)) + g(u32(8)))
}
`, 49},
		{"of a record", `
P: type = struct { x: u32, y: u32 }
f: (x: u32): P {
  {
    return P { x: x, y: u32(1) }
  }
}
main: (): i32 {
  p := f(u32(41))
  i32_bits_u32(p.x + p.y)
}
`, 42},
		{"in an order block", `
f: (x: u32): u32 {
  order left {
    return x + u32(1)
  }
}
main: (): i32 = i32_bits_u32(f(u32(41)))
`, 42},
		{"in an unsafe block", `
f: (x: u32): u32 {
  unsafe {
    return x + u32(1)
  }
}
main: (): i32 = i32_bits_u32(f(u32(41)))
`, 42},
		{"a guard in an unsafe block, and a tail after it", `
f: (x: u32): u32 {
  unsafe {
    x > u32(40) ? { return x + u32(1) }
  }
  u32(3)
}
main: (): i32 = i32_bits_u32(f(u32(41)) + f(u32(1)))
`, 45},
		{"an unsafe block of a function that yields nothing", `
g: (t: [*]u32, x: u32) {
  unsafe {
    x > u32(5) ? { t[0] = t[0] + x; return }
    t[0] = t[0] + u32(1)
  }
  t[0] = t[0] + u32(10)
}
main: (): i32 {
  t: [1]u32 = [u32(0)]
  g(span(&t), u32(7))
  g(span(&t), u32(1))
  i32_bits_u32(t[0])
}
`, 18},
		{"an unsafe block in a bare block", `
f: (x: u32): u32 {
  y: u32 = u32(1)
  {
    unsafe {
      x > u32(40) ? { return x + y }
      y = y + u32(1)
    }
    y = y + u32(1)
  }
  y
}
main: (): i32 = i32_bits_u32(f(u32(41)) + f(u32(1)))
`, 45},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			statementFormLanes(t, c.name, c.program, c.want)
		})
	}
}

// A bare block is a statement whose value is `()`, whatever its last
// expression is (docs/spec/10-syntax.md section 2d), so a body that can
// end at one ends without a value. The diagnostic stands where the body
// ends, and not at the function's name: at the block, the outermost one
// that nothing follows, at the body's last statement, at the guard nothing
// follows.
func TestBlockStatementThatEndsABodyHasNoValue(t *testing.T) {
	cases := []struct {
		name         string
		program      string
		line, column int
		message      string
	}{
		{"a block whose last expression is a value", "f: (x: u32): u32 {\n  {\n    x + u32(1)\n  }\n}\nmain: (): i32 = i32_bits_u32(f(u32(41)))\n", 2, 3, "function f: expected return type u32, got ()"},
		{"a block that returns on one path", "f: (x: u32): u32 {\n  {\n    x > u32(40) ? { return x + u32(1) }\n    u32(3)\n  }\n}\nmain: (): i32 = i32_bits_u32(f(u32(41)))\n", 2, 3, "match arm: expected type u32, got ()"},
		{"a block in a block that returns on one path", "f: (x: u32): u32 {\n  {\n    {\n      x > u32(40) ? { return x + u32(1) }\n    }\n  }\n}\nmain: (): i32 = i32_bits_u32(f(u32(41)))\n", 2, 3, "match arm: expected type u32, got ()"},
		{"a guard and nothing after it", "f: (x: u32): u32 {\n  x > u32(40) ? { return x + u32(1) }\n}\nmain: (): i32 = i32_bits_u32(f(u32(41)))\n", 2, 15, "match arm: expected type u32, got ()"},
		{"a declaration", "f: (x: u32): u32 {\n  y: u32 = x\n}\nmain: (): i32 = i32_bits_u32(f(u32(41)))\n", 2, 3, "function f: expected return type u32, got ()"},
		{"a loop", "f: (x: u32): u32 {\n  y: u32 = x\n  while y > u32(0) {\n    y = y - u32(1)\n  }\n}\nmain: (): i32 = i32_bits_u32(f(u32(41)))\n", 3, 3, "function f: expected return type u32, got ()"},
		{"an unsafe block that returns on one path", "f: (x: u32): u32 {\n  unsafe {\n    x > u32(40) ? { return x + u32(1) }\n  }\n}\nmain: (): i32 = i32_bits_u32(f(u32(41)))\n", 2, 3, "match arm: expected type u32, got ()"},
		{"a function literal", "main: (): i32 {\n  h := fn(x: u32): u32 {\n    y: u32 = x\n  }\n  i32_bits_u32(h(u32(41)))\n}\n", 3, 5, "function literal: expected return type u32, got ()"},
		{"an empty body", "f: (x: u32): u32 {\n}\nmain: (): i32 = i32_bits_u32(f(u32(41)))\n", 1, 18, "function f: expected return type u32, got ()"},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			_, err := New().WithSource("ends.oak", c.program).Check().Get()
			var rejected *DiagnosticError
			if !errors.As(err, &rejected) {
				t.Fatalf("want a diagnostic rejection, got %v", err)
			}
			for _, d := range rejected.Diagnostics {
				if string(d.Code) != "OAK-T1101" {
					continue
				}
				if !strings.Contains(d.Message, c.message) {
					t.Fatalf("OAK-T1101 says %q, want %q", d.Message, c.message)
				}
				if d.Range.Start.Line+1 != c.line || d.Range.Start.Character+1 != c.column {
					t.Fatalf("%q at %d:%d, want %d:%d", d.Message, d.Range.Start.Line+1, d.Range.Start.Character+1, c.line, c.column)
				}
				return
			}
			t.Fatalf("no OAK-T1101 among: %v", err)
		})
	}
}

// What follows an unsafe block is not unsafe code (docs/spec/10-syntax.md
// section 10). The lowering of a return used to thread the statements
// after a block into it, so a form that is admitted only inside an unsafe
// block (docs/spec/92-ffi.md section 2.7) was accepted after one that held
// a guard, and the program built and ran.
func TestReturnDoesNotWidenAnUnsafeBlock(t *testing.T) {
	const prelude = `strdup: (s: c.String): c.Ptr = c.extern("strdup")
free: (p: c.Ptr): () = c.extern("free")
`
	const use = `
main: (): i32 {
  log: [1]u32
  p: c.Ptr = strdup(c.String("hello"))
  tell(span(&log), p, u32(1))
  free(p)
  i32_bits_u32(log[0])
}
`
	outside := prelude + `
tell: (log: [*]u32, p: c.Ptr, x: u32) {
  unsafe {
    x > u32(5) ? { return }
  }
  text: []u8 = c.borrow_string(p)
  log[0] = len(text)
}
` + use
	_, err := New().WithSource("unsafe_after.oak", outside).Check().Get()
	var rejected *DiagnosticError
	if !errors.As(err, &rejected) {
		t.Fatalf("a borrow outside the unsafe block must be refused, got %v", err)
	}
	found := false
	for _, d := range rejected.Diagnostics {
		if string(d.Code) == "OAK-F0107" && d.Range.Start.Line+1 == 8 {
			found = true
		}
	}
	if !found {
		t.Fatalf("want OAK-F0107 at the borrow on line 8, got %v", err)
	}

	// Inside the block the same borrow is admitted, on the path the guard
	// leaves open, and the program reads the five bytes.
	inside := prelude + `
tell: (log: [*]u32, p: c.Ptr, x: u32) {
  unsafe {
    x > u32(5) ? { return }
    text: []u8 = c.borrow_string(p)
    log[0] = len(text)
  }
  log[0] = log[0] + u32(2)
}
` + use
	exit, abnormal := buildAndRun(t, "statement_forms_unsafe_inside", inside)
	if abnormal || exit != 7 {
		t.Fatalf("built program: exit %d, abnormal %v, want 7", exit, abnormal)
	}
}

// Braces in statement position that read as record syntax are a record
// (docs/spec/10-syntax.md section 4c), and an expression statement is
// evaluated and its value dropped (docs/spec/85-discipline.md section 6).
// The value is an anonymous record, which no compiled lane lays out
// (docs/spec/90-backend.md section 5b), and a dropped value needs no
// layout: the fields are evaluated in the order written (section 3d).
// `oak vet` accepted each program, `oak prove` decided a theorem about it,
// and the C compiler refused `(void)( { .q = x } )`.
func TestRecordLiteralStatementEvaluatesItsFields(t *testing.T) {
	const prelude = `mark: (t: [*]u32, digit: u32): u32 {
  t[0] = t[0] * u32(10) + digit
  digit
}
`
	cases := []struct {
		name string
		body string
		want int64
	}{
		{"one field that reads a local", "  { q: k }\n  mark(span(&t), u32(7))", 7},
		{"two fields that call", "  { q: mark(span(&t), u32(1)), r: mark(span(&t), u32(2)) }\n  mark(span(&t), u32(7))", 127},
		{"a literal in a literal", "  { q: { s: mark(span(&t), u32(1)) }, r: mark(span(&t), u32(2)) }\n  mark(span(&t), u32(7))", 127},
		{"discarded on purpose", "  _ = { q: mark(span(&t), u32(1)) }\n  mark(span(&t), u32(7))", 17},
		{"in the arm of a conditional", "  k == u32(7) ? {\n    { q: mark(span(&t), u32(1)) }\n    mark(span(&t), u32(7))\n  }", 17},
		{"in a loop", "  i: u32 = u32(0)\n  while i < u32(2) {\n    { q: mark(span(&t), u32(1)) }\n    i = i + u32(1)\n  }\n  mark(span(&t), u32(7))", 117},
		{"as both arms of a conditional", "  k == u32(7) ? ({ q: mark(span(&t), u32(1)) }) | ({ q: mark(span(&t), u32(2)) })\n  mark(span(&t), u32(7))", 17},
		{"a field that is a conditional", "  { q: k == u32(7) ? mark(span(&t), u32(1)) | mark(span(&t), u32(2)), r: mark(span(&t), u32(3)) }\n  mark(span(&t), u32(7))", 137},
		{"fields that read what an earlier field wrote", "  { q: mark(span(&t), u32(1)), r: t[0] == u32(1) ? mark(span(&t), u32(2)) | mark(span(&t), u32(9)) }\n  mark(span(&t), u32(7))", 127},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			program := prelude + "main: (): i32 {\n  t: [1]u32 = [u32(0)]\n  k: u32 = u32(7)\n" + c.body + "\n  i32_bits_u32(t[0])\n}\n"
			emitted, err := New().WithSource("record_statement.oak", program).EmitC().Get()
			if err != nil {
				t.Fatalf("emit: %v", err)
			}
			if strings.Contains(emitted, "(void)( {") {
				t.Fatalf("the literal was written as an initializer list:\n%s", emitted)
			}
			statementFormLanes(t, c.name, program, c.want)
		})
	}

	// A field that traps ends the program after the fields before it ran.
	trap := prelude + "main: (): i32 {\n  t: [1]u32 = [u32(0)]\n  k: u32 = u32(7)\n  { q: mark(span(&t), u32(1)), r: u32(1) / (k - k) }\n  i32_bits_u32(t[0])\n}\n"
	if _, abnormal := buildAndRun(t, "statement_forms_record_trap", trap); !abnormal {
		t.Fatalf("a division by zero in a field must trap")
	}
}

// A name, a parameter list and a result are the declaration of a function,
// and an empty list followed by `->` is one: `z: () -> u32 = seven` declares
// a function z whose body is not a u32, and the binding of that type is
// written with parentheses (docs/spec/10-syntax.md section 3). The grammar
// has both readings of those words, so the mismatch says how the binding is
// written; which reading the form is to have is the specification's to say.
func TestFunctionValueBodyOfAFunctionWithNoParameterNamesTheBinding(t *testing.T) {
	const seven = "seven: (): u32 = u32(7)\n"
	cases := []struct {
		name    string
		program string
		help    bool
	}{
		{"in a body", seven + "main: (): i32 {\n  z: () -> u32 = seven\n  i32_bits_u32(z())\n}\n", true},
		{"at package level", seven + "z: () -> u32 = seven\nmain: (): i32 = i32_bits_u32(z())\n", true},
		{"with the result after a colon", seven + "main: (): i32 {\n  z: (): u32 = seven\n  i32_bits_u32(z())\n}\n", true},
		{"a body of another type", "main: (): i32 {\n  z: () -> u32 = true\n  i32_bits_u32(z())\n}\n", false},
		{"a function of another result", seven + "main: (): i32 {\n  z: () -> u8 = seven\n  i32(z())\n}\n", false},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			_, err := New().WithSource("binding.oak", c.program).Check().Get()
			var rejected *DiagnosticError
			if !errors.As(err, &rejected) {
				t.Fatalf("want a diagnostic rejection, got %v", err)
			}
			for _, d := range rejected.Diagnostics {
				if string(d.Code) != "OAK-T1101" || !strings.Contains(d.Message, "function z: expected return type") {
					continue
				}
				helped := false
				for _, advice := range d.Advice {
					if strings.Contains(advice.Message, "`z: (() -> u32) = ...`") {
						helped = true
					}
				}
				if helped != c.help {
					t.Fatalf("the mismatch names the binding = %v, want %v: %v", helped, c.help, d.Advice)
				}
				return
			}
			t.Fatalf("no mismatch for z among: %v", err)
		})
	}
	statementFormLanes(t, "a binding in parentheses", seven+"main: (): i32 {\n  z: (() -> u32) = seven\n  i32_bits_u32(z())\n}\n", 7)
}
