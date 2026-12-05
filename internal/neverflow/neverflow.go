// Package neverflow generates programs that hold a value of type never
// where a value is expected.
//
// `never` has no values and `never <= T` flows in every expected position
// "because no runtime value is produced" (docs/spec/20-types.md sections 2
// and 3): the checker accepts a call of a function that does not return as
// an argument, a field, an element, a payload, a result, an arm, the value
// of a binding. A lane that writes the program writes something where the
// value would stand, and what it writes depends on what the position
// expects (docs/spec/90-backend.md section 5d).
//
// Three lists. Places holds every place a value stands in, for a position
// that expects a u32, with three ways to make the value. Wide holds the
// places where the checker lets never flow into the expected type, for
// twelve kinds of that type and five ways to make the value. Passes holds
// the value inside each thing a pass copies, moves or rewrites.
//
// A program whose value can be reached keeps it behind a comparison that
// main's call does not take, so main gives 42 by the other path and a
// program that exits with 42 was built and ran. Each program holds a
// theorem that is true and one that is false; one whose function is called
// holds both over that function, and names the same three questions for
// the interactive session.
package neverflow

import (
	"fmt"
	"strings"
)

// Theorem is a theorem of a program and whether it holds.
type Theorem struct {
	Name  string
	Holds bool
}

// Program is one generated program.
type Program struct {
	// Name is the producer, the place and the kind of the expected type
	// (Wide), the producer and the place (Places), or the row and the
	// kind (Passes).
	Name string
	// Producer is the way the value is made, Place where it stands and
	// Kind what its position expects; Passes names its row in Place.
	Producer, Place, Kind string
	// About says what the program holds.
	About string
	// Source is the program. main gives Value.
	Source string
	Value  int
	// Called says that main calls the function that holds the value, by
	// the path that does not reach it.
	Called bool
	// Session is the input of the interactive session for a program that
	// is Called: the declarations, each on a line of its own, then the
	// expressions whose answers are Answers.
	Session string
	Answers []string
	// Theorems are the theorems of the program.
	Theorems []Theorem
}

const (
	stop     = "stop: (): never = stop()\n"
	theorems = "sum: theorem (a: u8) { a + 0 == a }\noff: theorem (a: u8) { a + 1 == a }\n"
)

// kind is a type a position expects: how it is written, the declarations
// it needs (a reader `rd` of a value among them), a value of it made from
// an expression of type u32, a read of a value back to a u32, and the
// effects clause of a function that reads one.
type kind struct {
	name, T, decls string
	V, R           func(string) string
	fx             string
}

func rd(x string) string { return "rd(" + x + ")" }

// kinds are the kinds of Wide, in its order. The first four run with
// every producer; the others with a call and with a match whose arms
// call, an expression and a statement form.
func kinds() []kind {
	const fx = "effects { } "
	return []kind{
		{"scalar", "u32", "", func(e string) string { return e }, func(x string) string { return x }, fx},
		{"record", "Pair", "Pair: type = struct { a: u32, b: u32 }\nrd: (v: Pair): u32 effects { } = v.a + v.b\n", func(e string) string { return "Pair { a: " + e + ", b: 0 }" }, rd, fx},
		{"sum", "Opt", "Opt: type = None | Some: u32\nrd: (v: Opt): u32 effects { } = v ? .Some(w) => w | .None => 0\n", func(e string) string { return ".Some(" + e + ")" }, rd, fx},
		{"array", "[2]u32", "rd: (v: [2]u32): u32 effects { } = v[0]\n", func(e string) string { return "[" + e + ", 0]" }, rd, fx},
		{"view", "[]u32", "table: [2]u32 = [42, 0]\nrd: (v: []u32): u32 effects { } = v[0]\n", func(string) string { return "view(&table)" }, rd, fx},
		{"string", "string", "rd: (v: string): u32 effects { } = len(v) + 41\n", func(string) string { return `"x"` }, rd, fx},
		{"function", "(u32) -> u32", "ident: (v: u32): u32 = v\nrd: (v: (u32) -> u32): u32 = v(42)\n", func(string) string { return "ident" }, rd, ""},
		{"float", "f32", "rd: (v: f32): u32 effects { } = u32_trunc_f32(v)\n", func(e string) string { return "f32_round_u32(" + e + ")" }, rd, fx},
		{"u128", "u128", "rd: (v: u128): u32 effects { } = u32_trunc_u128(v)\n", func(e string) string { return "u128(" + e + ")" }, rd, fx},
		{"bool", "Bool", "rd: (v: Bool): u32 effects { } = v ? 42 | 0\n", func(e string) string { return "(" + e + " == " + e + ")" }, rd, fx},
		{"refined", "Above", "Above: type = u32 where value > 5\nrd: (v: Above): u32 effects { } = v\n", func(e string) string { return "Above(" + e + ")" }, rd, fx},
		{"instance", "Got[u32]", "Got[T]: type = | Some: T | None\nrd: (v: Got[u32]): u32 effects { } = v ? .Some(w) => w | .None => 0\n", func(e string) string { return ".Some(" + e + ")" }, rd, fx},
	}
}

// place is a place a value of a kind stands in: the declarations it
// needs, the lines of the function's body with the value in them, and
// whether the function's result is the kind and not a u32.
type place struct {
	name, decls string
	lines       []string
	result      bool
}

// widePlaces are the places of Wide for a kind, with n the expression of
// type never.
func widePlaces(t kind, n string) []place {
	T, V, R := t.T, t.V, t.R
	return []place{
		{"declaration-typed", "", []string{"x: " + T + " = " + n, R("x")}, false},
		{"argument", "g: (v: " + T + "): u32 " + t.fx + "= " + R("v") + "\n", []string{"g(" + n + ")"}, false},
		{"field", "Box: type = struct { held: " + T + " }\n", []string{"b := Box { held: " + n + " }", R("b.held")}, false},
		{"element", "", []string{"a: [2]" + T + " = [" + n + ", " + V("k") + "]", R("a[0]")}, false},
		{"payload", "Hold: type = Nothing | Held: " + T + "\n", []string{"o: Hold = .Held(" + n + ")", "o ? .Held(h) => " + R("h") + " | .Nothing => k"}, false},
		{"result", "", []string{n}, true},
		{"return", "", []string{"return " + n}, true},
		{"arm", "", []string{"x: " + T + " = k > 200 ? " + n + " | " + V("k"), R("x")}, false},
		{"arm-result", "", []string{"k > 200 ? " + n + " | " + V("k")}, true},
		{"assignment", "", []string{"x: " + T + " = " + V("k"), "x = " + n, R("x")}, false},
		{"store", "", []string{"a: [2]" + T + " = [" + V("k") + ", " + V("k") + "]", "a[0] = " + n, R("a[0]")}, false},
		{"field-store", "Box: type = struct { held: " + T + " }\n", []string{"b := Box { held: " + V("k") + " }", "b.held = " + n, R("b.held")}, false},
		{"literal-result", "", []string{"g := fn(v: u32): " + T + " = " + n, R("g(k)")}, false},
	}
}

// producer is a way to make a value of type never: the declarations it
// needs, the parameters of the function before k, a statement that
// stands before the place, the expression (from how a value of the
// function's result and a value of the kind are written), whether the
// place stands behind a comparison, and the call of the function that
// gives 42, empty when nothing can call it.
type producer struct {
	name, decls, params, before string
	expr                        func(result, value func(string) string) string
	guard                       bool
	call, about                 string
}

func producers() []producer {
	return []producer{
		{"ruled", "Only[T]: type = | A: u32 => Only[u32]\n", "e: Only[Bool], ", "",
			func(_, value func(string) string) string { return "(e ? .A(j) => " + value("j + k") + ")" },
			false, "", "a match whose arms are all ruled out"},
		{"call", stop, "", "",
			func(_, _ func(string) string) string { return "stop()" },
			true, "f(42)", "a call of a function whose result is never"},
		{"name", stop, "", "nv := stop()",
			func(_, _ func(string) string) string { return "nv" },
			true, "f(42)", "a read of a binding whose initializer does not return"},
		{"match-call", stop + "Two: type = Left | Right: u32\n", "two: Two, ", "",
			func(_, _ func(string) string) string { return "(two ? .Left => stop() | .Right(r) => stop())" },
			true, "f(.Left, 42)", "a match on a sum whose arms each call a function whose result is never"},
		{"returns", "", "", "",
			func(result, _ func(string) string) string {
				return "(k > 1 ? { return " + result("k + 2") + " } | { return " + result("k") + " })"
			},
			false, "f(40)", "a conditional whose arms both return"},
	}
}

// Wide returns the programs of the wide table.
func Wide() []Program {
	plain := func(e string) string { return e }
	var out []Program
	for i, t := range kinds() {
		for _, p := range producers() {
			if i >= 4 && p.name != "call" && p.name != "match-call" {
				continue
			}
			for index := range widePlaces(t, "") {
				result := plain
				if widePlaces(t, "")[index].result {
					result = t.V
				}
				l := widePlaces(t, p.expr(result, t.V))[index]
				resultType := "u32"
				if l.result {
					resultType = t.T
				}
				head := p.decls + t.decls + l.decls
				signature := "f: (" + p.params + "k: u32): " + resultType
				var body, flat string
				if p.guard {
					inner := l.lines
					if p.before != "" {
						inner = append([]string{p.before}, l.lines...)
					}
					body = "  k > 100 ? {\n" + indented(inner, "    ") + "\n  } | {\n    " + result("k") + "\n  }"
					flat = "k > 100 ? { " + strings.Join(inner, "; ") + " } | { " + result("k") + " }"
				} else {
					body = indented(l.lines, "  ")
					flat = strings.Join(l.lines, "; ")
				}
				program := Program{
					Name: p.name + "." + l.name + "." + t.name, Producer: p.name, Place: l.name, Kind: t.name, About: p.about, Value: 42,
					Theorems: []Theorem{{"sum", true}, {"off", false}},
				}
				source := head + signature + " {\n" + body + "\n}\n" + theorems
				if p.call != "" {
					// `returns` under the arm places returns only past
					// 200: f(42) takes the other arm there.
					call := p.call
					if p.name == "returns" && strings.HasPrefix(l.name, "arm") {
						call = "f(42)"
					}
					read := call
					if l.result {
						read = t.R(call)
					}
					source += over(read)
					program.Called = true
					program.Theorems = append(program.Theorems, Theorem{"gives", true}, Theorem{"misses", false})
					program.Session = head + signature + " { " + flat + " }\n" + asked(read)
					program.Answers = []string{"42", "true", "false"}
				} else {
					source += "main: (): i32 = 42\n"
				}
				program.Source = source
				out = append(out, program)
			}
		}
	}
	return out
}

// over is the two theorems over the read of a call and the main that
// gives it.
func over(read string) string {
	return "gives: theorem () { " + read + " == 42 }\nmisses: theorem () { " + read + " == 41 }\n" +
		"main: (): i32 = i32(u8_trunc_u32(" + read + "))\n"
}

// asked is what the session is asked: the value and the two comparisons.
func asked(read string) string {
	return read + "\n" + read + " == 42\n" + read + " == 41\n"
}

func indented(lines []string, by string) string {
	out := make([]string, len(lines))
	for i, line := range lines {
		out[i] = by + line
	}
	return strings.Join(out, "\n")
}

// Places returns the programs of the first table: every place a value
// stands in, for a position that expects a u32, with a match whose arms
// are all ruled out, a call of a function whose result is never, and a
// conditional whose arms both return. A function whose value can be
// reached is not called here; Wide calls it by another path.
func Places() []Program {
	type maker struct{ name, decls, params, expr, call, about string }
	makers := []maker{
		{"ruled", "Only[T]: type = | A: u32 => Only[u32]\n", "e: Only[Bool], ", "(e ? .A(j) => j + k)", "", "a match whose arms are all ruled out"},
		{"call", stop, "", "stop()", "", "a call of a function whose result is never"},
		{"returns", "", "", "(k > 1 ? { return k + 2 } | { return k })", "f(40)", "a conditional whose arms both return"},
	}
	type spot struct{ name, decls, result, body string }
	spots := []spot{
		{"declaration", "", "", "  x := @N@\n  x"},
		{"declaration-typed", "", "", "  x: u32 = @N@\n  x"},
		{"declaration-never", "", "", "  x: never = @N@\n  u32(7)"},
		{"argument", "g: (v: u32): u32 effects { } = v + 1\n", "", "  g(@N@)"},
		{"field", "Box: type = struct { held: u32 }\n", "", "  b := Box { held: @N@ }\n  b.held"},
		{"element", "", "", "  a: [2]u32 = [@N@, k]\n  a[0]"},
		{"payload", "Opt: type = None | Some: u32\n", "", "  o: Opt = .Some(@N@)\n  r: u32 = (o ? .Some(v) => v | .None => k)\n  r"},
		{"result", "", "", "  @N@"},
		{"operand", "", "", "  @N@ + k"},
		{"comparison", "", "", "  @N@ == k ? u32(1) | u32(2)"},
		{"condition", "", "", "  @N@ ? k | k + 1"},
		{"scrutinee", "", "", "  @N@ ? 1 => k | _ => k + 1"},
		{"index", "", "", "  a: [2]u32 = [k, k]\n  a[@N@]"},
		{"assignment", "", "", "  x: u32 = k\n  x = @N@\n  x"},
		{"store", "", "", "  a: [2]u32 = [k, k]\n  a[0] = @N@\n  a[0]"},
		{"return", "", "", "  return @N@"},
		{"statement", "", "", "  @N@\n  k"},
		{"discard", "", "", "  _ = @N@\n  k"},
		{"literal-result", "", "", "  g := fn(v: u32): u32 = @N@\n  g(k)"},
		{"try-operand", "Result[A, E]: type = | Ok: A | Err: E\n", "Result[u32, u32]", "  q: u32 = try @N@\n  .Ok(q)"},
		{"result-never", "", "never", "  @N@"},
	}
	var out []Program
	for _, p := range makers {
		for _, l := range spots {
			result := l.result
			if result == "" {
				result = "u32"
			}
			source := p.decls + l.decls
			source += fmt.Sprintf("f: (%sk: u32): %s {\n%s\n}\n", p.params, result, strings.ReplaceAll(l.body, "@N@", p.expr))
			source += theorems
			program := Program{
				Name: p.name + "." + l.name, Producer: p.name, Place: l.name, Kind: "scalar", About: p.about, Value: 42,
				Theorems: []Theorem{{"sum", true}, {"off", false}},
			}
			switch {
			case p.call != "" && result == "u32":
				source += "gives: theorem () { " + p.call + " == 42 }\n"
				program.Theorems = append(program.Theorems, Theorem{"gives", true})
				source += "main: (): i32 = i32(u8_trunc_u32(" + p.call + "))\n"
				program.Called = true
			case p.call != "" && strings.HasPrefix(result, "Result"):
				source += "main: (): i32 = " + p.call + " ? | .Ok(v) => i32(u8_trunc_u32(v)) | .Err(v) => i32(u8_trunc_u32(v))\n"
				program.Called = true
			default:
				source += "main: (): i32 = 42\n"
			}
			program.Source = source
			out = append(out, program)
		}
	}
	return out
}

// Passes returns the programs with the value inside each thing a pass
// copies, moves or rewrites, for a position that expects a u32 and one
// that expects a record.
func Passes() []Program {
	type row struct {
		name, about, decls, signature string
		lines                         []string
		call                          string
	}
	var out []Program
	for _, t := range kinds()[:2] {
		T, V, R := t.T, t.V, t.R
		F := func(x string) string { return x }
		if t.name == "record" {
			F = func(x string) string { return x + ".a + " + x + ".b" }
		}
		rows := []row{
			// The inliner copies an argument into a temporary of the
			// parameter's type where the parameter is a scalar, and takes
			// only a name for any other: the record's helper stays a call.
			{"inlined-argument", "the argument of a small helper, which the inliner expands where the parameter is a scalar",
				stop + "use: (v: " + T + "): u32 = " + F("v") + "\n",
				"f: (k: u32): u32", []string{"k > 100 ? use(stop()) | k"}, "f(42)"},
			{"inlined-body", "the body of a helper the inliner expands: a match whose arms are all ruled out",
				"Only[X]: type = | A => Only[u32]\nhelper: (e: Only[Bool], k: u32): " + T + " = e ? .A => " + V("k") + "\n" +
					"g: (e: Only[Bool], k: u32): u32 {\n  p: " + T + " = helper(e, k)\n  " + R("p") + "\n}\n",
				"f: (k: u32): u32", []string{"k"}, "f(42)"},
			{"instance", "an instance of a generic function",
				stop + "pick[X]: (k: u32, v: X): X = k > 200 ? stop() | v\n",
				"f: (k: u32): u32", []string{"k > 100 ? " + R("pick(k, "+V("k")+")") + " | " + R("pick(k, "+V("k")+")")}, "f(42)"},
			{"instance-of-two", "two instances of one generic function, at a scalar and at this type",
				stop + "pick[X]: (k: u32, v: X): X = k > 200 ? stop() | v\n",
				"f: (k: u32): u32", []string{"small: u8 = pick(k, u8(7))", R("pick(k, "+V("k")+")") + " + u32(small) - 7"}, "f(42)"},
			{"literal-body", "the body of a function literal",
				stop,
				"f: (k: u32): u32", []string{"g := fn(m: u32): " + T + " { m > 200 ? stop() | " + V("m") + " }", R("g(k)")}, "f(42)"},
			{"body-function", "the body of a function declared in a body",
				stop,
				"f: (k: u32): u32", []string{"inner: (m: u32): " + T + " { m > 200 ? stop() | " + V("m") + " }", R("inner(k)")}, "f(42)"},
			{"ruled-out-arm", "an arm the checker rules out, in a declaration",
				stop + "Expr[X]: type = | Int: u32 => Expr[u32] | Flag: Bool => Expr[Bool]\n",
				"f: (e: Expr[u32], k: u32): u32", []string{"x: " + T + " = e ? .Int(j) => " + V("j") + " | .Flag(b) => stop()", R("x")}, "f(.Int(42), 42)"},
			{"ruled-out-arm-argument", "an arm the checker rules out, in an argument",
				stop + "Expr[X]: type = | Int: u32 => Expr[u32] | Flag: Bool => Expr[Bool]\ng: (v: " + T + "): u32 effects { } = " + R("v") + "\n",
				"f: (e: Expr[u32], k: u32): u32", []string{"g(e ? .Int(j) => " + V("j") + " | .Flag(b) => stop())"}, "f(.Int(42), 42)"},
			{"after-try", "the block after a try",
				stop + "Result[A, E]: type = | Ok: A | Err: E\nhalf: (n: u32): Result[u32, u32] = n % 2 == 0 ? .Ok(n / 2) | .Err(n)\n" +
					"g: (k: u32): Result[" + T + ", u32] {\n  q: u32 = try half(k)\n  q > 200 ? stop() | .Ok(" + V("q") + ")\n}\n",
				"f: (k: u32): u32", []string{"g(k + k) ? | .Ok(v) => " + R("v") + " | .Err(e) => 0"}, "f(42)"},
			{"match-arm", "an arm of a match on a sum that is the value of a declaration",
				stop + "Two: type = Left | Right: u32\n",
				"f: (two: Two, k: u32): u32", []string{"x: " + T + " = two ? .Left => stop() | .Right(r) => " + V("r"), R("x")}, "f(.Right(42), 42)"},
			{"block-arm", "an arm that is a block of statements",
				stop,
				"f: (k: u32): u32", []string{"x: " + T + " = k > 200 ? { y := k + 1; stop() } | " + V("k"), R("x")}, "f(42)"},
			{"nested-conditional", "an arm that is a conditional of two such values",
				stop,
				"f: (k: u32): u32", []string{"x: " + T + " = k > 200 ? (k > 300 ? stop() | stop()) | " + V("k"), R("x")}, "f(42)"},
			{"short-circuit", "the right operand of &&, in an argument of a call there",
				stop + "g: (v: " + T + "): u32 effects { } = " + R("v") + "\n",
				"f: (k: u32): u32", []string{"(k > 100 && g(stop()) > 1) ? 0 | k"}, "f(42)"},
			{"while-body", "a declaration in the body of a loop",
				stop,
				"f: (k: u32): u32", []string{"i: u32 = k", "while i > 300 { x: " + T + " = stop(); i = " + R("x") + " }", "i"}, "f(42)"},
			{"nested-literal", "a field of a record literal inside another",
				stop + "Outer: type = struct { p: " + T + ", n: u32 }\n",
				"f: (k: u32): u32", []string{"k > 100 ? { o := Outer { p: stop(), n: k }; o.n } | k"}, "f(42)"},
			{"method", "the argument of a method",
				stop + "Side: type = Near | Far\nfn (s: Side) take(v: " + T + "): u32 = " + R("v") + "\n",
				"f: (k: u32): u32", []string{"s: Side = .Near", "k > 100 ? s.take(stop()) | k"}, "f(42)"},
			{"deferred", "the argument of a deferred call",
				stop + "sink: (v: " + T + "): u32 effects { } = " + R("v") + "\n",
				"f: (k: u32): u32", []string{"k > 100 ? { defer sink(stop()); k } | { k }"}, "f(42)"},
			{"generic-argument", "the argument of a generic function, which no declared type expects",
				stop + "keep[X]: (v: X, k: u32): u32 = k\n",
				"f: (k: u32): u32", []string{"k > 100 ? { x: " + T + " = stop(); keep(x, k) } | keep(" + V("k") + ", k)"}, "f(42)"},
			{"generic-parameter", "the argument of a generic function, for a parameter whose type the whole call binds",
				stop + "Wrapped[X]: type = | Inside: X | Empty\nunwrap[X]: (o: Wrapped[X], v: X): X = o ? .Inside(w) => w | .Empty => v\n",
				"f: (k: u32): u32", []string{"k > 100 ? " + R("unwrap(stop(), "+V("k")+")") + " | " + R("unwrap(.Empty, "+V("k")+")")}, "f(42)"},
			{"function-value-argument", "the argument of a call through a function value",
				stop + "take: (v: " + T + "): u32 = " + F("v") + "\n",
				"f: (k: u32): u32", []string{"h := take", "k > 100 ? h(stop()) | k"}, "f(42)"},
			{"variadic-argument", "an argument of a variadic parameter",
				stop + "count: (first: u32, rest: ..." + T + "): u32 = first + len(rest)\n",
				"f: (k: u32): u32", []string{"k > 100 ? count(k, stop(), " + V("k") + ") | count(k - 1, " + V("k") + ")"}, "f(42)"},
			{"nested-element", "an element of an array literal inside another",
				stop,
				"f: (k: u32): u32", []string{"k > 100 ? { a: [2][2]" + T + " = [[stop(), " + V("k") + "], [" + V("k") + ", " + V("k") + "]]; " + R("a[0][1]") + " } | k"}, "f(42)"},
			{"view-literal-element", "an element of a list literal that is a view",
				stop + "size: (v: []" + T + "): u32 effects { } = len(v)\n",
				"f: (k: u32): u32", []string{"k > 100 ? size([stop(), " + V("k") + "]) | k"}, "f(42)"},
			// A match that no position types: the arm that makes no value
			// stands where the other arms give the match its type.
			{"untyped-declaration", "an arm of a conditional that is the value of a binding without an annotation",
				stop,
				"f: (k: u32): u32", []string{"x := k > 200 ? stop() | " + V("k"), R("x")}, "f(42)"},
			{"untyped-block-arm", "the value of a block that is such an arm",
				stop,
				"f: (k: u32): u32", []string{"x := k > 200 ? { y := k + 1; stop() } | " + V("k"), R("x")}, "f(42)"},
			{"untyped-nested-arm", "an arm of a conditional that is such an arm",
				stop,
				"f: (k: u32): u32", []string{"x := k > 200 ? (k > 300 ? stop() | stop()) | " + V("k"), R("x")}, "f(42)"},
			{"untyped-match-arm", "an arm of a match on a sum that is the value of a binding without an annotation",
				stop + "Two: type = Left | Right: u32\n",
				"f: (two: Two, k: u32): u32", []string{"x := two ? .Left => stop() | .Right(r) => " + V("r"), R("x")}, "f(.Right(42), 42)"},
			{"scrutinee-arm", "an arm of a conditional that a match inspects",
				stop + "Kept: type = Nothing | Held: " + T + "\n",
				"f: (o: Kept, k: u32): u32", []string{"(k > 200 ? stop() | o) ? .Held(h) => " + R("h") + " | .Nothing => 0"}, "f(.Held(" + V("42") + "), 42)"},
			{"generic-argument-arm", "an arm of a conditional that is the argument of a generic function",
				stop + "same[X]: (v: X, k: u32): X = v\n",
				"f: (k: u32): u32", []string{R("same(k > 200 ? stop() | " + V("k") + ", k)")}, "f(42)"},
			{"discarded-arm", "an arm of a conditional whose value is discarded",
				stop,
				"f: (k: u32): u32", []string{"_ = k > 200 ? stop() | " + V("k"), "k"}, "f(42)"},
		}
		if t.name == "scalar" {
			rows = append(rows,
				row{"identity", "an operand the optimizer removes an identity from",
					stop,
					"f: (k: u32): u32", []string{"x: u32 = (k > 200 ? stop() | k) + 0", "x * 1"}, "f(42)"},
				row{"index", "an index",
					stop,
					"f: (k: u32): u32", []string{"a: [2]u32 = [k, 0]", "a[k > 200 ? stop() | 0]"}, "f(42)"},
				row{"condition-operand", "an argument inside the condition of a loop",
					stop + "g: (v: u32): u32 effects { } = v\n",
					"f: (k: u32): u32", []string{"i: u32 = k", "while i > 300 && g(stop()) > 1 { i = i - 1 }", "i"}, "f(42)"},
				row{"assertion", "the argument of an assertion",
					stop,
					"f: (k: u32): u32", []string{"assert(k > 200 ? stop() | true)", "k"}, "f(42)"},
				row{"comparison-operand", "an arm of a conditional that is an operand of a comparison",
					stop,
					"f: (k: u32): u32", []string{"(k > 200 ? stop() | k) == k ? k | 0"}, "f(42)"},
			)
		} else {
			rows = append(rows,
				row{"operator", "an operand of an operator bound to a function",
					stop + "operator(+) add: (a: Pair, b: Pair): Pair = Pair { a: a.a + b.a, b: a.b + b.b }\n",
					"f: (k: u32): u32", []string{"p := Pair { a: k, b: 0 }", "k > 100 ? rd(p + stop()) | rd(p + Pair { a: 0, b: 0 })"}, "f(42)"},
				row{"field-of-an-arm", "an arm of a conditional whose field is read",
					stop,
					"f: (k: u32): u32", []string{"(k > 200 ? stop() | " + V("k") + ").a"}, "f(42)"},
			)
		}
		for _, r := range rows {
			head := t.decls + r.decls
			source := head + r.signature + " {\n" + indented(r.lines, "  ") + "\n}\n" + theorems + over(r.call)
			out = append(out, Program{
				Name: r.name + "." + t.name, Place: r.name, Kind: t.name, About: r.about, Source: source, Value: 42, Called: true,
				Session:  flatDeclarations(head) + r.signature + " { " + strings.Join(r.lines, "; ") + " }\n" + asked(r.call),
				Answers:  []string{"42", "true", "false"},
				Theorems: []Theorem{{"sum", true}, {"off", false}, {"gives", true}, {"misses", false}},
			})
		}
	}
	return out
}

// flatDeclarations writes each declaration on one line: the session reads
// a line at a time.
func flatDeclarations(head string) string {
	var out []string
	var open string
	var inside []string
	pending := false
	for _, line := range strings.Split(strings.TrimSuffix(head, "\n"), "\n") {
		switch {
		case pending && line == "}":
			out = append(out, open+" { "+strings.Join(inside, "; ")+" }")
			pending = false
		case pending:
			inside = append(inside, strings.TrimSpace(line))
		case strings.HasSuffix(line, "{"):
			open, inside, pending = strings.TrimRight(strings.TrimSuffix(line, "{"), " "), nil, true
		default:
			out = append(out, line)
		}
	}
	if len(out) == 0 {
		return ""
	}
	return strings.Join(out, "\n") + "\n"
}
