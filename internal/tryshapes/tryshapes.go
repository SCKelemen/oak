// Package tryshapes generates programs with a `try` over each shape of
// type that a function can return under the two names the lowering of a
// `try` reads, and over each shape of operand.
//
// A `try` is lowered before checking to the match the library wrote by
// hand, with the pair of variants that the spelling of the function's
// result names: Ok and Err for `Result[…]`, Some and None for `Option[…]`
// (docs/spec/10-syntax.md section 2d). What the spelled name is, the
// lowering does not know: the library's type, the program's own with the
// same variants or with others, of another arity, with its payloads in
// another order, a record, an alias, a type parameter. The type checker
// judges it at the `try` (typechecker/propagation.go), and each program
// here says what it must find: the program propagates and gives 42, or the
// `try` is refused, once, with a code and in words that name the
// program's type.
//
// A shape stands at each of the four sites that read the spelling: a
// function of the package, a function declared in a body, a function
// literal, and an instance of a generic function.
package tryshapes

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
	// Name is the shape and the site.
	Name, Shape, Site string
	// About says what the shape is.
	About string
	// Source is the program. Where it is accepted main gives Value.
	Source string
	Value  int
	// Refused is the code the `try` is refused with, empty for a program
	// that is accepted, and Says words of the one refusal: they name the
	// program's type. The code is the lowering's (OAK-M0401: the `try`
	// stands in a function whose result is not spelled as one of the
	// two) or the type checker's (OAK-M0402: the function's result, or
	// the operand, is no type the `try` propagates through). Other is
	// set for the program that is refused for another reason than its
	// `try`, with the code of that reason; no diagnostic stands at its
	// `try`.
	Refused, Says, Other string
	// Theorems are the theorems of the program.
	Theorems []Theorem
}

// shape is a function's result and an operand: the declarations, the
// result as it is written, the operand's type, the body of `half`, which
// makes the operand, the statements that hold the `try` (with @n@ for the
// function's parameter) and the value after them, the body of `val`, which
// reads a result back to a u32, and the sum of the two values main reads,
// 0 where main reads the one.
type shape struct {
	name, about            string
	decls, ret, oper, half string
	bind, tail, val        string
	total                  int
	// refused and says are the verdict (Program.Refused, Program.Says),
	// and builtInAnInstance says that the shape is accepted where it
	// stands in an instance of a generic function.
	refused, says     string
	builtInAnInstance bool
}

const (
	std       = "import(std)\n"
	ownResult = "Result[A, E]: type = | Ok: A | Err: E\n"
	ownOption = "Option[T]: type = | Some: T | None\n"
	binding   = "q: u32 = try half(@n@)"
)

// resultLike is a shape whose happy value is ok(payload) and whose other
// value carries a payload.
func resultLike(name, about, decls, ret string) shape {
	return shape{name: name, about: about, decls: decls, ret: ret, oper: ret,
		half: "n % 2 == 0 ? .Ok(n / 2) | .Err(n)", bind: binding, tail: ".Ok(q + 1)",
		val: "r ? | .Ok(v) => v | .Err(e) => e + 100", total: 107}
}

// optionLike is a shape whose happy value is some(payload) and whose
// other value carries nothing.
func optionLike(name, about, decls, ret string) shape {
	return shape{name: name, about: about, decls: decls, ret: ret, oper: ret,
		half: "n % 2 == 0 ? .Some(n / 2) | .None", bind: binding, tail: ".Some(q + 1)",
		val: "r ? | .Some(v) => v | .None => 100", total: 100}
}

func (s shape) with(change func(*shape)) shape {
	change(&s)
	return s
}

func refuse(code, says string) func(*shape) {
	return func(s *shape) { s.refused, s.says = code, says }
}

func shapes() []shape {
	notSpelled := func(written string) func(*shape) {
		return refuse("OAK-M0401", "the function's result is written "+written+", and a try propagates only from a function whose result is written Result[…] or Option[…]")
	}
	return []shape{
		// The library's two, the controls: `import(std)` brings Option[T],
		// Optional[T] = Option[T] and Result[T, E].
		resultLike("lib-result", "the library's Result", std, "Result[u32, u32]"),
		optionLike("lib-option", "the library's Option", std, "Option[u32]"),
		optionLike("lib-optional", "the library's own alias Optional[T] of Option[T]", std, "Optional[u32]").with(func(s *shape) { s.oper = "Option[u32]" }),
		optionLike("lib-alias-option", "the program's alias of the library's Option", std+"Maybe: type = Option[u32]\n", "Maybe").with(func(s *shape) { s.oper = "Option[u32]" }).with(notSpelled("Maybe")),
		optionLike("lib-alias-option-generic", "the program's generic alias of the library's Option", std+"Maybe[T]: type = Option[T]\n", "Maybe[u32]").with(func(s *shape) { s.oper = "Option[u32]" }).with(notSpelled("Maybe[u32]")),
		resultLike("lib-alias-result", "the program's alias of the library's Result", std+"Outcome: type = Result[u32, u32]\n", "Outcome").with(func(s *shape) { s.oper = "Result[u32, u32]" }).with(notSpelled("Outcome")),
		{name: "lib-option-in-result", about: "an Option operand in a Result function (the chapter: a type error at the generated arm)",
			decls: std, ret: "Result[u32, u32]", oper: "Option[u32]", half: "n % 2 == 0 ? .Some(n / 2) | .None",
			bind: binding, tail: ".Ok(q + 1)", val: "r ? | .Ok(v) => v | .Err(e) => e + 100", total: 107,
			refused: "OAK-M0402", says: "the operand's type Option[u32] has no variant Ok and no variant Err: its variants are Some and None"},
		{name: "lib-result-in-option", about: "a Result operand in an Option function",
			decls: std, ret: "Option[u32]", oper: "Result[u32, u32]", half: "n % 2 == 0 ? .Ok(n / 2) | .Err(n)",
			bind: binding, tail: ".Some(q + 1)", val: "r ? | .Some(v) => v | .None => 100", total: 100,
			refused: "OAK-M0402", says: "the operand's type Result[u32, u32] has no variant Some and no variant None: its variants are Ok and Err"},
		{name: "lib-error-differs", about: "an operand whose error type differs from the function's (the chapter: a type error at the generated arm)",
			decls: std, ret: "Result[u32, u8]", oper: "Result[u32, u32]", half: "n % 2 == 0 ? .Ok(n / 2) | .Err(n)",
			bind: binding, tail: ".Ok(q + 1)", val: "r ? | .Ok(v) => v | .Err(e) => u32(e) + 100", total: 107,
			refused: "OAK-M0402", says: "the operand's Err carries u32, and the Err of the function's result Result[u32, u8] carries u8"},
		{name: "lib-operand-scalar", about: "an operand that is no sum at all",
			decls: std, ret: "Result[u32, u32]", oper: "u32", half: "n / 2",
			bind: binding, tail: ".Ok(q + 1)", val: "r ? | .Ok(v) => v | .Err(e) => e + 100", total: 107,
			refused: "OAK-M0402", says: "the operand is u32, which is not a sum type"},
		{name: "lib-operand-other-sum", about: "an operand of a sum with neither variant",
			decls: std + "Light: type = | Red | Green: u32\n", ret: "Result[u32, u32]", oper: "Light", half: "n % 2 == 0 ? .Green(n / 2) | .Red",
			bind: binding, tail: ".Ok(q + 1)", val: "r ? | .Ok(v) => v | .Err(e) => e + 100", total: 107,
			refused: "OAK-M0402", says: "the operand's type Light has no variant Ok and no variant Err: its variants are Red and Green"},
		resultLike("lib-result-untyped-bind", "the library's Result, the binding without an annotation", std, "Result[u32, u32]").with(func(s *shape) { s.bind = "q := try half(@n@)" }),
		resultLike("lib-result-discard", "the library's Result, the payload discarded", std, "Result[u32, u32]").with(func(s *shape) { s.bind = "_ = try half(@n@)\n  q: u32 = @n@ / 2" }),
		{name: "lib-result-tail", about: "the library's Result, a try alone as the block's value",
			decls: std, ret: "Result[u32, u32]", oper: "Result[u32, u32]", half: "n % 2 == 0 ? .Ok(n / 2 + 1) | .Err(n)",
			bind: "", tail: "try half(@n@)", val: "r ? | .Ok(v) => v | .Err(e) => e + 100", total: 107},
		// The program's own Result.
		resultLike("own-result-same", "the program's own Result with the library's shape", ownResult, "Result[u32, u32]"),
		resultLike("own-result-err-first", "the program's own Result, Err declared first", "Result[A, E]: type = | Err: E | Ok: A\n", "Result[u32, u32]"),
		resultLike("own-result-one-parameter", "the program's own Result of one parameter", "Result[A]: type = | Ok: A | Err: u32\n", "Result[u32]"),
		resultLike("own-result-three-parameters", "the program's own Result of three parameters and a third variant", "Result[A, E, X]: type = | Ok: A | Err: E | Other: X\n", "Result[u32, u32, u8]").
			with(func(s *shape) { s.val = "r ? | .Ok(v) => v | .Err(e) => e + 100 | .Other(x) => u32(x)" }).
			with(refuse("OAK-M0402", "the operand's type Result[u32, u32, u8] has more than the variants Ok and Err, and the try has no arm for .Other(_)")),
		resultLike("own-result-parameters-swapped", "the program's own Result, its parameters in the other order", "Result[E, A]: type = | Ok: A | Err: E\n", "Result[u32, u32]"),
		{name: "own-result-other-variants", about: "the program's own Result with other variants",
			decls: "Result[A, E]: type = | Good: A | Bad: E\n", ret: "Result[u32, u32]", oper: "Result[u32, u32]", half: "n % 2 == 0 ? .Good(n / 2) | .Bad(n)",
			bind: binding, tail: ".Good(q + 1)", val: "r ? | .Good(v) => v | .Bad(e) => e + 100", total: 107,
			refused: "OAK-M0402", says: "the function's result Result[u32, u32] has no variant Err: its variants are Good and Bad"},
		resultLike("own-result-third-variant", "the program's own Result with a third variant", "Result[A, E]: type = | Ok: A | Err: E | Later\n", "Result[u32, u32]").
			with(func(s *shape) { s.val = "r ? | .Ok(v) => v | .Err(e) => e + 100 | .Later => 3" }).
			with(refuse("OAK-M0402", "the operand's type Result[u32, u32] has more than the variants Ok and Err, and the try has no arm for .Later")),
		{name: "own-result-err-bare", about: "the program's own Result whose Err carries nothing",
			decls: "Result[A]: type = | Ok: A | Err\n", ret: "Result[u32]", oper: "Result[u32]", half: "n % 2 == 0 ? .Ok(n / 2) | .Err",
			bind: binding, tail: ".Ok(q + 1)", val: "r ? | .Ok(v) => v | .Err => 100", total: 100,
			refused: "OAK-M0402", says: "the variant Err of the function's result Result[u32] carries nothing"},
		{name: "own-result-ok-bare", about: "the program's own Result whose Ok carries nothing",
			decls: "Result[E]: type = | Ok | Err: E\n", ret: "Result[u32]", oper: "Result[u32]", half: "n % 2 == 0 ? .Ok | .Err(n)",
			bind: "_ = try half(@n@)\n  q: u32 = @n@ / 2", tail: "q == 41 ? .Ok | .Err(q)", val: "r ? | .Ok => 42 | .Err(e) => e + 100", total: 107,
			refused: "OAK-M0402", says: "the variant Ok of the operand's type Result[u32] carries nothing for the try to bind"},
		{name: "own-result-only-ok", about: "the program's own Result with the one variant Ok",
			decls: "Result[A]: type = | Ok: A\n", ret: "Result[u32]", oper: "Result[u32]", half: ".Ok(n / 2)",
			bind: binding, tail: ".Ok(q + 1)", val: "r ? | .Ok(v) => v", total: 0,
			refused: "OAK-M0402", says: "the function's result Result[u32] has no variant Err: its one variant is Ok"},
		resultLike("own-result-not-generic", "the program's own Result without parameters", "Result: type = | Ok: u32 | Err: u32\n", "Result").with(notSpelled("Result")),
		{name: "own-result-record", about: "a record under the name Result",
			decls: "Result[A, E]: type = struct { ok: A, err: E }\n", ret: "Result[u32, u32]", oper: "Result[u32, u32]", half: "Result { ok: n / 2, err: n % 2 }",
			bind: binding, tail: "Result { ok: q + 1, err: 0 }", val: "r.err == 0 ? r.ok | r.err + 106", total: 107,
			refused: "OAK-M0402", says: "the function's result is Result[u32, u32], which is not a sum type"},
		{name: "own-result-indexed", about: "an indexed sum under the name Result: the Err arm the lowering writes is ruled out",
			decls: "Result[T]: type = | Ok: u32 => Result[u32] | Err: Bool => Result[Bool]\n", ret: "Result[u32]", oper: "Result[u32]", half: ".Ok(n / 2)",
			bind: binding, tail: ".Ok(q + 1)", val: "r ? | .Ok(v) => v", total: 0,
			refused: "OAK-M0402", says: "no value of the function's result Result[u32] is the variant Err",
			// An instance of a generic function leaves the arm of an excluded
			// variant to the instance that has it
			// (docs/spec/35-pattern-analysis.md section 7.1): the program
			// builds, and the arm is the lowering's to write, so nothing is
			// reported for it.
			builtInAnInstance: true},
		resultLike("own-result-operand-of-another-name", "an operand of another sum with the variants Ok and Err", ownResult+"Outcome[A, E]: type = | Ok: A | Err: E\n", "Result[u32, u32]").with(func(s *shape) { s.oper = "Outcome[u32, u32]" }),
		resultLike("own-other-name", "the program's sum of another name with the variants Ok and Err", "Outcome[A, E]: type = | Ok: A | Err: E\n", "Outcome[u32, u32]").with(notSpelled("Outcome[u32, u32]")),
		// The program's own Option.
		optionLike("own-option-same", "the program's own Option with the library's shape", ownOption, "Option[u32]"),
		optionLike("own-option-none-first", "the program's own Option, None declared first", "Option[T]: type = | None | Some: T\n", "Option[u32]"),
		{name: "own-option-other-variants", about: "the program's own Option with other variants",
			decls: "Option[T]: type = | Present: T | Absent\n", ret: "Option[u32]", oper: "Option[u32]", half: "n % 2 == 0 ? .Present(n / 2) | .Absent",
			bind: binding, tail: ".Present(q + 1)", val: "r ? | .Present(v) => v | .Absent => 100", total: 100,
			refused: "OAK-M0402", says: "the function's result Option[u32] has no variant None: its variants are Present and Absent"},
		optionLike("own-option-third-variant", "the program's own Option with a third variant", "Option[T]: type = | Some: T | None | Unknown\n", "Option[u32]").
			with(func(s *shape) { s.val = "r ? | .Some(v) => v | .None => 100 | .Unknown => 3" }).
			with(refuse("OAK-M0402", "the operand's type Option[u32] has more than the variants Some and None, and the try has no arm for .Unknown")),
		{name: "own-option-none-with-a-payload", about: "the program's own Option whose None carries a payload",
			decls: "Option[T]: type = | Some: T | None: u32\n", ret: "Option[u32]", oper: "Option[u32]", half: "n % 2 == 0 ? .Some(n / 2) | .None(n)",
			bind: binding, tail: ".Some(q + 1)", val: "r ? | .Some(v) => v | .None(e) => e + 100", total: 107,
			refused: "OAK-M0402", says: "the variant None of the function's result Option[u32] carries a payload"},
		{name: "own-option-some-bare", about: "the program's own Option with the payload on the other variant",
			decls: "Option[T]: type = | Some | None: T\n", ret: "Option[u32]", oper: "Option[u32]", half: "n % 2 == 0 ? .Some | .None(n)",
			bind: "_ = try half(@n@)\n  q: u32 = @n@ / 2", tail: "q == 41 ? .Some | .None(q)", val: "r ? | .Some => 42 | .None(e) => e + 100", total: 107,
			refused: "OAK-M0402", says: "the variant None of the function's result Option[u32] carries a payload"},
		optionLike("own-option-two-parameters", "the program's own Option of two parameters and a third variant", "Option[T, U]: type = | Some: T | None | Else: U\n", "Option[u32, u8]").
			with(func(s *shape) { s.val = "r ? | .Some(v) => v | .None => 100 | .Else(x) => u32(x)" }).
			with(refuse("OAK-M0402", "the operand's type Option[u32, u8] has more than the variants Some and None, and the try has no arm for .Else(_)")),
		optionLike("own-option-not-generic", "the program's own Option without parameters", "Option: type = | Some: u32 | None\n", "Option").with(notSpelled("Option")),
		{name: "own-option-record", about: "a record under the name Option",
			decls: "Option[T]: type = struct { some: T, none: Bool }\n", ret: "Option[u32]", oper: "Option[u32]", half: "Option { some: n / 2, none: n % 2 == 1 }",
			bind: binding, tail: "Option { some: q + 1, none: false }", val: "r.none ? 100 | r.some", total: 100,
			refused: "OAK-M0402", says: "the function's result is Option[u32], which is not a sum type"},
		{name: "own-option-in-own-result", about: "the program's own Option as the operand in a function returning its own Result",
			decls: ownResult + ownOption, ret: "Result[u32, u32]", oper: "Option[u32]", half: "n % 2 == 0 ? .Some(n / 2) | .None",
			bind: binding, tail: ".Ok(q + 1)", val: "r ? | .Ok(v) => v | .Err(e) => e + 100", total: 107,
			refused: "OAK-M0402", says: "the operand's type Option[u32] has no variant Ok and no variant Err: its variants are Some and None"},
		// Ok and Err carry different types and the parameters are written
		// in the other order.
		{name: "own-result-payloads-differ", about: "the program's own Result, parameters in the other order and payloads of two types",
			decls: "Result[E, A]: type = | Ok: A | Err: E\n", ret: "Result[u8, u32]", oper: "Result[u8, u32]", half: "n % 2 == 0 ? .Ok(n / 2) | .Err(u8_trunc_u32(n))",
			bind: binding, tail: ".Ok(q + 1)", val: "r ? | .Ok(v) => v | .Err(e) => u32(e) + 100", total: 107},
	}
}

// The sites: where the function with the `try` stands.
var sites = []struct{ name, text string }{
	{"function", "f: (n: u32): @RET@ {\n@BODY:n@\n}\n"},
	{"declared-in-a-body", "f: (n: u32): @RET@ {\n  inner: (m: u32): @RET@ {\n@BODY:m@\n  }\n  inner(n)\n}\n"},
	{"literal", "f: (n: u32): @RET@ {\n  inner := fn(m: u32): @RET@ {\n@BODY:m@\n  }\n  inner(n)\n}\n"},
	{"generic-instance", "g[T]: (n: u32, also: T): @RET@ {\n@BODY:n@\n}\nf: (n: u32): @RET@ = g(n, u8(3))\n"},
}

func (s shape) body(parameter, indent string) string {
	var lines []string
	for _, line := range strings.Split(s.bind+"\n"+s.tail, "\n") {
		if strings.TrimSpace(line) != "" {
			lines = append(lines, indent+strings.ReplaceAll(strings.TrimSpace(line), "@n@", parameter))
		}
	}
	return strings.Join(lines, "\n")
}

// finish adds the theorems and main: main reads f at 82, which propagates
// nothing, and at 7, which leaves with what `half` gave, and total is the
// sum of the two readings less 42; a program whose type has the one value
// reads the first alone.
func finish(source string, total int) (string, []Theorem) {
	source += "sum: theorem (a: u8) { a + 0 == a }\noff: theorem (a: u8) { a + 1 == a }\n"
	if total != 0 {
		source += fmt.Sprintf("gives: theorem () { val(f(82)) == 42 && val(f(7)) == %d }\n", total)
		source += fmt.Sprintf("main: (): i32 = i32(u8_trunc_u32(val(f(82)) + val(f(7)) - %d))\n", total)
	} else {
		source += "gives: theorem () { val(f(82)) == 42 }\n"
		source += "main: (): i32 = i32(u8_trunc_u32(val(f(82))))\n"
	}
	return source, []Theorem{{"sum", true}, {"off", false}, {"gives", true}}
}

// Programs returns every shape at every site, and six programs of their
// own.
func Programs() []Program {
	var out []Program
	for _, s := range shapes() {
		for _, site := range sites {
			source := s.decls + "half: (n: u32): " + s.oper + " = " + s.half + "\n"
			fn := strings.ReplaceAll(site.text, "@RET@", s.ret)
			fn = strings.ReplaceAll(fn, "@BODY:n@", s.body("n", "  "))
			fn = strings.ReplaceAll(fn, "@BODY:m@", s.body("m", "    "))
			source += fn + "val: (r: " + s.ret + "): u32 = " + s.val + "\n"
			source, theorems := finish(source, s.total)
			p := Program{Name: s.name + "." + site.name, Shape: s.name, Site: site.name, About: s.about, Source: source, Value: 42,
				Refused: s.refused, Says: s.says, Theorems: theorems}
			if site.name == "generic-instance" && s.builtInAnInstance {
				p.Refused, p.Says = "", ""
			}
			out = append(out, p)
		}
	}
	special := []struct {
		name, about, source string
		total               int
		refused, says       string
		other               string
	}{
		// A type parameter under each name: the function's result is
		// spelled with the name, and it is a parameter of the function.
		{"parameter-named-option", "a type parameter named Option, the result spelled Option",
			ownResult + "half: (n: u32): Result[u32, u32] = n % 2 == 0 ? .Ok(n / 2) | .Err(n)\n" +
				"wrap[Option]: (v: Option, n: u32): Option {\n  q: u32 = try half(n)\n  v\n}\n" +
				"f: (n: u32): u32 = wrap(n / 2 + 1, n)\nval: (r: u32): u32 = r\n", 0,
			"OAK-M0401", "the function's result is written Option, and a try propagates only from a function whose result is written Result[…] or Option[…]", ""},
		{"parameter-named-result", "a type parameter named Result, the result spelled Result",
			ownOption + "half: (n: u32): Option[u32] = n % 2 == 0 ? .Some(n / 2) | .None\n" +
				"wrap[Result]: (v: Result, n: u32): Result {\n  q: u32 = try half(n)\n  v\n}\n" +
				"f: (n: u32): u32 = wrap(n / 2 + 1, n)\nval: (r: u32): u32 = r\n", 0,
			"OAK-M0401", "the function's result is written Result, and a try propagates only from a function whose result is written Result[…] or Option[…]", ""},
		{"parameter-named-option-shadows-the-programs", "a type parameter named Option beside the program's own Option, the result spelled Option[u32]",
			ownOption + "half: (n: u32): Option[u32] = n % 2 == 0 ? .Some(n / 2) | .None\n" +
				"wrap[Option]: (v: Option, n: u32): Option[u32] {\n  q: u32 = try half(n)\n  .Some(q + 1)\n}\n" +
				"f: (n: u32): Option[u32] = wrap(u8(3), n)\nval: (r: Option[u32]): u32 = r ? | .Some(v) => v | .None => 100\n", 100,
			// The result does not resolve, and says so where it is written
			// (OAK-T1004): the try has nothing to add.
			"", "", "OAK-T1004"},
		{"result-of-a-parameter", "the result is the library-shaped Result of the function's own type parameters",
			ownResult + "half[A]: (n: u32, v: A): Result[A, u32] = n % 2 == 0 ? .Ok(v) | .Err(n)\n" +
				"keep[A]: (n: u32, v: A): Result[A, u32] {\n  q: A = try half(n, v)\n  .Ok(q)\n}\n" +
				"f: (n: u32): Result[u32, u32] = keep(n, n / 2 + 1)\nval: (r: Result[u32, u32]): u32 = r ? | .Ok(v) => v | .Err(e) => e + 100\n", 107,
			"", "", ""},
		// An alias of a sum is a sum of its own with one variant, named as
		// the alias is: nothing makes a value of the aliased type from it,
		// so the function with the try takes its operand as a parameter
		// and is not called.
		{"operand-alias-of-the-librarys", "the operand's type is the program's alias of the library's Option",
			std + "Maybe: type = Option[u32]\n" +
				"pass: (m: Maybe, n: u32): Option[u32] {\n  q: u32 = try m\n  .Some(q + n)\n}\n" +
				"f: (n: u32): u32 = n / 2 + 1\nval: (r: u32): u32 = r\n", 0,
			"OAK-M0402", "the operand's type Maybe has no variant Some and no variant None: its one variant is Maybe", ""},
		{"alias-under-the-name-result", "an alias under the name Result, of the program's own sum, as the function's result and the operand's type",
			"Outcome[A, E]: type = | Ok: A | Err: E\nResult[A]: type = Outcome[A, u32]\n" +
				"pass: (r: Result[u32], n: u32): Result[u32] {\n  q: u32 = try r\n  r\n}\n" +
				"f: (n: u32): u32 = n / 2 + 1\nval: (r: u32): u32 = r\n", 0,
			"OAK-M0402", "the function's result Result[u32] has no variant Err: its one variant is Result", ""},
	}
	for _, s := range special {
		source, theorems := finish(s.source, s.total)
		out = append(out, Program{Name: s.name + ".function", Shape: s.name, Site: "function", About: s.about, Source: source, Value: 42,
			Refused: s.refused, Says: s.says, Other: s.other, Theorems: theorems})
	}
	return out
}
