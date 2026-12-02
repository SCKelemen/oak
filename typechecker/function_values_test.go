package typechecker

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// checkedFunctionValues checks a program and returns its checker. A
// checker made without a compilation is held to what the code generator
// lowers (SetCompiledLaneChecks).
func checkedFunctionValues(source string) *TypeChecker {
	checker := setupTypeChecker(source)
	checker.CheckProgram(parseProgram(source))
	return checker
}

// checkedWhereNoCodeIsGenerated checks a program as a command that
// generates no code does: a session, `oak prove`.
func checkedWhereNoCodeIsGenerated(source string) (*TypeChecker, *ast.Program) {
	checker := setupTypeChecker(source)
	checker.SetCompiledLaneChecks(false)
	program := parseProgram(source)
	checker.CheckProgram(program)
	return checker, program
}

// A function declared inside a body that reads a binding of the function
// around it is refused for the compiled lanes under the literal's code, at
// the declaration, with the bindings it reads
// (docs/spec/60-effects-allocation.md section 11). It is a restriction of
// those lanes: a check for a command that generates no code says nothing.
func TestDeclaredFunctionCaptureHasTheLiteralsCode(t *testing.T) {
	for _, program := range []struct {
		name, title string
		line        int
		source      string
	}{
		{"a local", "function add captures [k] without established environment storage", 3, `main: (): i32 {
  k: u32 = 5
  add: (i: u32): u32 = i + k
  i32_bits_u32(add(u32(37)))
}
`},
		{"a parameter and a local", "function add captures [k n] without established environment storage", 3, `run: (k: u32): u32 {
  n: u32 = 1
  add: (i: u32): u32 = i + k + n
  add(u32(36))
}
`},
		{"a parameter that holds a function", "function g captures [f] without established environment storage", 2, `run: (f: (u32) -> u32, x: u32): u32 {
  g: (v: u32): u32 = f(v)
  g(x)
}
`},
		{"a write to a local", "function bump captures [total] without established environment storage", 3, `main: (): i32 {
  total: u32 = 0
  bump: (): () { total = total + u32(1) }
  bump()
  i32_bits_u32(total)
}
`},
	} {
		t.Run(program.name, func(t *testing.T) {
			checker := checkedFunctionValues(program.source)
			diagnostics := checker.Diagnostics()
			if len(diagnostics) != 1 {
				t.Fatalf("%d diagnostics, want one: %v", len(diagnostics), checker.Errors())
			}
			d := diagnostics[0]
			if d.Code != CodeClosureCaptureStorage || d.Title != program.title {
				t.Errorf("got %s %q, want %s %q", d.Code, d.Title, CodeClosureCaptureStorage, program.title)
			}
			if d.Range.Start.Line+1 != program.line {
				t.Errorf("reported at line %d, want the declaration on line %d", d.Range.Start.Line+1, program.line)
			}
			if !checker.CompiledLaneRefusal(d) {
				t.Errorf("the capture is not recorded as a restriction of the compiled lanes")
			}
			if uncompiled, _ := checkedWhereNoCodeIsGenerated(program.source); len(uncompiled.Errors()) != 0 {
				t.Errorf("a check that generates no code: want no error, got %v", uncompiled.Errors())
			}
		})
	}
}

// What a function declared inside a body may read needs no environment: its
// own name, a function of the package, a function declared before it in the
// same body, a package-level binding, and its own parameters and locals
// whatever they are named.
func TestDeclaredFunctionReadsWhatNeedsNoEnvironment(t *testing.T) {
	for name, source := range map[string]string{
		"its own name": `main: (): i32 {
  count: (n: u32, acc: u32): u32 = n == u32(0) ? acc | count(n - u32(1), acc + u32(1))
  i32_bits_u32(count(u32(42), u32(0)))
}
`,
		"a function of the package and the one around it": `one: (v: u32): u32 = v + u32(1)
outer: (n: u32): u32 {
  inner: (k: u32): u32 = k == u32(0) ? one(k) | outer(u32(0))
  inner(n)
}
`,
		"a function declared before it": `main: (): i32 {
  one: (i: u32): u32 = i + u32(1)
  five: (i: u32): u32 = one(i) + u32(4)
  i32_bits_u32(five(u32(37)))
}
`,
		"a package-level binding": `base: u32 = 5
main: (): i32 {
  add: (i: u32): u32 = i + base
  i32_bits_u32(add(u32(37)))
}
`,
		"its own parameters and locals": `main: (): i32 {
  add: (i: u32, j: u32): u32 {
    k: u32 = i + j
    k
  }
  i32_bits_u32(add(u32(40), u32(2)))
}
`,
	} {
		t.Run(name, func(t *testing.T) {
			if errs := checkedFunctionValues(source).Errors(); len(errs) != 0 {
				t.Errorf("want no error, got %v", errs)
			}
		})
	}
}

// For the compiled lanes a function literal captures a binding of the
// function around it that holds a function value, as it captures any
// other; a check that generates no code takes it for the code pointer its
// type says, as it did. A function of the package, and one declared inside
// the body, are code pointers for both. A binding that holds no function
// is a capture for both, and then the diagnostic is no restriction of the
// compiled lanes.
func TestFunctionLiteralCapturesABindingThatHoldsAFunction(t *testing.T) {
	const held = `one: (v: u32): u32 = v + u32(1)
run: (f: (u32) -> u32): u32 {
  g := fn(): (u32) -> u32 = f
  h: (u32) -> u32 = g()
  h(u32(41))
}
`
	captured := checkedFunctionValues(held)
	diagnostics := captured.Diagnostics()
	if len(diagnostics) != 1 || diagnostics[0].Code != CodeClosureCaptureStorage || !strings.Contains(diagnostics[0].Title, "closure captures [f]") {
		t.Errorf("a parameter that holds a function: got %v, want one %s naming f", captured.Errors(), CodeClosureCaptureStorage)
	} else if !captured.CompiledLaneRefusal(diagnostics[0]) {
		t.Errorf("the capture of a function value is not recorded as a restriction of the compiled lanes")
	}
	if uncompiled, _ := checkedWhereNoCodeIsGenerated(held); len(uncompiled.Errors()) != 0 {
		t.Errorf("a check that generates no code: want no error, got %v", uncompiled.Errors())
	}

	const both = `one: (v: u32): u32 = v + u32(1)
run: (f: (u32) -> u32, k: u32): u32 {
  g := fn(i: u32): u32 = f(i) + k
  g(u32(36))
}
`
	compiled := checkedFunctionValues(both)
	diagnostics = compiled.Diagnostics()
	if len(diagnostics) != 1 || !strings.Contains(diagnostics[0].Title, "closure captures [f k]") || compiled.CompiledLaneRefusal(diagnostics[0]) {
		t.Errorf("a function value and a local, for the compiled lanes: got %v, want both named in a refusal of every command", compiled.Errors())
	}
	uncompiled, _ := checkedWhereNoCodeIsGenerated(both)
	if diagnostics = uncompiled.Diagnostics(); len(diagnostics) != 1 || !strings.Contains(diagnostics[0].Title, "closure captures [k]") {
		t.Errorf("a function value and a local, where no code is generated: got %v, want the local named", uncompiled.Errors())
	}

	if errs := checkedFunctionValues(`one: (v: u32): u32 = v + u32(1)
main: (): i32 {
  inner: (v: u32): u32 = one(v)
  g := fn(v: u32): u32 = inner(one(v))
  i32_bits_u32(g(u32(40)))
}
`).Errors(); len(errs) != 0 {
		t.Errorf("functions named by a literal: want no error, got %v", errs)
	}
}

// The name of a generic function in a position that gives it a function
// type is rewritten to the instance, which is a function of the program
// (docs/spec/20-types.md section 11.2).
func TestGenericFunctionValueBecomesItsInstance(t *testing.T) {
	const source = `same[T]: (v: T): T = v
apply: (f: (u32) -> u32, x: u32): u32 = f(x)
main: (): i32 {
  f: (u32) -> u32 = same
  g: (Bool) -> Bool = same
  g(true) ? i32_bits_u32(apply(same, f(u32(42)))) | 1
}
`
	checker := setupTypeChecker(source)
	program := parseProgram(source)
	checker.CheckProgram(program)
	if errs := checker.Errors(); len(errs) != 0 {
		t.Fatalf("check: %v", errs)
	}
	instances := map[string]bool{}
	for _, fn := range checker.InstantiatedFunctions() {
		if fn.Name != nil {
			instances[ast.SourceSpelling(fn.Name.Value)] = true
		}
	}
	if !instances["same_u32"] || !instances["same_Bool"] || len(instances) != 2 {
		t.Errorf("instances %v, want same_u32 and same_Bool", instances)
	}
	// The instances are added to the program after the functions it wrote:
	// main is found by its name.
	var main *ast.FunctionStatement
	for _, statement := range program.Statements {
		if fn, isFunction := statement.(*ast.FunctionStatement); isFunction && fn.Name != nil && fn.Name.Value == "main" {
			main = fn
		}
	}
	if main == nil {
		t.Fatal("the checked program has no main")
	}
	block, isBlock := main.Body.(*ast.BlockExpression)
	if !isBlock {
		t.Fatalf("the body of main is %T, want a block", main.Body)
	}
	body := block.Block.Statements
	for i, want := range []string{"same_u32", "same_Bool"} {
		value, isName := body[i].(*ast.VariableDeclaration).Value.(*ast.Identifier)
		if !isName || value.Value != ast.InstanceName(want) {
			t.Errorf("binding %d is initialized with %v, want the name %s", i, body[i].(*ast.VariableDeclaration).Value, want)
		}
	}
}

// Where no position gives the name a function type, or the type says
// nothing of a type parameter, the value is refused at the name with the
// code of a type parameter nothing determines, and the message names the
// parameters that are not determined as the program wrote them.
func TestGenericFunctionValueWithNothingToDetermineIt(t *testing.T) {
	for _, program := range []struct {
		name, says string
		line       int
		source     string
	}{
		{"inferred binding", "same is a generic function, and its type parameter T is not determined here: no position gives the value a function type", 3, `same[T]: (v: T): T = v
main: (): i32 {
  f := same
  i32_bits_u32(f(u32(42)))
}
`},
		{"a parameter the type does not name", "first is a generic function, and its type parameter B is not determined here: the type the position gives, fn(u32) -> u32, does not say what it is", 3, `first[A, B]: (a: A): A = a
main: (): i32 {
  f: (u32) -> u32 = first
  i32_bits_u32(f(u32(42)))
}
`},
		{"two parameters the type does not name", "its type parameters B and C are not determined here: the type the position gives, fn(u32) -> u32, does not say what they are", 3, `first[A, B, C]: (a: A): A = a
main: (): i32 {
  f: (u32) -> u32 = first
  i32_bits_u32(f(u32(42)))
}
`},
		{"a constrained function", "sum_xy is a generic function, and its type parameter T is not determined here: no position gives the value a function type", 6, `Position: type = { x: i32, y: i32 }
Point: type = struct { x: i32, y: i32 }
sum_xy[T: Position]: (p: T): i32 = p.x + p.y
main: (): i32 {
  pt: Point = Point { x: 40, y: 2 }
  f := sum_xy
  f(pt)
}
`},
		// The private parameter that stands for an extensible record is
		// named as the source has it.
		{"a function of an extensible record", "get is a function of an extensible record, and the type of its extensible-record parameter p is not determined here: no position gives the value a function type", 5, `P: type = struct { name: u32, age: u32 }
get: (p: { r | name: u32 }): u32 = p.name
main: (): i32 {
  p: P = P { name: 42, age: 7 }
  f := get
  i32_bits_u32(f(p))
}
`},
	} {
		t.Run(program.name, func(t *testing.T) {
			checker := checkedFunctionValues(program.source)
			var found bool
			for _, d := range checker.Diagnostics() {
				if d.Code != CodeUndeterminedTypeParameter {
					continue
				}
				found = true
				if !strings.Contains(d.Title, program.says) {
					t.Errorf("got %q, want it to say %q", d.Title, program.says)
				}
				if strings.Contains(d.Title, "__oak_row") {
					t.Errorf("the message names a parameter the program did not write: %q", d.Title)
				}
				if d.Range.Start.Line+1 != program.line {
					t.Errorf("reported at line %d, want the name on line %d", d.Range.Start.Line+1, program.line)
				}
			}
			if !found {
				t.Errorf("no %s: %v", CodeUndeterminedTypeParameter, checker.Errors())
			}
		})
	}
}

// A position whose type the function cannot have is a mismatch of the
// value and its position, under the code of one, and a contract the type
// arguments do not meet is reported under the code a call reports it with.
func TestGenericFunctionValueThatDoesNotFitItsPosition(t *testing.T) {
	for _, program := range []struct{ name, code, says, source string }{
		{"another number of parameters", CodeTypeMismatch, "same takes 1 parameter, and the position expects fn(u32, u32) -> u32", `same[T]: (v: T): T = v
main: (): i32 {
  f: (u32, u32) -> u32 = same
  i32_bits_u32(f(u32(42), u32(1)))
}
`},
		{"one parameter at two types", CodeTypeMismatch, "pair is no fn(u32, u8) -> u32: its type parameter T would be both u32 and u8", `pair[T]: (a: T, b: T): T = a
main: (): i32 {
  f: (u32, u8) -> u32 = pair
  i32_bits_u32(f(u32(42), u8(1)))
}
`},
		{"a contract not met", CodeConstraintUnsatisfied, "type `Line` does not satisfy `T: Position`", `Position: type = { x: i32, y: i32 }
Line: type = struct { x: i32 }
sum_xy[T: Position]: (p: T): i32 = p.x + p.y
main: (): i32 {
  l: Line = Line { x: 42 }
  f: (Line) -> i32 = sum_xy
  f(l)
}
`},
	} {
		t.Run(program.name, func(t *testing.T) {
			checker := checkedFunctionValues(program.source)
			var found bool
			for _, d := range checker.Diagnostics() {
				if d.Code == program.code && strings.Contains(d.Title, program.says) {
					found = true
				}
				if strings.Contains(d.Title, "argument ") {
					t.Errorf("a value is reported as an argument: %q", d.Title)
				}
			}
			if !found {
				t.Errorf("want %s saying %q, got %v", program.code, program.says, checker.Errors())
			}
		})
	}
}

// A constrained generic function, and a function of an extensible record,
// are templates as well, and a value of either is its instance.
func TestConstrainedFunctionValueBecomesItsInstance(t *testing.T) {
	checker := checkedFunctionValues(`Position: type = { x: i32, y: i32 }
Point: type = struct { x: i32, y: i32 }
P: type = struct { name: u32, age: u32 }
sum_xy[T: Position]: (p: T): i32 = p.x + p.y
get: (p: { r | name: u32 }): u32 = p.name
apply: (f: (Point) -> i32, p: Point): i32 = f(p)
main: (): i32 {
  pt: Point = Point { x: 40, y: 2 }
  p: P = P { name: 42, age: 7 }
  f: (Point) -> i32 = sum_xy
  g: (P) -> u32 = get
  f(pt) + apply(sum_xy, pt) + sum_xy(pt) + i32_bits_u32(g(p))
}
`)
	if errs := checker.Errors(); len(errs) != 0 {
		t.Fatalf("check: %v", errs)
	}
	instances := map[string]bool{}
	for _, fn := range checker.InstantiatedFunctions() {
		if fn.Name != nil {
			instances[ast.SourceSpelling(fn.Name.Value)] = true
		}
	}
	if !instances["sum_xy_Point"] || !instances["get_P"] || len(instances) != 2 {
		t.Errorf("instances %v, want sum_xy_Point and get_P", instances)
	}
}

// A generic function passed to a generic function is the instance its
// parameter asks for once the other arguments have determined the
// parameter's type, in whatever order they stand. Where they do not
// determine it, the value is refused as one that nothing determines.
func TestGenericFunctionPassedToAGenericFunction(t *testing.T) {
	checker := checkedFunctionValues(`same[T]: (v: T): T = v
apply[T]: (f: (T) -> T, x: T): T = f(x)
twice[T]: (x: T, f: (T) -> T): T = f(f(x))
both[A, B]: (f: (A) -> A, g: (B) -> B, a: A, b: B): A = g(b) == b ? f(a) | a
main: (): i32 = i32_bits_u32(apply(same, u32(10)) + twice(u32(10), same) + both(same, same, u32(22), u8(1)))
`)
	if errs := checker.Errors(); len(errs) != 0 {
		t.Fatalf("check: %v", errs)
	}
	instances := map[string]bool{}
	for _, fn := range checker.InstantiatedFunctions() {
		if fn.Name != nil {
			instances[ast.SourceSpelling(fn.Name.Value)] = true
		}
	}
	for _, want := range []string{"same_u32", "same_u8", "apply_u32", "twice_u32", "both_u32_u8"} {
		if !instances[want] {
			t.Errorf("no instance %s: %v", want, instances)
		}
	}
	undetermined := checkedFunctionValues(`same[T]: (v: T): T = v
lift[T, U]: (f: (T) -> U, x: T): U = f(x)
main: (): i32 = i32_bits_u32(lift(same, u32(42)))
`)
	var found bool
	for _, d := range undetermined.Diagnostics() {
		found = found || d.Code == CodeUndeterminedTypeParameter
		if strings.Contains(d.Title, "bound to both") {
			t.Errorf("the value is reported as an argument at two types: %q", d.Title)
		}
	}
	if !found {
		t.Errorf("a parameter type the other arguments do not determine: want %s, got %v", CodeUndeterminedTypeParameter, undetermined.Errors())
	}
}

// A name stands for what its scope declares. A function declared inside a
// body hides a generic function of the package: the call was rewritten to
// the package's instance, on every lane. A generic function declared
// inside a body is a function there, so naming it captures nothing, and a
// value of it is its instance.
func TestNameInABodyAndAGenericFunction(t *testing.T) {
	const hidden = `same[T]: (v: T): T = v
main: (): i32 {
  same: (v: u32): u32 = v + u32(1)
  i32_bits_u32(same(u32(41)))
}
`
	checker := setupTypeChecker(hidden)
	program := parseProgram(hidden)
	checker.CheckProgram(program)
	if errs := checker.Errors(); len(errs) != 0 {
		t.Fatalf("a declared function that hides a generic one: %v", errs)
	}
	if instances := checker.InstantiatedFunctions(); len(instances) != 0 {
		t.Errorf("the call of the declared function instantiated the package's: %d instances", len(instances))
	}
	for name, source := range map[string]string{
		"a value of it": `main: (): i32 {
  same[T]: (v: T): T = v
  f: (u32) -> u32 = same
  i32_bits_u32(f(u32(42)))
}
`,
		"named by a declared function": `main: (): i32 {
  same[T]: (v: T): T = v
  g: (v: u32): u32 = same(v) + u32(1)
  i32_bits_u32(g(u32(41)))
}
`,
		"named by a literal": `main: (): i32 {
  same[T]: (v: T): T = v
  g := fn(v: u32): u32 = same(v) + u32(1)
  i32_bits_u32(g(u32(41)))
}
`,
	} {
		t.Run(name, func(t *testing.T) {
			if errs := checkedFunctionValues(source).Errors(); len(errs) != 0 {
				t.Errorf("want no error, got %v", errs)
			}
		})
	}
}

// An index in callee position is a call of the element. A name in the
// brackets is an index like any other; only the dotted form is a method
// call (docs/spec/10-syntax.md section 13).
func TestIndexInCalleePositionIsACallOfTheElement(t *testing.T) {
	if errs := checkedFunctionValues(`one: (x: u32): u32 = x + u32(1)
main: (): i32 {
  fs: [2](u32) -> u32 = [one, one]
  v: [](u32) -> u32 = view(&fs)
  i: u32 = 1
  i32_bits_u32(fs[i](u32(20)) + v[i](u32(20)))
}
`).Errors(); len(errs) != 0 {
		t.Errorf("a name as the index: want no error, got %v", errs)
	}
	const bracketed = `Side: type = Left | Right
fn (s: Side) weight(k: u32): u32 = s ? | .Left => k + u32(1) | .Right => k
main: (): i32 {
  s: Side = .Left
  i32_bits_u32(s[weight](u32(41)))
}
`
	// A method named in brackets is the index it is written as for the
	// compiled lanes, which never lowered the other reading.
	compiled := checkedFunctionValues(bracketed)
	diagnostics := compiled.Diagnostics()
	if len(diagnostics) != 1 || diagnostics[0].Code != CodeNotIndexable || !strings.Contains(diagnostics[0].Title, "index expression not supported for type: Side") {
		t.Errorf("a method name in brackets, for the compiled lanes: want the index refused, got %v", compiled.Errors())
	} else {
		if !compiled.CompiledLaneRefusal(diagnostics[0]) {
			t.Errorf("the refusal is not recorded as a restriction of the compiled lanes")
		}
		if diagnostics[0].Range.Start.Line+1 != 5 {
			t.Errorf("reported at line %d, want the call on line 5", diagnostics[0].Range.Start.Line+1)
		}
	}
	// A check that generates no code reads it as the method, as it did,
	// and leaves the call as it is written: no method is recorded on it,
	// so every analysis after the checker sees what it saw.
	uncompiled, program := checkedWhereNoCodeIsGenerated(bracketed)
	if errs := uncompiled.Errors(); len(errs) != 0 {
		t.Fatalf("a method name in brackets, where no code is generated: want no error, got %v", errs)
	}
	resolved := "no call found"
	if program == nil {
		t.Fatal("no program")
	}
	for _, statement := range program.Statements {
		fn, isFunction := statement.(*ast.FunctionStatement)
		if !isFunction || fn.Name == nil || fn.Name.Value != "main" {
			continue
		}
		block, isBlock := fn.Body.(*ast.BlockExpression)
		if !isBlock || len(block.Block.Statements) == 0 {
			continue
		}
		last, isExpression := block.Block.Statements[len(block.Block.Statements)-1].(*ast.ExpressionStatement)
		if !isExpression {
			continue
		}
		if outer, isCall := last.Expression.(*ast.InvocationExpression); isCall && len(outer.Arguments) == 1 {
			if call, isCall := outer.Arguments[0].(*ast.InvocationExpression); isCall {
				resolved = call.ResolvedMethod
			}
		}
	}
	if resolved != "" {
		t.Errorf("the call records %q, want no method recorded on a bracketed call", resolved)
	}
	// A name that is no method of the type is an index for every command.
	for mode, check := range map[string]func(string) *TypeChecker{
		"the compiled lanes": checkedFunctionValues,
		"no code generated":  func(source string) *TypeChecker { checker, _ := checkedWhereNoCodeIsGenerated(source); return checker },
	} {
		checker := check(strings.Replace(bracketed, "s[weight]", "s[nosuch]", 1))
		found := false
		for _, d := range checker.Diagnostics() {
			found = found || (d.Code == CodeNotIndexable && !checker.CompiledLaneRefusal(d))
			if strings.Contains(d.Title, "method calls only supported") || strings.Contains(d.Title, "not found for type") {
				t.Errorf("%s: the index is still read as a method call: %s", mode, d.Title)
			}
		}
		if !found {
			t.Errorf("%s: a name that is no method: want the index refused by the language, got %v", mode, checker.Errors())
		}
	}
}
