package evaluator

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// The interpreter builds the zero value of a type whole, and a type decided
// how much it allocated: `oak prove` on a program with a global of 2^60
// bytes held 15.9 GB after 49 seconds and did not finish, and the REPL did
// the same at the first expression typed after such a declaration. A zero
// value of more than ZeroValueLeaves leaves is an error that says so, and
// nothing is built (docs/spec/125-verification.md section 4.3).

// overTheBound is the error of a zero value that is not built.
func overTheBound(spelled string) string {
	return "the zero value of " + spelled + " has more than 16777216 scalar elements, and the interpreter builds no value that large (docs/spec/125-verification.md section 4.3)"
}

// evalZeroBoundSource parses a program and evaluates it in env.
func evalZeroBoundSource(t *testing.T, source string, env *object.Environment) object.Object {
	t.Helper()
	p := parser.New(scanner.New(source))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatalf("parser errors: %v\n%s", errs, source)
	}
	return Eval(program, env)
}

// zeroBoundProgram evaluates declarations and then `x: typ`, and returns
// the result of that last declaration with the environment and the type as
// it was parsed.
func zeroBoundProgram(t *testing.T, declarations, typ string) (object.Object, *object.Environment, ast.Expression) {
	t.Helper()
	input := declarations + "x: " + typ + "\n"
	p := parser.New(scanner.New("package main\n" + input))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatalf("parser errors: %v\n%s", errs, input)
	}
	declared, isDeclaration := program.Statements[len(program.Statements)-1].(*ast.VariableDeclaration)
	if !isDeclaration || declared.Type == nil {
		t.Fatalf("the last statement of the program must be `x: %s`", typ)
	}
	env := object.NewEnvironment()
	return Eval(program, env), env, declared.Type
}

// leavesOf counts the leaves of a built value as zeroLeaves counts them
// for its type: one for each scalar, each cell and each sum's tag.
func leavesOf(value object.Object) uint64 {
	switch v := value.(type) {
	case *object.Array:
		// An element with no leaf is still one value of the array.
		total := uint64(0)
		for _, element := range v.Elements {
			total += max(1, leavesOf(element))
		}
		return total
	case *object.Record:
		total := uint64(0)
		for _, field := range v.Fields {
			total += leavesOf(field)
		}
		return total
	case *object.ADTValue:
		if v.Value == nil {
			return 1
		}
		return 1 + leavesOf(v.Value)
	}
	return 1
}

// The count is of what zeroValue builds: for every type of the zero-value
// zoo (zeroFieldCases), zeroLeaves is the number of leaves in the value.
func TestZeroLeavesCountsWhatZeroValueBuilds(t *testing.T) {
	cases := append([]struct{ name, declarations, field, want string }{}, zeroFieldCases...)
	cases = append(cases,
		struct{ name, declarations, field, want string }{"a grid", "", "[16][256]u8", ""},
		struct{ name, declarations, field, want string }{"an array of sums", "Shape: type = Box: [3]u8 | Dot\n", "[5]Shape", ""},
		struct{ name, declarations, field, want string }{"a record of arrays", "Inner: type = struct {\n  a: [7]u32\n  b: Bool\n}\n", "[4]Inner", ""},
		struct{ name, declarations, field, want string }{"an array of records with no fields", "Empty: type = struct {\n}\n", "[6]Empty", ""},
	)
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			result, env, typ := zeroBoundProgram(t, c.declarations, c.field)
			if failed, isErr := result.(*object.Error); isErr {
				t.Fatalf("interpreter error: %s", failed.Message)
			}
			built, found := env.Get("x")
			if !found {
				t.Fatalf("x: %s is unbound", c.field)
			}
			counted, known := zeroLeaves(typ, env)
			if !known || counted != leavesOf(built) {
				t.Fatalf("zeroLeaves(%s) = (%d, %v), and the value %s has %d leaves", c.field, counted, known, built.Inspect(), leavesOf(built))
			}
		})
	}
}

// A local over the bound stops the evaluation where it is declared. A
// global over it is a name without a value: the declaration does not stop
// the program, and the name holds the error.
func TestZeroValueOverTheBoundIsAnError(t *testing.T) {
	for name, tt := range map[string]struct{ declarations, typ, spelled string }{
		// 2^64 leaves: the count does not wrap to 0.
		"a nested array":         {"", "[65536][65536][65536][65536]u8", "[65536][65536][65536][65536]u8"},
		"one element too many":   {"", "[16777217]u8", "[16777217]u8"},
		"a length over a u64":    {"", "[18446744073709551615]u8", "[18446744073709551615]u8"},
		"an array of records":    {"Inner: type = struct {\n  a: [4]u32\n  b: Bool\n}\n", "[4194304]Inner", "[4194304]Inner"},
		"a record":               {"Wide: type = struct {\n  cells: [65536][512]u8\n  n: u8\n}\n", "Wide", "Wide"},
		"a sum's first payload":  {"Big: type = Has: [65536][65536]u8 | Not\n", "Big", "Big"},
		"a generic sum":          {"Option[T]: type = Some: T | None\n", "Option[[65536][65536]u8]", "Option[[65536][65536]u8]"},
		"a generic record":       {"Pair[T]: type = struct {\n  a: T\n}\n", "Pair[[65536][65536]u8]", "Pair[[65536][65536]u8]"},
		"an array of cells":      {"", "[16777217]Atomic[u8]", "[16777217]Atomic[u8]"},
		"an array of empty sums": {"Color: type = Red | Green\n", "[16777217]Color", "[16777217]Color"},
		"an array of no leaves":  {"Empty: type = struct {\n}\n", "[16777217]Empty", "[16777217]Empty"},
	} {
		t.Run(name, func(t *testing.T) {
			want := overTheBound(tt.spelled)
			local := evalZeroBoundSource(t, "package main\n"+tt.declarations+"probe: (): u8 {\n  x: "+tt.typ+"\n  u8(0)\n}\nprobe()\n", object.NewEnvironment())
			if failed, isErr := local.(*object.Error); !isErr || failed.Message != want {
				t.Fatalf("a local x: %s = %v, want the error\n%s", tt.typ, local, want)
			}
			result, env, _ := zeroBoundProgram(t, tt.declarations, tt.typ)
			if failed, isErr := result.(*object.Error); isErr {
				t.Fatalf("a global x: %s stopped the program: %s", tt.typ, failed.Message)
			}
			held, bound := env.Get("x")
			if failed, isErr := held.(*object.Error); !bound || !isErr || failed.Message != want {
				t.Fatalf("a global x: %s holds %v (bound %v), want the error\n%s", tt.typ, held, bound, want)
			}
		})
	}
}

// What reads a global over the bound fails with the reason, and the rest
// of the program is evaluated. That is how `oak prove` carries package
// state it cannot quantify (prove.proofEnvironment): a theorem that reads
// the global is open, and the others are decided. It is also what the REPL
// needs, which evaluates the session's declarations again for each
// expression: an expression that does not use the global has its value.
func TestGlobalOverTheBoundFailsWhatReadsIt(t *testing.T) {
	env := object.NewEnvironment()
	loaded := evalZeroBoundSource(t, "package main\n"+
		"big: [65536][65536][65536][65536]u8\n"+
		"small: [4]u8\n"+
		"reads: (): u8 = big[0][0][0][0]\n"+
		"writes: (): u8 {\n  big[0][0][0][0] = u8(1)\n  u8(0)\n}\n"+
		"other: (): u8 {\n  small[1] = u8(7)\n  small[1]\n}\n", env)
	if failed, isErr := loaded.(*object.Error); isErr {
		t.Fatalf("the program did not load: %s", failed.Message)
	}
	want := overTheBound("[65536][65536][65536][65536]u8")
	for _, use := range []string{"big", "big[0][0][0][0]", "len(big)", "big == big", "reads()", "writes()"} {
		result := evalZeroBoundSource(t, "package main\n"+use+"\n", env)
		if failed, isErr := result.(*object.Error); !isErr || failed.Message != want {
			t.Errorf("%s = %v, want the error\n%s", use, result, want)
		}
	}
	if result := evalZeroBoundSource(t, "package main\nother()\n", env); result == nil || result.Inspect() != "7" {
		t.Errorf("other() = %v, want 7: it does not read the global", result)
	}
}

// A value at the bound is counted as within it, and the values programs
// make are built as before. A sum is counted by the payload its zero value
// carries, the first variant's: one whose huge payload is a later variant
// has a small zero value.
func TestZeroValueWithinTheBoundIsBuilt(t *testing.T) {
	_, env, typ := zeroBoundProgram(t, "", "u8")
	for _, atBound := range []string{"[16777216]u8", "[65536][256]u8"} {
		statements := parser.New(scanner.New("package main\ny: " + atBound + "\n")).ParseProgram().Statements
		declared := statements[len(statements)-1].(*ast.VariableDeclaration)
		if leaves, known := zeroLeaves(declared.Type, env); !known || leaves != ZeroValueLeaves {
			t.Fatalf("zeroLeaves(%s) = (%d, %v), want the bound", atBound, leaves, known)
		}
		if tooLarge := zeroValueTooLarge(declared.Type, env); tooLarge != nil {
			t.Fatalf("%s is at the bound and was refused: %s", atBound, tooLarge.Message)
		}
	}
	if tooLarge := zeroValueTooLarge(typ, env); tooLarge != nil {
		t.Fatalf("u8 was refused: %s", tooLarge.Message)
	}
	for name, tt := range map[string]struct {
		declarations, typ string
		leaves            uint64
		inspect           string
	}{
		"a megabyte":                 {"", "[1048576]u8", 1 << 20, ""},
		"a sum with a later payload": {"Big: type = Not | Has: [65536][65536][65536][65536]u8\n", "Big", 1, "Big.Not"},
		"a generic sum, later":       {"Maybe[T]: type = Nothing | Just: T\n", "Maybe[[65536][65536]u8]", 1, "Maybe.Nothing"},
	} {
		t.Run(name, func(t *testing.T) {
			result, env, _ := zeroBoundProgram(t, tt.declarations, tt.typ)
			if failed, isErr := result.(*object.Error); isErr {
				t.Fatalf("interpreter error: %s", failed.Message)
			}
			built, found := env.Get("x")
			if !found || leavesOf(built) != tt.leaves {
				t.Fatalf("x: %s has %d leaves (bound %v), want %d", tt.typ, leavesOf(built), found, tt.leaves)
			}
			if tt.inspect != "" && built.Inspect() != tt.inspect {
				t.Fatalf("x: %s is %s, want %s", tt.typ, built.Inspect(), tt.inspect)
			}
		})
	}
}

// The error reaches whoever evaluates the declaration: a function that
// declares such a local returns it, which is what makes a theorem that
// calls the function open with the reason (prove, the exhaustive rung) and
// what the REPL prints.
func TestZeroValueErrorPropagatesFromACall(t *testing.T) {
	p := parser.New(scanner.New("package main\nprobe: (): u8 {\n  a: [65536][65536][65536][65536]u8\n  a[0][0][0][0]\n}\nprobe()\n"))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatalf("parser errors: %v", errs)
	}
	result := Eval(program, object.NewEnvironment())
	failed, isErr := result.(*object.Error)
	if !isErr || !strings.HasPrefix(failed.Message, "the zero value of [65536][65536][65536][65536]u8 has more than 16777216 scalar elements") {
		t.Fatalf("probe() = %v, want the error of the declaration", result)
	}
}
