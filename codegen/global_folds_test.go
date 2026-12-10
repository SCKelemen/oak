package codegen

import (
	"math"
	"regexp"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/lowering"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

// The value of a constant initializer is the language's
// (docs/spec/60-effects-allocation.md section 10a, docs/spec/90-backend.md
// section 8a): an operator wraps in the width of its own operands
// (docs/spec/20-types.md section 11.1). The emitter left the operators of
// a `u128` binding, a comparison at `u128`, a float operation and a
// constructor over a constructor to the C compiler, as a C constant
// expression, and C promotes a narrow operand to `int` first:
// `u128(u8(200) + u8(100))` was written `((u128)( ( ((u8)( 200 )) +
// ((u8)( 100 )) ) ))`, which is 300, and the program read 300 where the
// same expression in a function is 44.
//
// A literal, and a constructor of a fixed-width integer type over one,
// are written as the program wrote them. Every other scalar is evaluated
// by the interpreter and written as the literal of its value
// (global_folds.go). These tests hold the C that is written.

// foldedProgram generates the C of a program, or returns the generator's
// refusal.
func foldedProgram(t *testing.T, source string) (string, error) {
	t.Helper()
	p := parser.New(scanner.New(source))
	program := p.ParseProgram()
	if len(p.Errors()) > 0 {
		t.Fatalf("parser errors: %v", p.Errors())
	}
	checker := typechecker.New(object.NewEnvironment())
	checker.CheckProgram(program)
	if errs := checker.Errors(); len(errs) != 0 {
		t.Fatalf("the checker rejects the program: %v", errs)
	}
	return New("main", checker).Generate(lowering.LowerProgram(program, checker), checker)
}

// globalInitializer is the C initializer of the top-level binding name.
func globalInitializer(t *testing.T, code, name string) string {
	t.Helper()
	declaration := regexp.MustCompile(`(?m)^[^=\n]*\b` + regexp.QuoteMeta(name) + `\b[^=\n]* = (.*);$`)
	match := declaration.FindStringSubmatch(code)
	if match == nil {
		t.Fatalf("the emitted C declares no %s", name)
	}
	return match[1]
}

func TestAConstantInitializerIsWrittenAsTheValueTheLanguageGivesIt(t *testing.T) {
	// An operation's NaN is the implementation's (docs/spec/20-types.md
	// section 11.3.3): an x86 divides 0.0 by 0.0 to the negative default
	// NaN, and arm64 to the positive one. The fold keeps the sign the
	// interpreter's operation gave, so the expectation follows it.
	zero := 0.0
	invalid := zero / zero
	nanSign := ""
	if math.Signbit(invalid) {
		nanSign = "-"
	}
	for _, tc := range []struct {
		name, declarations, global, want string
	}{
		// The finding: a constructor over an operation of a narrower type.
		{"a u8 sum widened to u128", "x: u128 = u128(u8(200) + u8(100))\n", "x", "((((u128)0ULL) << 64) | 44ULL)"},
		{"a u8 difference widened to u128", "x: u128 = u128(u8(1) - u8(2))\n", "x", "((((u128)0ULL) << 64) | 255ULL)"},
		{"a u16 product widened to u128", "x: u128 = u128(u16(65535) * u16(65535))\n", "x", "((((u128)0ULL) << 64) | 1ULL)"},
		{"a u8 negation widened to u128", "x: u128 = u128(-u8(1))\n", "x", "((((u128)0ULL) << 64) | 255ULL)"},
		{"a u8 shift widened to u128", "x: u128 = u128(u8(128) << u8(1))\n", "x", "((((u128)0ULL) << 64) | 0ULL)"},
		{"a quotient of a widened sum", "x: u128 = u128(u8(200) + u8(100)) / u128(2)\n", "x", "((((u128)0ULL) << 64) | 22ULL)"},
		{"a comparison at u128", "b: Bool = u128(u8(200) + u8(100)) == u128(44)\n", "b", "oak_Bool_True"},
		{"a narrow sum beside a u128", "x: u128 = (u8(255) + u8(1)) + u128(1)\n", "x", "((((u128)0ULL) << 64) | 1ULL)"},
		// The operators of a u128 binding.
		{"a u128 sum past 64 bits", "x: u128 = u128(18446744073709551615) + u128(1)\n", "x", "((((u128)1ULL) << 64) | 0ULL)"},
		{"a u128 shift", "x: u128 = u128(1) << u128(127)\n", "x", "((((u128)9223372036854775808ULL) << 64) | 0ULL)"},
		{"a u128 difference below zero", "x: u128 = 0 - 1\n", "x", "((((u128)18446744073709551615ULL) << 64) | 18446744073709551615ULL)"},
		// Float operations, at the width of the checker's type.
		{"an f32 sum", "x: f32 = 0.1 + 0.2\n", "x", "((f32)0x1.333334p-02f)"},
		{"an f32 chain of sums", "x: f32 = 16777216.0 + 1.0 + 1.0\n", "x", "((f32)0x1p+24f)"},
		{"an f64 chain of sums", "x: f64 = 16777216.0 + 1.0 + 1.0\n", "x", "((f64)0x1.000002p+24)"},
		{"an f64 quotient by zero", "x: f64 = 1.0 / 0.0\n", "x", "((f64)__builtin_inf())"},
		{"an f64 zero by zero", "x: f64 = 0.0 / 0.0\n", "x", `((f64)` + nanSign + `__builtin_nan("0x0"))`},
		{"a negated f64 sum", "x: f64 = -(0.5 + 0.25)\n", "x", "((f64)-0x1.8p-01)"},
		{"a float comparison", "b: Bool = 0.1 + 0.2 == 0.3\n", "b", "oak_Bool_False"},
		// A constructor of a fixed-width integer type over one literal is
		// written as the program wrote it.
		{"a constructor over a literal", "x: u32 = u32(2048)\n", "x", "((u32)( 2048 ))"},
		{"a constructor over a negated literal", "x: i8 = i8(-128)\n", "x", "((i8)( -( 128 ) ))"},
		{"a constructor over the last u64", "x: u64 = u64(18446744073709551615)\n", "x", "((u64)( 18446744073709551615ULL ))"},
		{"constructors in a table", "t: [3]u8 = [u8(0), u8(2), u8(3)]\n", "t", "{ { ((u8)( 0 )), ((u8)( 2 )), ((u8)( 3 )) } }"},
		{"a constructor over a constructor", "x: i64 = i64(i8(-127))\n", "x", "((i64)(-127))"},
		{"the smallest i64", "x: i64 = i64(-9223372036854775807) - i64(1)\n", "x", "((i64)(-9223372036854775807LL - 1))"},
		// One literal is written as the program wrote it.
		{"a literal", "x: u8 = 200\n", "x", "200"},
		{"a negated literal", "x: i8 = -128\n", "x", "-( 128 )"},
		{"a float literal", "x: f32 = 1.5\n", "x", "((f32)0x1.8p+00f)"},
		{"a negated float literal", "x: f64 = -1.5\n", "x", "-( ((f64)0x1.8p+00) )"},
		{"a u128 literal", "x: u128 = 18446744073709551615\n", "x", "((u128)18446744073709551615ULL)"},
		{"a Bool literal", "x: Bool = true\n", "x", "oak_Bool_True"},
		// The operators the emitter folded before, as before.
		{"a u8 sum", "x: u8 = 255 + 1\n", "x", "((u8)(0))"},
		{"a u64 constructor of a u8 sum", "x: u64 = u64(u8(255) + u8(1))\n", "x", "((u64)(0))"},
		{"a read of an earlier constant", "k: u8 = 255\nx: u64 = k\n", "x", "((u8)(255))"},
		{"a sum over earlier constants", "a: u8 = 200\nb: u8 = 100\nx: u128 = u128(a + b)\n", "x", "((((u128)0ULL) << 64) | 44ULL)"},
		{"a conversion", "x: f32 = f32_round_u64(u64(9223372586610589696) + u64(1))\n", "x", "((f32)0x1.000002p+63f)"},
		// Inside a record, an array and a view of a list.
		{"a record field", "P: type = struct { x: u128, y: f32 }\np: P = P { x: u128(u8(200) + u8(100)), y: 0.1 + 0.2 }\n", "p", "{ .x = ((((u128)0ULL) << 64) | 44ULL), .y = ((f32)0x1.333334p-02f) }"},
		{"an array element", "t: [2]u128 = [u128(u8(200) + u8(100)), 1]\n", "t", "{ { ((((u128)0ULL) << 64) | 44ULL), ((u128)1ULL) } }"},
		{"a view of a list", "t: []f64 = [1.0 / 4.0, 2.0]\n", "t", "{ (f64[]){ ((f64)0x1p-02), ((f64)0x1p+01) }, 2 }"},
		{"an array of comparisons", "t: [2]Bool = [u128(1) < u128(2), 1.5 < 0.5]\n", "t", "{ { oak_Bool_True, oak_Bool_False } }"},
		// A bitwise operator of literals has no recorded type: its value
		// is written as the literal the program could have written.
		{"an and of literals in an array", "t: [2]u64 = [12 & 10, 18446744073709551615 & 18446744073709551615]\n", "t", "{ { 8, 18446744073709551615ULL } }"},
		{"an or of literals at uint", "x: uint = 12 | 3\n", "x", "15"},
		{"an and of literals at u32", "x: u32 = 240 & 60\n", "x", "((u32)(48))"},
		// The names whose width is the target's: an operator is recorded
		// at that width, and a read of an int is written with C's own.
		{"a sum at uint", "a: uint = 4294967295\nx: uint = a + 1\n", "x", "((u32)(0))"},
		{"a complement at uptr", "a: uptr = 0\nx: uptr = ^a\n", "x", "((u64)(18446744073709551615ULL))"},
		// An unsigned value of 2^63 or more is written with its digits.
		{"a read of the last u64", "a: u64 = 18446744073709551615\nx: u64 = a\n", "x", "((u64)(18446744073709551615ULL))"},
		{"a u64 sum of 2^63", "x: u64 = u64(9223372036854775807) + u64(1)\n", "x", "((u64)(9223372036854775808ULL))"},
		{"the least i64", "x: i64 = i64(-9223372036854775807) - i64(1)\n", "x", "((i64)(-9223372036854775807LL - 1))"},
		{"a read of an int", "a: int = 7\nx: int = a\n", "x", "((int)(7))"},
		{"a read of a byte", "a: byte = 200\nx: byte = a\n", "x", "((u8)(200))"},
		{"a constructor of a rune", "x: rune = rune(65)\n", "x", "((u32)(65))"},
		{"a constructor of a byte in an array", "t: [2]byte = [byte(200), 1]\n", "t", "{ { 200, 1 } }"},
		// A refinement may be named like a builtin type. Its constructor is
		// the checked construction and no conversion: it is evaluated,
		// which asks the predicate, and written at the base. The builtin
		// conversion beside it is written as the program wrote it.
		{"a refinement named like a builtin", "u8: type = u16 where value < 300\nx := u8(257)\n", "x", "((u16)(257))"},
		{"a refinement named like a builtin, over a negated literal", "i8: type = i16 where value > -300\nx := i8(-257)\n", "x", "((i16)(-257))"},
		{"a refinement named like a builtin, in an array", "u8: type = u16 where value < 300\nt: [2]u16 = [u8(257), u16(258)]\n", "t", "{ { ((u16)(257)), ((u16)( 258 )) } }"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			code, err := foldedProgram(t, tc.declarations+"main: (): i32 = 0\n")
			if err != nil {
				t.Fatalf("Generate: %v", err)
			}
			if got := globalInitializer(t, code, tc.global); got != tc.want {
				t.Errorf("%s is initialized with\n  %s\nwant\n  %s", tc.global, got, tc.want)
			}
		})
	}
}

// operatorInC matches an operator, or a conversion of something that is no
// literal, in the C of an initializer: what would be left for the C
// compiler to evaluate. The spellings the generator has for a value are
// taken out first (literalsInC).
var operatorInC = regexp.MustCompile(`[-+*/%<>=!&|^~]|\)\s*\(`)

// literalsInC are the spellings of one value: the literal a program
// wrote, a negated one, and the literal of a folded value.
var literalsInC = []*regexp.Regexp{
	regexp.MustCompile(`\(\(\(\(u128\)\d+ULL\) << 64\) \| \d+ULL\)`),
	regexp.MustCompile(`\(\(i64\)\(-9223372036854775807LL - 1\)\)`),
	regexp.MustCompile(`\(\((?:u8|u16|u32|u64|u128|i8|i16|i32|i64|int)\)\(-?\d+(?:ULL)?\)\)`),
	regexp.MustCompile(`\(\((?:u8|u16|u32|u64|u128|i8|i16|i32|i64)\)\( (?:-\( )?\d+(?:ULL)?(?: \))? \)\)`),
	regexp.MustCompile(`\(\((?:f32|f64)\)-?(?:0x[0-9a-f.]+p[+-]\d+f?|__builtin_(?:inf|nan|nans)f?\((?:"0x[0-9a-f]+")?\))\)`),
	regexp.MustCompile(`\(\((?:f16|bf16|f8e4m3|f8e5m2)\)0x[0-9A-F]+u\)`),
	regexp.MustCompile(`\(\(u128\)\d+ULL\)`),
	regexp.MustCompile(`-\( \d+(?:ULL)? \)`),
	regexp.MustCompile(`-\( LITERAL \)`),
	regexp.MustCompile(`\(\w+\[\]\)`),
	regexp.MustCompile(`\(u8\*\)str_lit_\d+`),
	regexp.MustCompile(`\.\w+ = `),
}

// TestNoOperationOfAnInitializerIsLeftToTheCCompiler holds the principle
// over the shapes at once: whatever the type of the binding and wherever
// the scalar stands, the C of the initializer holds values and no
// operator.
func TestNoOperationOfAnInitializerIsLeftToTheCCompiler(t *testing.T) {
	scalars := []string{
		"u8(200) + u8(100)", "u8(1) - u8(2)", "u16(65535) * u16(65535)", "-u8(1)", "^u8(0)", "u8(128) << u8(1)",
		"u8(255) / u8(2)", "u8(255) % u8(7)", "u8(12) & u8(10)", "u8(12) | u8(3)", "u8(12) ^ u8(10)", "u8(200)",
	}
	var source strings.Builder
	source.WriteString("P: type = struct { a: u128, b: f64, c: Bool, d: i64 }\n")
	names := []string{}
	declare := func(name, typ, value string) {
		names = append(names, name)
		source.WriteString(name + ": " + typ + " = " + value + "\n")
	}
	for i, scalar := range scalars {
		for _, wide := range []string{"u16", "u32", "u64", "u128"} {
			declare("w"+wide+string(rune('a'+i)), wide, wide+"("+scalar+")")
			declare("c"+wide+string(rune('a'+i)), "Bool", wide+"("+scalar+") == "+wide+"(44)")
			declare("t"+wide+string(rune('a'+i)), "[2]"+wide, "["+wide+"("+scalar+"), "+wide+"("+scalar+") + "+wide+"(1)]")
		}
	}
	declare("fa", "f32", "0.1 + 0.2 * 3.0 - 1.0 / 3.0")
	declare("fb", "f64", "-(0.1 + 0.2) / 0.0")
	declare("fc", "Bool", "0.1 + 0.2 < 0.3 || 1.0 / 0.0 > 1.0e308")
	declare("fd", "f64", "f64(f32(0.1) + f32(0.2)) + 0.5")
	declare("fe", "[3]f32", "[0.5 + 0.25, -0.5, f32_round_f64(0.1 + 0.2)]")
	declare("ia", "i8", "i8(-128) / i8(-1)")
	declare("ib", "i64", "i64(i8(127) + i8(1)) - i64(1)")
	declare("ic", "i16", "-(i16(-32767) - i16(1))")
	declare("pa", "P", "P { a: u128(u8(200) + u8(100)) * u128(3), b: 1.5 * 2.0, c: !(1 < 2) && true, d: i64(i32(2147483647) + i32(1)) }")
	declare("va", "[]u128", "[u128(u16(65535) + u16(1)), 7]")
	declare("ra", "u128", "wu128a + u128(1)")
	declare("rb", "f64", "fb + fd")
	source.WriteString("main: (): i32 = 0\n")
	code, err := foldedProgram(t, source.String())
	if err != nil {
		t.Fatalf("Generate: %v", err)
	}
	for _, name := range names {
		initializer := globalInitializer(t, code, name)
		rest := initializer
		for _, literal := range literalsInC {
			rest = literal.ReplaceAllString(rest, "LITERAL")
		}
		if found := operatorInC.FindString(rest); found != "" {
			t.Errorf("the initializer of %s leaves %q to the C compiler: %s", name, found, initializer)
		}
	}
}

// What the evaluation has no value for is refused, with the binding's
// place and in the words the emitter used. A compilation asks the same
// evaluation at its last gate (compiler/static_initializers.go), so the
// emitter's refusal is the backstop, for a tree that was checked without
// the gate, as this one is.
func TestAnInitializerWithoutAValueIsRefused(t *testing.T) {
	for _, tc := range []struct {
		name, declarations, want string
		kind                     FoldRefusalKind
	}{
		{"a division by a constant zero", "zero: u32 = 0\nq: u32 = u32(7) / zero\n", "2:1: global initializer (u32(7) / zero) does not fold: division by zero", FoldTraps},
		{"a division of literals", "q: u32 = 7 / 0\n", "1:1: global initializer (7 / 0) does not fold: division by zero", FoldTraps},
		{"a remainder by a constant zero", "zero: i8 = 0\nq: i8 = i8(7) % zero\n", "2:1: global initializer (i8(7) % zero) does not fold: modulo by zero", FoldTraps},
		{"a shift by the width", "n: u32 = 32\ns: u32 = u32(1) << n\n", "2:1: global initializer (u32(1) << n) does not fold: shift count out of range: 32", FoldTraps},
		{"a u128 shift by a sum past the width", "big: u128 = u128(1) << (u128(100) + u128(100))\n", "1:1: global initializer (u128(1) << (u128(100) + u128(100))) does not fold: shift count out of range: 200", FoldTraps},
		{"a u128 division by zero", "q: u128 = u128(7) / u128(0)\n", "1:1: global initializer (u128(7) / u128(0)) does not fold: division by zero", FoldTraps},
		{"a truncation above the range", "t: u8 = u8_trunc_f64(300.5)\n", "1:1: global initializer u8_trunc_f64(300.5) does not fold: u8_trunc_f64: 300.5 is outside the range of u8 (the compiled program traps)", FoldTraps},
		{"a truncation of a NaN", "t: i32 = i32_trunc_f32(0.0 / 0.0)\n", "1:1: global initializer i32_trunc_f32((0.0 / 0.0)) does not fold: i32_trunc_f32: NaN is outside the range of i32 (the compiled program traps)", FoldTraps},
		{"in a record field", "P: type = struct { x: u32, y: u32 }\nzero: u32 = 0\np: P = P { x: 1, y: u32(7) / zero }\n", "3:1: global initializer (u32(7) / zero) does not fold: division by zero", FoldTraps},
		{"in an array element", "zero: u8 = 0\nt: [3]u8 = [1, u8(7) % zero, 3]\n", "2:1: global initializer (u8(7) % zero) does not fold: modulo by zero", FoldTraps},
		{"a read of a string", "a: string = \"ab\"\nb: string = a\n", "2:1: global initializer a folds to STRING, which static storage cannot hold", FoldNotStorable},
		{"a read of a record", "P: type = struct { x: u32, y: u32 }\np: P = P { x: 40, y: 2 }\nq: P = p\n", "3:1: global initializer p folds to RECORD, which static storage cannot hold", FoldNotStorable},
		{"a read of an array", "t: [2]u32 = [40, 2]\nu: [2]u32 = t\n", "2:1: global initializer t folds to ARRAY, which static storage cannot hold", FoldNotStorable},
		{"a read of a uint", "a: uint = 30\nb: uint = a\n", "2:1: global initializer a folds to a value of type uint, which the C backend has no constant for", FoldNoWidth},
		{"an and of two uptr", "a: uptr = 12\nb: uptr = 10\nc: uptr = a & b\n", "3:1: global initializer (a & b) folds to a value of type uptr, which the C backend has no constant for", FoldNoWidth},
		{"a read of a ptr", "a: ptr = 7\nb: ptr = a\n", "2:1: global initializer a folds to a value of type ptr, which the C backend has no constant for", FoldNoWidth},
		{"a refinement named like a builtin, outside its predicate", "u8: type = u16 where value < 300\nstored := u8(300)\n", "2:1: global initializer u8(300) does not fold: assertion failed", FoldTraps},
		{"the same over a negated literal", "i8: type = i16 where value > -300\nstored := i8(-301)\n", "2:1: global initializer i8((-301)) does not fold: assertion failed", FoldTraps},
		{"the same in an array element", "u8: type = u16 where value < 300\nt: [2]u16 = [u8(1), u8(300)]\n", "2:1: global initializer u8(300) does not fold: assertion failed", FoldTraps},
	} {
		t.Run(tc.name, func(t *testing.T) {
			source := tc.declarations + "main: (): i32 = 0\n"
			_, err := foldedProgram(t, source)
			if want := "error[" + typechecker.CodeGlobalInitializerNotConstant + "]: " + tc.want; err == nil || err.Error() != want {
				t.Errorf("the emitter says\n  %v\nwant\n  %s", err, want)
			}
			// The evaluation alone, as the last gate asks it.
			p := parser.New(scanner.New(source))
			program := p.ParseProgram()
			checker := typechecker.New(object.NewEnvironment())
			checker.CheckProgram(program)
			refusals := FoldGlobals(lowering.LowerProgram(program, checker), checker).Refusals()
			if len(refusals) != 1 {
				t.Fatalf("the evaluation refuses %d bindings, want 1: %v", len(refusals), refusals)
			}
			if refusals[0].Kind != tc.kind || !strings.HasSuffix(tc.want, refusals[0].Message) {
				t.Errorf("the evaluation says %q of kind %d, want the emitter's words and kind %d", refusals[0].Message, refusals[0].Kind, tc.kind)
			}
		})
	}
}

// One reason for each binding, and none for a binding that only reads one
// the evaluation refused: the binding after it is no constant to the
// evaluation, and the refusal that is told is the first.
func TestTheEvaluationRefusesEachBindingOnce(t *testing.T) {
	const source = `zero: u32 = 0
q: u32 = u32(7) / zero
r: u32 = q + u32(1)
t: [2]u32 = [u32(1) % zero, u32(2) / zero]
s: u32 = u32(1) << u32(32)
ok: u32 = u32(40) + u32(2)
main: (): i32 = 0
`
	p := parser.New(scanner.New(source))
	program := p.ParseProgram()
	checker := typechecker.New(object.NewEnvironment())
	checker.CheckProgram(program)
	refusals := FoldGlobals(lowering.LowerProgram(program, checker), checker).Refusals()
	var said []string
	for _, refusal := range refusals {
		said = append(said, refusal.Declaration.Name.Value+": "+refusal.Message)
	}
	want := []string{
		"q: global initializer (u32(7) / zero) does not fold: division by zero",
		"t: global initializer (u32(1) % zero) does not fold: modulo by zero",
		"s: global initializer (u32(1) << u32(32)) does not fold: shift count out of range: 32",
	}
	if strings.Join(said, "\n") != strings.Join(want, "\n") {
		t.Errorf("the evaluation refuses\n  %s\nwant\n  %s", strings.Join(said, "\n  "), strings.Join(want, "\n  "))
	}
}
