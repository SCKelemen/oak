package parser

import (
	"reflect"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/scanner"
)

func parseProgramForBlockTest(t *testing.T, input string) *ast.Program {
	t.Helper()
	p := New(scanner.New(input))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) > 0 {
		t.Fatalf("parser errors for %q: %v", input, errs)
	}
	return program
}

// Function block bodies must retain every statement, not only the trailing
// expression — the checkers and backends see the whole body.
func TestFunctionBlockBodyRetainsAllStatements(t *testing.T) {
	program := parseProgramForBlockTest(t, "fn f() -> i32 { x: i32 = 1\nx }")
	fn, ok := program.Statements[0].(*ast.FunctionStatement)
	if !ok {
		t.Fatalf("expected FunctionStatement, got %T", program.Statements[0])
	}
	body, ok := fn.Body.(*ast.BlockExpression)
	if !ok {
		t.Fatalf("expected BlockExpression body, got %T", fn.Body)
	}
	if got := len(body.Block.Statements); got != 2 {
		t.Fatalf("block body retained %d statements, want 2: %s", got, body.Block.String())
	}
	result := body.Result()
	ident, ok := result.(*ast.Identifier)
	if !ok || ident.Value != "x" {
		t.Fatalf("block result = %#v, want identifier x", result)
	}
}

// IDENT '[' in statement position is an index/slice expression statement
// unless the bracket group is followed by ':' (a generic type definition).
func TestIndexAndSliceExpressionStatementsParse(t *testing.T) {
	inputs := []string{
		"fn f(buf: [16]u8) -> u8 { v: []u8 = buf[0:8]\nbuf[0] }",
		"fn f(buf: [16]u8) -> []u8 { buf[0:8] }",
		"fn f(m: [4]u8) -> u8 { m[0]\nm[1] }",
	}
	for _, input := range inputs {
		parseProgramForBlockTest(t, input)
	}
}

// Generic type definitions keep their routing: Name[E]: type = ...
func TestGenericTypeDefinitionStillParses(t *testing.T) {
	program := parseProgramForBlockTest(t, "Option[T]: type = Some: T | None")
	if len(program.Statements) != 1 {
		t.Fatalf("expected a single generic type definition, got %d statements", len(program.Statements))
	}
	if _, ok := program.Statements[0].(*ast.ADTType); !ok {
		t.Fatalf("expected ADTType, got %T", program.Statements[0])
	}
}

func TestVariantPayloadDeclarationBoundary(t *testing.T) {
	for _, input := range []string{
		"Option[T]: type = Some(T) | None",
		"Option[T]: type = | Some(T) | None",
		"type Option[T]: type = | None | Some(T)",
	} {
		p := New(scanner.New(input))
		p.ParseProgram()
		if errs := p.Errors(); len(errs) == 0 || !strings.Contains(errs[0], "expected ':' before a variant payload type") {
			t.Fatalf("%q: expected a payload declaration diagnostic, got %v", input, errs)
		}
	}
	program := parseProgramForBlockTest(t, "Flag: type = On | Off\n(1)")
	if len(program.Statements) != 2 {
		t.Fatalf("expected the following line to start a separate expression, got %d statements", len(program.Statements))
	}
}

// Variadic markers parse on the last parameter only; two dots are illegal.
func TestVariadicParameterParsing(t *testing.T) {
	program := parseProgramForBlockTest(t, "fn total(base: i32, rest: ...i32) -> i32 { base }")
	fn := program.Statements[0].(*ast.FunctionStatement)
	if len(fn.Parameters) != 2 || fn.Parameters[0].Variadic || !fn.Parameters[1].Variadic {
		t.Fatalf("variadic flags wrong: %#v", fn.Parameters)
	}
	if fn.Parameters[1].Type.String() != "i32" {
		t.Fatalf("variadic element type = %s, want i32", fn.Parameters[1].Type.String())
	}

	p := New(scanner.New("fn bad(rest: ...i32, tail: i32) -> i32 { tail }"))
	p.ParseProgram()
	if len(p.Errors()) == 0 {
		t.Fatal("non-last variadic parameter must be rejected")
	}

	p = New(scanner.New("x: i32 = 1 .. 2"))
	p.ParseProgram()
	if len(p.Errors()) == 0 {
		t.Fatal("two-dot token must be illegal")
	}
}

// Canonical declaration-form functions (docs/spec/10-syntax.md section 3):
// name: (params): Ret = body, with grouped parameter names and both return
// spellings; function-type variables stay variable declarations.
func TestDeclarationFormFunctions(t *testing.T) {
	program := parseProgramForBlockTest(t, "addi32: (a, b: i32): i32 = a + b")
	fn, ok := program.Statements[0].(*ast.FunctionStatement)
	if !ok {
		t.Fatalf("expected FunctionStatement, got %T", program.Statements[0])
	}
	if fn.Name.Value != "addi32" || len(fn.Parameters) != 2 {
		t.Fatalf("unexpected function shape: %s / %d params", fn.Name.Value, len(fn.Parameters))
	}
	if fn.Parameters[0].Name.Value != "a" || fn.Parameters[1].Name.Value != "b" ||
		fn.Parameters[0].Type.String() != "i32" || fn.Parameters[1].Type.String() != "i32" {
		t.Fatalf("grouped parameters wrong: %v %v", fn.Parameters[0], fn.Parameters[1])
	}

	program = parseProgramForBlockTest(t, "addu8: (a, b: u8) -> u8 = a + b")
	if _, ok := program.Statements[0].(*ast.FunctionStatement); !ok {
		t.Fatalf("arrow spelling: expected FunctionStatement, got %T", program.Statements[0])
	}

	program = parseProgramForBlockTest(t, "mixed: (a: u8, b, c: i32) -> i32 { b + c }")
	fn = program.Statements[0].(*ast.FunctionStatement)
	if len(fn.Parameters) != 3 || fn.Parameters[0].Type.String() != "u8" ||
		fn.Parameters[2].Type.String() != "i32" {
		t.Fatalf("mixed groups wrong: %v", fn.Parameters)
	}

	program = parseProgramForBlockTest(t, "total: (base: i32, rest: ...i32): i32 = base")
	fn = program.Statements[0].(*ast.FunctionStatement)
	if !fn.Parameters[1].Variadic {
		t.Fatal("variadic group not flagged")
	}

	program = parseProgramForBlockTest(t, "answer: (): i32 = 42")
	fn = program.Statements[0].(*ast.FunctionStatement)
	if len(fn.Parameters) != 0 {
		t.Fatalf("nullary function has %d params", len(fn.Parameters))
	}

	// A parenthesized function TYPE (no top-level colon) stays a variable.
	program = parseProgramForBlockTest(t, "addi32: (a, b: i32): i32 = a + b\nhandler: (i32, i32) -> i32 = addi32")
	if _, ok := program.Statements[1].(*ast.VariableDeclaration); !ok {
		t.Fatalf("function-type variable: expected VariableDeclaration, got %T", program.Statements[1])
	}
}

func TestLongPositionalMatchArm(t *testing.T) {
	// Nested separators and trivia do not delimit the outer true arm.
	body := "f((1 | 2)" + strings.Repeat(",  1", 300) + ")"
	program := parseProgramForBlockTest(t, "x := true ? "+body+" | 0")
	match, ok := program.Statements[0].(*ast.VariableDeclaration).Value.(*ast.MatchExpression)
	if !ok || len(match.Arms) != 2 {
		t.Fatalf("wanted a two-arm match, got %#v", match)
	}
	call, ok := match.Arms[0].Body.(*ast.InvocationExpression)
	if !ok || len(call.Arguments) != 301 {
		t.Fatal("the first arm lost part of the call")
	}
}

// Exercise the delimiters and terminators represented by Oak.MatchLookahead
// against the parser's actual token cursor, including both arrow spellings.
func TestPositionalMatchLookahead(t *testing.T) {
	for _, prefix := range []string{"? x", "? | x", "? | | x", "? x([a | b], { c => d; e })"} {
		for _, end := range []struct {
			suffix     string
			positional bool
		}{{" | rhs", true}, {" => rhs", false}, {" -> rhs", false}, {" ; later | rhs", false}, {") | rhs", false}, {"", false}} {
			p := New(scanner.New(prefix + end.suffix))
			if got := p.positionalArmsAhead(); got != end.positional {
				t.Errorf("lookahead on %q = %t, want %t", prefix+end.suffix, got, end.positional)
			}
		}
	}
}

func TestGrammarLookaheadToDelimiter(t *testing.T) {
	padding := strings.Repeat("/*c*/ ", 4100)
	follow := strings.Repeat("/*c*/ ", 24)
	for _, test := range []struct {
		name, input string
		want        ast.Statement
	}{
		{"generic head", "Option[T " + padding + "] " + follow + ": type = Some: T | None", (*ast.ADTType)(nil)},
		{"selective import", "{ read, write " + padding + "} " + follow + ":= " + follow + "import(io)", (*ast.ImportStatement)(nil)},
		{"parameter colon", "f: (x " + padding + ": u8): u8 = x", (*ast.FunctionStatement)(nil)},
		{"empty parameter list", "f: () " + follow + ": u8 = 0", (*ast.FunctionStatement)(nil)},
		{"callable definition", "f(x: u8 " + padding + ") " + follow + ": u8 = x", (*ast.FunctionStatement)(nil)},
		{"call statement", "f(0 " + padding + ")", (*ast.ExpressionStatement)(nil)},
	} {
		t.Run(test.name, func(t *testing.T) {
			p := New(scanner.New(test.input))
			program := p.ParseProgram()
			if errs := p.Errors(); len(errs) != 0 {
				t.Fatalf("unexpected parse error: %v", errs[0])
			}
			if len(program.Statements) != 1 {
				t.Fatalf("expected one %T, got %d statements", test.want, len(program.Statements))
			}
			if reflect.TypeOf(program.Statements[0]) != reflect.TypeOf(test.want) {
				t.Fatalf("got %T, want %T", program.Statements[0], test.want)
			}
		})
	}
	// The first field spans the old record and function-type limits in real
	// grammar tokens, with trivia between its closing parenthesis and arrow.
	const arguments = 2100
	p := New(scanner.New("{ apply: (u8" + strings.Repeat(",u8", arguments-1) + ") " + follow + "-> u8 }"))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatalf("unexpected record parse error: %v", errs[0])
	}
	if len(program.Statements) != 1 {
		t.Fatalf("got %d statements, want one record", len(program.Statements))
	}
	stmt, ok := program.Statements[0].(*ast.ExpressionStatement)
	if !ok {
		t.Fatalf("got %T, want expression statement", program.Statements[0])
	}
	record, ok := stmt.Expression.(*ast.RecordLiteral)
	if !ok {
		t.Fatalf("got %T, want record", stmt.Expression)
	}
	member, ok := record.Fields["apply"].(*ast.FunctionTypeExpression)
	if !ok || len(member.Parameters) != arguments {
		t.Fatalf("expected a function field with %d parameters, got %T", arguments, record.Fields["apply"])
	}
}

func BenchmarkPositionalMatchLookahead(b *testing.B) {
	for _, c := range []struct {
		name  string
		terms int
	}{{"short", 8}, {"medium", 64}, {"long", 192}} {
		b.Run(c.name, func(b *testing.B) {
			p := New(scanner.New("? f(0" + strings.Repeat(", 1", c.terms-1) + ") | 2"))
			if !p.positionalArmsAhead() {
				b.Fatal("expected positional match")
			}
			b.ReportAllocs()
			for b.Loop() {
				if !p.positionalArmsAhead() {
					b.Fatal("expected positional match")
				}
			}
		})
	}
}
