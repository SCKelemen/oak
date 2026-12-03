package parser

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/scanner"
)

// Returns in block statements (docs/spec/10-syntax.md sections 2e, 4c and
// 10; return_blocks.go).

// A bare block that returns is the value of the block around it: the body
// of `f` below is the returned expression, and no statement of it is a
// block, which would have the value `()`.
func TestReturnInABareBlockIsTheBodysValue(t *testing.T) {
	cases := map[string]string{
		"at the end":        "f: (x: u32): u32 {\n  {\n    return x + u32(1)\n  }\n}\n",
		"after statements":  "f: (x: u32): u32 {\n  y: u32 = x + u32(0)\n  {\n    return y + u32(1)\n  }\n}\n",
		"before dead code":  "f: (x: u32): u32 {\n  {\n    return x + u32(1)\n  }\n  u32(0)\n}\n",
		"two blocks deep":   "f: (x: u32): u32 {\n  {\n    {\n      return x + u32(1)\n    }\n  }\n}\n",
		"in a literal":      "f: (u32) -> u32 = fn(x: u32): u32 {\n  {\n    return x + u32(1)\n  }\n}\n",
		"in an order block": "f: (x: u32): u32 {\n  order left {\n    return x + u32(1)\n  }\n}\n",
	}
	for name, src := range cases {
		t.Run(name, func(t *testing.T) {
			body, errs := parseFunctionBody(t, src)
			if len(errs) != 0 || body == nil {
				t.Fatalf("parse: %v", errs)
			}
			if hasReturn(t, body) {
				t.Fatalf("returns must be lowered:\n%s", body.String())
			}
			if strings.Contains(body.String(), "return__") {
				t.Fatalf("a return outside a loop needs no cell and no flag:\n%s", body.String())
			}
			last := body.Statements[len(body.Statements)-1]
			tail, isValue := last.(*ast.ExpressionStatement)
			if !isValue || tail.Discard {
				t.Fatalf("the body ends in %T, which is no value:\n%s", last, body.String())
			}
			if !strings.Contains(tail.Expression.String(), "+ u32(1)") {
				t.Fatalf("the body's value is not the returned one:\n%s", body.String())
			}
			if name != "in an order block" {
				if _, block := tail.Expression.(*ast.BlockExpression); block {
					t.Fatalf("a block that ends its block stands in it, not under it:\n%s", body.String())
				}
			}
		})
	}
}

// What follows a bare block that holds a guard is threaded into the path
// that does not return, and the conditional is the body's value, as it is
// without the braces.
func TestReturnThreadsTheRestIntoABareBlock(t *testing.T) {
	body, errs := parseFunctionBody(t, "f: (x: u32): u32 {\n  {\n    x > u32(40) ? { return x + u32(1) }\n  }\n  y: u32 = x + u32(2)\n  y\n}\n")
	if len(errs) != 0 || body == nil {
		t.Fatalf("parse: %v", errs)
	}
	text := body.String()
	if hasReturn(t, body) || strings.Contains(text, "return__") {
		t.Fatalf("a guard in a block is lowered by nesting:\n%s", text)
	}
	if len(body.Statements) != 1 {
		t.Fatalf("the conditional is the body's one statement:\n%s", text)
	}
	match, isMatch := body.Statements[0].(*ast.ExpressionStatement).Expression.(*ast.MatchExpression)
	if !isMatch || len(match.Arms) != 2 {
		t.Fatalf("the body's value is not the guard:\n%s", text)
	}
	if rest := match.Arms[1].Body.String(); !strings.Contains(rest, "y: u32 = (x + u32(2))") {
		t.Fatalf("the statements after the block are not in the arm that falls through: %s", rest)
	}
}

// The last expression of a bare block is no value (section 2d). Where
// nothing follows the block, the path that leaves it without a return ends
// with the unit value, placed at the block, and not with the block's last
// expression: `u32(3)` below is not what `f` yields.
func TestReturnLeavesABareBlockWithoutAValue(t *testing.T) {
	body, errs := parseFunctionBody(t, "f: (x: u32): u32 {\n  {\n    x > u32(40) ? { return x + u32(1) }\n    u32(3)\n  }\n}\n")
	if len(errs) != 0 || body == nil {
		t.Fatalf("parse: %v", errs)
	}
	match, isMatch := body.Statements[len(body.Statements)-1].(*ast.ExpressionStatement).Expression.(*ast.MatchExpression)
	if !isMatch || len(match.Arms) != 2 {
		t.Fatalf("the body's value is not the guard:\n%s", body.String())
	}
	falls, isBlock := match.Arms[1].Body.(*ast.BlockExpression)
	if !isBlock || len(falls.Block.Statements) != 2 {
		t.Fatalf("the arm that falls through holds the block's last expression and the end:\n%s", body.String())
	}
	end, isMark := falls.Block.Statements[1].(*ast.ExpressionStatement)
	if !isMark || !end.Discard {
		t.Fatalf("the path ends in %s, not in the unit value", falls.Block.Statements[1].String())
	}
	if end.Token.Line != 2 || end.Token.Column != 3 {
		t.Fatalf("the end is placed at %d:%d, not at the block (2:3)", end.Token.Line, end.Token.Column)
	}
}

// In a function that yields nothing a bare block stays the statement it
// is, with what follows it threaded in.
func TestReturnInABareBlockOfAUnitFunction(t *testing.T) {
	body, errs := parseFunctionBody(t, "g: (x: u32) {\n  {\n    x > u32(5) ? { return }\n    note(x)\n  }\n  note(u32(0))\n}\n")
	if len(errs) != 0 || body == nil {
		t.Fatalf("parse: %v", errs)
	}
	if hasReturn(t, body) || len(body.Statements) != 1 {
		t.Fatalf("the block is the body's one statement:\n%s", body.String())
	}
	if _, bare := body.Statements[0].(*ast.BlockStatement); !bare {
		t.Fatalf("the block became %T:\n%s", body.Statements[0], body.String())
	}
	if text := body.String(); !strings.Contains(text, "note(u32(0))") || strings.Contains(text, "_ = 0") {
		t.Fatalf("the rest is threaded in, and nothing marks an end:\n%s", text)
	}
}

// What follows an unsafe block is not unsafe code (section 10) and stays
// outside it. The block's returns are saved, and the exit test follows it.
func TestReturnDoesNotThreadIntoAnUnsafeBlock(t *testing.T) {
	for name, src := range map[string]string{
		"a unit function":   "g: (x: u32) {\n  unsafe {\n    x > u32(5) ? { return }\n  }\n  after(x)\n}\n",
		"a valued function": "f: (x: u32): u32 {\n  unsafe {\n    x > u32(5) ? { return x }\n  }\n  after(x)\n}\n",
	} {
		t.Run(name, func(t *testing.T) {
			body, errs := parseFunctionBody(t, src)
			if len(errs) != 0 || body == nil {
				t.Fatalf("parse: %v", errs)
			}
			if hasReturn(t, body) {
				t.Fatalf("returns must be lowered:\n%s", body.String())
			}
			var block *ast.UnsafeBlock
			for _, stmt := range body.Statements {
				if unsafe, isUnsafe := stmt.(*ast.UnsafeBlock); isUnsafe {
					block = unsafe
				}
			}
			if block == nil {
				t.Fatalf("the unsafe block is no statement of the body:\n%s", body.String())
			}
			if strings.Contains(block.String(), "after(") {
				t.Fatalf("the statement after the block was moved into it:\n%s", block.String())
			}
			if !strings.Contains(block.String(), "return__done = true") {
				t.Fatalf("the block does not save its return:\n%s", block.String())
			}
			if !strings.Contains(body.String(), "after(x)") {
				t.Fatalf("the statement after the block is gone:\n%s", body.String())
			}
		})
	}
}

// An unsafe block every path of which returns is followed by the return
// itself, and not by a test that could fall through to no value.
func TestReturnFromEveryPathOfAnUnsafeBlock(t *testing.T) {
	body, errs := parseFunctionBody(t, "f: (x: u32): u32 {\n  unsafe {\n    x > u32(5) ? { return x } | { return u32(0) }\n  }\n}\n")
	if len(errs) != 0 || body == nil {
		t.Fatalf("parse: %v", errs)
	}
	last := body.Statements[len(body.Statements)-1]
	tail, isValue := last.(*ast.ExpressionStatement)
	if !isValue || tail.Expression.String() != "return__value" {
		t.Fatalf("the body ends in %s, not in the saved value:\n%s", last.String(), body.String())
	}
}

// A function literal without a result annotation has no type for the
// cell an unsafe block's return is saved in.
func TestReturnFromAnUnsafeBlockNeedsTheResultType(t *testing.T) {
	p := New(scanner.New("k := fn(n: u32) {\n  unsafe {\n    return n\n  }\n}\n"))
	p.ParseProgram()
	if joined := strings.Join(p.Errors(), "\n"); !strings.Contains(joined, "inside an unsafe block needs the function's return type annotated") {
		t.Fatalf("want the rule for an unsafe block, got:\n%s", joined)
	}
}

func TestBlockAlwaysReturns(t *testing.T) {
	cases := map[string]bool{
		"return x":                               true,
		"{ return x }":                           true,
		"unsafe { return x }":                    true,
		"c ? { return x } | { return y }":        true,
		"c ? { return x }":                       false,
		"c ? { return x } | { y }":               false,
		"while c { return x }":                   false,
		"note(x)\n  { c ? { return x } }":        false,
		"c ? { { return x } } | { return y }":    true,
		"o ? | .A => { return x } | .B => { y }": false,
	}
	for body, want := range cases {
		p := New(scanner.New("f: (c: Bool, x: u32, y: u32, o: O): u32 {\n  " + body + "\n}\n"))
		asked := false
		p.ParseProgramBeforeReturnLowering(func(program *ast.Program) {
			asked = true
			fn := program.Statements[0].(*ast.FunctionStatement)
			if got := blockAlwaysReturns(fn.Body.(*ast.BlockExpression).Block); got != want {
				t.Errorf("%q: always returns = %v, want %v", body, got, want)
			}
		})
		if !asked || len(p.Errors()) != 0 {
			t.Errorf("%q: the body was not read before its returns were lowered: %v", body, p.Errors())
		}
	}
}
