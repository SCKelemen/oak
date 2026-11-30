package asm

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/object"
)

func TestInductionRefusesHeaderMutation(t *testing.T) {
	src := `{
  bump: u32 = n == u32(1234) ? u32(1) | u32(0)
  i: u32 = u32(0)
  while (true ? { i = i + bump; i } | u32(0)) < n { i = i + u32(1) }
  i
}`
	code := `  bind w0 = n
  clobber w9, w10, w11
  cmp w0, #1234
  cset w10, eq
  mov w9, w10
loop:
  add w11, w9, w10
  cmp w11, w0
  b.hs done
  add w9, w11, #1
  b loop
done:
  mov w0, w9
  ret`
	decl := "counter: (n: u32) -> u32"
	if v := verifyCase(t, decl, src, code); v.Kind != VerdictTrusted || !strings.Contains(v.Message, "possibly effectful header") {
		t.Fatalf("n=1234: Oak returns 1235, machine returns 1233; got %s: %s", v.Kind, v.Message)
	}
	// The same instructions implement this pure-header program, including
	// its distinct initial value and its single increment in the body.
	match := `{
  bump: u32 = n == u32(1234) ? u32(1) | u32(0)
  i: u32 = bump
  while i + bump < n { i = i + bump + u32(1) }
  i
}`
	for _, check := range []struct {
		body string
		want int64
	}{{src, 1235}, {match, 1233}} {
		fn, err := parseSignatureWithBody(decl + " = " + check.body)
		if err != nil {
			t.Fatal(err)
		}
		env := object.NewEnvironment()
		env.Set("n", &object.Integer{Value: 1234})
		got := evaluator.Eval(fn.Body, env)
		if n, ok := got.(*object.Integer); !ok || n.Value != check.want {
			t.Fatalf("Oak result for n=1234: got %v, want %d", got, check.want)
		}
	}
	if v := verifyCase(t, decl, match, code); v.Kind != VerdictProven {
		t.Fatalf("read-only test: %s: %s", v.Kind, v.Message)
	}
}

func TestUnrolledLoopRunsMutatingExitHeader(t *testing.T) {
	const source = `{
	  i: u32 = 0
	  while (true ? { i = i + u32(1); i } | u32(0)) < u32(4) { }
	  i
	}`
	const machine = "  mov w0, #4\n  ret"
	if v := verifyCase(t, "counter: () -> u32", source, machine); v.Kind != VerdictProven {
		t.Fatalf("four evaluated headers, including the exiting one: %s: %s", v.Kind, v.Message)
	}
}

func TestReplayedHeaderCallEffects(t *testing.T) {
	parse := func(source string) *ast.FunctionStatement {
		t.Helper()
		fn, err := parseSignatureWithBody(source)
		if err != nil {
			t.Fatal(err)
		}
		return fn
	}
	probe := parse("probe: (v: []u32, n: u32) -> Bool = check(v, n)")
	read := parse(`check: (v: []u32, n: u32) -> Bool {
	  k: u32 = 0
	  while k < len(v) && k < n { k = k + u32(1) }
	  k < n
	}`)
	lo := newLowering(probe)
	lo.functions = map[string]*ast.FunctionStatement{"check": read}
	if !lo.readOnlyLoopHeader(probe.Body) {
		t.Fatal("a read-only view and a private scalar counter must be admitted")
	}
	lo.conditionalOperand = true
	if lo.readOnlyLoopHeader(probe.Body) {
		t.Fatal("a guarded header helper with its own loop must stay open")
	}
	lo.functions["check"] = parse("check: (v: []u32, n: u32) -> Bool = nested(v, n)")
	lo.functions["nested"] = parse(`nested: (v: []u32, n: u32) -> Bool {
	  i: u32 = 0
	  while i < n { i = i + u32(1) }
	  i < len(v)
	}`)
	if lo.readOnlyLoopHeader(probe.Body) {
		t.Fatal("a transitive loop in a guarded header helper must stay open")
	}
	lo.functions["nested"] = parse("nested: (v: []u32, n: u32) -> Bool = n < len(v)")
	if !lo.readOnlyLoopHeader(probe.Body) {
		t.Fatal("a guarded chain of read-only helpers without loops must be admitted")
	}
	for _, impure := range []string{
		"check: (v: [*]u32, n: u32) -> Bool { v[0] = n; true }",
		"check: (v: []u32, n: u32) -> Bool { global = n; true }",
		"check: (v: []u32, n: u32) -> Bool = nested(v, n)",
	} {
		lo.functions["nested"] = parse("nested: (v: []u32, n: u32) -> Bool { global = n; true }")
		lo.functions["check"] = parse(impure)
		lo.globals = map[string]Global{"global": {Type: "u32"}}
		for _, guarded := range []bool{false, true} {
			lo.conditionalOperand = guarded
			if lo.readOnlyLoopHeader(probe.Body) {
				t.Fatalf("mutating header call accepted (guarded=%t): %s", guarded, impure)
			}
		}
	}
}
