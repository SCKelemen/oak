package asm

import (
	"fmt"
	"os"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

// Project the typed AST and the source reader's returned terms separately.
// Ascribing each word's checked width lets Lean check the promotion at every
// add, even when the final comparison has the same width in both programs.
func sourceProofWord(t *testing.T, tc *typechecker.TypeChecker, expr ast.Expression) string {
	t.Helper()
	typ := tc.Env().CheckedExpressionType(expr)
	if typ == nil {
		t.Fatalf("no checked type for %s", expr)
	}
	w := typ.String()
	switch w {
	case "u8", "u16", "u32", "u64":
	default:
		t.Fatalf("unsupported checked word %s in %s", w, expr)
	}
	var s string
	switch e := expr.(type) {
	case *ast.Identifier:
		s = fmt.Sprintf(".var .%s %q (by decide)", w, e.Value)
	case *ast.IntegerLiteral:
		s = fmt.Sprintf(".lit .%s %d (by decide)", w, e.Magnitude())
	case *ast.InvocationExpression:
		id, ok := e.Function.(*ast.Identifier)
		if !ok || id.Value != w || e.CheckedBinding != ast.CallIntrinsic || len(e.Arguments) != 1 {
			t.Fatalf("unsupported checked conversion %s", e)
		}
		if n, ok := e.Arguments[0].(*ast.IntegerLiteral); ok {
			s = fmt.Sprintf(".lit .%s %d (by decide)", w, n.Magnitude())
		} else {
			s = fmt.Sprintf(".widen .%s %s (by decide)", w, sourceProofWord(t, tc, e.Arguments[0]))
		}
	case *ast.InfixExpression:
		opWidth, known := tc.ArithmeticType(e.Token)
		_, overloaded := tc.OperatorCallee(e.Token)
		if e.Operator != "+" || overloaded || !known || opWidth != w {
			t.Fatalf("unsupported checked operation %s at width %s", e, opWidth)
		}
		s = fmt.Sprintf(".add %s %s", sourceProofWord(t, tc, e.Left), sourceProofWord(t, tc, e.Right))
	default:
		t.Fatalf("unsupported word %T", e)
	}
	return fmt.Sprintf("(%s : Word inputs .%s)", s, w)
}

func sourceProofTest(t *testing.T, tc *typechecker.TypeChecker, expr ast.Expression) string {
	t.Helper()
	if typ := tc.Env().CheckedExpressionType(expr); typ == nil || typ.String() != "Bool" {
		t.Fatalf("expected checked Bool at %s", expr)
	}
	if b, ok := expr.(*ast.Boolean); ok {
		return fmt.Sprintf("(.literal %t)", b.Value)
	}
	if e, ok := expr.(*ast.InfixExpression); ok {
		op := map[string]string{"==": "eq", "!=": "ne", "<": "lt", "<=": "le", ">": "gt", ">=": "ge"}[e.Operator]
		if _, overloaded := tc.OperatorCallee(e.Token); op != "" && !overloaded {
			return fmt.Sprintf("(.cmp .%s %s %s)", op, sourceProofWord(t, tc, e.Left), sourceProofWord(t, tc, e.Right))
		}
	}
	t.Fatalf("unsupported predicate %s", expr)
	return ""
}

func sourceProofClaim(t *testing.T, tc *typechecker.TypeChecker, expr ast.Expression) string {
	t.Helper()
	switch e := expr.(type) {
	case *ast.BlockExpression:
		stmts := e.Block.Statements
		if len(stmts) == 0 || e.Block.Order != "" || e.Block.DeferredFrom != 0 {
			t.Fatalf("unsupported block %s", e)
		}
		last, ok := stmts[len(stmts)-1].(*ast.ExpressionStatement)
		if !ok || last.Discard {
			t.Fatalf("missing block result in %s", e)
		}
		body := sourceProofClaim(t, tc, last.Expression)
		for i := len(stmts) - 2; i >= 0; i-- {
			stmt, ok := stmts[i].(*ast.ExpressionStatement)
			if !ok {
				t.Fatalf("unsupported statement %T", stmts[i])
			}
			call, ok := stmt.Expression.(*ast.InvocationExpression)
			if !ok || call.CheckedBinding != ast.CallIntrinsic || call.Function.String() != "assert" || len(call.Arguments) != 1 {
				t.Fatalf("expected checked assertion in %s", stmt)
			}
			body = fmt.Sprintf("(.assertThen %s %s)", sourceProofTest(t, tc, call.Arguments[0]), body)
		}
		return body
	case *ast.MatchExpression:
		hasBool := func(pattern ast.Pattern, want bool) bool {
			p, ok := pattern.(*ast.LiteralPattern)
			if !ok {
				return false
			}
			b, ok := p.Value.(*ast.Boolean)
			return ok && b.Value == want
		}
		if len(e.Arms) != 2 || !hasBool(e.Arms[0].Pattern, true) {
			t.Fatalf("expected true and fallback arms in %s", e)
		}
		if _, wild := e.Arms[1].Pattern.(*ast.WildcardPattern); !wild && !hasBool(e.Arms[1].Pattern, false) {
			t.Fatalf("expected false or wildcard arm in %s", e)
		}
		return fmt.Sprintf("(.branch %s %s %s)", sourceProofTest(t, tc, e.Scrutinee), sourceProofClaim(t, tc, e.Arms[0].Body), sourceProofClaim(t, tc, e.Arms[1].Body))
	case *ast.InfixExpression:
		if _, overloaded := tc.OperatorCallee(e.Token); e.Operator == "||" && !overloaded {
			return fmt.Sprintf("(.orElse %s %s)", sourceProofTest(t, tc, e.Left), sourceProofClaim(t, tc, e.Right))
		}
	}
	return fmt.Sprintf("(.test %s)", sourceProofTest(t, tc, expr))
}

func sourceProofTerm(t *testing.T, n *term) string {
	t.Helper()
	switch n.kind {
	case termParam:
		if n.declaredWidth() != n.width {
			t.Fatalf("rewidthed source parameter %s", n)
		}
		return fmt.Sprintf("(.param %q %d)", n.name, n.width)
	case termConst:
		return fmt.Sprintf("(.const %d %d)", n.value, n.width)
	case termCmp, termBinary:
		ctor := "bin"
		if n.kind == termCmp {
			ctor = "cmp"
		}
		return fmt.Sprintf("(.%s .%s %d %s %s)", ctor, n.op, n.width, sourceProofTerm(t, n.left), sourceProofTerm(t, n.right))
	case termIte:
		return fmt.Sprintf("(.ite %d %s %s %s)", n.width, sourceProofTerm(t, n.cond), sourceProofTerm(t, n.left), sourceProofTerm(t, n.right))
	default:
		t.Fatalf("unsupported raw source node %s", n)
		return ""
	}
}

func TestScalarSourceTermsMatchLean(t *testing.T) {
	var proof strings.Builder
	proof.WriteString("import Oak.ScalarSourceTerms\nopen Oak.ScalarSourceTerms Oak.ScalarElaboration Oak.LoweringRefinement\n")
	var corpus []string
	for _, fixture := range []string{"scalar-widening", "scalar-source-guard"} {
		raw, err := os.ReadFile("../prove/testdata/" + fixture + ".oak")
		if err != nil {
			t.Fatal(err)
		}
		corpus = append(corpus, string(raw))
	}
	var mixed strings.Builder
	ops := []string{"==", "!=", "<", "<=", ">", ">="}
	widths := []int{8, 16, 32, 64}
	for i, a := range widths {
		for j, b := range widths {
			op := ops[(i*len(widths)+j)%len(ops)]
			fmt.Fprintf(&mixed, "mixed_%d_%d: theorem (x: u%d, y: u%d) { x %s y || x + y %s y }\n", a, b, a, b, op, op)
		}
	}
	mixed.WriteString(`
narrow_add: theorem (x: u16) { u64(u16(x) + u16(1)) == u64(x) + u64(1) }
two_arms: theorem (x: u8) {
  x < u8(8) ? { assert(x != u8(7)); true } | { assert(x != u8(9)); false }
}
main: (): i32 = 0
`)
	corpus = append(corpus, mixed.String())
	for _, file := range corpus {
		p := parser.New(layout.New(scanner.New(file)))
		program := p.ParseProgram()
		if len(p.Errors()) != 0 {
			t.Fatal(p.Errors())
		}
		tc := typechecker.New(object.NewEnvironment())
		tc.CheckProgram(program)
		if len(tc.Errors()) != 0 {
			t.Fatal(tc.Errors())
		}
		for _, stmt := range program.Statements {
			fn, ok := stmt.(*ast.FunctionStatement)
			if !ok || !fn.Theorem {
				continue
			}
			r, err := (scalarReader{tc: tc}).read(fn)
			if err != nil {
				t.Fatal(err)
			}
			var params, traps []string
			for _, p := range fn.Parameters {
				params = append(params, fmt.Sprintf("(%q, .%s)", p.Name.Value, p.Type.String()))
			}
			for _, trap := range r.traps {
				traps = append(traps, sourceProofTerm(t, trap))
			}
			name := fn.Name.Value
			fmt.Fprintf(&proof, "namespace %s\nabbrev inputs := context [%s]\n", name, strings.Join(params, ", "))
			fmt.Fprintf(&proof, "def source : Claim inputs := %s\n", sourceProofClaim(t, tc, fn.Body))
			fmt.Fprintf(&proof, "def observed : Roots := ⟨%s, [%s]⟩\n", sourceProofTerm(t, r.claim), strings.Join(traps, ", "))
			proof.WriteString("theorem reader_pin : source.read none = observed := by decide\n")
			fmt.Fprintf(&proof, "end %s\n", name)
		}
	}
	proof.WriteString(`
example (ρ : Env) : widen_add.source.outcome ρ = some true := by
  let x := ρ "x" % 65536
  have hx : x < 65536 := Nat.mod_lt _ (by decide)
  change some (decide (BitVec.ofNat 64 ((x + 1) % 4294967296) =
    BitVec.ofNat 64 ((x + 1) % 18446744073709551616))) = some true
  rw [Nat.mod_eq_of_lt (by omega : x + 1 < 4294967296),
    Nat.mod_eq_of_lt (by omega : x + 1 < 18446744073709551616)]
  simp
example : no_wrap.source.outcome (fun _ => 4294967295) = some false := by decide
example : narrow_add.source.outcome (fun _ => 65535) = some false := by decide
example : widen_add.source.read none ≠ narrow_add.observed := by decide
example : guarded_sum.source.outcome (fun _ => 8) = some true := by decide
example : boundary_sum.source.outcome (fun _ => 8) = none := by decide
example : boundary_sum.source.read none ≠ { boundary_sum.observed with traps := [] } := by decide
example : two_arms.source.read none ≠ { two_arms.observed with traps := two_arms.observed.traps.reverse } := by decide
`)
	checkNativeCNFLean(t, "CheckedScalarReader.lean", proof.String())
}
