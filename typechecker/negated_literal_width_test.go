package typechecker

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
)

// negatedLiterals collects the negations of a literal under an expression.
func negatedLiterals(expr ast.Expression, out *[]*ast.PrefixExpression) {
	switch e := expr.(type) {
	case *ast.PrefixExpression:
		if _, isLiteral := e.Right.(*ast.IntegerLiteral); isLiteral && e.Operator == "-" {
			*out = append(*out, e)
		}
		negatedLiterals(e.Right, out)
	case *ast.InfixExpression:
		negatedLiterals(e.Left, out)
		negatedLiterals(e.Right, out)
	case *ast.InvocationExpression:
		for _, argument := range e.Arguments {
			negatedLiterals(argument, out)
		}
	}
}

// A negated literal is one constant of the type it is checked at, and that
// type is the width recorded for its negation: what the interpreter wraps
// to, what the native lane lowers at and what constant folding reads. A
// constructor checks its argument once untyped, which records the literal's
// default `int` (32 bits under a build's data model), and again at its own
// type; the second check returned without recording, so `i64(-5000000000)`
// kept the 32-bit record and evaluated to -705032704 everywhere but in the
// emitted C.
func TestNegatedLiteralRecordsTheTypeItIsCheckedAt(t *testing.T) {
	cases := []struct {
		declaration string
		want        []string // the recorded width of each negated literal, in source order
	}{
		{"a: i64 = i64(-5000000000)", []string{"i64"}},
		{"b: i64 = i64(-9223372036854775807) - i64(1)", []string{"i64"}},
		{"c: i64 = -5000000000 + i64(1)", []string{"i64"}},
		{"d: i64 = i64(2) * -5000000000", []string{"i64"}},
		{"e: i64 = i64(-(-5000000000))", []string{"i64"}},
		{"f: i64 = i64(-5000000000 / 2)", []string{"i64"}},
		{"g: i8 = -128", []string{"i8"}},
		{"h: i32 = i32(-2147483648)", []string{"i32"}},
		{"k: Bool = i64(5) > -5000000000", []string{"i64"}},
	}
	for _, c := range cases {
		tc := NewWithPlatformSizes(object.NewEnvironment(), 32, 64)
		program := parseProgram(c.declaration + "\n")
		tc.CheckProgram(program)
		if len(tc.Errors()) > 0 {
			t.Errorf("%s: unexpected errors: %v", c.declaration, tc.Errors())
			continue
		}
		var negations []*ast.PrefixExpression
		for _, statement := range program.Statements {
			if declaration, isDeclaration := statement.(*ast.VariableDeclaration); isDeclaration {
				negatedLiterals(declaration.Value, &negations)
			}
		}
		if len(negations) != len(c.want) {
			t.Errorf("%s: found %d negated literals, want %d", c.declaration, len(negations), len(c.want))
			continue
		}
		for i, negation := range negations {
			if width, recorded := tc.ArithmeticType(negation.Token); !recorded || width != c.want[i] {
				t.Errorf("%s: the negation is recorded at (%q, %v), want %s", c.declaration, width, recorded, c.want[i])
			}
		}
	}
}
