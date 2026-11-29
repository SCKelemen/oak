package typechecker

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
)

// A bounded quantifier is Bool, binds its names for the body only, and
// ranges over finite domains (docs/spec/10-syntax.md section 3e).
func TestQuantifierExpressionTypes(t *testing.T) {
	tests := []struct {
		input string
		err   string
	}{
		{"f: (y: u8): Bool = forall (x: u8) { x + y == y + x }", ""},
		{"Color: type = Red | Green | Blue\nf: (): Bool = exists (c: Color) { c == .Blue }", ""},
		{"f: (): Bool = forall (a: Bool, b: i16) { a || b < i16(0) || b >= i16(0) }", ""},
		{"f: (): Bool = forall (x: u32) { x == x }", "more than 65536 values"},
		{"f: (): Bool = forall (x: u8) { x }", "a quantifier body is Bool, not u8"},
		{"f: (): u8 = forall (x: u8) { x == x }", "expected return type u8, got Bool"},
		{"f: (): Bool {\n  forall (x: u8) { x == x }\n  x == u8(1)\n}", "undefined"},
		{"Shape: type = Dot | Line: u8\nf: (): Bool = forall (s: Shape) { s == .Dot }", "carries a payload"},
	}
	for _, tt := range tests {
		tc := setupTypeChecker(tt.input)
		tc.CheckProgram(parseProgram(tt.input))
		joined := strings.Join(tc.Errors(), "\n")
		if tt.err == "" && joined != "" {
			t.Errorf("%s: unexpected errors:\n%s", tt.input, joined)
		}
		if tt.err != "" && !strings.Contains(joined, tt.err) {
			t.Errorf("%s: want an error containing %q, got:\n%s", tt.input, tt.err, joined)
		}
	}
}

func TestQuantifierNominalDomainLimit(t *testing.T) {
	tc := New(object.NewEnvironment())
	domain := &ADTType{Name: "Domain"}
	definition := &object.ADTType{Name: domain.Name}
	tc.adtTypes[domain.Name] = definition
	const limit = 1 << 16
	// The cardinality check counts declared variants. Their names are
	// irrelevant here, so the boundary fixture shares one nullary definition.
	variant := &object.ADTVariantDef{Name: "Value"}
	definition.Variants = make([]*object.ADTVariantDef, limit+1)
	for i := range definition.Variants {
		definition.Variants[i] = variant
	}
	if reason := tc.QuantifierDomainReason(domain); !strings.Contains(reason, "more than 65536 values") {
		t.Fatalf("over limit: %q", reason)
	}
	definition.Variants = definition.Variants[:limit]
	if reason := tc.QuantifierDomainReason(domain); reason != "" {
		t.Fatalf("at limit: %s", reason)
	}
}

func TestQuantifierGeneralizationScope(t *testing.T) {
	tc := New(object.NewEnvironment())
	tc.env.SetType("outer", &BoolType{})
	for _, test := range []struct {
		source            string
		captures, updates bool
	}{
		{"forall (outer: Bool) { outer = true; outer }", false, false},
		{"forall (a: Bool) { exists (outer: Bool) { outer == a } }", false, false},
		{"exists (a: Bool) { a == outer }", true, false},
		{"exists (a: Bool) { outer = a; true }", true, true},
	} {
		expr := parseProgram("f: (): Bool = " + test.source).Statements[0].(*ast.FunctionStatement).Body
		fn := &ast.FunctionLiteral{Body: &ast.BlockStatement{Statements: []ast.Statement{&ast.ExpressionStatement{Expression: expr}}}}
		if got := functionCaptureFacts(fn, tc.env).Has(GeneralizationMutableAuthority); got != test.captures {
			t.Errorf("%s: captures = %v, want %v", test.source, got, test.captures)
		}
		if got := deriveGeneralizationFacts(&BoolType{}, expr, tc.env, tc).Has(GeneralizationEffectfulCapture); got != test.updates {
			t.Errorf("%s: updates = %v, want %v", test.source, got, test.updates)
		}
	}
}
