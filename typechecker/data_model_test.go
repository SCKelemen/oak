package typechecker

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/target"
)

// A checker made without sizes has the host target's data model, the one a
// build that names no target uses (docs/spec/90-backend.md §2a). It defaulted
// to a 64-bit `int`, which no target has.
func TestNewUsesTheHostDataModel(t *testing.T) {
	intBits, ptrBits := target.Host().DataModel()
	tc := New(object.NewEnvironment())
	if tc.GetIntSize() != intBits || tc.GetPtrSize() != ptrBits {
		t.Fatalf("New has int %d and ptr %d bits; the host target has %d and %d", tc.GetIntSize(), tc.GetPtrSize(), intBits, ptrBits)
	}
	last := uint64(1)<<(intBits-1) - 1
	for _, c := range []struct {
		value uint64
		fits  bool
	}{{last, true}, {last + 1, false}} {
		source := fmt.Sprintf("x: int = %d", c.value)
		tc := setupTypeChecker(source)
		tc.CheckProgram(parseProgram(source))
		errs := strings.Join(tc.Errors(), "\n")
		if c.fits && errs != "" {
			t.Errorf("%s: unexpected errors: %s", source, errs)
		}
		if !c.fits && !strings.Contains(errs, "does not fit in type int") {
			t.Errorf("%s: errors %q do not reject the literal", source, errs)
		}
	}
}

// A negated literal under a typed context is one constant of that type
// (docs/spec/25-type-inference.md §3a), and the negation is recorded at that
// type. A constructor checks its argument without a context first and then
// against the constructed type; the first check's `int` negation used to
// stay recorded, and the interpreter wrapped `i64(-5000000000)` to the width
// of `int`.
func TestNegatedLiteralUnderAConstructorIsRecordedAtItsType(t *testing.T) {
	for _, source := range []string{
		"x: i64 = i64(-5000000000)",
		"x: i64 = i64(-5000000000 + 1)",
		"x: i64 = i64(-(-5000000000))",
		"c: Bool = true\nx: i64 = i64(c ? -5000000000 | 5000000000)",
	} {
		for _, intSize := range []int{32, 64} {
			tc := setupTypeChecker(source)
			tc.SetIntSize(intSize)
			program := parseProgram(source)
			tc.CheckProgram(program)
			if errs := tc.Errors(); len(errs) != 0 {
				t.Fatalf("%s: unexpected errors: %v", source, errs)
			}
			negations := 0
			var walk func(ast.Expression)
			walk = func(expr ast.Expression) {
				switch e := expr.(type) {
				case *ast.PrefixExpression:
					negations++
					if width, recorded := tc.ArithmeticType(e.Token); !recorded || width != "i64" {
						t.Errorf("%s with a %d-bit int: the negation is recorded as %q (%v), want i64", source, intSize, width, recorded)
					}
					walk(e.Right)
				case *ast.InfixExpression:
					if width, recorded := tc.ArithmeticType(e.Token); !recorded || width != "i64" {
						t.Errorf("%s with a %d-bit int: %s is recorded as %q (%v), want i64", source, intSize, e.Operator, width, recorded)
					}
					walk(e.Left)
					walk(e.Right)
				case *ast.InvocationExpression:
					for _, arg := range e.Arguments {
						walk(arg)
					}
				case *ast.MatchExpression:
					for _, arm := range e.Arms {
						walk(arm.Body)
					}
				}
			}
			for _, stmt := range program.Statements {
				if decl, ok := stmt.(*ast.VariableDeclaration); ok {
					walk(decl.Value)
				}
			}
			if negations == 0 {
				t.Fatalf("%s: no negation found in the tree", source)
			}
		}
	}
}

// A binding inferred as the default `int` is recorded at the width of `int`
// under its declaration, which is where the interpreter reads the width it
// stores the value at (docs/spec/90-backend.md §2a). A binding the
// programmer typed, or one inferred at another type, has no such record.
func TestInferredIntBindingIsRecordedAtTheWidthOfInt(t *testing.T) {
	const source = "a := 5\nb := u64(5)\nc: int = 5\nd := a\ne: i64 = 5\nf := e"
	for _, intSize := range []int{32, 64} {
		tc := setupTypeChecker(source)
		tc.SetIntSize(intSize)
		program := parseProgram(source)
		tc.CheckProgram(program)
		if errs := tc.Errors(); len(errs) != 0 {
			t.Fatalf("unexpected errors: %v", errs)
		}
		want := map[string]string{"a": fmt.Sprintf("i%d", intSize), "d": fmt.Sprintf("i%d", intSize)}
		for _, stmt := range program.Statements {
			decl, ok := stmt.(*ast.VariableDeclaration)
			if !ok {
				t.Fatalf("%s is not a declaration", stmt)
			}
			width, recorded := tc.ArithmeticType(decl.Token)
			if expected, inferredInt := want[decl.Name.Value]; inferredInt != recorded || width != expected {
				t.Errorf("%s with a %d-bit int: recorded %q (%v), want %q (%v)", decl.Name.Value, intSize, width, recorded, expected, inferredInt)
			}
		}
	}
}
