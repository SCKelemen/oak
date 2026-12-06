package object_test

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/token"
)

// plainChecker is a checker that answers what SetCheckedTypes requires and
// nothing more.
type plainChecker struct{}

func (plainChecker) ArithmeticType(token.Token) (string, bool) { return "", false }

func (plainChecker) VariantResolution(*ast.VariantExpression) (string, bool) { return "", false }

// instanceChecker is a checker that specializes generic refinements: it
// names the instance an application was recorded as, by the application's
// spelling, and the base each declared refinement has.
type instanceChecker struct {
	plainChecker
	instances map[string]string
	bases     map[string]string
	asked     *int
}

func (c instanceChecker) RefinementApplicationName(application ast.Expression) (string, bool) {
	*c.asked++
	name, recorded := c.instances[application.String()]
	return name, recorded
}

func (c instanceChecker) Refinement(name string) (string, ast.Expression, bool) {
	base, declared := c.bases[name]
	return base, nil, declared
}

// application writes the type application `name[argument]`.
func application(name string, argument int64) ast.Expression {
	return &ast.IndexExpression{
		TypeForm: ast.IndexGenericType,
		Left:     &ast.Identifier{Value: name},
		Index:    &ast.IntegerLiteral{Token: token.Token{TokenKind: token.INT, Literal: "41"}, Value: argument},
	}
}

// The base of the instance the checker recorded for an application of a
// generic refinement is one of the answers SetCheckedTypes installs, read
// through the scope chain from wherever an evaluation stands. The
// interpreter makes the zero value of storage declared at `Under[41]` from
// it (evaluator/zero.go) and spells no instance name of its own.
func TestRefinementInstanceBaseIsTheCheckersAnswer(t *testing.T) {
	under := application("Under", 41)
	asked := 0
	checker := instanceChecker{
		instances: map[string]string{under.String(): "Under_41", "Lost[41]": "Lost_41"},
		bases:     map[string]string{"Under_41": "u64"},
		asked:     &asked,
	}

	root := object.NewEnvironment()
	if base, recorded := root.RefinementInstanceBase(under); recorded || base != "" {
		t.Errorf("without a checker the application has the base %q (%v)", base, recorded)
	}

	root.SetCheckedTypes(checker)
	inner := object.NewEnclosedEnvironment(object.NewEnclosedEnvironment(root))
	for name, scope := range map[string]*object.Environment{"the scope it was installed on": root, "a scope two calls in": inner} {
		if base, recorded := scope.RefinementInstanceBase(under); !recorded || base != "u64" {
			t.Errorf("from %s the application has the base %q (%v), want u64", name, base, recorded)
		}
	}
	if asked != 2 {
		t.Errorf("the checker was asked %d times for two questions", asked)
	}

	// An application the checker made no instance of, and an instance it
	// names without a declaration, have no base: nothing is made up.
	if base, recorded := inner.RefinementInstanceBase(application("Other", 41)); recorded || base != "" {
		t.Errorf("an application the checker did not record has the base %q (%v)", base, recorded)
	}
	if base, recorded := inner.RefinementInstanceBase(application("Lost", 41)); recorded || base != "" {
		t.Errorf("an instance without a declaration has the base %q (%v)", base, recorded)
	}

	// A checker that does not specialize refinements installs no answer,
	// and installing it takes away the one that was there.
	root.SetCheckedTypes(plainChecker{})
	if base, recorded := inner.RefinementInstanceBase(under); recorded || base != "" {
		t.Errorf("after a checker without the answer was installed the application has the base %q (%v)", base, recorded)
	}
}
