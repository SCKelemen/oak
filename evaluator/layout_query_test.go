package evaluator

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
)

// layoutAnswers stands in for the checker: it answers a layout query by the
// spelling of the builtin's callee token.
type layoutAnswers map[string]uint32

func (a layoutAnswers) ArithmeticType(token.Token) (string, bool) { return "", false }

func (a layoutAnswers) VariantResolution(*ast.VariantExpression) (string, bool) { return "", false }

func (a layoutAnswers) LayoutValue(tok token.Token) (uint32, bool) {
	value, answered := a[tok.Literal]
	return value, answered
}

func evalWithLayout(input string, answers layoutAnswers) object.Object {
	program := parser.New(scanner.New(input)).ParseProgram()
	env := object.NewEnvironment()
	if answers != nil {
		env.SetCheckedTypes(answers)
	}
	return Eval(program, env)
}

// size_of, align_of and offset_of evaluate to the layout model's answers,
// installed with the checker (docs/spec/40-records.md section 6b). The
// checker has rewritten `size_of[T]()` to the plain call by the time the
// interpreter runs; offset_of's argument is a field name, which is never
// evaluated. The interpreter used to refuse all three, so no package that
// asked a layout question could be loaded.
func TestLayoutBuiltinsReadTheLayoutModel(t *testing.T) {
	answers := layoutAnswers{"size_of": 16, "offset_of": 4, "align_of": 8}
	testIntegerObj(t, evalWithLayout("size_of() + offset_of(tail)", answers), 20)
	// Inside a function the answers are read through the scope chain.
	testIntegerObj(t, evalWithLayout("probe: (): u32 = align_of() + size_of()\nprobe()", answers), 24)
}

// A query without an answer is an error that names the builtin: a program
// evaluated without its checker, or a type the layout model cannot place.
func TestLayoutBuiltinsWithoutAnAnswer(t *testing.T) {
	for name, answers := range map[string]layoutAnswers{
		"no checker installed":        nil,
		"the model declined the type": {"align_of": 8},
	} {
		result, isError := evalWithLayout("size_of()", answers).(*object.Error)
		if !isError || !strings.Contains(result.Message, "size_of has no answer in the interpreter") {
			t.Errorf("%s: want the size_of error, got %v", name, result)
		}
	}
}
