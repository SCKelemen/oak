package evaluator

import (
	"math"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
)

// narrowInferredInt gives a binding inferred as the default integer type
// (`x := 5`) the value an `int` of the target's data model holds
// (docs/spec/90-backend.md §2a): the value the lanes that build the program
// store. The checker records the width under the declaration's token
// (typechecker.recordInferredIntBinding) and does not reject an initializer
// outside the range, so `x := 3000000000` is negative here as it is in the
// built program. A value that every `int` holds needs no lookup.
func narrowInferredInt(val object.Object, vd *ast.VariableDeclaration, env *object.Environment) object.Object {
	integer, isInteger := val.(*object.Integer)
	if vd.Type != nil || !isInteger || integer.Value >= math.MinInt32 && integer.Value <= math.MaxInt32 {
		return val
	}
	width, _ := env.ArithmeticWidth(vd.Token)
	return wrapToWidth(val, width)
}
