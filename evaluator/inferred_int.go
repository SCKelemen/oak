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
// (typechecker.recordInferredIntBinding). A value that every `int` holds
// needs no lookup.
//
// It was written when the checker did not reject an initializer outside
// the range (#904): `x := 3000000000` was accepted, every lane that built
// the program kept the low 32 bits, and this made the interpreter keep them
// too. The checker holds a literal that no context types to the range of
// `int` now (OAK-T1501, docs/spec/25-type-inference.md section 3a), and
// the operators of `int` wrap where they are evaluated, so no checked
// program is known to bring a value here that its `int` does not hold.
// What is left is the guard for one that would
// (docs/notes/library-language-requests-2026-11.md, D53).
func narrowInferredInt(val object.Object, vd *ast.VariableDeclaration, env *object.Environment) object.Object {
	integer, isInteger := val.(*object.Integer)
	if vd.Type != nil || !isInteger || integer.Value >= math.MinInt32 && integer.Value <= math.MaxInt32 {
		return val
	}
	width, _ := env.ArithmeticWidth(vd.Token)
	return wrapToWidth(val, width)
}
