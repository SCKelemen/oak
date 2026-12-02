package typechecker

import (
	"fmt"

	"github.com/SCKelemen/oak/ast"
)

// A function declared with no parameter whose body is a function.
//
// `z: () -> u32 = f` is the declaration of a function z, as a name, a
// parameter list and a result always are, and its body `f`, a function, is
// not a u32 (docs/spec/10-syntax.md section 3). The grammar reads the same
// words as a binding of the function type `() -> u32`, and the
// specification gives them to the declaration, with parentheses for the
// binding: `z: (() -> u32) = f`. Whoever wrote the first may have meant the
// second, so the mismatch says how the second is written.

// helpFunctionTypeBinding adds that help to the mismatch just reported for
// stmt, a function whose body has the type body where result is declared,
// when the body is a function of no parameter that yields result.
func (tc *TypeChecker) helpFunctionTypeBinding(stmt *ast.FunctionStatement, body, result Type) {
	value, isFunction := body.(*FunctionType)
	if !isFunction || value.Variadic || len(value.Parameters) != 0 || value.ReturnType == nil || result == nil || !value.ReturnType.Equals(result) {
		return
	}
	if stmt == nil || stmt.Name == nil || stmt.Receiver != nil || len(stmt.TypeParams) != 0 || len(stmt.Parameters) != 0 {
		return
	}
	if _, block := stmt.Body.(*ast.BlockExpression); block {
		return
	}
	reported := tc.Diagnostics()
	if len(reported) == 0 {
		return
	}
	mismatch := reported[len(reported)-1]
	if mismatch.Code != CodeTypeMismatch {
		return
	}
	name := tc.SourceSpellingOfName(stmt.Name.Value)
	mismatch.AddHelp(fmt.Sprintf("a name, an empty parameter list and a result declare a function, and this declares %s; a binding that holds a function of that type is written with parentheses, `%s: (() -> %s) = ...` (docs/spec/10-syntax.md section 3)", name, name, result))
}
