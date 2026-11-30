package typechecker

import "github.com/SCKelemen/oak/ast"

// recordInferredIntBinding notes, under the declaration's own token, the
// width of a binding whose type is the default `int` of an integer literal
// with no context (`x := 5`; docs/spec/25-type-inference.md §3a). Every lane
// that builds the program stores such a binding in an `int` of the target's
// data model (docs/spec/90-backend.md §2a), and the checker does not reject
// an initializer outside that range, so the interpreter reads the record to
// store what the built program stores (evaluator.narrowInferredInt). A check
// of the same declaration at another type drops the record.
func (tc *TypeChecker) recordInferredIntBinding(stmt *ast.VariableDeclaration) {
	if stmt == nil || stmt.Name == nil || stmt.Type != nil {
		return
	}
	key := positionKey(stmt.Token)
	if scheme, ok := tc.env.Get(stmt.Name.Value); ok && scheme != nil {
		if prim, isPrimitive := scheme.Type.(*PrimitiveType); isPrimitive && prim.Name == "int" {
			if tc.arithmeticTypes == nil {
				tc.arithmeticTypes = make(map[tokenKey]string)
			}
			tc.arithmeticTypes[key] = tc.FixedWidthName("int")
			return
		}
	}
	delete(tc.arithmeticTypes, key)
}
