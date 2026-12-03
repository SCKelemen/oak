package typechecker

import "github.com/SCKelemen/oak/ast"

// FunctionInstantiation reports the template a specialized function was
// instantiated from and its argument atoms, by the function's symbol
// (`f1_u64` is f1 at u64; an argument that is an instance of a generic
// declaration is the atom of its own symbol). Every specialization of a
// template shares the template's source positions, so a diagnostic about
// one of them has to say which it is, and spells it as the source applies
// the template: SourceSpellingOfName of the function's symbol
// (docs/spec/15-diagnostics.md section 4). ok is false for a function that
// is not a specialization.
func (tc *TypeChecker) FunctionInstantiation(symbol string) (Instantiation, bool) {
	if tc.functionInstantiations[symbol] == nil {
		return Instantiation{}, false
	}
	inst, known := tc.specializationNames[symbol]
	return inst, known
}

// InstantiatedFunction reports whether fn is the declaration the checker
// made for a specialization of a generic function: a function of the
// program, or one of the body its template is declared in
// (local_instances.go). Its syntax is a copy of the template's, and each
// token of it holds the place of the token it was copied from.
func (tc *TypeChecker) InstantiatedFunction(fn *ast.FunctionStatement) bool {
	return fn != nil && fn.Name != nil && tc.functionInstantiations[fn.Name.Value] == fn
}

// DeclaresTemplate reports whether fn is declared as a template: a generic
// function, or a function with an extensible-record parameter
// (docs/spec/20-types.md section 11.2, docs/spec/40-records.md section 15).
// A template is never checked or emitted as it is declared: each instance
// is a function of its own, which the checker makes and types. A template
// of the package is replaced by its instances when the program is checked.
// One declared inside a body stays in the body beside them
// (local_instances.go), so a stage that walks a checked body asks this of
// each function it meets there, and reads the instances and not the
// declaration.
func DeclaresTemplate(fn *ast.FunctionStatement) bool {
	return fn != nil && fn.Receiver == nil && (len(fn.TypeParams) != 0 || hasOpenRowParameters(fn))
}
