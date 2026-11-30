package typechecker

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
