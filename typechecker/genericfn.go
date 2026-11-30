package typechecker

// Generic function monomorphization (docs/spec/20-types.md §11.2): a
// declaration with type parameters (max[T]: (a: T, b: T): T = ...) is a
// TEMPLATE, never checked or emitted generically. Each call site infers
// type bindings from its argument types (or supplies them explicitly:
// max[u32](x, y)), the body is specialized through the single
// substitution authority (SubstituteTypeAST, the Oak.Monomorphization
// transliteration ADT payloads use), and the SPECIALIZED declaration is
// typechecked per instantiation and appended to the program before the
// borrow checker, discipline analysis, lowering, and codegen run — every
// safety gate sees only ordinary functions, and runs on every
// instantiation. Call sites are rewritten to the mangled name (oak_max_u32
// after the backend prefix). Anything unsubstitutable or uninferable
// fails closed with a diagnostic, never a guess.

import (
	"reflect"
	"slices"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// stampSemanticContext walks a freshly substituted declaration and sets
// SemanticContext on every token it contains — the clone is private to
// this instantiation, so the walk never touches the template.
func stampSemanticContext(value reflect.Value, context string) {
	switch value.Kind() {
	case reflect.Ptr, reflect.Interface:
		if value.IsNil() {
			return
		}
		stampSemanticContext(value.Elem(), context)
	case reflect.Struct:
		if value.Type() == reflect.TypeOf(token.Token{}) {
			if value.CanSet() {
				field := value.FieldByName("SemanticContext")
				// A package-stamped token keeps its package prefix so the
				// module system can still tell which package the syntax
				// belongs to (opaque-type projection, typechecker/modules.go).
				if existing := field.String(); existing != "" && existing != context && !strings.Contains(existing, "|") {
					field.SetString(existing + "|" + context)
				} else {
					field.SetString(context)
				}
			}
			return
		}
		for i := 0; i < value.NumField(); i++ {
			field := value.Field(i)
			if field.CanSet() || field.Kind() == reflect.Ptr || field.Kind() == reflect.Interface || field.Kind() == reflect.Slice {
				stampSemanticContext(field, context)
			}
		}
	case reflect.Slice:
		for i := 0; i < value.Len(); i++ {
			stampSemanticContext(value.Index(i), context)
		}
	case reflect.Map:
		for _, key := range value.MapKeys() {
			stampSemanticContext(value.MapIndex(key), context)
		}
	}
}

// registerFunctionTemplate notes a generic function declaration and keeps
// it out of the ordinary checking path.
func (tc *TypeChecker) registerFunctionTemplate(stmt *ast.FunctionStatement) {
	if tc.functionTemplates == nil {
		tc.functionTemplates = make(map[string]*ast.FunctionStatement)
	}
	tc.functionTemplates[stmt.Name.Value] = stmt
	tc.predeclareFunctionSignature(stmt)
	if scheme, ok := tc.env.Get(stmt.Name.Value); ok && scheme != nil {
		factsEnv := NewEnclosedTypeEnvironment(tc.env)
		if signature, ok := scheme.Type.(*FunctionType); ok && len(signature.Parameters) == len(stmt.Parameters) {
			for i, parameter := range stmt.Parameters {
				factsEnv.SetType(parameter.Name.Value, signature.Parameters[i])
			}
		}
		facts := functionStatementCaptureFacts(stmt, factsEnv)
		facts.Barriers |= scheme.GeneralizationBarriers
		// Callers still see every barrier (facts, recorded below); what
		// fixes a package-level template's own parameters is narrower
		// (resolveTemplateBarriers). A template the forward pass did not
		// analyze keeps every barrier.
		blocking := facts
		if barriers, analyzed := tc.templateBarriers[stmt.Name.Value]; analyzed && tc.globalEnv != nil && tc.env == tc.globalEnv {
			blocking = GeneralizationFacts{Barriers: barriers}
		}
		if !blocking.Safe() && len(scheme.TypeVars) > 0 {
			scheme = makeMonomorphicScheme(scheme.Type, scheme.Constraints)
		}
		scheme.GeneralizationBarriers = facts.Barriers
		tc.env.Set(stmt.Name.Value, scheme)
	}
}

// IsFunctionTemplate reports whether name is a registered generic function.
func (tc *TypeChecker) IsFunctionTemplate(name string) bool {
	_, ok := tc.functionTemplates[name]
	return ok
}

// resolveGenericInvocation recognizes and monomorphizes a call to a generic
// function. Reports (type, true) when the invocation was a generic call
// (even on error, so the caller does not double-diagnose).
func (tc *TypeChecker) resolveGenericInvocation(expr *ast.InvocationExpression) (Type, bool) {
	// Explicit instantiation: max[u32](x, y).
	if indexExpr, isIndex := expr.Function.(*ast.IndexExpression); isIndex && !indexExpr.Dot {
		name, argExprs, ok := lenientFlattenApplication(indexExpr)
		if !ok || len(argExprs) == 0 {
			return nil, false
		}
		template, isTemplate := tc.functionTemplates[name]
		if !isTemplate || typeParamsConstrained(template.TypeParams) {
			return nil, false
		}
		if len(argExprs) != len(template.TypeParams) {
			tc.addError(expr, "%s takes %d type arguments, got %d", name, len(template.TypeParams), len(argExprs))
			return nil, true
		}
		args := make([]Type, 0, len(argExprs))
		for _, argExpr := range argExprs {
			argType := tc.parseTypeExpression(argExpr)
			if argType == nil {
				tc.addError(expr, "%s: cannot resolve type argument", name)
				return nil, true
			}
			args = append(args, argType)
		}
		if !tc.checkConstArguments(expr, template, args) {
			return nil, true
		}
		return tc.invokeInstantiated(expr, template, args), true
	}

	ident, isIdent := expr.Function.(*ast.Identifier)
	if !isIdent {
		return nil, false
	}
	template, isTemplate := tc.functionTemplates[ident.Value]
	if !isTemplate || typeParamsConstrained(template.TypeParams) {
		return nil, false
	}

	// Inference: match each argument's checked type against the parameter's
	// type expression; a bare type-parameter position binds directly.
	if len(expr.Arguments) != len(template.Parameters) {
		tc.addCodedError(expr, CodeArgumentCount, "%s expects %d arguments, got %d", ident.Value, len(template.Parameters), len(expr.Arguments))
		return nil, true
	}
	paramSet := make(map[string]bool, len(template.TypeParams))
	for _, tp := range template.TypeParams {
		paramSet[tp.Name.Value] = true
	}
	bindings := make(map[string]Type)
	// First infer from ordinary arguments. A field accessor has no concrete
	// input type on its own, so it is resolved in the second pass after the
	// value/container arguments have established the record type.
	for i, param := range template.Parameters {
		if _, accessor := expr.Arguments[i].(*ast.FieldAccessorExpression); accessor {
			continue
		}
		argType := tc.checkExpression(expr.Arguments[i])
		if argType == nil {
			return nil, true
		}
		if !tc.bindTypeParams(param.Type, argType, paramSet, bindings, expr, i+1) {
			return nil, true
		}
	}
	for i, param := range template.Parameters {
		accessor, ok := expr.Arguments[i].(*ast.FieldAccessorExpression)
		if !ok {
			continue
		}
		if !tc.bindFieldAccessorTypeParams(param.Type, accessor, paramSet, bindings, expr, i+1) {
			return nil, true
		}
	}
	args := make([]Type, 0, len(template.TypeParams))
	for _, tp := range template.TypeParams {
		bound, ok := bindings[tp.Name.Value]
		if !ok {
			tc.addError(expr, "cannot infer type parameter %s of %s from the arguments; instantiate explicitly: %s[T](...)", tp.Name.Value, ident.Value, ident.Value)
			return nil, true
		}
		args = append(args, bound)
	}
	if !tc.checkConstArguments(expr, template, args) {
		return nil, true
	}
	return tc.invokeInstantiated(expr, template, args), true
}

// bindFieldAccessorTypeParams relates .field to a generic unary function
// parameter (T) -> U. Bindings learned from other arguments resolve T to a
// concrete record; the selected field then binds U. This makes calls such
// as project(.name, person) independent of argument order.
func (tc *TypeChecker) bindFieldAccessorTypeParams(paramType ast.Expression, accessor *ast.FieldAccessorExpression, paramSet map[string]bool, bindings map[string]Type, at ast.Node, argPosition int) bool {
	fn, ok := paramType.(*ast.FunctionTypeExpression)
	if !ok || len(fn.Parameters) != 1 || fn.Return == nil {
		tc.addError(at, "argument %d: field accessor .%s requires a unary function parameter", argPosition, accessor.Field.Value)
		return false
	}
	spellings := make(map[string]ast.Expression, len(bindings))
	for name, bound := range bindings {
		spelling, ok := tc.argumentSpelling(bound)
		if !ok {
			tc.addError(at, "argument %d: cannot specialize field accessor .%s for %s", argPosition, accessor.Field.Value, bound)
			return false
		}
		spellings[name] = spelling
	}
	inputExpr, ok := SubstituteTypeAST(fn.Parameters[0], spellings)
	if !ok {
		return false
	}
	inputType := tc.parseTypeExpression(inputExpr)
	record, ok := inputType.(*RecordType)
	if !ok || record.Name == "" || !record.Struct {
		tc.addError(at, "argument %d: cannot infer a concrete record input for .%s", argPosition, accessor.Field.Value)
		return false
	}
	fieldType, found := record.Fields[accessor.Field.Value]
	if !found {
		tc.addCodedError(at, CodeUnknownField, "argument %d: field %s not found in record type %s", argPosition, accessor.Field.Value, record)
		return false
	}
	return tc.bindTypeParams(fn.Return, fieldType, paramSet, bindings, at, argPosition)
}

// bindTypeParams walks a parameter's type expression beside the concrete
// argument type, binding bare type-parameter positions. Conflicting
// bindings are errors; positions the walk cannot relate contribute nothing
// (the per-instantiation body check catches any residual mismatch).
func (tc *TypeChecker) bindTypeParams(paramType ast.Expression, argType Type, paramSet map[string]bool, bindings map[string]Type, at ast.Node, argPosition int) bool {
	switch t := paramType.(type) {
	case *ast.Identifier:
		if !paramSet[t.Value] {
			return true
		}
		if existing, bound := bindings[t.Value]; bound {
			if !existing.Equals(argType) {
				tc.addError(at, "argument %d: type parameter %s bound to both %s and %s", argPosition, t.Value, existing, argType)
				return false
			}
			return true
		}
		bindings[t.Value] = argType
		return true
	case *ast.IndexExpression:
		bind := func(name string, typ Type) bool {
			if existing, bound := bindings[name]; bound {
				if !existing.Equals(typ) {
					tc.addError(at, "argument %d: type parameter %s bound to both %s and %s", argPosition, name, existing, typ)
					return false
				}
				return true
			}
			bindings[name] = typ
			return true
		}
		// [N]T / []T: descend into the element against the argument's
		// element type; an owned array's static length binds a const
		// parameter in the length position.
		if arr, isArr := argType.(*ArrayType); isArr {
			if idx, isIdent := t.Index.(*ast.Identifier); isIdent && paramSet[idx.Value] &&
				arr.Length >= 0 && !arr.IsSlice && !arr.IsSpan {
				if !bind(idx.Value, &ConstIntType{Value: arr.Length}) {
					return false
				}
			}
			// An arithmetic length ([M*K]T) binds nothing: its parameters
			// come from a plain position or an explicit argument, and the
			// folded length is checked against the argument afterwards.
			return tc.bindTypeParams(t.Left, arr.ElementType, paramSet, bindings, at, argPosition)
		}
		// Ring[T, N] against a record instantiation Ring_u8_8: recover the
		// arguments positionally from the recorded instantiation. They are
		// the types the instance was built from, never its name atoms read
		// back as identifiers: the atom of a nested instance (Box_u8 inside
		// Box[Box[u8]]) is a symbol, and an identifier spelled like it names
		// a different type (docs/spec/20-types.md §11.2).
		if rec, isRec := argType.(*RecordType); isRec {
			name, argExprs, ok := lenientFlattenApplication(t)
			inst, known := tc.recordInstantiationArgs[rec.Name]
			if ok && known {
				// A region record's region parameters were erased before
				// its instantiation was named (regions.go), so Mat[R, N, K]
				// against Mat_2_3 recovers N and K from the positions that
				// remain (docs/spec/56-kernels.md section 8b).
				if info := tc.regions(); info != nil {
					if regionRec, isRegionRecord := info.records[name]; isRegionRecord && len(argExprs) == len(inst.Args)+len(regionRec.Positions) {
						erased := map[int]bool{}
						for _, position := range regionRec.Positions {
							erased[position] = true
						}
						kept := make([]ast.Expression, 0, len(inst.Args))
						for i, argExpr := range argExprs {
							if !erased[i] {
								kept = append(kept, argExpr)
							}
						}
						argExprs = kept
					}
				}
			}
			if !ok || !known || inst.Template != name || len(inst.Args) != len(argExprs) {
				return true
			}
			for i, argExpr := range argExprs {
				ident, isIdent := argExpr.(*ast.Identifier)
				if !isIdent || !paramSet[ident.Value] || inst.Args[i] == nil {
					continue
				}
				if !bind(ident.Value, inst.Args[i]) {
					return false
				}
			}
		}
		return true
	case *ast.FunctionTypeExpression:
		fn, ok := argType.(*FunctionType)
		if !ok || len(t.Parameters) != len(fn.Parameters) {
			return true
		}
		for i := range t.Parameters {
			if !tc.bindTypeParams(t.Parameters[i], fn.Parameters[i], paramSet, bindings, at, argPosition) {
				return false
			}
		}
		return tc.bindTypeParams(t.Return, fn.ReturnType, paramSet, bindings, at, argPosition)
	}
	return true
}

// checkConstArguments validates type arguments against the template's
// parameter kinds: a const parameter takes an integer constant within its
// declared kind, a type parameter takes a type.
func (tc *TypeChecker) checkConstArguments(expr *ast.InvocationExpression, template *ast.FunctionStatement, args []Type) bool {
	if len(args) != len(template.TypeParams) {
		return true // arity is reported by the caller
	}
	for i, param := range template.TypeParams {
		constant, isConst := args[i].(*ConstIntType)
		if isConstParameter(param) {
			kind := constParameterKind(param)
			if !isConst {
				tc.addError(expr, "%s: const parameter %s takes an integer constant of kind %s, got type %s", template.Name.Value, param.Name.Value, kind, args[i])
				return false
			}
			if !tc.literalFitsInType(constant.Value, kind) {
				tc.addCodedError(expr, CodeLiteralRange, "%s: literal %d does not fit in type %s (const parameter %s)", template.Name.Value, constant.Value, kind, param.Name.Value)
				return false
			}
			continue
		}
		if isConst {
			tc.addError(expr, "%s: type parameter %s takes a type, got constant %d", template.Name.Value, param.Name.Value, constant.Value)
			return false
		}
	}
	return true
}

// invokeInstantiated monomorphizes the template for the given arguments,
// rewrites the call site to the mangled name, and returns the call's type.
func (tc *TypeChecker) invokeInstantiated(expr *ast.InvocationExpression, template *ast.FunctionStatement, args []Type) Type {
	// A template and all of its specializations share the original binding's
	// authority restriction. Stage equations in the enclosing call transaction.
	if scheme, found := tc.env.Get(template.Name.Value); found && scheme.Monomorphic != nil {
		bindings := make(Substitution)
		for i, parameter := range template.TypeParams {
			// A const parameter is an integer, not an authority-bearing type:
			// instantiating at 3 and at 4 in one scope is ordinary reuse.
			if isConstParameter(parameter) {
				continue
			}
			for _, variable := range typeVarsIn(scheme.Type) {
				if variable.Name != parameter.Name.Value {
					continue
				}
				expected := tc.applyPendingMonomorphic(bindings.Apply(variable))
				equation := NewUnifier().Unify(expected, args[i])
				if equation == nil {
					tc.addError(expr, "%s cannot reuse authority at incompatible type %s (previously %s)", template.Name.Value, args[i], expected)
					return nil
				}
				bindings = bindings.Compose(equation)
			}
		}
		tc.stageMonomorphicBindings(bindings)
	}
	if !tc.validateTemplateRowArguments(expr, template, args) {
		return nil
	}
	// A type argument becomes the type of what the function declares with
	// it (docs/spec/20-types.md section 3.2).
	for index, arg := range args {
		if !tc.requireFunctionTypeArgument(expr, template.Name.Value, index, arg) {
			return nil
		}
	}
	mangled, ok := tc.instantiateFunctionTemplate(template, args)
	if !ok {
		tc.addError(expr, "cannot instantiate %s: type arguments must be mangleable concrete types", template.Name.Value)
		return nil
	}
	// Rewrite the call site: downstream stages see an ordinary call.
	expr.Function = &ast.Identifier{Token: template.Name.Token, Value: mangled}
	// Type the rewritten call through the ordinary path (checks argument
	// assignability against the specialized signature).
	return tc.checkInvocationExpression(expr)
}

// instantiateFunctionTemplate builds (or reuses) one specialization. The
// cache is registered before the body is checked, so recursive generic
// functions terminate.
func (tc *TypeChecker) instantiateFunctionTemplate(template *ast.FunctionStatement, args []Type) (string, bool) {
	if len(args) != len(template.TypeParams) {
		return "", false
	}
	atoms := make([]string, 0, len(args))
	for _, arg := range args {
		atom, ok := tc.argumentAtom(arg, true)
		if !ok {
			return "", false
		}
		atoms = append(atoms, atom)
	}
	inst := Instantiation{ADT: template.Name.Value, Args: atoms}
	short := inst.MangledName()
	// A source declaration that owns the short spelling (law_idem_u64 beside
	// law_idem[T] at u64) leaves this instantiation the generated spelling,
	// as a type specialization takes it (chooseName).
	_, reserved := tc.specializationReserved[short]
	mangled, allocated := inst.chooseName(short, tc.specializationNames, reserved)
	if mangled == "" {
		return "", false
	}
	if tc.functionInstantiations[mangled] != nil {
		return mangled, true
	}
	if tc.instantiationDepth >= maxFunctionInstantiationDepth {
		tc.addError(template, "generic instantiation depth limit (%d) exceeded while instantiating %s (polymorphic recursion is not supported)", maxFunctionInstantiationDepth, template.Name.Value)
		return "", false
	}
	if len(tc.functionInstantiationOrder) >= maxFunctionInstantiations {
		tc.addError(template, "generic instantiation limit (%d) exceeded while instantiating %s", maxFunctionInstantiations, template.Name.Value)
		return "", false
	}
	// The mangled name must be free: a user declaration spelled like an
	// instantiation (identity_i32) would silently merge with it in C.
	if tc.globalEnv != nil {
		if _, taken := tc.globalEnv.Get(mangled); taken {
			return "", false
		}
	}

	bindings := make(map[string]ast.Expression, len(args))
	for i, tp := range template.TypeParams {
		spelling, ok := tc.argumentSpelling(args[i])
		if !ok {
			return "", false
		}
		bindings[tp.Name.Value] = spelling
	}

	specialized, ok := substituteFunctionAST(template, bindings, mangled)
	if !ok {
		return "", false
	}
	// A refinement applied to a const parameter (IrqId[N]) is now an
	// application to a literal: specialize it before the clone is checked
	// (typechecker/refinement_templates.go).
	if tc.refinementTemplateSet != nil {
		tc.rewriteRefinementApplications(reflect.ValueOf(specialized), tc.refinementTemplateSet)
	}
	// Every instantiation shares the template's source positions; the
	// position-keyed resolution records (variants, matches, shift widths)
	// disambiguate through the token's SemanticContext, stamped with the
	// instantiation's name (the stdlib stamps "std" the same way).
	stampSemanticContext(reflect.ValueOf(specialized), mangled)
	if tc.functionInstantiations == nil {
		tc.functionInstantiations = make(map[string]*ast.FunctionStatement)
	}
	tc.functionInstantiations[mangled] = specialized
	if !allocated {
		tc.registerSpecialization(mangled, inst)
	}
	tc.functionInstantiationOrder = append(tc.functionInstantiationOrder, mangled)
	tc.copyRegionSignature(template.Name.Value, mangled)

	// The specialized declaration is an ordinary function checked in the
	// GLOBAL scope (templates are top-level; a caller's locals must not
	// leak into the instantiation): predeclare its signature (recursion)
	// and check its body with concrete types.
	callerEnv := tc.env
	if tc.globalEnv != nil {
		tc.env = tc.globalEnv
	}
	wasSpecializing := tc.checkingSpecialization
	tc.checkingSpecialization = true
	tc.instantiationDepth++
	tc.predeclareFunctionSignature(specialized)
	tc.checkFunctionStatement(specialized)
	tc.instantiationDepth--
	tc.checkingSpecialization = wasSpecializing
	tc.env = callerEnv
	return mangled, true
}

// InstantiatedFunctions returns the specialized declarations in creation
// order, for the program rewrite at the end of CheckProgram.
func (tc *TypeChecker) InstantiatedFunctions() []*ast.FunctionStatement {
	decls := make([]*ast.FunctionStatement, 0, len(tc.functionInstantiationOrder))
	for _, mangled := range tc.functionInstantiationOrder {
		decls = append(decls, tc.functionInstantiations[mangled])
	}
	return decls
}

// The copy a specialization is made from (docs/spec/20-types.md §11.2).
//
// An instance is the template's syntax with every type parameter replaced,
// and nothing else may differ between a generic function and the same
// function written at the concrete type. Three things keep it so, and
// TestSpecializationCopy* holds each node kind to them by reflection:
//
//   - The copy is complete. Every node is copied whole (`clone := *node`),
//     so the instance carries each field the node has, whether or not this
//     file names it: a mark the parser left on a statement (the discard of
//     `_ = e`, the order of a block, where its deferred statements begin,
//     what the return lowering generated and why) is the statement's
//     meaning, and a copy that names its fields one by one loses the next
//     one that is added.
//   - The copy is private. Every field that holds syntax is rebuilt, so the
//     instance shares no node with the template or with another instance.
//     The tokens of an instance are stamped with its name, and a node two
//     instances share is stamped for the last one: a diagnostic there loses
//     its file, and a declaration is judged in the wrong package.
//   - The copy is substituted. A field that can name a type is rebuilt
//     through the substitution, in a type position (substituteType) and
//     where the syntax holds the type by name (substituteTypeName).
//
// A field a later pass writes (the checker's resolution of a call, the
// borrow checker's frame fact) is carried like any other: it is empty on a
// template that pass has not seen, and the pass writes it again on the
// instance. Unknown node kinds fail closed: a construct the walk does not
// cover is a diagnosed non-instantiation, never a silently unsubstituted
// body.

// substituteFunctionAST clones the template with every type spelling
// substituted: parameter types, return type, variable-declaration
// annotations, and generic applications inside the body.
//
// The declaration is the one node that is not copied whole, because an
// instance is not the declaration the template is: it has no type
// parameters and another name, and what the template declares about itself
// beyond its signature, body and effects is not the instance's
// (specializedDeclarationFields in the test lists each field and why).
func substituteFunctionAST(template *ast.FunctionStatement, bindings map[string]ast.Expression, mangled string) (*ast.FunctionStatement, bool) {
	// The effect clauses are the declaration's, so every instantiation
	// declares and forbids what the generic function does
	// (docs/spec/60-effects-allocation.md section 2). Each gets its own
	// copy: an instantiation's tokens are stamped with its name, and a
	// clause shared between instantiations ends up stamped for the last one
	// only, which loses the file of a diagnostic reported at the clause.
	specialized := &ast.FunctionStatement{
		Token:           template.Token,
		EndToken:        template.EndToken,
		Name:            &ast.Identifier{Token: template.Name.Token, Value: mangled},
		Effects:         cloneEffectNames(template.Effects),
		EffectsDeclared: template.EffectsDeclared,
		Forbids:         cloneEffectNames(template.Forbids),
	}
	for _, param := range template.Parameters {
		if param.Name != nil {
			if _, shadows := bindings[param.Name.Value]; shadows {
				return nil, false
			}
		}
		paramType, ok := substituteType(param.Type, bindings)
		if !ok {
			return nil, false
		}
		clone := *param
		clone.Name = cloneIdentifier(param.Name)
		clone.Type = paramType
		specialized.Parameters = append(specialized.Parameters, &clone)
	}
	returnType, ok := substituteType(template.ReturnType, bindings)
	if !ok {
		return nil, false
	}
	specialized.ReturnType = returnType
	body, ok := substituteExpr(template.Body, bindings)
	if !ok {
		return nil, false
	}
	specialized.Body = body
	return specialized, true
}

// cloneEffectNames copies an effect clause for one instantiation. A clause
// that is absent stays absent (nil), which an empty one is not.
func cloneEffectNames(names []*ast.EffectName) []*ast.EffectName {
	if names == nil {
		return nil
	}
	clones := make([]*ast.EffectName, len(names))
	for i, name := range names {
		clone := *name
		clones[i] = &clone
	}
	return clones
}

// cloneIdentifier copies a name the substitution leaves as it is: what a
// declaration binds, a field, a variant.
func cloneIdentifier(name *ast.Identifier) *ast.Identifier {
	if name == nil {
		return nil
	}
	clone := *name
	return &clone
}

// substituteTypeName rebuilds an identifier that names a type where the
// syntax holds the type by name and not as a type expression: the
// constructor of a record literal (`T { ... }`), the type of a variant.
// A type parameter there takes the name of its argument and keeps its own
// position. An argument the source writes as an application (Box[u8]) has
// no spelling in that place, and the instantiation fails closed.
func substituteTypeName(name *ast.Identifier, bindings map[string]ast.Expression) (*ast.Identifier, bool) {
	if name == nil {
		return nil, true
	}
	clone := *name
	if replacement, bound := bindings[name.Value]; bound {
		argument, isName := replacement.(*ast.Identifier)
		if !isName {
			return nil, false
		}
		clone.Value = argument.Value
	}
	return &clone, true
}

// substituteType substitutes a type expression of the template: the type
// of a parameter, a result, a declaration, a typed array literal, a
// binding a `try` declared. SubstituteTypeAST is the substitution. What it
// returns shares the template's leaves and puts the argument's spelling,
// which has no position, where a type parameter stood, so the instance
// takes a copy of its own in which every token stands where the type was
// written (ownedType).
func substituteType(expr ast.Expression, bindings map[string]ast.Expression) (ast.Expression, bool) {
	substituted, ok := SubstituteTypeAST(expr, bindings)
	if !ok {
		return nil, false
	}
	return ownedType(substituted, typeExpressionToken(expr))
}

// ownedType copies a substituted type expression for one instantiation. A
// token a compiler pass built has no line; it takes the position and the
// context of the nearest source token around it, which is the type
// parameter's own when the whole type was one, so a diagnostic about the
// type names a place and the file it is in, as it does for the same
// function written at that type.
func ownedType(expr ast.Expression, at token.Token) (ast.Expression, bool) {
	if value := reflect.ValueOf(expr); !value.IsValid() || value.Kind() == reflect.Pointer && value.IsNil() {
		return expr, true
	}
	switch t := expr.(type) {
	case *ast.Identifier:
		clone := *t
		clone.Token = positionedToken(t.Token, at)
		return &clone, true
	case *ast.IntegerLiteral:
		clone := *t
		clone.Token = positionedToken(t.Token, at)
		return &clone, true
	case *ast.IndexExpression:
		clone := *t
		clone.Token = positionedToken(t.Token, at)
		left, okLeft := ownedType(t.Left, clone.Token)
		index, okIndex := ownedType(t.Index, clone.Token)
		if !okLeft || !okIndex {
			return nil, false
		}
		clone.Left, clone.Index = left, index
		return &clone, true
	case *ast.InfixExpression:
		clone := *t
		clone.Token = positionedToken(t.Token, at)
		left, okLeft := ownedType(t.Left, clone.Token)
		right, okRight := ownedType(t.Right, clone.Token)
		if !okLeft || !okRight {
			return nil, false
		}
		clone.Left, clone.Right = left, right
		return &clone, true
	case *ast.FunctionTypeExpression:
		clone := *t
		clone.Token = positionedToken(t.Token, at)
		clone.Effects = cloneEffectNames(t.Effects)
		if t.Parameters != nil {
			clone.Parameters = make([]ast.Expression, 0, len(t.Parameters))
		}
		for _, parameter := range t.Parameters {
			owned, ok := ownedType(parameter, clone.Token)
			if !ok {
				return nil, false
			}
			clone.Parameters = append(clone.Parameters, owned)
		}
		result, ok := ownedType(t.Return, clone.Token)
		if !ok {
			return nil, false
		}
		clone.Return = result
		return &clone, true
	}
	// SubstituteTypeAST returns no other kind.
	return nil, false
}

// typeExpressionToken is the token a type expression is positioned by.
func typeExpressionToken(expr ast.Expression) token.Token {
	if function, isFunction := expr.(*ast.FunctionTypeExpression); isFunction && function != nil {
		return function.Token
	}
	tok, _ := ast.ExpressionToken(expr)
	return tok
}

// positionedToken gives a token without a line the place of at, and a
// token without a context, which a compiler pass built as well, the
// package and file of at.
func positionedToken(tok, at token.Token) token.Token {
	if tok.SemanticContext == "" {
		tok.SemanticContext = at.SemanticContext
	}
	if tok.Line > 0 || at.Line <= 0 {
		return tok
	}
	tok.Line, tok.Column = at.Line, at.Column
	tok.EndLine, tok.EndColumn = at.EndLine, at.EndColumn
	tok.ByteStart, tok.ByteEnd = at.ByteStart, at.ByteEnd
	return tok
}

func substituteStmt(stmt ast.Statement, bindings map[string]ast.Expression) (ast.Statement, bool) {
	switch s := stmt.(type) {
	case nil:
		return nil, true
	case *ast.VariableDeclaration:
		// A local named like a type parameter would be rewritten by the
		// identifier substitution: fail closed rather than mis-instantiate.
		if s.Name != nil {
			if _, shadows := bindings[s.Name.Value]; shadows {
				return nil, false
			}
		}
		declType, ok := substituteType(s.Type, bindings)
		if !ok {
			return nil, false
		}
		value, ok := substituteExpr(s.Value, bindings)
		if !ok {
			return nil, false
		}
		returnField, ok := substituteReturnField(s.ReturnField, bindings)
		if !ok {
			return nil, false
		}
		clone := *s
		clone.Name, clone.Type, clone.Value, clone.ReturnField = cloneIdentifier(s.Name), declType, value, returnField
		if s.Measured != nil {
			measured := *s.Measured
			clone.Measured = &measured
		}
		return &clone, true
	case *ast.AssignmentStatement:
		value, ok := substituteExpr(s.Value, bindings)
		if !ok {
			return nil, false
		}
		clone := *s
		clone.Name, clone.Value = cloneIdentifier(s.Name), value
		return &clone, true
	case *ast.IndexAssignmentStatement:
		target, ok := substituteExpr(s.Target, bindings)
		if !ok {
			return nil, false
		}
		targetIndex, isIndex := target.(*ast.IndexExpression)
		if !isIndex {
			return nil, false
		}
		value, ok := substituteExpr(s.Value, bindings)
		if !ok {
			return nil, false
		}
		clone := *s
		clone.Target, clone.Value = targetIndex, value
		return &clone, true
	case *ast.ExpressionStatement:
		value, ok := substituteExpr(s.Expression, bindings)
		if !ok {
			return nil, false
		}
		clone := *s
		clone.Expression = value
		return &clone, true
	case *ast.WhileStatement:
		condition, ok := substituteExpr(s.Condition, bindings)
		if !ok {
			return nil, false
		}
		body, ok := substituteBlock(s.Body, bindings)
		if !ok {
			return nil, false
		}
		clone := *s
		clone.Condition, clone.Body = condition, body
		return &clone, true
	case *ast.UnsafeBlock:
		body, ok := substituteBlock(s.Body, bindings)
		if !ok {
			return nil, false
		}
		clone := *s
		clone.Body = body
		return &clone, true
	case *ast.BlockStatement:
		return substituteBlockAsStmt(s, bindings)
	case *ast.BreakStatement:
		// Nothing to substitute; a break inside a generic body is ordinary.
		clone := *s
		return &clone, true
	case *ast.DeferStatement:
		body, ok := substituteStmt(s.Body, bindings)
		if !ok {
			return nil, false
		}
		clone := *s
		clone.Body = body
		return &clone, true
	}
	return nil, false
}

// substituteReturnField copies what the return lowering recorded about a
// field it moved into a binding of its own (parser/return_record.go): the
// record's constructor and the annotation that typed the literal are types,
// and name a type parameter when the literal did.
func substituteReturnField(field *ast.ReturnFieldContext, bindings map[string]ast.Expression) (*ast.ReturnFieldContext, bool) {
	if field == nil {
		return nil, true
	}
	constructor, ok := substituteTypeName(field.Constructor, bindings)
	if !ok {
		return nil, false
	}
	annotation, ok := substituteType(field.Annotation, bindings)
	if !ok {
		return nil, false
	}
	clone := *field
	clone.Constructor, clone.Annotation, clone.Binding = constructor, annotation, cloneIdentifier(field.Binding)
	return &clone, true
}

func substituteBlockAsStmt(block *ast.BlockStatement, bindings map[string]ast.Expression) (ast.Statement, bool) {
	substituted, ok := substituteBlock(block, bindings)
	if !ok {
		return nil, false
	}
	return substituted, true
}

func substituteBlock(block *ast.BlockStatement, bindings map[string]ast.Expression) (*ast.BlockStatement, bool) {
	if block == nil {
		return nil, true
	}
	// The block's order and the place its deferred statements begin are
	// the parser's record of `order left { }` and of `defer`
	// (docs/spec/55-parallelism.md section 4, 10-syntax.md section 4b).
	out := *block
	out.DeferredAt = slices.Clone(block.DeferredAt)
	out.Statements = nil
	if block.Statements != nil {
		out.Statements = make([]ast.Statement, 0, len(block.Statements))
	}
	for _, stmt := range block.Statements {
		substituted, ok := substituteStmt(stmt, bindings)
		if !ok {
			return nil, false
		}
		out.Statements = append(out.Statements, substituted)
	}
	return &out, true
}

// substitutePattern copies the pattern of a match arm. A pattern names a
// type where it is written `Type.Variant`, and in the binding a `try`
// declared with an annotation (compiler/try.go).
func substitutePattern(pattern ast.Pattern, bindings map[string]ast.Expression) (ast.Pattern, bool) {
	switch p := pattern.(type) {
	case nil:
		return nil, true
	case *ast.WildcardPattern:
		clone := *p
		return &clone, true
	case *ast.BindingPattern:
		ascribed, ok := substituteType(p.Ascribed, bindings)
		if !ok {
			return nil, false
		}
		clone := *p
		clone.Name, clone.Ascribed = cloneIdentifier(p.Name), ascribed
		return &clone, true
	case *ast.LiteralPattern:
		value, ok := substituteExpr(p.Value, bindings)
		if !ok {
			return nil, false
		}
		clone := *p
		clone.Value = value
		return &clone, true
	case *ast.VariantPattern:
		typeName, ok := substituteTypeName(p.TypeName, bindings)
		if !ok {
			return nil, false
		}
		payload, ok := substitutePattern(p.Payload, bindings)
		if !ok {
			return nil, false
		}
		clone := *p
		clone.TypeName, clone.Variant, clone.Payload = typeName, cloneIdentifier(p.Variant), payload
		return &clone, true
	}
	return nil, false
}

func substituteExpr(expr ast.Expression, bindings map[string]ast.Expression) (ast.Expression, bool) {
	switch e := expr.(type) {
	case nil:
		return nil, true
	// A type parameter never names a value, so an identifier matching a
	// binding in ANY expression position is a type reference (explicit
	// type arguments inner[T](x), constructors T(x)) and takes the concrete
	// spelling, at the position the parameter was written. Leaves are
	// copied too, so the instantiation shares no node with the template
	// (token stamping must never touch the template).
	case *ast.Identifier:
		if replacement, bound := bindings[e.Value]; bound {
			if ident, isIdent := replacement.(*ast.Identifier); isIdent {
				clone := *ident
				clone.Token = e.Token
				return &clone, true
			}
			// An argument spelled as an application (Box[u8]) or a
			// constant: a copy of its own for each place it stands in.
			return ownedType(replacement, e.Token)
		}
		clone := *e
		return &clone, true
	case *ast.IntegerLiteral:
		clone := *e
		return &clone, true
	case *ast.FloatLiteral:
		// A float literal in a generic body (`acc: f32 = 0.0`) is a leaf
		// like any other; without this case every such template failed
		// closed with the instantiation message.
		clone := *e
		return &clone, true
	case *ast.StringLiteral:
		clone := *e
		return &clone, true
	case *ast.Boolean:
		clone := *e
		return &clone, true
	case *ast.FieldAccessorExpression:
		clone := *e
		clone.Field = cloneIdentifier(e.Field)
		return &clone, true
	case *ast.PrefixExpression:
		right, ok := substituteExpr(e.Right, bindings)
		if !ok {
			return nil, false
		}
		clone := *e
		clone.Right = right
		return &clone, true
	case *ast.InfixExpression:
		left, okL := substituteExpr(e.Left, bindings)
		right, okR := substituteExpr(e.Right, bindings)
		if !okL || !okR {
			return nil, false
		}
		clone := *e
		clone.Left, clone.Right = left, right
		return &clone, true
	case *ast.IndexExpression:
		left, okL := substituteExpr(e.Left, bindings)
		index, okI := substituteExpr(e.Index, bindings)
		if !okL || !okI {
			return nil, false
		}
		clone := *e
		clone.Left, clone.Index = left, index
		return &clone, true
	case *ast.InvocationExpression:
		// A bound type parameter in callee position becomes its concrete
		// spelling: T(x) instantiates to u32(x), and inner[T](y) to
		// inner[u32](y) — nested generic calls re-resolve concretely.
		function, ok := substituteExpr(e.Function, bindings)
		if !ok {
			return nil, false
		}
		clone := *e
		clone.Function, clone.Arguments = function, nil
		if e.Arguments != nil {
			clone.Arguments = make([]ast.Expression, 0, len(e.Arguments))
		}
		for _, arg := range e.Arguments {
			substituted, ok := substituteExpr(arg, bindings)
			if !ok {
				return nil, false
			}
			clone.Arguments = append(clone.Arguments, substituted)
		}
		return &clone, true
	case *ast.MatchExpression:
		scrutinee, ok := substituteExpr(e.Scrutinee, bindings)
		if !ok {
			return nil, false
		}
		clone := *e
		clone.Scrutinee, clone.Arms = scrutinee, nil
		if e.Arms != nil {
			clone.Arms = make([]*ast.MatchArm, 0, len(e.Arms))
		}
		for _, arm := range e.Arms {
			pattern, ok := substitutePattern(arm.Pattern, bindings)
			if !ok {
				return nil, false
			}
			body, ok := substituteExpr(arm.Body, bindings)
			if !ok {
				return nil, false
			}
			copied := *arm
			copied.Pattern, copied.Body = pattern, body
			clone.Arms = append(clone.Arms, &copied)
		}
		return &clone, true
	case *ast.VariantExpression:
		typeName, ok := substituteTypeName(e.TypeName, bindings)
		if !ok {
			return nil, false
		}
		payload, ok := substituteExpr(e.Payload, bindings)
		if !ok {
			return nil, false
		}
		clone := *e
		clone.TypeName, clone.Variant, clone.Payload = typeName, cloneIdentifier(e.Variant), payload
		return &clone, true
	case *ast.BlockExpression:
		// A block the return lowering generated says so
		// (ReturnContinuation), and the checker keys its type apart from
		// the operand whose position it borrows.
		block, ok := substituteBlock(e.Block, bindings)
		if !ok {
			return nil, false
		}
		clone := *e
		clone.Block = block
		return &clone, true
	case *ast.SliceExpression:
		seq, okS := substituteExpr(e.Seq, bindings)
		low, okLo := substituteExpr(e.Low, bindings)
		high, okH := substituteExpr(e.High, bindings)
		if !okS || !okLo || !okH {
			return nil, false
		}
		clone := *e
		clone.Seq, clone.Low, clone.High = seq, low, high
		return &clone, true
	// A record literal in a template body (`Pair { index: a, hint: b }`)
	// substitutes each field value, and its constructor when that is the
	// type parameter (`T { index: a, hint: b }`).
	case *ast.RecordLiteral:
		typeName, ok := substituteTypeName(e.TypeName, bindings)
		if !ok {
			return nil, false
		}
		clone := *e
		clone.TypeName, clone.Extension = typeName, cloneIdentifier(e.Extension)
		if e.Layout != nil {
			layout := *e.Layout
			clone.Layout = &layout
		}
		// The literal has two views of its fields: the order they were
		// written in, and the map a rewrite keeps current
		// (ast.RecordLiteral.FieldValues). Both are copied, each value
		// once, read from the map where the map has the field.
		clone.Fields, clone.FieldOrder = nil, nil
		if e.Fields != nil {
			clone.Fields = make(map[string]ast.Expression, len(e.Fields))
		}
		if e.FieldOrder != nil {
			clone.FieldOrder = make([]ast.RecordField, 0, len(e.FieldOrder))
		}
		ordered := make(map[string]bool, len(e.FieldOrder))
		for _, field := range e.FieldOrder {
			current, mapped := e.Fields[field.Name]
			if !mapped {
				current = field.Value
			}
			value, ok := substituteExpr(current, bindings)
			if !ok {
				return nil, false
			}
			manifest, ok := substituteType(field.Manifest, bindings)
			if !ok {
				return nil, false
			}
			copied := field
			copied.Value, copied.Manifest, copied.Tags = value, manifest, nil
			if field.Tags != nil {
				copied.Tags = make([]ast.FieldTag, 0, len(field.Tags))
			}
			for _, tag := range field.Tags {
				tagValue, ok := substituteExpr(tag.Value, bindings)
				if !ok {
					return nil, false
				}
				tag.Value = tagValue
				copied.Tags = append(copied.Tags, tag)
			}
			clone.FieldOrder = append(clone.FieldOrder, copied)
			ordered[field.Name] = true
			if mapped {
				clone.Fields[field.Name] = value
			}
		}
		for name, current := range e.Fields {
			if ordered[name] {
				continue
			}
			value, ok := substituteExpr(current, bindings)
			if !ok {
				return nil, false
			}
			clone.Fields[name] = value
		}
		return &clone, true
	case *ast.ArrayLiteral:
		// The type of a typed literal (`[2]T{ x, x }`) is a type position.
		literalType, ok := substituteType(e.Type, bindings)
		if !ok {
			return nil, false
		}
		clone := *e
		clone.Type, clone.Elements = literalType, nil
		if e.Elements != nil {
			clone.Elements = make([]ast.Expression, 0, len(e.Elements))
		}
		for _, element := range e.Elements {
			value, ok := substituteExpr(element, bindings)
			if !ok {
				return nil, false
			}
			clone.Elements = append(clone.Elements, value)
		}
		return &clone, true
	}
	return nil, false
}

// specializeConstrainedCall monomorphizes a constrained generic function
// after the ordinary contract path has inferred the bindings and
// discharged every constraint: the concrete types are read from the same
// substitution the diagnostics used, so a call that satisfies its contract
// is exactly a call that specializes.
func (tc *TypeChecker) specializeConstrainedCall(expr *ast.InvocationExpression, template *ast.FunctionStatement, scheme *TypeScheme, bindings Substitution) {
	args := make([]Type, 0, len(template.TypeParams))
	for _, tp := range template.TypeParams {
		concrete, ok := bindings.LookupName(tp.Name.Value)
		if scheme.Monomorphic != nil {
			concrete, ok = tc.monomorphicConstraintBinding(scheme, bindings, tp.Name.Value)
		}
		if !ok || concrete == nil || len(typeVarsIn(concrete)) != 0 {
			tc.addError(expr, "cannot determine a concrete type for %s of %s to specialize this call; instantiate with a concrete argument", tp.Name.Value, template.Name.Value)
			return
		}
		args = append(args, concrete)
	}
	// As for an unconstrained template (invokeInstantiated).
	for index, arg := range args {
		if !tc.requireFunctionTypeArgument(expr, template.Name.Value, index, arg) {
			return
		}
	}
	mangled, ok := tc.instantiateFunctionTemplate(template, args)
	if !ok {
		tc.addError(expr, "cannot instantiate %s: type arguments must be mangleable concrete types", template.Name.Value)
		return
	}
	expr.Function = &ast.Identifier{Token: template.Name.Token, Value: mangled}
}
