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
	"fmt"
	"reflect"
	"slices"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/token"
)

// stampSemanticContext walks a freshly substituted declaration and sets
// SemanticContext on every token it contains — the clone is private to
// this instantiation, so the walk never touches the template.
//
// A token keeps what it says of its package and file and takes the
// specialization after it: `package#file|specialization`. The walk reaches
// a node once for every place of the copy that holds it, and the copy holds
// some nodes in two places (the value of a record literal's field, by name
// and in written order; the name of a typed function literal's parameter),
// so a token may be stamped already when it is reached.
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
				// What follows the first `|` is what an earlier pass keyed
				// the token by (another specialization, a return the
				// checker told apart), and is this specialization's now.
				owner := field.String()
				if at := strings.IndexByte(owner, '|'); at >= 0 {
					owner = owner[:at]
				}
				if owner == "" || owner == context {
					field.SetString(context)
				} else {
					field.SetString(owner + "|" + context)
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
	template := tc.templateDeclared(stmt)
	tc.functionTemplates[template.Name.Value] = template
	tc.noteTemplateLiterals(template)
	tc.predeclareFunctionSignature(stmt)
	if template != stmt {
		// What the checker keeps about a template by its name (its region
		// signature) is kept under the name the template is known by.
		tc.predeclareFunctionSignature(template)
	}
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

// holdTemplateToItsScope applies the rule against shadowing to a template
// where it is declared (docs/spec/83-modules.md section 3.4): a parameter
// of it, and a local its body declares, repeats no name that is in scope
// there, nor the template's own name, and a local repeats no parameter of
// the template.
//
// A template is registered and not checked: each instance is, at the types
// it is made at. The instance is checked where its call stands, in a scope
// of its own (instanceScope), and the rule is not asked of its parameters
// there, since what the program declares between the template and the call
// is no part of the template's scope. So nothing held a template to the
// scope it is written in. `g[T]: (p: T, n: u32)` in a function with a
// parameter `n`, or at package level beside a binding `n`, was accepted,
// where the same function without the type parameter, and the one with a
// constraint, are OAK-T1003; a local of it could repeat a parameter or a
// local of the function around it; and a template that nothing calls was
// held to no name at all.
//
// The binders are read off the syntax, since the body of a template is
// typed only as an instance, and they are the ones the check of a function
// holds (checkFunctionStatement, checkVariableDeclaration): a parameter, a
// receiver and a declared variable, of the template and of what its body
// declares. A binder the language lets repeat a name (the binder of an
// arm, a parameter of a literal) is not read. The words are the ones a
// function that is not generic is refused with.
func (tc *TypeChecker) holdTemplateToItsScope(stmt *ast.FunctionStatement) {
	if stmt == nil || stmt.Name == nil || stmt.Body == nil || tc.checkingSpecialization {
		return
	}
	own := make(map[string]bool, len(stmt.Parameters))
	repeats := func(name *ast.Identifier, inBody bool) bool {
		if name == nil {
			return false
		}
		return tc.shadowsVisibleBinding(name.Value, name.Token) || tc.respelledOverBinding(name) ||
			name.Value == stmt.Name.Value || inBody && own[name.Value]
	}
	parameter := func(name *ast.Identifier, inBody bool) bool {
		if !repeats(name, inBody) {
			return false
		}
		tc.addCodedError(name, CodeRedeclared, "parameter '%s' already declared in outer scope; Oak does not allow shadowing", writtenName(name))
		return true
	}
	for _, param := range stmt.Parameters {
		if param == nil || param.Name == nil {
			continue
		}
		if parameter(param.Name, false) {
			return
		}
		own[param.Name.Value] = true
	}
	walkTemplateSyntax(reflect.ValueOf(stmt.Body), func(node any) {
		switch n := node.(type) {
		case *ast.VariableDeclaration:
			if !repeats(n.Name, true) {
				return
			}
			if n.Type != nil {
				tc.addCodedError(n.Name, CodeRedeclared, "variable %s already declared; cannot redeclare with type annotation. Use assignment (x = value) instead", writtenName(n.Name))
			} else {
				tc.addCodedError(n.Name, CodeRedeclared, "variable %s already declared; Oak does not allow shadowing or redefinition", writtenName(n.Name))
			}
		case *ast.FunctionStatement:
			if n.Receiver != nil && repeats(n.Receiver.Name, true) {
				tc.addCodedError(n.Receiver.Name, CodeRedeclared, "receiver '%s' already declared in outer scope; Oak does not allow shadowing", n.Receiver.Name.Value)
			}
			for _, param := range n.Parameters {
				if param != nil && parameter(param.Name, true) {
					break
				}
			}
		}
	})
}

// templateDeclared is the template the checker keeps for a generic
// function it meets: the declaration itself for a function of the package,
// and for one declared inside a body the declaration under a name of its
// own (ast.LocalTemplateName), bound to the name the program wrote in the
// scope that declares it.
//
// The templates of a unit were kept by the name the program wrote, and an
// instance was named and found by that name and its type arguments. So a
// generic function declared inside a body replaced the package's function
// of the same name for every call checked after it, in any function, and
// two bodies that each declared their own shared the instance of the first
// at each type: `oak vet` accepted, and every lane returned the other
// function's value. A function declared in a body is its own function
// (docs/spec/10-syntax.md section 3): it is in scope from its declaration
// to the end of its block, its instances are its own, and it changes
// nothing outside that scope.
func (tc *TypeChecker) templateDeclared(stmt *ast.FunctionStatement) *ast.FunctionStatement {
	if tc.templateNames == nil {
		tc.templateNames = make(map[string]bool)
	}
	tc.templateNames[stmt.Name.Value] = true
	if !tc.insideBody() {
		return stmt
	}
	template, known := tc.localTemplateDecls[stmt]
	if !known {
		order := len(tc.localTemplateDecls)
		renamed := *stmt
		renamed.Name = &ast.Identifier{Token: stmt.Name.Token, Value: ast.LocalTemplateName(order, stmt.Name.Value)}
		template = &renamed
		if tc.localTemplateDecls == nil {
			tc.localTemplateDecls = make(map[*ast.FunctionStatement]*ast.FunctionStatement)
			tc.localTemplateScopes = make(map[*ast.FunctionStatement]*TypeEnvironment)
		}
		tc.localTemplateDecls[stmt] = template
		tc.noteLocalTemplate(stmt, template, order)
	}
	tc.bindLocalTemplate(stmt.Name.Value, template)
	return template
}

// bindLocalTemplate puts a template declared inside a body in scope, under
// the name the program wrote, where the checker is.
func (tc *TypeChecker) bindLocalTemplate(name string, template *ast.FunctionStatement) {
	if tc.localTemplates == nil {
		tc.localTemplates = make(map[*TypeEnvironment]map[string]*ast.FunctionStatement)
	}
	if tc.localTemplates[tc.env] == nil {
		tc.localTemplates[tc.env] = make(map[string]*ast.FunctionStatement)
	}
	tc.localTemplates[tc.env][name] = template
	tc.localTemplateScopes[template] = tc.env
}

// templateInScope is the generic function a name stands for where the
// checker is: the one a scope of the body declares, innermost first, and
// else the package's. A binding of a body that is no template hides the
// name: a function declared inside the body hides a generic function of
// the package, as it hides any other.
//
// The body of a specialization is checked where no scope of a body is
// open. The template names in it are read in the scope the template was
// declared in (specializationScope), as that scope stood at the
// declaration (specializationOrder), so a generic function declared inside
// a body calls itself, and the generic functions declared before it around
// it, and not the package's function of that name. One declared after it
// in the same body is not in scope in it: the instance called it, where
// the function written at the type calls the package's or names nothing.
//
// The call `same(x)` beside a declared `same: (v: u32): u32` went to the
// package's `same[T]`, on every lane: the checker rewrote it to the
// instance before any lane ran.
func (tc *TypeChecker) templateInScope(name string) (*ast.FunctionStatement, bool) {
	// A name no template was declared with is no template in any scope,
	// which is the answer for almost every name the checker asks about.
	if !tc.templateNames[name] {
		return nil, false
	}
	if tc.globalEnv != nil {
		for env := tc.env; env != nil && env != tc.globalEnv; env = env.outer {
			if local, declared := tc.localTemplates[env][name]; declared {
				return local, true
			}
			if _, bound := env.store[name]; bound {
				return nil, false
			}
		}
		for scope := tc.specializationScope; scope != nil && scope != tc.globalEnv; scope = scope.outer {
			// A template declared after the one being specialized is not
			// in scope in it, though the scope holds it by now: the name
			// is what it was at the declaration, a template around it or
			// the package's.
			if local, declared := tc.localTemplates[scope][name]; declared && tc.localTemplateOrder[local] <= tc.specializationOrder {
				return local, true
			}
		}
	}
	template, isTemplate := tc.functionTemplates[name]
	return template, isTemplate
}

// IsFunctionTemplate reports whether name is a registered generic function.
func (tc *TypeChecker) IsFunctionTemplate(name string) bool {
	_, ok := tc.functionTemplates[name]
	return ok
}

// resolveGenericInvocation recognizes and monomorphizes a call to a generic
// function. Reports (type, true) when the invocation was a generic call
// (even on error, so the caller does not double-diagnose).
// writtenWhereATypeStands gives a type argument the spelling the program
// wrote where the elaborator read it as a value. A single bracket after
// an expression is a subscript and a type argument alike, and the checker
// is the stage that knows which: after a generic function it holds a
// type. A value the root declares under a builtin type's name gives the
// name up (ast.GivenUpName), and the elaborator, which reads the syntax,
// gives the identifier in such a bracket the value's spelling, as a
// subscript reads it. Where the bracket holds a type the name is the
// builtin type, whatever the program declares under it
// (docs/spec/20-types.md section 11.0c). A package that is not the root
// reads its own text the same way: what it declares under a builtin
// type's name stands under the package's internal name, and the
// elaborator gave the identifier that spelling (modules.Mangle).
func writtenWhereATypeStands(arg ast.Expression) {
	if id, isName := arg.(*ast.Identifier); isName && id != nil {
		if written, givenUp := ast.GivenUp(id.Value); givenUp && builtinTypeNames[written] {
			id.Value = written
		} else if _, written, internal := modules.Demangle(id.Value); internal && builtinTypeNames[written] {
			id.Value = written
		}
	}
}

func (tc *TypeChecker) resolveGenericInvocation(expr *ast.InvocationExpression) (Type, bool) {
	// Explicit instantiation: max[u32](x, y).
	if indexExpr, isIndex := expr.Function.(*ast.IndexExpression); isIndex && !indexExpr.Dot {
		name, argExprs, ok := lenientFlattenApplication(indexExpr)
		if !ok || len(argExprs) == 0 {
			return nil, false
		}
		template, isTemplate := tc.templateInScope(name)
		if !isTemplate || typeParamsConstrained(template.TypeParams) {
			return nil, false
		}
		if len(argExprs) != len(template.TypeParams) {
			tc.addError(expr, "%s takes %d type arguments, got %d", name, len(template.TypeParams), len(argExprs))
			return nil, true
		}
		args := make([]Type, 0, len(argExprs))
		for _, argExpr := range argExprs {
			writtenWhereATypeStands(argExpr)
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
	template, isTemplate := tc.templateInScope(ident.Value)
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
	// A generic function named as an argument has no type of its own
	// either: it is the instance its parameter asks for
	// (checkGenericFunctionValue), and the parameter's type is known once
	// the other arguments have determined it, `apply(same, u32(1))` with
	// `apply[T]: (f: (T) -> T, x: T)`. It waits for them.
	waits := func(i int) bool {
		name, isName := expr.Arguments[i].(*ast.Identifier)
		if !isName {
			return false
		}
		if _, takesFunction := template.Parameters[i].Type.(*ast.FunctionTypeExpression); !takesFunction {
			return false
		}
		_, isTemplate := tc.templateInScope(name.Value)
		return isTemplate
	}
	// First infer from ordinary arguments. A field accessor has no concrete
	// input type on its own, so it is resolved in the second pass after the
	// value/container arguments have established the record type.
	for i, param := range template.Parameters {
		if _, accessor := expr.Arguments[i].(*ast.FieldAccessorExpression); accessor || waits(i) {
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
	for i, param := range template.Parameters {
		if !waits(i) {
			continue
		}
		var argType Type
		if expected := tc.parameterTypeAt(param.Type, paramSet, bindings); expected != nil {
			argType = tc.checkExpression(expr.Arguments[i], expected)
		} else {
			argType = tc.checkExpression(expr.Arguments[i])
		}
		if argType == nil {
			return nil, true
		}
		if !tc.bindTypeParams(param.Type, argType, paramSet, bindings, expr, i+1) {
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

// parameterTypeAt is the type a parameter of a template has under the
// bindings its call has found so far, and nil while a type parameter it
// names has none, or where the type is written in a form this does not
// read (a length that is a parameter).
func (tc *TypeChecker) parameterTypeAt(written ast.Expression, paramSet map[string]bool, bindings map[string]Type) Type {
	env := NewEnclosedTypeEnvironment(tc.env)
	determined := true
	var read func(ast.Expression)
	read = func(expr ast.Expression) {
		switch t := expr.(type) {
		case *ast.Identifier:
			if t == nil || !paramSet[t.Value] {
				return
			}
			bound, isBound := bindings[t.Value]
			if _, isLength := bound.(*ConstIntType); !isBound || isLength {
				determined = false
				return
			}
			env.SetTypeName(t.Value, bound)
		case *ast.FunctionTypeExpression:
			for _, parameter := range t.Parameters {
				read(parameter)
			}
			read(t.Return)
		case *ast.IndexExpression:
			read(t.Left)
			read(t.Index)
		case *ast.IntegerLiteral:
		default:
			determined = false
		}
	}
	read(written)
	if !determined {
		return nil
	}
	return tc.parseTypeExpressionInEnv(written, env)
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

// bindingConflict reports a type parameter that two positions bind to two
// types. A call names the argument. The name of a generic function as a
// value has no argument: checkGenericFunctionValue sets valueConflict and
// reports the two types as the mismatch of the value and its position.
func (tc *TypeChecker) bindingConflict(at ast.Node, position int, parameter string, first, second Type) {
	if tc.valueConflict != nil {
		*tc.valueConflict = fmt.Sprintf("its type parameter %s would be both %s and %s", parameter, tc.SourceSpelling(first), tc.SourceSpelling(second))
		return
	}
	tc.addError(at, "argument %d: type parameter %s bound to both %s and %s", position, parameter, first, second)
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
				tc.bindingConflict(at, argPosition, t.Value, existing, argType)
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
					tc.bindingConflict(at, argPosition, name, existing, typ)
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
// declared kind, a type parameter takes a type. Whether a constant is
// within the kind is the one judgment every value argument has
// (holdValueArgument, value_arguments.go).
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
			if !tc.holdValueArgument(expr, template.Name.Value, param, constant) {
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
	mangled, ok := tc.instantiateAt(expr, template, args)
	if !ok {
		return nil
	}
	// Rewrite the call site: downstream stages see an ordinary call.
	expr.Function = &ast.Identifier{Token: template.Name.Token, Value: mangled}
	// Type the rewritten call through the ordinary path (checks argument
	// assignability against the specialized signature).
	return tc.checkInvocationExpression(expr)
}

// instantiateAt monomorphizes the template for the given arguments at a
// use, a call or the function's name as a value, and returns the name of
// the specialization.
func (tc *TypeChecker) instantiateAt(expr ast.Node, template *ast.FunctionStatement, args []Type) (string, bool) {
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
					return "", false
				}
				bindings = bindings.Compose(equation)
			}
		}
		tc.stageMonomorphicBindings(bindings)
	}
	if !tc.validateTemplateRowArguments(expr, template, args) {
		return "", false
	}
	// A type argument becomes the type of what the function declares with
	// it (docs/spec/20-types.md section 3.2).
	for index, arg := range args {
		if !tc.requireFunctionTypeArgument(expr, template.Name.Value, index, arg) {
			return "", false
		}
	}
	return tc.instantiateFunctionTemplate(template, args, expr)
}

// checkGenericFunctionValue types the name of a generic function where it
// is a value: passed, bound, stored, returned. It reports false for any
// other identifier.
//
// A generic function is a template, and only its instances are functions
// (docs/spec/20-types.md section 11.2). So the name is a value where the
// position gives it a function type: the type arguments are read off that
// type as a call reads them off its arguments, and the name becomes the
// instance, in the tree every later stage reads. Where no position gives
// one, `f := identity`, there is no instance to name and the value is
// refused (OAK-T1005): the checker used to type it `fn(T) -> T` and go on,
// and the template, which no stage after the checker has, was "identifier
// not found" in the interpreter and an undeclared name in C.
func (tc *TypeChecker) checkGenericFunctionValue(ident *ast.Identifier, expected Type) (Type, bool) {
	template, isTemplate := tc.templateInScope(ident.Value)
	if !isTemplate || len(template.TypeParams) == 0 || ident == tc.calleeName {
		return nil, false
	}
	// A constrained generic function is a template as well: its body is
	// checked once against the contract, and each use that satisfies the
	// contract is specialized (specializeConstrainedCall). As a value it is
	// the instance too, and the contract is checked at the type arguments
	// the position gives, as a call checks it at the ones it infers.
	constrained := typeParamsConstrained(template.TypeParams)
	parameters := make([]string, 0, len(template.TypeParams))
	paramSet := make(map[string]bool, len(template.TypeParams))
	for _, tp := range template.TypeParams {
		parameters = append(parameters, tp.Name.Value)
		paramSet[tp.Name.Value] = true
	}
	name := ast.SourceSpelling(ident.Value)
	// A function with an extensible-record parameter is a template of that
	// parameter's type and has no type parameter the source wrote
	// (rowfn.go, docs/spec/40-records.md section 15): the message names
	// what the program wrote.
	kind, note := "a generic function", "a generic function is a template; its instances are the functions, and a value is one of them (docs/spec/20-types.md section 11.2)"
	if tc.rowFunctionTemplates[template.Name.Value] {
		kind, note = "a function of an extensible record", "a function with an extensible-record parameter is a template of that parameter's type (docs/spec/40-records.md section 15); its instances are the functions, and a value is one of them (docs/spec/20-types.md section 11.2)"
	}
	undetermined := func(missing []string, why string) (Type, bool) {
		which, verb := tc.typeParametersPhrase(template, missing)
		d := tc.addTypeDiagnostic(ident, CodeUndeterminedTypeParameter,
			fmt.Sprintf("%s is %s, and %s %s not determined here: %s", name, kind, which, verb, why))
		d.AddNote(note)
		d.AddHelp(fmt.Sprintf("give the position a function type, as the annotation of a binding or of a parameter does (`f: (u8) -> u8 = %s`, with the types you mean), or call %s where it is used", name, name))
		return nil, true
	}
	wanted, isFunction := expected.(*FunctionType)
	if !isFunction || wanted == nil {
		return undetermined(parameters, "no position gives the value a function type")
	}
	if len(typeVarsIn(wanted)) != 0 {
		return undetermined(parameters, fmt.Sprintf("the type the position gives, %s, is not determined itself", tc.SourceSpelling(wanted)))
	}
	if len(wanted.Parameters) != len(template.Parameters) {
		takes := "parameters"
		if len(template.Parameters) == 1 {
			takes = "parameter"
		}
		tc.addCodedError(ident, CodeTypeMismatch, "%s takes %d %s, and the position expects %s", name, len(template.Parameters), takes, tc.SourceSpelling(wanted))
		return nil, true
	}
	bindings := make(map[string]Type)
	var conflict string
	tc.valueConflict = &conflict
	fits := true
	for i, parameter := range template.Parameters {
		if fits = tc.bindTypeParams(parameter.Type, wanted.Parameters[i], paramSet, bindings, ident, i+1); !fits {
			break
		}
	}
	if fits && template.ReturnType != nil {
		fits = tc.bindTypeParams(template.ReturnType, wanted.ReturnType, paramSet, bindings, ident, len(template.Parameters)+1)
	}
	tc.valueConflict = nil
	if !fits {
		if conflict != "" {
			tc.addCodedError(ident, CodeTypeMismatch, "%s is no %s: %s", name, tc.SourceSpelling(wanted), conflict)
		}
		return nil, true
	}
	args := make([]Type, 0, len(parameters))
	var missing []string
	for _, parameter := range parameters {
		bound, determined := bindings[parameter]
		if !determined {
			missing = append(missing, parameter)
			continue
		}
		args = append(args, bound)
	}
	if len(missing) != 0 {
		what := "it is"
		if len(missing) > 1 {
			what = "they are"
		}
		return undetermined(missing, fmt.Sprintf("the type the position gives, %s, does not say what %s", tc.SourceSpelling(wanted), what))
	}
	// The position's type gave each value parameter its argument, a
	// length or the argument of an instance, and it is held to the
	// parameter's kind as a call's is (docs/spec/20-types.md section
	// 11.0). A call asked; the name as a value did not, and a function
	// over `Buf[N]` with `N: u8` read 300 through it.
	for index, parameter := range template.TypeParams {
		if constant, isConstant := args[index].(*ConstIntType); isConstant && isConstParameter(parameter) {
			if !tc.holdValueArgument(ident, name, parameter, constant) {
				return nil, true
			}
		}
	}
	var mangled string
	var ok bool
	if constrained {
		if !tc.valueSatisfiesContract(ident, name, bindings, wanted) {
			return nil, true
		}
		// As a call of a constrained function (specializeConstrainedCall).
		for index, arg := range args {
			if !tc.requireFunctionTypeArgument(ident, template.Name.Value, index, arg) {
				return nil, true
			}
		}
		mangled, ok = tc.instantiateFunctionTemplate(template, args, ident)
	} else {
		mangled, ok = tc.instantiateAt(ident, template, args)
	}
	if !ok {
		return nil, true
	}
	// The name is the instance from here on: downstream stages see an
	// ordinary function named as a value.
	ident.Value = mangled
	return tc.checkIdentifier(ident), true
}

// valueSatisfiesContract checks the contract of a constrained generic
// function at the type arguments a position gives its name as a value, and
// reports the first requirement they do not meet under the code a call
// reports it with (OAK-T0104, generic_constraints.go).
func (tc *TypeChecker) valueSatisfiesContract(ident *ast.Identifier, name string, bindings map[string]Type, wanted *FunctionType) bool {
	scheme, bound := tc.env.Get(ident.Value)
	if !bound || scheme == nil {
		return true
	}
	for _, constraint := range scheme.Constraints {
		concrete, determined := bindings[constraint.Var]
		if !determined || tc.SatisfiesConstraint(concrete, constraint) {
			continue
		}
		d := tc.addTypeDiagnostic(ident, CodeConstraintUnsatisfied,
			fmt.Sprintf("type `%s` does not satisfy `%s`", tc.SourceSpelling(concrete), constraint))
		d.AddNote(fmt.Sprintf("the type the position gives %s, %s, makes `%s = %s`", name, tc.SourceSpelling(wanted), constraint.Var, tc.SourceSpelling(concrete)))
		if detail := tc.constraintMismatchDetail(concrete, constraint); detail != "" {
			d.AddNote(detail)
		}
		d.AddHelp("give the position a function type whose types satisfy the declared requirement, or change the generic contract explicitly")
		return false
	}
	return true
}

// instanceSymbol is the name an instance of a generic function is declared
// and called under, given the spelling chosen for it (chooseName).
//
// A call of a generic function is rewritten to a call of its instance by
// name, and the checker and every stage after it find what a name means by
// looking it up where it stands: among the builtins, which are told from a
// function by the spelling of the callee, and in the scopes around the
// call. Under its flat spelling an instance was whatever else that
// spelling found there. `u8_trunc[T]` at `u32` is `u8_trunc_u32`, a
// conversion: the C backend emitted the conversion and the program
// returned its argument truncated. `same[T]` at `u32` beside a function
// `same_u32` declared in the body called that function, on every lane,
// and beside a parameter of that name was a call of a value that is no
// function (OAK-T1202). The free-name test asks the package only, and a
// builtin, a function of a body, a parameter, a local and a binder are not
// the package's.
//
// So the name is one no program can write (ast.InstanceName,
// docs/spec/20-types.md section 11.2): nothing a program declares, and no
// builtin, has it. A spelling that begins with a digit is the compiler's
// already, the instance of a generic function declared in a body
// (ast.LocalTemplateName). So is the spelling of an instance of another
// package's function, which holds that package's `__`: no package can
// declare such a name, and a single file that imports one is held to that
// too (docs/spec/83-modules.md section 7). The generated spelling, which
// an instance takes when a declaration owns its flat one, begins with
// `__` and gets the name like the flat one: a file oak itself wrote is not
// held to the reservation (compiler/reserved_names.go), and a function
// declared in a body of a single file under that spelling took the
// instance's call.
func instanceSymbol(spelling string) string {
	if spelling == "" || (spelling[0] >= '0' && spelling[0] <= '9') {
		return spelling
	}
	if strings.Contains(spelling, modules.Separator) && !strings.HasPrefix(spelling, modules.SpecializationPrefix) {
		return spelling
	}
	return ast.InstanceName(spelling)
}

// instantiateFunctionTemplate builds (or reuses) one specialization. The
// cache is registered before the body is checked, so recursive generic
// functions terminate.
//
// When there is no specialization to build it says why, and reports false:
// at the call for what the call gives (a type argument no specialization
// is named by), and at the place in the template for what the template
// holds (notSpecialized). call is the call that asked.
func (tc *TypeChecker) instantiateFunctionTemplate(template *ast.FunctionStatement, args []Type, call ast.Node) (string, bool) {
	if len(args) != len(template.TypeParams) {
		tc.addError(call, "cannot instantiate %s: it has %d type parameters, and the call determines %d", ast.SourceSpelling(template.Name.Value), len(template.TypeParams), len(args))
		return "", false
	}
	unnamed := func(index int) (string, bool) {
		parameter := tc.typeParameterPhrase(template, template.TypeParams[index].Name.Value)
		kind, taken := unnamedArgument(args[index])
		if !taken {
			// Not a type a function takes a value of, generic or not.
			tc.reportNotSpecialized(template, notSpecialized{at: call, mistake: true,
				what: fmt.Sprintf("%s is %s here, which is not a type a function is specialized at", parameter, tc.SourceSpelling(args[index]))})
			return "", false
		}
		tc.reportNotSpecialized(template, notSpecialized{
			at:   call,
			what: fmt.Sprintf("%s is %s here, and a specialization is named by its type arguments: %s has no name", parameter, tc.SourceSpelling(args[index]), kind),
			help: "write the function at that type, or declare a record that holds the value and instantiate at the record",
		})
		return "", false
	}
	atoms := make([]string, 0, len(args))
	for index, arg := range args {
		atom, ok := tc.argumentAtom(arg, true)
		// An instance whose view or span states an alignment has the
		// symbol of the instance that states none (structural_atoms.go,
		// docs/spec/20-types.md section 11.2), so a specialization named
		// by it would declare the parameter without the fact its argument
		// has. The type has no name of its own.
		if !ok || carriesAlignmentFact(arg) {
			return unnamed(index)
		}
		atoms = append(atoms, atom)
	}
	inst := Instantiation{ADT: template.Name.Value, Args: atoms}
	// The short spelling is made from the name the program gave the
	// template. A function declared under a builtin's name, or with a body
	// under a layout query's, is compiled under an internal name
	// (ast.BuiltinShadowName), and an instance spelled from that name,
	// `0fn_len_u32`, was the compiler's own already: nothing asked whether
	// its spelling was free. So `len[T]` at `u32` beside a function
	// `len_u32` of the package, or beside the instance of `len_b[T]` at a
	// type `c`, had that function's symbol in C and its name in a message
	// (two definitions of `oak_len_u32`, which the C compiler refused).
	short := inst.MangledName()
	if user, shadowed := ast.BuiltinShadowed(short); shadowed {
		short = user
	}
	// A source declaration that owns the short spelling (law_idem_u64 beside
	// law_idem[T] at u64) leaves this instantiation the generated spelling,
	// as a type specialization takes it (chooseName). A function the root
	// declares under a builtin's name owns it too: it is declared under an
	// internal name, and its C symbol is the one its spelling gives
	// (compiler/builtin_shadow.go). So does a type or a value the root
	// declares under a name the language means (spellingReserved).
	reserved := tc.spellingReserved(short)
	if !reserved {
		_, reserved = tc.specializationReserved[ast.BuiltinShadowName(short)]
	}
	spelling, allocated := inst.chooseName(short, tc.specializationNames, reserved)
	if spelling == "" {
		tc.reportNotSpecialized(template, notSpecialized{at: call, what: fmt.Sprintf("another specialization has both of the names this one could take, %s and its generated spelling", short)})
		return "", false
	}
	// The spelling is the instance's in C and in a message. The name the
	// program is checked, lowered and run under is one no source can
	// write (instanceSymbol).
	mangled := instanceSymbol(spelling)
	if tc.functionInstantiations[mangled] != nil {
		tc.nameInstanceHere(mangled)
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
	// The spelling must be free: a user declaration spelled like an
	// instantiation (identity_i32) would silently merge with it in C.
	if tc.globalEnv != nil {
		for _, name := range []string{spelling, mangled} {
			if _, taken := tc.globalEnv.Get(name); taken {
				tc.reportNotSpecialized(template, notSpecialized{at: call, what: fmt.Sprintf("the specialization would be named %s, and the program declares that name", spelling), help: "rename the declaration"})
				return "", false
			}
		}
	}

	copying := &specialization{
		bindings: make(map[string]ast.Expression, len(args)),
		variants: func(name, variant string) bool {
			_, declared := tc.findADTVariant(name, variant)
			return declared
		},
		spell: tc.SourceSpellingOfTypeExpression,
	}
	for i, tp := range template.TypeParams {
		spelling, ok := tc.argumentSpelling(args[i])
		if !ok {
			return unnamed(i)
		}
		copying.bindings[tp.Name.Value] = spelling
	}

	specialized, ok := copying.substituteFunctionAST(template, mangled)
	if !ok {
		refused := copying.refused
		if refused == nil {
			// No copy function stops without saying why; this is the
			// report of one that did.
			refused = &notSpecialized{at: template.Name, what: "its declaration or its body holds a form that a specialization does not carry"}
		}
		if refused.mistake {
			refused.at = call
		}
		tc.reportNotSpecialized(template, *refused)
		return "", false
	}
	// What a literal of this specialization cannot capture
	// (reportGenericCapture).
	tc.noteGenericLiterals(template.Name.Value, copying.declaredGeneric, copying.literals)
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
		tc.registerSpecialization(spelling, inst)
	}
	if mangled != spelling {
		// The instance is known by its name as well as by its spelling:
		// a message about the function says which instance it is
		// (FunctionInstantiation, SourceSpellingOfName).
		inst.symbol = mangled
		tc.registerSpecialization(mangled, inst)
	}
	// The specialized declaration is an ordinary function checked in the
	// GLOBAL scope (a caller's locals must not leak into the
	// instantiation): predeclare its signature (recursion) and check its
	// body with concrete types. The instance of a template that reads the
	// body it was declared in is a function of that body, checked with
	// what the template read there (local_instances.go).
	scope, inBody := tc.instanceScope(template, mangled)
	if inBody {
		declaration := tc.localTemplateStatements[template]
		if tc.localInstances == nil {
			tc.localInstances = make(map[*ast.FunctionStatement][]*ast.FunctionStatement)
		}
		tc.localInstances[declaration] = append(tc.localInstances[declaration], specialized)
		tc.copyLocalRegionSignature(template.Name.Value, specialized)
	} else {
		tc.functionInstantiationOrder = append(tc.functionInstantiationOrder, mangled)
	}
	tc.copyRegionSignature(template.Name.Value, mangled)

	// A function of the program is declared in the package's scope, and
	// one of a body in the scope it is checked in.
	callerEnv := tc.env
	if tc.globalEnv != nil {
		tc.env = tc.globalEnv
	}
	if inBody {
		tc.env = scope
	}
	// The names of templates in the body are read where the template was
	// declared: in the package, or in the scope of a body as it stood at
	// the declaration (templateInScope).
	callerScope, callerOrder := tc.specializationScope, tc.specializationOrder
	tc.specializationScope = tc.localTemplateScopes[template]
	tc.specializationOrder = tc.localTemplateOrder[template]
	wasSpecializing := tc.checkingSpecialization
	tc.checkingSpecialization = true
	tc.instantiationDepth++
	tc.predeclareFunctionSignature(specialized)
	if scope != nil {
		tc.env = scope
	}
	tc.checkFunctionStatement(specialized)
	if !inBody && scope != nil && scope != tc.globalEnv {
		// The function was checked in a scope of its own and is one of
		// the program: its signature is the package's to hold.
		if scheme, checked := scope.store[mangled]; checked && scheme != nil {
			tc.globalEnv.Set(mangled, scheme)
		}
	}
	tc.instantiationDepth--
	tc.checkingSpecialization = wasSpecializing
	tc.specializationScope, tc.specializationOrder = callerScope, callerOrder
	tc.env = callerEnv
	tc.instanceChecked(template, mangled)
	tc.nameInstanceHere(mangled)
	return mangled, true
}

// reportNotSpecialized says that the generic function has no
// specialization here and why (OAK-T1007). what completes "the generic
// function f is not specialized: ...". A reason that is the template's own
// reads the same for every call, so the diagnostics of several calls are
// one (docs/spec/15-diagnostics.md section 9); a reason that depends on
// the type argument names it. A mistake of the call is an ordinary error
// of the call: no function written at those arguments would be accepted.
func (tc *TypeChecker) reportNotSpecialized(template *ast.FunctionStatement, refused notSpecialized) {
	if refused.mistake {
		tc.addError(refused.at, "cannot instantiate %s: %s", ast.SourceSpelling(template.Name.Value), refused.what)
		return
	}
	d := tc.addTypeDiagnostic(refused.at, CodeNotSpecialized, fmt.Sprintf("%s is not specialized: %s", tc.templatePhrase(template.Name.Value), refused.what))
	note := refused.note
	if note == "" {
		note = "a specialization is a copy of the function with each type parameter replaced by its argument (docs/spec/20-types.md section 11.2); this is a limit of that copy and no rule about the function, which is checked as any other when it is written at the type"
	}
	d.AddNote(note)
	if refused.help != "" {
		d.AddHelp(refused.help)
	}
}

// templatePhrase names the function a diagnostic is about: a generic
// function, or a function with an extensible-record parameter, which is a
// template of that parameter's type and has no type parameter the source
// wrote (rowfn.go, docs/spec/40-records.md section 15).
func (tc *TypeChecker) templatePhrase(template string) string {
	if tc.rowFunctionTemplates[template] {
		return "the function " + ast.SourceSpelling(template)
	}
	return "the generic function " + ast.SourceSpelling(template)
}

// typeParameterPhrase names a type parameter of a template as the source
// has it: by its name, or, for the private parameter that stands for an
// extensible record, as the type of the parameter that is declared with
// one.
func (tc *TypeChecker) typeParameterPhrase(template *ast.FunctionStatement, parameter string) string {
	if _, row := tc.functionTemplateRowRequirements[template.Name.Value][parameter]; row {
		for _, declared := range template.Parameters {
			if written, isName := declared.Type.(*ast.Identifier); isName && written.Value == parameter && declared.Name != nil {
				return "the type of its extensible-record parameter " + declared.Name.Value
			}
		}
		return "the type of its extensible-record parameter"
	}
	return "its type parameter " + parameter
}

// typeParametersPhrase names several type parameters of a template as
// typeParameterPhrase names one, and gives the verb that agrees with them.
func (tc *TypeChecker) typeParametersPhrase(template *ast.FunctionStatement, parameters []string) (phrase, verb string) {
	var named, parts []string
	for _, parameter := range parameters {
		if _, row := tc.functionTemplateRowRequirements[template.Name.Value][parameter]; row {
			parts = append(parts, tc.typeParameterPhrase(template, parameter))
		} else {
			named = append(named, parameter)
		}
	}
	switch len(named) {
	case 0:
	case 1:
		parts = append([]string{"its type parameter " + named[0]}, parts...)
	default:
		parts = append([]string{"its type parameters " + strings.Join(named[:len(named)-1], ", ") + " and " + named[len(named)-1]}, parts...)
	}
	if len(parameters) > 1 {
		return strings.Join(parts, " and "), "are"
	}
	return strings.Join(parts, " and "), "is"
}

// extensibleRecordSpelling writes the requirement of an extensible-record
// parameter as the source writes the type, `{ r | a: u8 }`.
func (tc *TypeChecker) extensibleRecordSpelling(requirement *RecordType) string {
	row := requirement.Row
	if row == "" {
		row = "r"
	}
	// The order of the fields is kept for a declared record; a
	// requirement has them by name.
	names := requirement.Order
	if len(names) != len(requirement.Fields) {
		names = make([]string, 0, len(requirement.Fields))
		for name := range requirement.Fields {
			names = append(names, name)
		}
		slices.Sort(names)
	}
	fields := make([]string, 0, len(names))
	for _, name := range names {
		fields = append(fields, name+": "+tc.SourceSpelling(requirement.Fields[name]))
	}
	return "{ " + row + " | " + strings.Join(fields, ", ") + " }"
}

// unnamedArgument says what kind of type an argument without a name is,
// and whether it is a type a function written at it could take: an array,
// a view, a span, a function type, the unit type, a record shape, and a
// generic type applied to what its instance is not identified by. An
// instance is identified by an array, a view, a span or a function type
// among its arguments (docs/spec/20-types.md section 11.2), so what is
// left is a record shape, and a view or a span that states an alignment:
// the fact is no part of the instance's symbol, and the type that states
// it has no name of its own. Any other type without a name (a Buffer, an
// atomic cell) is not passed to a function at all.
func unnamedArgument(arg Type) (kind string, taken bool) {
	switch t := arg.(type) {
	case *ArrayType:
		switch {
		case t != nil && t.IsSpan:
			return "a span", true
		case t != nil && t.IsSlice:
			return "a view", true
		}
		return "an array type", true
	case *FunctionType:
		return "a function type", true
	case *UnitType:
		return "the unit type", true
	case *RecordType:
		return "a record shape that no declaration names", true
	case *GenericType:
		// What is in the way comes first: a view or a span that states
		// an alignment, or an argument no instance is identified by. An
		// instance with neither that still has no symbol is described by
		// its first argument without a name, as before.
		const states = " that states an alignment"
		for _, identified := range []bool{true, false} {
			for _, inner := range t.TypeArgs {
				aligned := carriesAlignmentFact(inner)
				_, named := typeAtom(inner)
				if !named && identified {
					_, named = ArgumentSpelling(inner)
				}
				if named && !aligned {
					continue
				}
				kind, taken := unnamedArgument(inner)
				if !taken {
					return "", false
				}
				if aligned && !strings.HasSuffix(kind, states) {
					kind += states
				}
				return "a type applied to " + kind, true
			}
		}
	}
	return "", false
}

// genericCaptures is what the function literals of a generic function
// cannot capture: the bindings the function declares with a type that
// names a type parameter.
type genericCaptures struct {
	template string
	declared map[string]ast.Expression
}

// noteGenericLiterals records what the given literals cannot capture.
func (tc *TypeChecker) noteGenericLiterals(template string, declared map[string]ast.Expression, literals []*ast.FunctionLiteral) {
	if len(literals) == 0 {
		return
	}
	if tc.genericLiterals == nil {
		tc.genericLiterals = make(map[*ast.FunctionLiteral]*genericCaptures)
	}
	captures := &genericCaptures{template: template, declared: declared}
	for _, literal := range literals {
		tc.genericLiterals[literal] = captures
	}
}

// noteTemplateLiterals records the same for the literals a generic function
// is written with. A template with a constraint is checked once at its
// declaration (docs/spec/20-types.md section 11.2), where its own literals
// are judged; the literals of a template without one are never checked,
// only their copies in its specializations.
func (tc *TypeChecker) noteTemplateLiterals(template *ast.FunctionStatement) {
	if template == nil || template.Name == nil || template.Body == nil {
		return
	}
	var literals []*ast.FunctionLiteral
	walkTemplateSyntax(reflect.ValueOf(template.Body), func(node any) {
		if literal, isLiteral := node.(*ast.FunctionLiteral); isLiteral {
			literals = append(literals, literal)
		}
	})
	if len(literals) == 0 {
		return
	}
	parameters := &specialization{bindings: map[string]ast.Expression{}}
	for _, parameter := range template.TypeParams {
		if parameter != nil && parameter.Name != nil {
			parameters.bindings[parameter.Name.Value] = nil
		}
	}
	tc.noteGenericLiterals(template.Name.Value, parameters.genericDeclarations(template), literals)
}

// reportGenericCapture reports a function literal of a generic function,
// in a specialization or in a constrained template checked at its
// declaration, that captures a binding the function declares with a type
// parameter, and reports true when it did. A literal that captures in the one shape with
// justified storage is rewritten before the checker runs: the callee is
// cloned for the call and the captured values are passed as arguments
// (compiler/closures.go, docs/spec/60-effects-allocation.md section 11).
// That pass reads the type of each capture from its declaration, and in a
// template the type is a type parameter, which is no type the clone could
// take a value at. So the literal reaches the specialization with its
// capture, where the function written at the type would have had it
// passed. The ordinary rejection (OAK-T0401) names a shape the source
// already has; this one names what is in the way.
func (tc *TypeChecker) reportGenericCapture(fn *ast.FunctionLiteral, captures []string) bool {
	facts := tc.genericLiterals[fn]
	if facts == nil {
		return false
	}
	var generic []string
	with := "a type parameter"
	for _, name := range captures {
		written, declared := facts.declared[name]
		if !declared {
			continue
		}
		spelled := ast.SourceSpelling(written.String())
		// The private parameter that stands for an extensible record is
		// the record type the source wrote.
		if private, isName := written.(*ast.Identifier); isName {
			if requirement, row := tc.functionTemplateRowRequirements[facts.template][private.Value]; row && requirement != nil {
				spelled, with = tc.extensibleRecordSpelling(requirement), "an extensible record type"
			}
		}
		generic = append(generic, fmt.Sprintf("%s: %s", name, spelled))
	}
	if len(generic) == 0 {
		return false
	}
	d := tc.addTypeDiagnostic(fn, CodeNotSpecialized, fmt.Sprintf("the function literal captures %s, which %s declares with %s: a specialization has no storage for that capture",
		strings.Join(generic, ", "), tc.templatePhrase(facts.template), with))
	d.AddNote(fmt.Sprintf("a captured value is passed to the callee as an argument, and the callee is cloned for that before the function is specialized (docs/spec/60-effects-allocation.md section 11): %s is not yet a type the clone could take a value at", with))
	d.AddNote("the same function written at the type is held to the rule for captures as it stands (docs/spec/10-syntax.md section 3c)")
	d.AddHelp("pass the value to the callee as a parameter, or declare what the literal reads with a type that names no type parameter")
	return true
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

// CodeNotSpecialized reports a generic function that is not specialized
// for a call, where the function written at the type is not refused: its
// declaration or its body holds something the copy does not carry, or the
// call gives a type argument no specialization is named by
// (docs/spec/20-types.md section 11.2).
const CodeNotSpecialized = "OAK-T1007"

// CodeMarkerOnGeneric refuses what a generic function declares about
// itself beyond its signature, its body and its effect clauses: a
// `(kernel)` marker, a `dispatch` clause and a `laws` clause, and a
// generic function named as a realization. No specialization carries any
// of them, so a template that held one was accepted and the marker was
// dropped (docs/spec/20-types.md section 11.2).
const CodeMarkerOnGeneric = "OAK-T1008"

// specialization is one copy in the making: what stands for each type
// parameter, what the copy has to know about the function it copies, and
// the first thing it could not carry over.
type specialization struct {
	// bindings holds the spelling of each type parameter's argument.
	bindings map[string]ast.Expression
	// variants reports whether the declared sum type name has the variant.
	// `T.Variant(payload)` and `T.Variant` are a call and a field access to
	// the parser, which cannot know that `T` names a sum type; for a
	// declared type the compiler rewrites them before the checker runs
	// (compiler/variants.go), and for a type parameter the copy does, when
	// the argument is known. Nil where no declarations are at hand: the
	// shapes are then copied as they are written.
	variants func(name, variant string) bool
	// declaredGeneric holds, for each parameter and annotated local of the
	// template whose type names a type parameter, that type as written.
	declaredGeneric map[string]ast.Expression
	// literals are the function literals of the copy, for the checker to
	// know which captures a specialization cannot have
	// (reportGenericCapture).
	literals []*ast.FunctionLiteral
	// spell writes a type expression as the source writes it, for a
	// diagnostic; nil prints the expression.
	spell func(ast.Expression) string
	// refused is why the copy stopped, when it did.
	refused *notSpecialized
}

// spelled is a type expression as a diagnostic names it.
func (c *specialization) spelled(expr ast.Expression) string {
	if c.spell != nil {
		return c.spell(expr)
	}
	return ast.SourceSpelling(expr.String())
}

// notSpecialized is the first thing in a template that a specialization
// cannot carry: where the template writes it, and what the diagnostic says
// about it.
type notSpecialized struct {
	at ast.Node
	// what completes "the generic function f is not specialized: ...".
	what string
	// help says what to write instead, when there is something to write.
	help string
	// note replaces the note that the function written at the type has no
	// such limit, where that is not what is in the way.
	note string
	// mistake is set for what no function could be instantiated with: a
	// length that is no length at these arguments, a type that is not
	// passed to a function. That is an error of the call, reported there
	// as one, and not a limit of specialization.
	mistake bool
}

// oneNameNote is the note of a place that holds a type by one name.
const oneNameNote = "a type parameter stands for the whole type, and a place that holds a type by one name has no spelling for a type the source writes as an application (docs/spec/20-types.md section 11.2)"

// stop records why the copy stops, once: the first reason is the one
// nearest the construct, and every caller on the way out only passes the
// failure on. It reports false, for the copy functions to return.
func (c *specialization) stop(reason notSpecialized) bool {
	if c.refused == nil {
		c.refused = &reason
	}
	return false
}

// refuse stops the copy at a construct it does not carry.
func (c *specialization) refuse(at ast.Node, help string, format string, args ...any) bool {
	return c.stop(notSpecialized{at: at, what: fmt.Sprintf(format, args...), help: help})
}

// uncopied names a kind of syntax the copy has no case for, as a reader
// would: no name of the compiler's own types reaches a diagnostic.
func uncopied(node ast.Node) (what, help string) {
	switch n := node.(type) {
	case *ast.FunctionStatement:
		name := "a function"
		if n.Name != nil {
			name = "the function " + ast.SourceSpelling(n.Name.Value)
		}
		return name + " is declared inside its body, and a specialization does not carry a declaration", "declare it at package level"
	case *ast.FunctionTypeExpression:
		return "a function type stands where its body has an expression", ""
	case *ast.ADTType, *ast.InterfaceType, *ast.TagDeclaration, *ast.ProtocolDeclaration, *ast.ConcurrentDeclaration, *ast.LiteralsDeclaration:
		return "a declaration stands inside its body, and a specialization does not carry one", "declare it at package level"
	}
	return "its body holds a form that a specialization does not carry", ""
}

// substituteFunctionAST clones the template with every type spelling
// substituted: parameter types, return type, variable-declaration
// annotations, and generic applications inside the body.
//
// The declaration is the one node that is not copied whole, because an
// instance is not the declaration the template is: it has no type
// parameters and another name, and what the template declares about itself
// beyond its signature, body and effects is not the instance's
// (specializedDeclarationFields in the test lists each field and why).
func (c *specialization) substituteFunctionAST(template *ast.FunctionStatement, mangled string) (*ast.FunctionStatement, bool) {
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
	c.declaredGeneric = c.genericDeclarations(template)
	parameters, ok := c.substituteParameters(template.Parameters, "parameter")
	if !ok {
		return nil, false
	}
	specialized.Parameters = parameters
	returnType, ok := c.substituteType(template.ReturnType)
	if !ok {
		return nil, false
	}
	specialized.ReturnType = returnType
	body, ok := c.substituteExpr(template.Body)
	if !ok {
		return nil, false
	}
	specialized.Body = body
	return specialized, true
}

// substituteParameters copies a parameter list: a declaration's, a function
// literal's, the binders of a quantifier. kind names what the list
// declares, for a parameter that has the name of a type parameter: the
// substitution of identifiers would read that name as the type.
func (c *specialization) substituteParameters(parameters []*ast.FunctionParameter, kind string) ([]*ast.FunctionParameter, bool) {
	if parameters == nil {
		return nil, true
	}
	copies := make([]*ast.FunctionParameter, 0, len(parameters))
	for _, param := range parameters {
		if param == nil {
			copies = append(copies, nil)
			continue
		}
		if param.Name != nil {
			if _, shadows := c.bindings[param.Name.Value]; shadows {
				return nil, c.refuse(param.Name, "rename it", "the %s %s has the name of its type parameter %s, which a specialization would read as the type", kind, param.Name.Value, param.Name.Value)
			}
		}
		paramType, ok := c.substituteType(param.Type)
		if !ok {
			return nil, false
		}
		clone := *param
		clone.Name = cloneIdentifier(param.Name)
		clone.Type = paramType
		copies = append(copies, &clone)
	}
	return copies, true
}

// genericDeclarations maps each parameter and annotated local of the
// template whose declared type names a type parameter to that type. These
// are the bindings a function literal in the body cannot capture: a
// capture travels as an argument of a callee that is cloned for the call
// before any function is specialized (compiler/closures.go), and that
// pass takes the type of what it passes from the declaration, where a type
// parameter is no type yet. The locals are read as that pass reads them:
// every declaration anywhere in the body.
func (c *specialization) genericDeclarations(template *ast.FunctionStatement) map[string]ast.Expression {
	declared := map[string]ast.Expression{}
	note := func(name *ast.Identifier, written ast.Expression) {
		if name != nil && written != nil && c.namesTypeParameter(written) {
			declared[name.Value] = written
		}
	}
	for _, param := range template.Parameters {
		if param != nil {
			note(param.Name, param.Type)
		}
	}
	walkTemplateSyntax(reflect.ValueOf(template.Body), func(node any) {
		if declaration, isDeclaration := node.(*ast.VariableDeclaration); isDeclaration {
			note(declaration.Name, declaration.Type)
		}
	})
	return declared
}

// walkTemplateSyntax visits every node of the syntax under value: what a
// pointer points at, through the exported fields of each node, the
// elements of each list and the values of each map.
func walkTemplateSyntax(value reflect.Value, visit func(node any)) {
	switch value.Kind() {
	case reflect.Pointer:
		if !value.IsNil() {
			visit(value.Interface())
			walkTemplateSyntax(value.Elem(), visit)
		}
	case reflect.Interface:
		if !value.IsNil() {
			walkTemplateSyntax(value.Elem(), visit)
		}
	case reflect.Struct:
		if value.Type() == reflect.TypeOf(token.Token{}) {
			return
		}
		for i := 0; i < value.NumField(); i++ {
			if value.Type().Field(i).IsExported() {
				walkTemplateSyntax(value.Field(i), visit)
			}
		}
	case reflect.Slice:
		for i := 0; i < value.Len(); i++ {
			walkTemplateSyntax(value.Index(i), visit)
		}
	case reflect.Map:
		for _, key := range value.MapKeys() {
			walkTemplateSyntax(value.MapIndex(key), visit)
		}
	}
}

// namesTypeParameter reports whether a type expression names one of the
// type parameters being substituted.
func (c *specialization) namesTypeParameter(written ast.Expression) bool {
	switch t := written.(type) {
	case *ast.Identifier:
		_, bound := c.bindings[t.Value]
		return bound
	case *ast.IndexExpression:
		return c.namesTypeParameter(t.Left) || c.namesTypeParameter(t.Index)
	case *ast.InfixExpression:
		return c.namesTypeParameter(t.Left) || c.namesTypeParameter(t.Right)
	case *ast.FunctionTypeExpression:
		for _, parameter := range t.Parameters {
			if c.namesTypeParameter(parameter) {
				return true
			}
		}
		return c.namesTypeParameter(t.Return)
	}
	return false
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
// no spelling in that place, and the instantiation fails closed; held says
// what the place is, for the diagnostic.
func (c *specialization) substituteTypeName(name *ast.Identifier, held string) (*ast.Identifier, bool) {
	if name == nil {
		return nil, true
	}
	clone := *name
	if replacement, bound := c.bindings[name.Value]; bound {
		argument, isName := replacement.(*ast.Identifier)
		if !isName {
			return nil, c.stop(notSpecialized{
				at:   name,
				what: fmt.Sprintf("%s is %s here, and %s is written as one name", name.Value, c.spelled(replacement), held),
				help: "instantiate it at a type the source writes as one name, or write this without the type where the expected type is known",
				note: oneNameNote,
			})
		}
		clone.Value = argument.Value
	}
	return &clone, true
}

// qualifiedVariant reads `T.Variant` where T is a type parameter: the
// construction of a variant of the argument, qualified by its type
// (docs/spec/30-adts-patterns.md). The parser cannot tell the form from a
// field access or the callee of a method call, because it does not know
// which names are types; for a declared sum type a pass of the compiler
// rewrites it before the checker runs (compiler/variants.go), and a type
// parameter names no declared type until it has an argument. So the copy
// rewrites it, under that pass's conditions: the argument is a declared
// sum type and the member is one of its variants. Anything else is copied
// as it is written and judged by the checker, as it is for a declared
// type.
//
// It returns the type's name at the parameter's position and the variant,
// each a copy. An argument written as an application (Option[u8]) has no
// spelling as the one name a variant is qualified by, and the copy stops.
func (c *specialization) qualifiedVariant(expr ast.Expression) (typeName, variant *ast.Identifier, isVariant, ok bool) {
	access, isAccess := expr.(*ast.IndexExpression)
	if !isAccess || access == nil || !access.Dot || c.variants == nil {
		return nil, nil, false, true
	}
	parameter, isName := access.Left.(*ast.Identifier)
	member, isMember := access.Index.(*ast.Identifier)
	if !isName || !isMember {
		return nil, nil, false, true
	}
	replacement, bound := c.bindings[parameter.Value]
	if !bound {
		return nil, nil, false, true
	}
	argument, isOneName := replacement.(*ast.Identifier)
	if !isOneName {
		// Head[arguments]: the sum type is the head's.
		head := replacement
		for {
			application, isApplication := head.(*ast.IndexExpression)
			if !isApplication {
				break
			}
			head = application.Left
		}
		if name, named := head.(*ast.Identifier); named && c.variants(name.Value, member.Value) {
			return nil, nil, false, c.stop(notSpecialized{
				at:   parameter,
				what: fmt.Sprintf("%s is %s here, and a variant is qualified by a type written as one name", parameter.Value, c.spelled(replacement)),
				help: fmt.Sprintf("write .%s where the expected type is %s", member.Value, parameter.Value),
				note: oneNameNote,
			})
		}
		return nil, nil, false, true
	}
	if !c.variants(argument.Value, member.Value) {
		return nil, nil, false, true
	}
	named := *parameter
	named.Value = argument.Value
	return &named, cloneIdentifier(member), true, true
}

// substituteType substitutes a type expression of the template: the type
// of a parameter, a result, a declaration, a typed array literal, a
// binding a `try` declared. SubstituteTypeAST is the substitution. What it
// returns shares the template's leaves and puts the argument's spelling,
// which has no position, where a type parameter stood, so the instance
// takes a copy of its own in which every token stands where the type was
// written (ownedType).
func (c *specialization) substituteType(expr ast.Expression) (ast.Expression, bool) {
	substituted, ok := SubstituteTypeAST(expr, c.bindings)
	if !ok {
		// A length computed from const parameters that is no length at
		// these arguments ([N-4]T at N = 2) is the call's mistake.
		if length, operands, invalid := c.invalidLength(expr); invalid {
			written := ast.SourceSpelling(length.String())
			if strings.HasPrefix(written, "(") && strings.HasSuffix(written, ")") {
				written = written[1 : len(written)-1]
			}
			return nil, c.stop(notSpecialized{at: expr, mistake: true,
				what: fmt.Sprintf("the length %s of %s is %s here, which is not a length", written, c.spelled(expr), operands)})
		}
		return nil, c.refuse(expr, "", "the type %s is written in a form that the substitution of type parameters does not cover", c.spelled(expr))
	}
	owned, ok := ownedType(substituted, typeExpressionToken(expr))
	if !ok {
		return nil, c.refuse(expr, "", "the type %s is written in a form that the substitution of type parameters does not cover", c.spelled(expr))
	}
	return owned, true
}

// invalidLength finds, in a type expression, arithmetic over const
// parameters that does not fold to a length once the arguments stand in
// it: a negative difference, a division by zero, a product past the range
// of a length (SubstituteTypeAST, foldConstLength). It returns the
// arithmetic as the template writes it and as it reads with the arguments.
func (c *specialization) invalidLength(expr ast.Expression) (length ast.Expression, operands string, invalid bool) {
	switch t := expr.(type) {
	case *ast.InfixExpression:
		for _, side := range []ast.Expression{t.Left, t.Right} {
			if length, operands, invalid := c.invalidLength(side); invalid {
				return length, operands, true
			}
		}
		left, okLeft := SubstituteTypeAST(t.Left, c.bindings)
		right, okRight := SubstituteTypeAST(t.Right, c.bindings)
		if !okLeft || !okRight {
			return nil, "", false
		}
		leftLiteral, leftIsLiteral := left.(*ast.IntegerLiteral)
		rightLiteral, rightIsLiteral := right.(*ast.IntegerLiteral)
		if !leftIsLiteral || !rightIsLiteral {
			return nil, "", false
		}
		if _, folds := foldConstLength(t.Operator, leftLiteral.Value, rightLiteral.Value); folds {
			return nil, "", false
		}
		return t, fmt.Sprintf("%d %s %d", leftLiteral.Value, t.Operator, rightLiteral.Value), true
	case *ast.IndexExpression:
		for _, part := range []ast.Expression{t.Left, t.Index} {
			if length, operands, invalid := c.invalidLength(part); invalid {
				return length, operands, true
			}
		}
	case *ast.FunctionTypeExpression:
		for _, part := range append(append([]ast.Expression{}, t.Parameters...), t.Return) {
			if length, operands, invalid := c.invalidLength(part); invalid {
				return length, operands, true
			}
		}
	}
	return nil, "", false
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

func (c *specialization) substituteStmt(stmt ast.Statement) (ast.Statement, bool) {
	switch s := stmt.(type) {
	case nil:
		return nil, true
	case *ast.VariableDeclaration:
		// A local named like a type parameter would be rewritten by the
		// identifier substitution: fail closed rather than mis-instantiate.
		if s.Name != nil {
			if _, shadows := c.bindings[s.Name.Value]; shadows {
				return nil, c.refuse(s.Name, "rename it", "the local %s has the name of its type parameter %s, which a specialization would read as the type", s.Name.Value, s.Name.Value)
			}
		}
		declType, ok := c.substituteType(s.Type)
		if !ok {
			return nil, false
		}
		value, ok := c.substituteExpr(s.Value)
		if !ok {
			return nil, false
		}
		returnField, ok := c.substituteReturnField(s.ReturnField)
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
		value, ok := c.substituteExpr(s.Value)
		if !ok {
			return nil, false
		}
		clone := *s
		clone.Name, clone.Value = cloneIdentifier(s.Name), value
		return &clone, true
	case *ast.IndexAssignmentStatement:
		target, ok := c.substituteExpr(s.Target)
		if !ok {
			return nil, false
		}
		targetIndex, isIndex := target.(*ast.IndexExpression)
		if !isIndex {
			what, help := uncopied(s)
			return nil, c.refuse(s, help, "%s", what)
		}
		value, ok := c.substituteExpr(s.Value)
		if !ok {
			return nil, false
		}
		clone := *s
		clone.Target, clone.Value = targetIndex, value
		return &clone, true
	case *ast.ExpressionStatement:
		value, ok := c.substituteExpr(s.Expression)
		if !ok {
			return nil, false
		}
		clone := *s
		clone.Expression = value
		return &clone, true
	case *ast.WhileStatement:
		condition, ok := c.substituteExpr(s.Condition)
		if !ok {
			return nil, false
		}
		body, ok := c.substituteBlock(s.Body)
		if !ok {
			return nil, false
		}
		clone := *s
		clone.Condition, clone.Body = condition, body
		return &clone, true
	case *ast.UnsafeBlock:
		body, ok := c.substituteBlock(s.Body)
		if !ok {
			return nil, false
		}
		clone := *s
		clone.Body = body
		return &clone, true
	case *ast.BlockStatement:
		return c.substituteBlockAsStmt(s)
	case *ast.BreakStatement:
		// Nothing to substitute; a break inside a generic body is ordinary.
		clone := *s
		return &clone, true
	case *ast.DeferStatement:
		body, ok := c.substituteStmt(s.Body)
		if !ok {
			return nil, false
		}
		clone := *s
		clone.Body = body
		return &clone, true
	}
	what, help := uncopied(stmt)
	return nil, c.refuse(stmt, help, "%s", what)
}

// substituteReturnField copies what the return lowering recorded about a
// field it moved into a binding of its own (parser/return_record.go): the
// record's constructor and the annotation that typed the literal are types,
// and name a type parameter when the literal did.
func (c *specialization) substituteReturnField(field *ast.ReturnFieldContext) (*ast.ReturnFieldContext, bool) {
	if field == nil {
		return nil, true
	}
	constructor, ok := c.substituteTypeName(field.Constructor, "the constructor of a record literal")
	if !ok {
		return nil, false
	}
	annotation, ok := c.substituteType(field.Annotation)
	if !ok {
		return nil, false
	}
	clone := *field
	clone.Constructor, clone.Annotation, clone.Binding = constructor, annotation, cloneIdentifier(field.Binding)
	return &clone, true
}

func (c *specialization) substituteBlockAsStmt(block *ast.BlockStatement) (ast.Statement, bool) {
	substituted, ok := c.substituteBlock(block)
	if !ok {
		return nil, false
	}
	return substituted, true
}

func (c *specialization) substituteBlock(block *ast.BlockStatement) (*ast.BlockStatement, bool) {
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
		substituted, ok := c.substituteStmt(stmt)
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
func (c *specialization) substitutePattern(pattern ast.Pattern) (ast.Pattern, bool) {
	switch p := pattern.(type) {
	case nil:
		return nil, true
	case *ast.WildcardPattern:
		clone := *p
		return &clone, true
	case *ast.BindingPattern:
		ascribed, ok := c.substituteType(p.Ascribed)
		if !ok {
			return nil, false
		}
		clone := *p
		clone.Name, clone.Ascribed = cloneIdentifier(p.Name), ascribed
		return &clone, true
	case *ast.LiteralPattern:
		value, ok := c.substituteExpr(p.Value)
		if !ok {
			return nil, false
		}
		clone := *p
		clone.Value = value
		return &clone, true
	case *ast.VariantPattern:
		typeName, ok := c.substituteTypeName(p.TypeName, "the type of a variant pattern")
		if !ok {
			return nil, false
		}
		payload, ok := c.substitutePattern(p.Payload)
		if !ok {
			return nil, false
		}
		clone := *p
		clone.TypeName, clone.Variant, clone.Payload = typeName, cloneIdentifier(p.Variant), payload
		return &clone, true
	}
	what, help := uncopied(pattern)
	return nil, c.refuse(pattern, help, "%s", what)
}

// substituteExpr copies one expression under bindings, for a caller that
// has an expression and no function to specialize: the predicate of a
// refinement template (refinement_templates.go).
func substituteExpr(expr ast.Expression, bindings map[string]ast.Expression) (ast.Expression, bool) {
	return (&specialization{bindings: bindings}).substituteExpr(expr)
}

func (c *specialization) substituteExpr(expr ast.Expression) (ast.Expression, bool) {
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
		if replacement, bound := c.bindings[e.Value]; bound {
			if ident, isIdent := replacement.(*ast.Identifier); isIdent {
				clone := *ident
				clone.Token = e.Token
				return &clone, true
			}
			// An argument spelled as an application (Box[u8]) or a
			// constant: a copy of its own for each place it stands in.
			owned, ok := ownedType(replacement, e.Token)
			if !ok {
				return nil, c.refuse(e, "", "%s is %s here, which has no spelling where its body names it", e.Value, c.spelled(replacement))
			}
			return owned, true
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
		right, ok := c.substituteExpr(e.Right)
		if !ok {
			return nil, false
		}
		clone := *e
		clone.Right = right
		return &clone, true
	case *ast.InfixExpression:
		left, okL := c.substituteExpr(e.Left)
		right, okR := c.substituteExpr(e.Right)
		if !okL || !okR {
			return nil, false
		}
		clone := *e
		clone.Left, clone.Right = left, right
		return &clone, true
	case *ast.IndexExpression:
		// `T.Variant`: the variant of the argument, without a payload.
		if typeName, variant, isVariant, ok := c.qualifiedVariant(e); !ok {
			return nil, false
		} else if isVariant {
			return &ast.VariantExpression{BaseNode: e.BaseNode, Token: e.Token, TypeName: typeName, Variant: variant}, true
		}
		left, okL := c.substituteExpr(e.Left)
		index, okI := c.substituteExpr(e.Index)
		if !okL || !okI {
			return nil, false
		}
		clone := *e
		clone.Left, clone.Index = left, index
		return &clone, true
	case *ast.InvocationExpression:
		// `T.Variant(payload)`: one argument is the payload, as where the
		// type is declared (compiler/variants.go).
		if len(e.Arguments) == 1 {
			if typeName, variant, isVariant, ok := c.qualifiedVariant(e.Function); !ok {
				return nil, false
			} else if isVariant {
				payload, ok := c.substituteExpr(e.Arguments[0])
				if !ok {
					return nil, false
				}
				return &ast.VariantExpression{BaseNode: e.BaseNode, Token: e.Token, TypeName: typeName, Variant: variant, Payload: payload}, true
			}
		}
		// A bound type parameter in callee position becomes its concrete
		// spelling: T(x) instantiates to u32(x), and inner[T](y) to
		// inner[u32](y) — nested generic calls re-resolve concretely.
		function, ok := c.substituteExpr(e.Function)
		if !ok {
			return nil, false
		}
		clone := *e
		clone.Function, clone.Arguments = function, nil
		if e.Arguments != nil {
			clone.Arguments = make([]ast.Expression, 0, len(e.Arguments))
		}
		for _, arg := range e.Arguments {
			substituted, ok := c.substituteExpr(arg)
			if !ok {
				return nil, false
			}
			clone.Arguments = append(clone.Arguments, substituted)
		}
		return &clone, true
	case *ast.MatchExpression:
		scrutinee, ok := c.substituteExpr(e.Scrutinee)
		if !ok {
			return nil, false
		}
		clone := *e
		clone.Scrutinee, clone.Arms = scrutinee, nil
		if e.Arms != nil {
			clone.Arms = make([]*ast.MatchArm, 0, len(e.Arms))
		}
		for _, arm := range e.Arms {
			pattern, ok := c.substitutePattern(arm.Pattern)
			if !ok {
				return nil, false
			}
			body, ok := c.substituteExpr(arm.Body)
			if !ok {
				return nil, false
			}
			copied := *arm
			copied.Pattern, copied.Body = pattern, body
			clone.Arms = append(clone.Arms, &copied)
		}
		return &clone, true
	case *ast.VariantExpression:
		typeName, ok := c.substituteTypeName(e.TypeName, "the type of a variant")
		if !ok {
			return nil, false
		}
		payload, ok := c.substituteExpr(e.Payload)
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
		block, ok := c.substituteBlock(e.Block)
		if !ok {
			return nil, false
		}
		clone := *e
		clone.Block = block
		return &clone, true
	case *ast.SliceExpression:
		seq, okS := c.substituteExpr(e.Seq)
		low, okLo := c.substituteExpr(e.Low)
		high, okH := c.substituteExpr(e.High)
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
		typeName, ok := c.substituteTypeName(e.TypeName, "the constructor of a record literal")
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
			value, ok := c.substituteExpr(current)
			if !ok {
				return nil, false
			}
			manifest, ok := c.substituteType(field.Manifest)
			if !ok {
				return nil, false
			}
			copied := field
			copied.Value, copied.Manifest, copied.Tags = value, manifest, nil
			if field.Tags != nil {
				copied.Tags = make([]ast.FieldTag, 0, len(field.Tags))
			}
			for _, tag := range field.Tags {
				tagValue, ok := c.substituteExpr(tag.Value)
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
			value, ok := c.substituteExpr(current)
			if !ok {
				return nil, false
			}
			clone.Fields[name] = value
		}
		return &clone, true
	case *ast.ArrayLiteral:
		// The type of a typed literal (`[2]T{ x, x }`) is a type position.
		literalType, ok := c.substituteType(e.Type)
		if !ok {
			return nil, false
		}
		clone := *e
		clone.Type, clone.Elements = literalType, nil
		if e.Elements != nil {
			clone.Elements = make([]ast.Expression, 0, len(e.Elements))
		}
		for _, element := range e.Elements {
			value, ok := c.substituteExpr(element)
			if !ok {
				return nil, false
			}
			clone.Elements = append(clone.Elements, value)
		}
		return &clone, true
	// A function literal is a function written where its value is used
	// (docs/spec/10-syntax.md section 3c): its parameters, its result and
	// its body are copied as a declaration's are. The literal lists its
	// parameter names twice, with and without their annotations, and the
	// two lists hold the same names; so do the copies.
	case *ast.FunctionLiteral:
		parameters, ok := c.substituteParameters(e.Parameters, "parameter of a function literal")
		if !ok {
			return nil, false
		}
		result, ok := c.substituteType(e.ReturnType)
		if !ok {
			return nil, false
		}
		body, ok := c.substituteBlock(e.Body)
		if !ok {
			return nil, false
		}
		clone := *e
		clone.Parameters, clone.ReturnType, clone.Body, clone.Arguments = parameters, result, body, nil
		if e.Arguments != nil {
			clone.Arguments = make([]*ast.Identifier, 0, len(e.Arguments))
		}
		for i, name := range e.Arguments {
			if i < len(e.Parameters) && e.Parameters[i] != nil && e.Parameters[i].Name == name {
				clone.Arguments = append(clone.Arguments, parameters[i].Name)
				continue
			}
			if name != nil {
				if _, shadows := c.bindings[name.Value]; shadows {
					return nil, c.refuse(name, "rename it", "the parameter of a function literal %s has the name of its type parameter %s, which a specialization would read as the type", name.Value, name.Value)
				}
			}
			clone.Arguments = append(clone.Arguments, cloneIdentifier(name))
		}
		c.literals = append(c.literals, &clone)
		return &clone, true
	// A quantifier's binders are declared like parameters and range over
	// their types (docs/spec/10-syntax.md section 3e): `forall (v: T)`
	// enumerates the argument.
	case *ast.QuantifierExpression:
		binders, ok := c.substituteParameters(e.Binders, "binder")
		if !ok {
			return nil, false
		}
		var body *ast.BlockExpression
		if e.Body != nil {
			copied, ok := c.substituteExpr(e.Body)
			if !ok {
				return nil, false
			}
			body = copied.(*ast.BlockExpression)
		}
		clone := *e
		clone.Binders, clone.Body = binders, body
		return &clone, true
	}
	what, help := uncopied(expr)
	return nil, c.refuse(expr, help, "%s", what)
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
	// A value parameter's argument is held to its kind at every site
	// that gives one (holdValueArgument, value_arguments.go), this one
	// too, though no program reaches it with a value parameter today.
	for index, parameter := range template.TypeParams {
		if constant, isConstant := args[index].(*ConstIntType); isConstant && isConstParameter(parameter) {
			if !tc.holdValueArgument(expr, template.Name.Value, parameter, constant) {
				return
			}
		}
	}
	// As for an unconstrained template (invokeInstantiated).
	for index, arg := range args {
		if !tc.requireFunctionTypeArgument(expr, template.Name.Value, index, arg) {
			return
		}
	}
	mangled, ok := tc.instantiateFunctionTemplate(template, args, expr)
	if !ok {
		return
	}
	expr.Function = &ast.Identifier{Token: template.Name.Token, Value: mangled}
	// The call is a call of the instance from here on, and its record is
	// the instance's (docs/spec/83-modules.md section 3.4). The call of an
	// unconstrained function is rewritten first and typed again under the
	// instance's name (invokeInstantiated), which makes the record. This
	// one was typed under the name the program wrote, since its contract
	// is checked there, and kept that name's record: for a function
	// declared inside a body a value in scope, where the instance of a
	// template that reads nothing of the body is a function of the
	// program and its call of itself the function's own. The tail
	// lowering, the borrow checker's region contract and the effect
	// analysis read the record.
	expr.CheckedBinding = ast.CallValue
	instance, _ := tc.env.Get(mangled)
	tc.recordDeclaredCallee(expr, instance, false)
}
