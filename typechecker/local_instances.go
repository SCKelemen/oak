package typechecker

// Instances of a generic function that reads the body it is declared in.
//
// A function declared inside a body is the function it would be at package
// level, with one scope more: what its body names is read where it is
// declared, from the declaration backwards (docs/spec/10-syntax.md
// section 3). For a function that is not generic the checker reads the
// body there and then. A generic function is a template, and its body is
// read when an instance is made, which is where it is first called: the
// instance was checked at package level, with the names of the generic
// functions around the template and nothing else of the body. So a
// template that named a function declared before it in the same body, or a
// parameter or a local of the function around it, named nothing
// (OAK-T1001), and one that named a function of the body which hides a
// function of the package called the package's, on every lane.
//
// What a template reads of the bodies around it is found where it is
// declared (noteLocalTemplate), and a template that reads anything there,
// or calls one that does, is bound to the body: an instance of it is
// checked with those bindings as they stood at the declaration, and it is
// a function of the body, placed after the template once the program is
// checked (placeLocalInstances). From there every stage has a function
// declared inside a body, as if the program had written the instance: the
// interpreter runs it in the environment it was declared in, the backends
// emit it as they emit any function of a body, and a capture is refused
// where code is generated under the code of the function that is not
// generic (OAK-T0401, closures.go). A template that reads nothing of the
// body keeps its instances among the functions of the program
// (docs/spec/20-types.md section 11.2).

import (
	"fmt"
	"reflect"

	"github.com/SCKelemen/oak/ast"
)

// functionAsLiteral is a declared function in the shape the capture
// analysis reads (closureCaptures): its own name, its type parameters, its
// receiver and its parameters are its binders, and its body is a block.
func functionAsLiteral(stmt *ast.FunctionStatement) *ast.FunctionLiteral {
	binders := []*ast.Identifier{stmt.Name}
	for _, parameter := range stmt.TypeParams {
		if parameter != nil && parameter.Name != nil {
			binders = append(binders, parameter.Name)
		}
	}
	if stmt.Receiver != nil && stmt.Receiver.Name != nil {
		binders = append(binders, stmt.Receiver.Name)
	}
	for _, parameter := range stmt.Parameters {
		if parameter != nil && parameter.Name != nil {
			binders = append(binders, parameter.Name)
		}
	}
	body, isBlock := stmt.Body.(*ast.BlockExpression)
	block := &ast.BlockStatement{Statements: []ast.Statement{&ast.ExpressionStatement{Expression: stmt.Body}}}
	if isBlock && body.Block != nil {
		block = body.Block
	}
	return &ast.FunctionLiteral{Arguments: binders, Body: block}
}

// noteLocalTemplate records what a generic function declared inside a body
// reads of the bodies around it, where the checker first meets it: the
// place the declaration stands, with the scope as it is there. stmt is the
// declaration and template the copy the checker keeps it as, numbered in
// the order the declarations are met.
func (tc *TypeChecker) noteLocalTemplate(stmt, template *ast.FunctionStatement, order int) {
	if tc.localTemplateOrder == nil {
		tc.localTemplateOrder = make(map[*ast.FunctionStatement]int)
		tc.localTemplateStatements = make(map[*ast.FunctionStatement]*ast.FunctionStatement)
		tc.localTemplateReads = make(map[*ast.FunctionStatement]map[string]*TypeScheme)
		tc.boundTemplates = make(map[*ast.FunctionStatement]bool)
	}
	tc.localTemplateOrder[template] = order
	tc.localTemplateStatements[template] = stmt
	tc.nameLocalRegionSignature(stmt, template.Name.Value)
	if stmt.Body == nil || tc.globalEnv == nil {
		return
	}
	reads := make(map[string]*TypeScheme)
	constrained := make(map[string]*ast.FunctionStatement)
	bound := false
	tc.closureCaptures(functionAsLiteral(stmt), func(name string) bool {
		for env := tc.env; env != nil && env != tc.globalEnv; env = env.outer {
			// A generic function of the body is found by its template
			// where the instance is made (templateInScope); this one is
			// bound to the body when that one is.
			if local, isTemplate := tc.localTemplates[env][name]; isTemplate {
				bound = bound || tc.boundTemplates[local]
				if typeParamsConstrained(local.TypeParams) {
					constrained[name] = local
				}
				return false
			}
			if scheme, held := env.store[name]; held {
				reads[name] = scheme
				return true
			}
		}
		return false
	})
	// A function with a constraint is called by its name and its
	// contract, which the scope that declares it holds
	// (checkInvocationExpression): a function that calls itself names
	// itself there.
	if typeParamsConstrained(template.TypeParams) {
		constrained[stmt.Name.Value] = template
	}
	if len(reads) != 0 {
		tc.localTemplateReads[template] = reads
	}
	if len(constrained) != 0 {
		if tc.localTemplateCallees == nil {
			tc.localTemplateCallees = make(map[*ast.FunctionStatement]map[string]*ast.FunctionStatement)
		}
		tc.localTemplateCallees[template] = constrained
	}
	tc.boundTemplates[template] = bound || len(reads) != 0
}

// instanceScope is the scope the body of an instance is checked in, and
// whether the instance is a function of the body its template was declared
// in. An instance of a template that reads nothing of a body is checked at
// package level. One that does is checked with what its template read
// there, as it stood at the declaration: what the body declares after the
// template is not in scope in it, as it is not in a function that is not
// generic.
//
// The generic functions of the body are found by their templates
// (templateInScope), and one with a constraint is called by its name
// besides: the scope holds it under that name, with its contract, where
// the template names one. The call of a constrained function of the body
// from another generic function of that body, and its call of itself,
// named nothing (OAK-T1001).
func (tc *TypeChecker) instanceScope(template *ast.FunctionStatement, mangled string) (*TypeEnvironment, bool) {
	bound := tc.boundTemplates[template]
	constrained := tc.localTemplateCallees[template]
	if tc.globalEnv == nil || !bound && len(constrained) == 0 {
		return tc.globalEnv, false
	}
	scope := NewEnclosedTypeEnvironment(tc.globalEnv)
	for name, local := range constrained {
		if tc.localTemplates[scope] == nil {
			tc.localTemplates[scope] = make(map[string]*ast.FunctionStatement)
		}
		tc.localTemplates[scope][name] = local
		if declared := tc.localTemplateScopes[local]; declared != nil {
			if scheme, held := declared.store[name]; held {
				scope.store[name] = scheme
			}
		}
	}
	if !bound {
		return scope, false
	}
	for name, scheme := range tc.localTemplateReads[template] {
		scope.store[name] = scheme
	}
	// The instances that are functions of the bodies around the template
	// are in scope with it. A template checked against its contract where
	// it is declared has its calls of generic functions rewritten there,
	// so its copy names such an instance already.
	for declared := tc.localTemplateScopes[template]; declared != nil && declared != tc.globalEnv; declared = declared.outer {
		for name, scheme := range declared.store {
			if _, isInstance := tc.boundInstanceScopes[name]; isInstance {
				if _, held := scope.store[name]; !held {
					scope.store[name] = scheme
				}
			}
		}
	}
	if tc.boundInstanceScopes == nil {
		tc.boundInstanceScopes = make(map[string]*TypeEnvironment)
	}
	tc.boundInstanceScopes[mangled] = scope
	return scope, true
}

// instanceChecked puts an instance that is a function of a body in scope
// where its template is: from the template's declaration to the end of its
// block, which is where a call of the template can stand. The instance is
// a declared function there, as the function written at the type would be
// (noteDeclaredFunction).
func (tc *TypeChecker) instanceChecked(template *ast.FunctionStatement, mangled string) {
	scope, bound := tc.boundInstanceScopes[mangled]
	if !bound {
		return
	}
	scheme, checked := scope.store[mangled]
	if !checked || scheme == nil {
		return
	}
	tc.noteDeclaredFunction(scheme)
	if declared := tc.localTemplateScopes[template]; declared != nil {
		declared.store[mangled] = scheme
	}
}

// nameInstanceHere makes an instance that is a function of a body nameable
// where the checker is. Where the template is in scope its instance is
// (instanceChecked), except in the body of another instance, which is
// checked in a scope of its own: there the name is added to that scope.
func (tc *TypeChecker) nameInstanceHere(mangled string) {
	scope, bound := tc.boundInstanceScopes[mangled]
	if !bound || tc.env == nil || tc.env == tc.globalEnv {
		return
	}
	if _, nameable := tc.env.Get(mangled); nameable {
		return
	}
	scheme, declared := scope.store[mangled]
	if !declared || scheme == nil {
		return
	}
	outermost := tc.env
	for outermost.outer != nil && outermost.outer != tc.globalEnv {
		outermost = outermost.outer
	}
	outermost.store[mangled] = scheme
	tc.noteDeclaredFunction(scheme)
}

// placeLocalInstances puts each instance that is a function of a body
// after the declaration of its template, in the block that holds it, once
// the program is checked. A block is walked by position while it is
// checked, so nothing is added to one before.
func (tc *TypeChecker) placeLocalInstances(program *ast.Program) {
	if len(tc.localInstances) == 0 || program == nil {
		return
	}
	walkTemplateSyntax(reflect.ValueOf(program.Statements), func(node any) {
		block, isBlock := node.(*ast.BlockStatement)
		if !isBlock || len(tc.localInstances) == 0 {
			return
		}
		for i := 0; i < len(block.Statements); i++ {
			declaration, isFunction := block.Statements[i].(*ast.FunctionStatement)
			if !isFunction {
				continue
			}
			instances := tc.localInstances[declaration]
			if len(instances) == 0 {
				continue
			}
			delete(tc.localInstances, declaration)
			placed := make([]ast.Statement, 0, len(block.Statements)+len(instances))
			placed = append(placed, block.Statements[:i+1]...)
			for _, instance := range instances {
				placed = append(placed, instance)
			}
			placed = append(placed, block.Statements[i+1:]...)
			block.Statements = placed
			// The statements a `defer` moved to the end of the block are
			// counted by position (ast.BlockStatement).
			if block.DeferredFrom > i {
				block.DeferredFrom += len(instances)
			}
			for j, at := range block.DeferredAt {
				if at > i {
					block.DeferredAt[j] += len(instances)
				}
			}
			i += len(instances)
		}
	})
	// A declaration is a statement of a block, so every instance has a
	// place. One that had none would be named by the calls of its template
	// and declared nowhere: that is the compiler's failure and no error
	// of the program (docs/spec/15-diagnostics.md section 13), and it
	// stops here instead of in a later stage.
	for declaration := range tc.localInstances {
		panic(fmt.Sprintf("typechecker: the instances of %s have no place in the body that declares it", ast.SourceSpelling(declaration.Name.Value)))
	}
}
