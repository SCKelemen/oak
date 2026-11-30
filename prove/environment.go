package prove

import (
	"errors"
	"fmt"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/codegen"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/typechecker"
)

// A theorem over package state quantifies over its input state. The
// interpreter enumerates explicit arguments, so it cannot use the current
// host measurement or a mutable binding's initializer as a universal input.
// Unavailable bindings carry errors through normal evaluation, including
// indirect calls and initializers of dependent globals. Independent theorems
// can share this environment without mutating its root.
func proofEnvironment(model *compiler.SemanticModel) (*object.Environment, error) {
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	// An initializer's operation may yield a NaN, and which is the
	// implementation's (docs/spec/20-types.md section 11.3.3): the package
	// loads with them tracked, so a global holds one as some NaN and a
	// theorem that reads its bits is not decided on the interpreter's
	// choice. The root keeps the record only when it yielded one
	// (loadedSomeNaN), which is what the exhaustive rung asks.
	loaded := &object.NaNs{}
	env.SetEvaluation(object.Evaluation{NaNs: loaded})
	defer func() {
		if loaded.Yielded() == 0 {
			env.SetEvaluation(object.Evaluation{})
		}
	}()
	var variable map[string]bool
	unavailable := map[*object.Error]bool{}
	for _, stmt := range model.Tree.Root.Statements {
		decl, global := stmt.(*ast.VariableDeclaration)
		if global && decl.Name != nil {
			if variable == nil {
				variable = codegen.VariableGlobalValues(model.Tree.Root)
			}
			_, target := typechecker.TargetConstantCall(decl.Value)
			if variable[decl.Name.Value] || decl.Measured != nil || target || decl.Section != "" || decl.Threadgroup ||
				typechecker.ContainsAtomicStorage(model.TypeChecker.Env().CheckedDeclarationType(decl)) {
				problem := &object.Error{Message: fmt.Sprintf("package state %s is not quantified by the finite decider", decl.Name.Value)}
				unavailable[problem] = true
				env.Set(decl.Name.Value, problem)
				continue
			}
		}
		if fn, ok := stmt.(*ast.FunctionStatement); ok && len(fn.Dispatch) > 0 {
			// Proofs describe the Oak body on every host.
			source := *fn
			source.Dispatch = nil
			stmt = &source
		}
		if problem, failed := evaluator.Eval(stmt, env).(*object.Error); failed {
			if global && decl.Name != nil && unavailable[problem] {
				env.Set(decl.Name.Value, problem)
				continue
			}
			return nil, errors.New(problem.Message)
		}
	}
	return env, nil
}
