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
	// choice. A global whose initializer observed which NaN it was — its
	// bits as an integer, a Bool compared from them — or read a global
	// that did holds an ordinary value with the choice in it: it is
	// marked derived, and a tracked evaluation that reads it counts an
	// observation (loadGlobal). After the load the root carries the set
	// of derived globals, shared by every scope under it, and the load's
	// record only when the load yielded or observed a NaN
	// (loadedSomeNaN), which is what the exhaustive rung asks.
	loaded := &object.NaNs{}
	env.TrackDerivedGlobals()
	env.SetEvaluation(object.Evaluation{NaNs: loaded})
	defer func() {
		if loaded.Yielded() == 0 && loaded.Observed() == 0 {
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
		name := ""
		if global && decl.Name != nil {
			name = decl.Name.Value
		}
		result, stopped := loadStatement(env, loaded, name, func() object.Object { return evaluator.Eval(stmt, env) })
		if problem, failed := result.(*object.Error); failed {
			if name != "" && (stopped || unavailable[problem]) {
				// A global the load could not compute carries the
				// failure to whatever reads it: a theorem that does is
				// open, and the others are not touched.
				unavailable[problem] = true
				env.Set(name, problem)
				continue
			}
			return nil, errors.New(problem.Message)
		}
	}
	return env, nil
}

// loadStatement evaluates one top-level statement of the package under the
// load's record. A global (name is not empty) whose initializer observed
// which NaN an operation yielded, or read a derived global, is marked
// derived in env. The evaluation is guarded like a tracked case
// (evaluator.GuardSomeNaN): an unclassified use of an operation's NaN
// stops it, which is an observation and — stopped — a failed initializer,
// never a panic out of the command.
func loadStatement(env *object.Environment, loaded *object.NaNs, name string, eval func() object.Object) (result object.Object, stopped bool) {
	before := loaded.Observed()
	result, stopped = evaluator.GuardSomeNaN(loaded, eval)
	if name != "" && loaded.Observed() != before {
		env.MarkDerivedGlobal(name)
	}
	return result, stopped
}
