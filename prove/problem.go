package prove

import (
	"fmt"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
)

// ProblemFor serializes the named theorem for the Oak solver
// (prove/solver/bdd.oak) under the variable order that decided it and the
// node budget given: the same lowering the bit-level decider ran, so the
// Oak solver replays the decision and the two are compared on the verdict
// and the node count. The reason names what keeps the theorem from the
// bit level.
func ProblemFor(model *compiler.SemanticModel, name, order string, budget int) (asm.Problem, string, error) {
	stated, callees, guards, decls, reason, err := deciderInputs(model, name)
	if err != nil || reason != "" {
		return asm.Problem{}, reason, err
	}
	problem, reason, ok := asm.ExportProblem(stated, callees, guards, decls, order, budget)
	if !ok {
		return asm.Problem{}, reason, nil
	}
	return problem, "", nil
}

// deciderInputs restates the named theorem for the decider as the ladder
// does (forDecider, declarationsOf).
func deciderInputs(model *compiler.SemanticModel, name string) (*ast.FunctionStatement, map[string]*ast.FunctionStatement, map[string]asm.Guard, asm.Declarations, string, error) {
	if model == nil || model.Tree == nil || model.Tree.Root == nil || model.TypeChecker == nil {
		return nil, nil, nil, asm.Declarations{}, "", fmt.Errorf("prove: no checked program")
	}
	functions, err := proofFunctions(model.Tree.Root)
	if err != nil {
		return nil, nil, nil, asm.Declarations{}, "", err
	}
	theorem := functions[name]
	if theorem == nil || !theorem.Theorem {
		return nil, nil, nil, asm.Declarations{}, "", fmt.Errorf("prove: no theorem %s", name)
	}
	decls := declarationsOf(model.Tree.Root, model.TypeChecker)
	stated, callees, guards, reason := forDecider(model.TypeChecker, theorem, functions, decls)
	return stated, callees, guards, decls, reason, nil
}

// A theorem and a direct call resolve in the free function namespace. A
// receiver-qualified declaration with the same spelling is a different body.
func proofFunctions(root *ast.Program) (map[string]*ast.FunctionStatement, error) {
	functions := make(map[string]*ast.FunctionStatement)
	for _, stmt := range root.Statements {
		fn, ok := stmt.(*ast.FunctionStatement)
		if !ok || fn.Name == nil || fn.Receiver != nil {
			continue
		}
		name := fn.Name.Value
		if functions[name] != nil {
			return nil, fmt.Errorf("prove: duplicate function declaration %s", name)
		}
		functions[name] = fn
	}
	return functions, nil
}
