package prove

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
)

// CheckProgramWithLean admits a checked projection as evidence about its Oak
// source. The extraction's bounds, division, shift and conversion defaults
// agree with completed Oak executions. A universal claim using those defaults
// also needs evidence that the source cannot trap on an admitted input.
func CheckProgramWithLean(model *compiler.SemanticModel, leanBinary, path, projection string, results []Result) ([]Result, error) {
	if model == nil || model.Tree == nil || model.Tree.Root == nil || model.TypeChecker == nil {
		return results, fmt.Errorf("prove: the Lean source check requires a checked program")
	}
	checked, err := CheckWithLean(leanBinary, path, projection, results)
	if err != nil {
		return results, err
	}
	functions, err := proofFunctions(model.Tree.Root)
	if err != nil {
		return results, err
	}
	var decls *asm.Declarations
	for i, r := range checked {
		if r.Status != Proved || results[i].Status != Open {
			continue
		}
		fn := functions[r.Name]
		if fn == nil || !fn.Theorem {
			return results, fmt.Errorf("prove: no checked source theorem %s", r.Name)
		}
		operation := projectionRequiresTotality(fn, functions, model)
		if operation == "" {
			continue
		}
		if decls == nil {
			d := declarationsOf(model.Tree.Root, model.TypeChecker)
			decls = &d
		}
		stated, callees, guards, reason := forDecider(model.TypeChecker, fn, functions, *decls)
		if reason == "" && asm.CheckTheoremTotality(stated, callees, guards, *decls) {
			continue
		}
		checked[i] = results[i]
		checked[i].Detail += fmt.Sprintf(" (Lean checked the projection, but source totality for %s was not established)", operation)
	}
	return checked, nil
}

// Follow the free calls in the checked source. A read inside a helper has
// the same source obligation as a read in the theorem itself. The matching
// totalized operations are specified in docs/spec/95-extraction.md section 3.
func projectionRequiresTotality(root *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, model *compiler.SemanticModel) string {
	visited := map[*ast.FunctionStatement]bool{}
	pending := []*ast.FunctionStatement{root}
	for len(pending) > 0 {
		fn := pending[len(pending)-1]
		pending = pending[:len(pending)-1]
		if visited[fn] {
			continue
		}
		visited[fn] = true
		reason := ""
		walkAST(fn.Body, func(n ast.Node) {
			if reason != "" {
				return
			}
			switch e := n.(type) {
			case *ast.IndexExpression:
				if !e.Dot {
					reason = "array or view indexing"
				}
			case *ast.SliceExpression:
				reason = "a view window"
			case *ast.InfixExpression:
				switch e.Operator {
				case "/", "%":
					reason = "division or remainder"
				case "<<", ">>":
					reason = "a shift count"
				}
			case *ast.QuantifierExpression:
				reason = "an ordered quantifier body"
			case *ast.InvocationExpression:
				id, ok := e.Function.(*ast.Identifier)
				if !ok {
					// Generic and receiver calls must establish source safety
					// through the checker when their own target is not a free name.
					reason = "an indirect or receiver call"
					return
				}
				if callee := functions[id.Value]; callee != nil {
					pending = append(pending, callee)
					return
				}
				switch {
				case id.Value == "subslice":
					reason = "a view window"
				case strings.Contains(id.Value, "_trunc_f"):
					reason = "a float-to-integer conversion"
				default:
					if _, _, refined := model.TypeChecker.Refinement(id.Value); refined {
						reason = "a refinement construction"
					}
				}
			}
		})
		if reason != "" {
			return reason
		}
	}
	return ""
}
