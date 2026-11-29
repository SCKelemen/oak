package prove

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/typechecker"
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
				if fn != root && isFunctionParam(fn, id.Value) {
					// Concrete callbacks bound to this parameter are already
					// enqueued at the call sites of fn.
					return
				}
				if callee := functions[id.Value]; callee != nil {
					pending = append(pending, callee)
					// Higher-order calls specialize named function arguments in
					// codegen/lean/specialization.go; inspect every callback body
					// too, and fail closed on any non-named callback argument.
					if len(e.Arguments) != len(callee.Parameters) {
						reason = "an indirect or receiver call"
						return
					}
					for i, param := range callee.Parameters {
						if _, isFunc := param.Type.(*ast.FunctionTypeExpression); !isFunc {
							continue
						}
						argID, isIdent := e.Arguments[i].(*ast.Identifier)
						if !isIdent {
							reason = "an indirect or receiver call"
							return
						}
						if fn != root && isFunctionParam(fn, argID.Value) {
							continue
						}
						if argFn := functions[argID.Value]; argFn != nil {
							pending = append(pending, argFn)
						} else {
							reason = "an indirect or receiver call"
							return
						}
					}
					return
				}
				switch {
				case id.Value == "subslice":
					reason = "a view window"
				case strings.Contains(id.Value, "_trunc_f"):
					reason = "a float-to-integer conversion"
				case isKnownTotalLeanBuiltin(id.Value):
				default:
					if _, _, refined := model.TypeChecker.Refinement(id.Value); refined {
						reason = "a refinement construction"
					} else {
						reason = "an indirect or receiver call"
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

func isFunctionParam(fn *ast.FunctionStatement, name string) bool {
	if fn == nil {
		return false
	}
	for _, p := range fn.Parameters {
		if p != nil && p.Name != nil && p.Name.Value == name {
			_, isFunc := p.Type.(*ast.FunctionTypeExpression)
			return isFunc
		}
	}
	return false
}

// isKnownTotalLeanBuiltin reports builtins whose Lean extraction in
// codegen/lean/lean.go either cannot trap in Oak or models traps explicitly
// via Option.none. Any call outside functions and this allowlist fails
// closed in projectionRequiresTotality.
func isKnownTotalLeanBuiltin(name string) bool {
	switch name {
	case "assert", "assert_eq", "assert_ne",
		"str_bytes", "str_from_utf8", "len", "is_valid_utf8", "view_as", "view", "span",
		"u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "f32", "f64":
		return true
	}
	if typechecker.FloatIntrinsicName(name) {
		return true
	}
	if _, op, source, ok := typechecker.ConversionParts(name); ok {
		if op == "trunc" && (source == "f32" || source == "f64") {
			return false
		}
		switch op {
		case "trunc", "bits", "saturating", "checked", "round":
			return true
		}
	}
	return false
}
