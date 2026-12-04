package prove

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/object"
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
	var loaded *object.Environment
	var globals map[string]ast.Expression
	for i, r := range checked {
		if r.Status != Proved || results[i].Status != Open {
			continue
		}
		fn := functions[r.Name]
		if fn == nil || !fn.Theorem {
			return results, fmt.Errorf("prove: no checked source theorem %s", r.Name)
		}
		// The projection defines a global by its initializer, and Lean
		// computes that with its own floats: one implementation's NaN
		// (docs/spec/20-types.md section 11.3.3). A proof over a global
		// that holds an operation's NaN, or was computed from which one
		// it is, is a proof about that NaN only.
		if loaded == nil {
			if loaded, err = proofEnvironment(model); err != nil {
				return results, fmt.Errorf("prove: loading the program in the interpreter: %w", err)
			}
		}
		if global := nanGlobalReached(fn, functions, loaded); global != "" {
			checked[i] = results[i]
			checked[i].Detail += fmt.Sprintf(" (Lean checked the projection, but %s is computed at load from an operation's NaN, and which NaN is the implementation's: Lean's is one)", modules.DemangleText(global))
			continue
		}
		// The same for a NaN the theorem's own code makes: Lean's floats
		// give it a pattern, and a use that can read which NaN it is
		// reads Lean's (prove/lean_nan.go). The reading is of the source
		// and claims no precision; the projection-level remedy, a free
		// value for each application's NaN, is pending.
		if globals == nil {
			globals = globalInitializers(model.Tree.Root)
		}
		if reading := nanReadingOf(fn, functions, globals, model.TypeChecker); reading.reads() {
			checked[i] = results[i]
			checked[i].Detail += fmt.Sprintf(" (Lean checked the projection, but the claim can read which NaN `%s` yields, through `%s`: its sign, quiet bit, and payload are the implementation's, and Lean's is one)", modules.DemangleText(reading.mints), modules.DemangleText(reading.observes))
			continue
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

// nanGlobalReached names a package global that root's body, or the body of
// a function it names, names, and that holds an operation's NaN or was
// computed from which NaN one was (proofEnvironment); "" when there is
// none. The walk is by name, so it errs toward naming one: a local of the
// same spelling counts.
func nanGlobalReached(root *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, loaded *object.Environment) string {
	if loaded.NaNs() == nil && !loaded.AnyDerivedGlobal() {
		return ""
	}
	visited := map[*ast.FunctionStatement]bool{}
	pending := []*ast.FunctionStatement{root}
	found := ""
	for len(pending) > 0 && found == "" {
		fn := pending[len(pending)-1]
		pending = pending[:len(pending)-1]
		if visited[fn] || fn.Body == nil {
			continue
		}
		visited[fn] = true
		walkAST(fn.Body, func(n ast.Node) {
			id, isIdent := n.(*ast.Identifier)
			if !isIdent || found != "" {
				return
			}
			if callee := functions[id.Value]; callee != nil {
				pending = append(pending, callee)
				return
			}
			if loaded.DerivedGlobal(id.Value) {
				found = id.Value
				return
			}
			if value, bound := loaded.Get(id.Value); bound && loaded.ScopeOf(id.Value).IsRoot() && holdsSomeNaN(value) {
				found = id.Value
			}
		})
	}
	return found
}

// holdsSomeNaN reports whether value is an operation's NaN or an aggregate
// that holds one.
func holdsSomeNaN(value object.Object) bool {
	switch v := value.(type) {
	case object.SomeNaN:
		return true
	case *object.Record:
		for _, field := range v.Fields {
			if holdsSomeNaN(field) {
				return true
			}
		}
	case *object.Array:
		for _, element := range v.Elements {
			if holdsSomeNaN(element) {
				return true
			}
		}
	case *object.ADTValue:
		return v.Value != nil && holdsSomeNaN(v.Value)
	}
	return false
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
				if e.CheckedBinding == ast.CallRefinement {
					// The checker resolved the call to a refinement's
					// construction, which traps where the predicate fails,
					// whatever builtin its callee is spelled like: `u8(x)`
					// under `u8: type = u32 where value > 5`
					// (compiler/e2e_refinement_globals_test.go).
					reason = "a refinement construction"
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
