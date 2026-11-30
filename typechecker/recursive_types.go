package typechecker

import (
	"strings"

	"github.com/SCKelemen/oak/ast"
)

const (
	// Bound recursive generic function specialization so polymorphic
	// recursion (e.g. grow[T] calling grow[Wrap[T]]) fails closed with a
	// diagnostic instead of exhausting memory.
	maxFunctionInstantiationDepth = 32
	maxFunctionInstantiations     = 2048
	maxRecursiveTypeCheckDepth    = 64
)

// orderTypeDeclarations returns top-level ADTType statements sorted so that
// referenced declarations precede the declarations that reference them
// (order-independent package scope, fixing forward references to records,
// refinements, and generic templates). Cycles fall back to source order.
func orderTypeDeclarations(program *ast.Program) []*ast.ADTType {
	if program == nil {
		return nil
	}
	byName := make(map[string]*ast.ADTType)
	var all []*ast.ADTType
	for _, stmt := range program.Statements {
		adt, ok := stmt.(*ast.ADTType)
		if !ok || adt == nil {
			continue
		}
		all = append(all, adt)
		if adt.Name != nil {
			if _, exists := byName[adt.Name.Value]; !exists {
				byName[adt.Name.Value] = adt
			}
		}
	}
	depsOf := func(adt *ast.ADTType) []string {
		params := make(map[string]bool, len(adt.TypeParams))
		for _, tp := range adt.TypeParams {
			if tp != nil && tp.Name != nil {
				params[tp.Name.Value] = true
			}
		}
		var deps []string
		seen := make(map[string]bool)
		var walk func(expr ast.Expression)
		walk = func(expr ast.Expression) {
			if expr == nil {
				return
			}
			switch e := expr.(type) {
			case *ast.Identifier:
				if !params[e.Value] && !seen[e.Value] && byName[e.Value] != nil && (adt.Name == nil || e.Value != adt.Name.Value) {
					seen[e.Value] = true
					deps = append(deps, e.Value)
				}
			case *ast.RecordLiteral:
				for _, f := range e.FieldOrder {
					walk(f.Value)
				}
			case *ast.InfixExpression:
				walk(e.Left)
				walk(e.Right)
			case *ast.PrefixExpression:
				walk(e.Right)
			case *ast.IndexExpression:
				if !e.Dot {
					walk(e.Left)
					walk(e.Index)
				}
			case *ast.FunctionTypeExpression:
				for _, p := range e.Parameters {
					walk(p)
				}
				walk(e.Return)
			}
		}
		for _, v := range adt.Variants {
			if v == nil || isUnitSingletonVariant(adt, v) {
				continue
			}
			walk(v.Literal)
			walk(v.Payload)
		}
		return deps
	}

	visited := make(map[*ast.ADTType]bool, len(all))
	visiting := make(map[*ast.ADTType]bool, len(all))
	ordered := make([]*ast.ADTType, 0, len(all))
	var visit func(adt *ast.ADTType)
	visit = func(adt *ast.ADTType) {
		if visited[adt] || visiting[adt] {
			return
		}
		visiting[adt] = true
		for _, dep := range depsOf(adt) {
			if target := byName[dep]; target != nil {
				visit(target)
			}
		}
		delete(visiting, adt)
		visited[adt] = true
		ordered = append(ordered, adt)
	}
	for _, adt := range all {
		visit(adt)
	}
	return ordered
}

// zeroContainsNever reports whether a zero-initialized binding of typ would
// fabricate a value of the uninhabited type never.
func (tc *TypeChecker) zeroContainsNever(typ Type) bool {
	return tc.zeroContainsNeverSeen(typ, map[Type]bool{})
}

func (tc *TypeChecker) zeroContainsNeverSeen(typ Type, seen map[Type]bool) bool {
	if typ == nil || seen[typ] {
		return false
	}
	switch t := typ.(type) {
	case *NeverType:
		return true
	case *ArrayType:
		if t.IsSlice || t.IsSpan || t.Length == 0 {
			return false
		}
		return tc.zeroContainsNeverSeen(t.ElementType, seen)
	case *RecordType:
		seen[t] = true
		for _, field := range t.Fields {
			if tc.zeroContainsNeverSeen(field, seen) {
				return true
			}
		}
	}
	return false
}

// checkRecursiveValueTypes rejects by-value recursive type declarations whose
// storage size is infinite: self- or mutually-recursive records, non-empty
// fixed arrays of a recursive type, recursive sum payloads, generic-mediated
// value cycles (e.g. Chain containing Option[Chain]), and type alias cycles.
// Indirect references (views, spans, pointers, buffers, function types) and
// phantom generic parameters (e.g. Idx[Node] where T is not stored by value)
// remain finite and are admitted.
func (tc *TypeChecker) checkRecursiveValueTypes(program *ast.Program) {
	if program == nil {
		return
	}
	decls := make(map[string]*ast.ADTType)
	order := make([]*ast.ADTType, 0)
	for _, stmt := range program.Statements {
		adt, ok := stmt.(*ast.ADTType)
		if !ok || adt == nil || adt.Name == nil {
			continue
		}
		if _, exists := decls[adt.Name.Value]; !exists {
			decls[adt.Name.Value] = adt
			order = append(order, adt)
		}
	}
	if len(decls) == 0 {
		return
	}
	// The value-type judgment reads the same declarations (value_types.go).
	tc.noteTypeDeclarations(decls)
	// Precompute which type parameters of each generic ADT are actually stored
	// by value, so phantom parameters (Idx[Node] storing only raw: u32) do not
	// create false containment edges.
	valueParams := make(map[string][]bool, len(decls))
	var computeValueParams func(name string, visiting map[string]bool) []bool
	computeValueParams = func(name string, visiting map[string]bool) []bool {
		if cached, ok := valueParams[name]; ok {
			return cached
		}
		decl := decls[name]
		if decl == nil || len(decl.TypeParams) == 0 {
			return nil
		}
		used := make([]bool, len(decl.TypeParams))
		if visiting[name] {
			return used
		}
		visiting[name] = true
		defer delete(visiting, name)
		paramIdx := make(map[string]int, len(decl.TypeParams))
		for i, tp := range decl.TypeParams {
			if tp != nil && tp.Name != nil && !isConstParameter(tp) {
				paramIdx[tp.Name.Value] = i
			}
		}
		var walk func(expr ast.Expression)
		walk = func(expr ast.Expression) {
			if expr == nil {
				return
			}
			switch e := expr.(type) {
			case *ast.Identifier:
				if idx, ok := paramIdx[e.Value]; ok {
					used[idx] = true
				}
			case *ast.RecordLiteral:
				for _, f := range e.FieldOrder {
					walk(f.Value)
				}
			case *ast.InfixExpression:
				if e.Operator == "&" {
					walk(e.Left)
					walk(e.Right)
				}
			case *ast.IndexExpression:
				if e.Dot || isIndirectTypeSyntax(e) {
					return
				}
				if fixedElem, isFixed := fixedArrayElementSyntax(e, decls); isFixed {
					walk(fixedElem)
					return
				}
				if head, args, ok := lenientFlattenApplication(e); ok && len(args) > 0 {
					if isIndirectGenericName(head) {
						return
					}
					if head == "Atomic" {
						walk(args[0])
						return
					}
					if target := decls[head]; target != nil && len(target.TypeParams) == len(args) {
						targetUsed := computeValueParams(head, visiting)
						for i, arg := range args {
							if i < len(targetUsed) && targetUsed[i] {
								walk(arg)
							}
						}
					}
				}
			}
		}
		for _, v := range decl.Variants {
			if v == nil {
				continue
			}
			walk(v.Literal)
			walk(v.Payload)
		}
		valueParams[name] = used
		return used
	}
	for _, adt := range order {
		if len(adt.TypeParams) > 0 {
			computeValueParams(adt.Name.Value, map[string]bool{})
		}
	}

	reported := make(map[string]bool)
	for _, adt := range order {
		name := adt.Name.Value
		if reported[name] {
			continue
		}
		if cycle := findByValueCycle(name, decls, valueParams); len(cycle) > 0 {
			tc.addError(adt, "recursive value type %s has infinite size (%s); use a view, span, or index handle for indirection", name, strings.Join(cycle, " -> "))
			reported[name] = true
		}
	}
}

func isIndirectGenericName(name string) bool {
	switch name {
	case "View", "Span", "Buffer", "Ptr", "Str":
		return true
	}
	return false
}

// isUnitSingletonVariant recognizes Oak's singleton unit enum spelling
// (`Overflow: type = Overflow`), which the parser records as a single variant
// whose name and payload identifier both equal the declared type name.
func isUnitSingletonVariant(decl *ast.ADTType, v *ast.ADTVariant) bool {
	if decl == nil || v == nil || decl.Refinement != nil || len(decl.Variants) != 1 || v.Literal != nil || v.Name == nil || decl.Name == nil {
		return false
	}
	if v.Name.Value != decl.Name.Value {
		return false
	}
	id, ok := v.Payload.(*ast.Identifier)
	return ok && id.Value == decl.Name.Value
}

func isIndirectTypeSyntax(e *ast.IndexExpression) bool {
	if e.Left == nil {
		return true // legacy []T
	}
	if ident, ok := e.Index.(*ast.Identifier); ok && (ident.Value == "" || ident.Value == "*") {
		return true // []T or [*]T
	}
	return false
}

// fixedArrayElementSyntax recognizes [N]T with N > 0 (or symbolic const length
// when not a declared generic ADT application). [0]T has zero size and creates
// no infinite-size cycle.
func fixedArrayElementSyntax(e *ast.IndexExpression, decls map[string]*ast.ADTType) (ast.Expression, bool) {
	if intLit, ok := e.Index.(*ast.IntegerLiteral); ok {
		if intLit.Value > 0 {
			return e.Left, true
		}
		return nil, true // [0]T: finite zero-sized array
	}
	if head, _, ok := lenientFlattenApplication(e); ok {
		if decls[head] != nil || isIndirectGenericName(head) || head == "Atomic" {
			return nil, false
		}
	}
	if isArrayTypeSyntax(e) {
		return e.Left, true
	}
	return nil, false
}

func findByValueCycle(start string, decls map[string]*ast.ADTType, valueParams map[string][]bool) []string {
	var dfs func(cur string, path []string, active map[string]bool, depth int) []string
	var walkExpr func(expr ast.Expression, params map[string]bool, path []string, active map[string]bool, depth int) []string

	walkExpr = func(expr ast.Expression, params map[string]bool, path []string, active map[string]bool, depth int) []string {
		if expr == nil || depth > maxRecursiveTypeCheckDepth {
			return nil
		}
		switch e := expr.(type) {
		case *ast.Identifier:
			if params[e.Value] {
				return nil
			}
			if e.Value == start {
				return append(append([]string(nil), path...), start)
			}
			if _, isDecl := decls[e.Value]; isDecl && !active[e.Value] {
				return dfs(e.Value, path, active, depth+1)
			}
		case *ast.RecordLiteral:
			for _, f := range e.FieldOrder {
				if cycle := walkExpr(f.Value, params, path, active, depth); len(cycle) > 0 {
					return cycle
				}
			}
		case *ast.InfixExpression:
			if e.Operator == "&" {
				if cycle := walkExpr(e.Left, params, path, active, depth); len(cycle) > 0 {
					return cycle
				}
				return walkExpr(e.Right, params, path, active, depth)
			}
		case *ast.IndexExpression:
			if e.Dot || isIndirectTypeSyntax(e) {
				return nil
			}
			if fixedElem, isFixed := fixedArrayElementSyntax(e, decls); isFixed {
				return walkExpr(fixedElem, params, path, active, depth)
			}
			if head, args, ok := lenientFlattenApplication(e); ok && len(args) > 0 {
				if isIndirectGenericName(head) {
					return nil
				}
				if head == "Atomic" {
					return walkExpr(args[0], params, path, active, depth)
				}
				if head == start {
					return append(append([]string(nil), path...), start)
				}
				if target := decls[head]; target != nil && len(target.TypeParams) == len(args) {
					// Check any non-parameterized by-value cycle through head itself,
					// and check every argument that head stores by value.
					used := valueParams[head]
					for i, arg := range args {
						if i < len(used) && used[i] {
							if cycle := walkExpr(arg, params, append(path, head), active, depth+1); len(cycle) > 0 {
								return cycle
							}
						}
					}
					if !active[head] {
						return dfs(head, path, active, depth+1)
					}
				}
			}
		}
		return nil
	}

	dfs = func(cur string, path []string, active map[string]bool, depth int) []string {
		decl := decls[cur]
		if decl == nil || depth > maxRecursiveTypeCheckDepth {
			return nil
		}
		active[cur] = true
		defer delete(active, cur)
		nextPath := append(path, cur)
		params := make(map[string]bool, len(decl.TypeParams))
		for _, tp := range decl.TypeParams {
			if tp != nil && tp.Name != nil {
				params[tp.Name.Value] = true
			}
		}
		for _, v := range decl.Variants {
			if v == nil || isUnitSingletonVariant(decl, v) {
				continue
			}
			if cycle := walkExpr(v.Literal, params, nextPath, active, depth); len(cycle) > 0 {
				return cycle
			}
			if cycle := walkExpr(v.Payload, params, nextPath, active, depth); len(cycle) > 0 {
				return cycle
			}
		}
		return nil
	}

	return dfs(start, nil, map[string]bool{}, 0)
}
