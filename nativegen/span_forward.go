package nativegen

import "github.com/SCKelemen/oak/ast"

// Copy the checked body only when it contains a possible forwarding
// site. Most candidate bodies have no span declaration at all.
func forwardSpansInCheckedBody(body ast.Expression, functions map[string]*ast.FunctionStatement) (ast.Expression, bool) {
	possible := false
	walk(body, func(node ast.Node) {
		if decl, ok := node.(*ast.VariableDeclaration); ok && spanLocalType(decl.Type) && spanExpression(decl.Value) {
			possible = true
		}
	})
	if possible {
		if forwarded, changed := forwardSingleUseSpans(cloneNode(body).(ast.Expression), functions); changed {
			return forwarded, true
		}
	}
	return body, false
}

// Single-use span locals forwarded into their call (docs/spec/94-assembler.md
// §9 "The register budget"). A span or view local — `hs: [*]u32 =
// span(&state)`, `w: []u8 = subslice(a, i, u32(4))` — takes a callee-saved
// pair for its whole scope. A single use in the immediate next call can
// evaluate the span directly in argument registers. The use must be
// unconditional, and moving the bounds computation past earlier arguments
// must preserve evaluation order, including traps and effects.
func forwardSingleUseSpans(body ast.Expression, functions map[string]*ast.FunctionStatement) (ast.Expression, bool) {
	changed := false
	walk(body, func(n ast.Node) {
		block, ok := n.(*ast.BlockStatement)
		if !ok {
			return
		}
		stmts := block.Statements
		var uses map[string]int
		removed := false
		for i := len(stmts) - 2; i >= 0; i-- {
			decl, local := stmts[i].(*ast.VariableDeclaration)
			if local && decl.Name != nil && spanLocalType(decl.Type) && spanExpression(decl.Value) {
				if slot := forwardArgument(stmts[i+1], decl.Name.Value, decl.Value, functions); slot != nil {
					// Count the suffix once. Moving an initializer into a call
					// preserves its operands' uses in every earlier suffix.
					if uses == nil {
						uses = make(map[string]int)
						for _, later := range stmts[i+1:] {
							countSpanUses(later, uses)
						}
					}
					if uses[decl.Name.Value] == 1 {
						*slot = decl.Value
						uses[decl.Name.Value]--
						countSpanUses(decl.Value, uses)
						stmts[i] = nil
						removed = true
						continue
					}
				}
			}
			if uses != nil {
				countSpanUses(stmts[i], uses)
			}
		}
		if removed {
			out := stmts[:0]
			for _, stmt := range stmts {
				if stmt != nil {
					out = append(out, stmt)
				}
			}
			clear(stmts[len(out):])
			block.Statements = out
			changed = true
		}
	})
	return body, changed
}

// spanLocalType reports a span or view type, `[]T` or `[*]T`.
func spanLocalType(typ ast.Expression) bool {
	index, isIndex := typ.(*ast.IndexExpression)
	if !isIndex || index.Dot {
		return false
	}
	marker, isMarker := index.Index.(*ast.Identifier)
	return isMarker && (marker.Value == "" || marker.Value == "*")
}

// spanExpression reports the span-making calls: span(&…), view(&…),
// subslice(…), subview(…).
func spanExpression(expr ast.Expression) bool {
	call, isCall := expr.(*ast.InvocationExpression)
	if !isCall {
		return false
	}
	ident, isIdent := call.Function.(*ast.Identifier)
	if !isIdent {
		return false
	}
	switch ident.Value {
	case "span", "view", "subslice", "subview":
		return true
	}
	return false
}

// Count identifier uses in a statement. A field label is not a use of a
// local. Assignment targets count because they still need the binding.
func countSpanUses(n ast.Node, uses map[string]int) {
	walk(n, func(node ast.Node) {
		switch e := node.(type) {
		case *ast.Identifier:
			uses[e.Value]++
		case *ast.IndexExpression:
			if field, ok := e.Index.(*ast.Identifier); ok && e.Dot {
				uses[field.Value]--
			}
		case *ast.AssignmentStatement:
			if e.Name != nil {
				uses[e.Name.Value]++
			}
		}
	})
}

// Find the use along operands that execute exactly once in the next
// statement. Crossing a preceding expression also requires that it is a
// total read whose value the initializer preserves.
func forwardArgument(stmt ast.Statement, name string, initializer ast.Expression, functions map[string]*ast.FunctionStatement) *ast.Expression {
	var value ast.Expression
	switch s := stmt.(type) {
	case *ast.ExpressionStatement:
		value = s.Expression
	case *ast.VariableDeclaration:
		value = s.Value
	case *ast.AssignmentStatement:
		value = s.Value
	default:
		return nil
	}

	canCross := func(expr ast.Expression) bool {
		switch expr.(type) {
		case *ast.IntegerLiteral, *ast.FloatLiteral, *ast.Boolean:
			return true
		case *ast.Identifier:
			return spanInputsReadOnly(initializer)
		}
		return false
	}
	var search func(ast.Expression) *ast.Expression
	search = func(expr ast.Expression) *ast.Expression {
		switch e := expr.(type) {
		case *ast.InfixExpression:
			if slot := search(e.Left); slot != nil {
				return slot
			}
			if e.Operator != "&&" && e.Operator != "||" && canCross(e.Left) {
				return search(e.Right)
			}
		case *ast.InvocationExpression:
			fn, named := e.Function.(*ast.Identifier)
			if !named || functions[fn.Value] == nil {
				return nil
			}
			for i, arg := range e.Arguments {
				if id, ok := arg.(*ast.Identifier); ok && id.Value == name {
					return &e.Arguments[i]
				}
				if slot := search(arg); slot != nil {
					return slot
				}
				if !canCross(arg) {
					return nil
				}
			}
		}
		return nil
	}
	return search(value)
}

// Such inputs may read state or trap, but cannot update an earlier
// identifier argument. A call in an index or bound may update it.
func spanInputsReadOnly(expr ast.Expression) bool {
	switch e := expr.(type) {
	case *ast.Identifier, *ast.IntegerLiteral, *ast.Boolean:
		return true
	case *ast.PrefixExpression:
		return e.Operator == "&" && spanInputsReadOnly(e.Right)
	case *ast.InvocationExpression:
		id, named := e.Function.(*ast.Identifier)
		if !named || !(spanExpression(expr) || isConversion(id.Value) || id.Value == "len") {
			return false
		}
		for _, a := range e.Arguments {
			if !spanInputsReadOnly(a) {
				return false
			}
		}
		return true
	default:
		return false
	}
}
