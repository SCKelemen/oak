package parser

import (
	"fmt"
	"slices"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// Evaluate the base, each dynamic path index, and the value in source
// order. Keeping selectors as selectors preserves field labels and lets the
// checker distinguish an owned lvalue from a copied sequence descriptor.
func (lr *returnLowering) prepareReturnStore(store *ast.IndexAssignmentStatement) ast.Statement {
	if store.Target == nil {
		return store
	}
	var path []*ast.IndexExpression
	var base ast.Expression = store.Target
	for {
		selector, ok := base.(*ast.IndexExpression)
		if !ok {
			break
		}
		path = append(path, selector)
		base = selector.Left
	}
	slices.Reverse(path)
	base = lr.prepareReturnValue(base)
	path[0].Left = base
	found := expressionReturns(base, true)
	for _, selector := range path {
		if !selector.Dot {
			selector.Index = lr.prepareReturnValue(selector.Index)
			found = found || expressionReturns(selector.Index, true)
		}
	}
	store.Value = lr.prepareReturnValue(store.Value)
	if !found && !expressionReturns(store.Value, true) {
		return store
	}
	tok := store.Token
	var build func(ast.Expression, int) ast.Statement
	build = func(receiver ast.Expression, n int) ast.Statement {
		decl, captured := lr.bindReturnOperand(tok, receiver, true)
		selector := path[n]
		finish := func(index ast.Expression) ast.Statement {
			target := *selector
			target.Left, target.Index = captured, index
			if n+1 < len(path) {
				return build(&target, n+1)
			}
			return lr.bindReturnChoice(store.Value, func(value ast.Expression) ast.Statement {
				result := *store
				result.Target, result.Value = &target, value
				return &result
			})
		}
		var next ast.Statement
		if selector.Dot {
			next = finish(selector.Index)
		} else {
			next = lr.bindReturnChoice(selector.Index, func(index ast.Expression) ast.Statement {
				if _, literal := index.(*ast.IntegerLiteral); literal {
					return finish(index)
				}
				decl, id := lr.bindReturnOperand(tok, index, false)
				return returnExprStmt(returnValueBlock(tok, decl, finish(id)))
			})
		}
		return returnExprStmt(returnValueBlock(tok, decl, next))
	}
	return lr.bindReturnChoice(base, func(value ast.Expression) ast.Statement { return build(value, 0) })
}

func (lr *returnLowering) bindReturnChoice(value ast.Expression, normal func(ast.Expression) ast.Statement) ast.Statement {
	if expressionReturns(value, true) {
		return returnExprStmt(lr.withReturnValue(value, normal))
	}
	return normal(value)
}

func (lr *returnLowering) bindReturnOperand(tok token.Token, value ast.Expression, place bool) (*ast.VariableDeclaration, *ast.Identifier) {
	lr.nextValue++
	name := fmt.Sprintf("return__operand_%d", lr.nextValue)
	return &ast.VariableDeclaration{Token: tok, Name: lr.ident(name, tok), Value: value, ReturnPlace: place}, lr.ident(name, tok)
}

// A nested receiver designates the storage selected *now*. Snapshot its
// dynamic indices before entering a later bound or value, just as for a
// store path. A view or span also snapshots its current descriptor.
func (lr *returnLowering) snapshotReturnPlace(tok token.Token, receiver ast.Expression, prefix *[]ast.Statement) ast.Expression {
	if x, ok := receiver.(*ast.IndexExpression); ok && x.TypeForm == ast.IndexValue {
		selectAt := *x
		selectAt.Left = lr.snapshotReturnPlace(tok, x.Left, prefix)
		if !x.Dot {
			selectAt.Index = lr.snapshotReturnValue(tok, x.Index, prefix)
		}
		receiver = &selectAt
	}
	decl, id := lr.bindReturnOperand(tok, receiver, true)
	*prefix = append(*prefix, decl)
	return id
}
