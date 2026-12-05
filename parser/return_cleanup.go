package parser

import (
	"fmt"
	"github.com/SCKelemen/oak/ast"
)

// Save the return value before running the registered actions of the
// scopes it leaves. Moving the outer continuation can then discard the
// unreachable normal-exit suffix without dropping or repeating cleanup.
func (lr *returnLowering) unwindSourceReturns(block *ast.BlockStatement, outer []returnDeferFrame) {
	if block == nil {
		return
	}
	end := len(block.Statements) - len(block.DeferredAt)
	frames := outer
	hasDefers := len(block.DeferredAt) > 0
	if hasDefers {
		frames = append(frames, returnDeferFrame{block: block})
	}
	visit := func(inner *ast.BlockStatement) { lr.unwindSourceReturns(inner, frames) }
	for pos, stmt := range block.Statements[:end] {
		if hasDefers {
			frames[len(frames)-1].statement = pos
		}
		switch node := stmt.(type) {
		case *ast.ReturnStatement:
			visitReturnBlocks(node.Value, visit)
			var actions []ast.Statement
			for j := len(frames) - 1; j >= 0; j-- {
				frame := frames[j]
				if lr.sourceDefers == nil {
					lr.sourceDefers = make(map[*ast.BlockStatement]bool)
				}
				lr.sourceDefers[frame.block] = true
				cleanup := frame.block.Statements[len(frame.block.Statements)-len(frame.block.DeferredAt):]
				for k, at := range frame.block.DeferredAt {
					if at <= frame.statement {
						actions = append(actions, lr.copyStatement(cleanup[k]))
					}
				}
			}
			if len(actions) == 0 {
				continue
			}
			var before []ast.Statement
			if node.Value != nil {
				lr.nextValue++
				name := fmt.Sprintf("return__saved_%d", lr.nextValue)
				before = append(before, &ast.VariableDeclaration{Token: node.Token, Name: lr.ident(name, node.Token), Type: cloneExpression(lr.returnType), Value: node.Value})
				node.Value = lr.ident(name, node.Token)
			}
			before = append(before, actions...)
			block.Statements[pos] = returnExprStmt(returnValueBlock(node.Token, append(before, node)...))
		case *ast.ExpressionStatement:
			visitReturnBlocks(node.Expression, visit)
		case *ast.VariableDeclaration:
			visitReturnBlocks(node.Value, visit)
		case *ast.AssignmentStatement:
			visitReturnBlocks(node.Value, visit)
		case *ast.IndexAssignmentStatement:
			visitReturnBlocks(node.Target, visit)
			visitReturnBlocks(node.Value, visit)
		case *ast.WhileStatement:
			visitReturnBlocks(node.Condition, visit)
			if len(frames) > 0 {
				visit(node.Body)
			}
		case *ast.BlockStatement:
			visit(node)
		case *ast.UnsafeBlock:
			visit(node.Body)
		case *ast.IfStatement:
			visitReturnBlocks(node.Condition, visit)
			visit(node.Consequence)
			if alt, ok := node.Alternative.(*ast.BlockStatement); ok {
				visit(alt)
			}
		}
	}
}

func visitReturnBlocks(expr ast.Expression, visit func(*ast.BlockStatement)) {
	switch x := expr.(type) {
	case *ast.BlockExpression:
		visit(x.Block)
	case *ast.MatchExpression:
		visitReturnBlocks(x.Scrutinee, visit)
		for _, a := range x.Arms {
			if a != nil {
				visitReturnBlocks(a.Body, visit)
			}
		}
	case *ast.QuantifierExpression:
		if x.Body != nil {
			visit(x.Body.Block)
		}
	case *ast.InvocationExpression:
		visitReturnBlocks(x.Function, visit)
		for _, a := range x.Arguments {
			visitReturnBlocks(a, visit)
		}
	case *ast.PrefixExpression:
		visitReturnBlocks(x.Right, visit)
	case *ast.InfixExpression:
		visitReturnBlocks(x.Left, visit)
		visitReturnBlocks(x.Right, visit)
	case *ast.IndexExpression:
		visitReturnBlocks(x.Left, visit)
		if !x.Dot {
			visitReturnBlocks(x.Index, visit)
		}
	case *ast.ArrayLiteral:
		for _, a := range x.Elements {
			visitReturnBlocks(a, visit)
		}
	case *ast.RecordLiteral:
		for _, a := range x.OrderedFields() {
			visitReturnBlocks(a.Value, visit)
		}
	case *ast.SliceExpression:
		visitReturnBlocks(x.Seq, visit)
		visitReturnBlocks(x.Low, visit)
		visitReturnBlocks(x.High, visit)
	case *ast.TryExpression:
		visitReturnBlocks(x.Operand, visit)
	case *ast.VariantExpression:
		visitReturnBlocks(x.Payload, visit)
	}
}

// Each normal terminal value retains the checker's contextual typing and
// ordinary deferred-tail behavior. Explicit returns already carry the
// subset of actions reached at their source location.
func (lr *returnLowering) normalizeCleanupTail(block *ast.BlockStatement) {
	end := len(block.Statements) - len(block.DeferredAt)
	if end == 0 {
		return
	}
	tail, valued := block.Statements[end-1].(*ast.ExpressionStatement)
	if valued && !tail.Discard {
		actions := block.Statements[end:]
		block.Statements[end-1] = returnExprStmt(lr.withReturnValue(tail.Expression, func(value ast.Expression) ast.Statement {
			cleanup := &ast.BlockStatement{Token: block.Token, DeferredFrom: 1}
			cleanup.Statements = append([]ast.Statement{returnExprStmt(value)}, lr.copyStatements(actions)...)
			return returnExprStmt(&ast.BlockExpression{Token: block.Token, Block: cleanup})
		}))
		block.Statements = block.Statements[:end]
	} else {
		block.Statements = append(block.Statements, returnUnitStatement(block.Token))
	}
	block.DeferredFrom = 0
	block.DeferredAt = nil
}
