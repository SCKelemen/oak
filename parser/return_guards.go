package parser

import (
	"slices"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// A guarded exit at the start of a Boolean arm can be decided before
// choosing the arm's value. Only the Boolean discriminator crosses the
// join, so both values keep their original contextual type and lifetime.
func (lr *returnLowering) shareReturnGuards(value ast.Expression) ast.Expression {
	m, ok := value.(*ast.MatchExpression)
	if !ok || len(m.Arms) != 2 {
		return value
	}
	first, ok := boolReturnPattern(m.Arms[0])
	second, ok2 := boolReturnPattern(m.Arms[1])
	if !ok || !ok2 || first == second {
		return value
	}
	var selector *ast.Identifier
	var statements []ast.Statement
	result := *m
	for i, arm := range m.Arms {
		body, ok := arm.Body.(*ast.BlockExpression)
		if !ok || body.Block == nil || body.Block.Order != "" || body.Block.DeferredFrom != 0 || len(body.Block.DeferredAt) != 0 {
			continue
		}
		stmts := body.Block.Statements
		prefixEnd := 0
		for prefixEnd < len(stmts) {
			decl, ok := stmts[prefixEnd].(*ast.VariableDeclaration)
			if !ok || expressionReturns(decl.Value, true) {
				break
			}
			prefixEnd++
		}
		prefix := stmts[:prefixEnd]
		count := 0
		for _, stmt := range stmts[prefixEnd:] {
			guard, exits, ok := returnGuardStatement(stmt)
			if !ok || (len(prefix) > 0 && !lr.stableReturnGuard(guard)) {
				break
			}
			if len(prefix) > 0 {
				// Reading the guard commutes with the prefix. Exactly one
				// selected exit or the normal arm runs these declarations.
				// The nested block preserves the original exit arm's scope.
				exitBlock := &ast.BlockExpression{Token: m.Token, Block: &ast.BlockStatement{Token: m.Token, Statements: exits}}
				exits = append(lr.copyStatements(prefix), returnExprStmt(exitBlock))
			}
			if selector == nil {
				var decl *ast.VariableDeclaration
				decl, selector = lr.bindReturnOperand(m.Token, m.Scrutinee, false)
				decl.Type = lr.ident("Bool", m.Token)
				statements = append(statements, decl)
				result.Arms = slices.Clone(m.Arms)
				result.Scrutinee = selector
			}
			var selected ast.Expression = selector
			positive, _ := boolReturnPattern(arm)
			if !positive {
				tok := m.Token
				tok.Literal = "!"
				tok.TokenKind = token.BANG
				selected = &ast.PrefixExpression{Token: tok, Operator: "!", Right: selected}
			}
			tok := m.Token
			tok.Literal = "&&"
			tok.TokenKind = token.LAND
			condition := &ast.InfixExpression{Token: tok, Operator: "&&", Left: selected, Right: guard}
			statements = append(statements, returnExprStmt(lr.conditional(condition, exits, nil, m.Token)))
			count++
		}
		if count != 0 {
			newBlock := *body.Block
			if prefixEnd == 0 {
				newBlock.Statements = stmts[count:]
			} else {
				newBlock.Statements = append(slices.Clone(prefix), stmts[prefixEnd+count:]...)
			}
			newBody := *body
			newBody.Block = &newBlock
			newArm := *arm
			newArm.Body = &newBody
			result.Arms[i] = &newArm
		}
	}
	if selector == nil {
		return value
	}
	return returnValueBlock(m.Token, append(statements, returnExprStmt(&result))...)
}

// Only a total, stable discriminator may be read before a source initializer.
// This does not require knowing the type or effects of the initializer.
func (lr *returnLowering) stableReturnGuard(guard ast.Expression) bool {
	switch g := guard.(type) {
	case *ast.Boolean:
		return true
	case *ast.Identifier:
		return lr.stableGuardParameters[g.Value]
	}
	return false
}

func boolReturnPattern(arm *ast.MatchArm) (bool, bool) {
	if arm == nil {
		return false, false
	}
	p, ok := arm.Pattern.(*ast.LiteralPattern)
	if !ok {
		return false, false
	}
	b, ok := p.Value.(*ast.Boolean)
	if !ok {
		return false, false
	}
	return b.Value, true
}

// Only the condition of an actual Boolean guard moves. The exit's statements,
// including any cleanup or return-value computations, keep their own scope.
func returnGuardStatement(stmt ast.Statement) (ast.Expression, []ast.Statement, bool) {
	s, ok := stmt.(*ast.ExpressionStatement)
	if !ok || s.Discard {
		return nil, nil, false
	}
	m, ok := s.Expression.(*ast.MatchExpression)
	if !ok || len(m.Arms) != 2 || expressionReturns(m.Scrutinee, true) {
		return nil, nil, false
	}
	var abrupt *ast.BlockStatement
	for _, arm := range m.Arms {
		positive, ok := boolReturnPattern(arm)
		if !ok {
			return nil, nil, false
		}
		b, ok := arm.Body.(*ast.BlockExpression)
		if !ok || b.Block == nil || b.Block.Order != "" || b.Block.DeferredFrom != 0 || len(b.Block.DeferredAt) != 0 {
			return nil, nil, false
		}
		n := len(b.Block.Statements)
		if positive {
			if n == 0 || abrupt != nil {
				return nil, nil, false
			}
			if !endsInReturn(b.Block) {
				return nil, nil, false
			}
			abrupt = b.Block
		} else if n != 0 {
			return nil, nil, false
		}
	}
	if abrupt == nil {
		return nil, nil, false
	}
	return m.Scrutinee, abrupt.Statements, true
}

// Saving a returned value and running source defers can wrap the terminal
// return in an expression block. Its normal successor is still unreachable.
func endsInReturn(block *ast.BlockStatement) bool {
	for block != nil && len(block.Statements) > 0 && block.DeferredFrom == 0 {
		switch last := block.Statements[len(block.Statements)-1].(type) {
		case *ast.ReturnStatement:
			return true
		case *ast.ExpressionStatement:
			inner, ok := last.Expression.(*ast.BlockExpression)
			if !ok || last.Discard {
				return false
			}
			block = inner.Block
		default:
			return false
		}
	}
	return false
}
