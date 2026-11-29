package parser

import (
	"fmt"
	"slices"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// Expose a return-bearing scalar operand as ordinary control flow before
// lowering loop exits and threading the rest of the function into its
// continuing arms. Return-free operand trees remain the original AST.
func (lr *returnLowering) prepareReturnBlock(block *ast.BlockStatement) {
	if block == nil {
		return
	}
	for i, statement := range block.Statements {
		switch s := statement.(type) {
		case *ast.ExpressionStatement:
			s.Expression = lr.prepareReturnValue(s.Expression)
			if s.Discard && expressionReturns(s.Expression, true) {
				block.Statements[i] = returnExprStmt(lr.withReturnValue(s.Expression, func(value ast.Expression) ast.Statement {
					result := *s
					result.Expression = value
					return &result
				}))
			}
		case *ast.VariableDeclaration:
			s.Value = lr.prepareReturnValue(s.Value)
			if expressionReturns(s.Value, true) {
				block.Statements[i] = returnExprStmt(lr.withReturnValue(s.Value, func(value ast.Expression) ast.Statement {
					result := *s
					result.Value = value
					return &result
				}))
			}
		case *ast.AssignmentStatement:
			s.Value = lr.prepareReturnValue(s.Value)
			if expressionReturns(s.Value, true) {
				block.Statements[i] = returnExprStmt(lr.withReturnValue(s.Value, func(value ast.Expression) ast.Statement {
					result := *s
					result.Value = value
					return &result
				}))
			}
		case *ast.ReturnStatement:
			s.Value = lr.prepareReturnValue(s.Value)
			if expressionReturns(s.Value, true) {
				block.Statements[i] = returnExprStmt(lr.withReturnValue(s.Value, func(value ast.Expression) ast.Statement {
					result := *s
					result.Value = value
					return &result
				}))
			}
		case *ast.BlockStatement:
			lr.prepareReturnBlock(s)
		case *ast.IfStatement:
			lr.prepareReturnBlock(s.Consequence)
			if alt, ok := s.Alternative.(*ast.BlockStatement); ok {
				lr.prepareReturnBlock(alt)
			}
		case *ast.WhileStatement:
			lr.prepareReturnBlock(s.Body)
		case *ast.UnsafeBlock:
			lr.prepareReturnBlock(s.Body)
		}
	}
	if lr.sourceDefers[block] {
		lr.normalizeCleanupTail(block)
	}
}

func returnUnitStatement(tok token.Token) ast.Statement {
	tok.TokenKind, tok.Literal = token.INT, "0"
	return &ast.ExpressionStatement{Token: tok, Discard: true, Expression: &ast.IntegerLiteral{Token: tok, Value: 0}}
}
func returnBool(tok token.Token, value bool) *ast.Boolean {
	tok.TokenKind, tok.Literal = token.FALSE, "false"
	if value {
		tok.TokenKind, tok.Literal = token.TRUE, "true"
	}
	return &ast.Boolean{Token: tok, Value: value}
}

func returnExprStmt(value ast.Expression) ast.Statement {
	tok, _ := ast.ExpressionToken(value)
	return &ast.ExpressionStatement{Token: tok, Expression: value}
}

func returnValueBlock(tok token.Token, statements ...ast.Statement) ast.Expression {
	return &ast.BlockExpression{Token: tok, ReturnContinuation: true, Block: &ast.BlockStatement{Token: tok, Statements: statements}}
}

// Unknown names can be mutable bindings from another package source. Take
// their value before entering an argument, just as for a local callable.
func (lr *returnLowering) staticReturnTarget(name string) bool {
	switch name {
	case "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "f32", "f64", "Bool":
		return true
	}
	return lr.p.staticReturnFunctions[name]
}

func (lr *returnLowering) prepareReturnValue(value ast.Expression) ast.Expression {
	switch e := value.(type) {
	case *ast.QuantifierExpression:
		return lr.prepareReturnQuantifier(e)
	case *ast.BlockExpression:
		lr.prepareReturnBlock(e.Block)
	case *ast.MatchExpression:
		e.Scrutinee = lr.prepareReturnValue(e.Scrutinee)
		for _, arm := range e.Arms {
			if arm != nil {
				arm.Body = lr.prepareReturnValue(arm.Body)
			}
		}
		if expressionReturns(e.Scrutinee, true) {
			return lr.withReturnValue(e.Scrutinee, func(scrutinee ast.Expression) ast.Statement {
				result := *e
				result.Scrutinee = scrutinee
				return returnExprStmt(&result)
			})
		}
	case *ast.PrefixExpression:
		e.Right = lr.prepareReturnValue(e.Right)
		if expressionReturns(e.Right, true) {
			return lr.withReturnValue(e.Right, func(right ast.Expression) ast.Statement {
				result := *e
				result.Right = right
				return returnExprStmt(&result)
			})
		}
	case *ast.InfixExpression:
		e.Left, e.Right = lr.prepareReturnValue(e.Left), lr.prepareReturnValue(e.Right)
		if !expressionReturns(e.Left, true) && !expressionReturns(e.Right, true) {
			return e
		}
		if e.Operator == "&&" || e.Operator == "||" {
			return lr.withReturnValue(e.Left, func(left ast.Expression) ast.Statement {
				constant := returnBool(e.Token, e.Operator == "||")
				yes, no := e.Right, ast.Expression(constant)
				if e.Operator == "||" {
					yes, no = no, yes
				}
				return returnExprStmt(lr.conditional(left, []ast.Statement{returnExprStmt(yes)}, []ast.Statement{returnExprStmt(no)}, e.Token))
			})
		}
		return lr.sequenceReturnValues([]ast.Expression{e.Left, e.Right}, 0, e.Token, func(values []ast.Expression) ast.Statement {
			result := *e
			result.Left, result.Right = values[0], values[1]
			return returnExprStmt(&result)
		})
	case *ast.InvocationExpression:
		// A named function or primitive stays in its invocation slot for
		// ordinary type inference. A function value or method receiver is
		// evaluated before its first argument, including a returning one.
		first := e.Function
		member, indexed := first.(*ast.IndexExpression)
		if indexed {
			first = member.Left
		}
		if id, ok := first.(*ast.Identifier); ok && !lr.dynamicNames[id.Value] && !lr.p.globalReturnValues[id.Value] && lr.staticReturnTarget(id.Value) {
			first = nil
		}
		if indexed && !member.Dot && first != nil {
			first = e.Function
			indexed = false
		}
		if first != nil {
			first = lr.prepareReturnValue(first)
		}
		found := expressionReturns(first, true)
		for i, arg := range e.Arguments {
			e.Arguments[i] = lr.prepareReturnValue(arg)
			found = found || expressionReturns(e.Arguments[i], true)
		}
		if found {
			operands := e.Arguments
			if first != nil {
				operands = append([]ast.Expression{first}, operands...)
			}
			return lr.sequenceReturnValues(operands, 0, e.Token, func(values []ast.Expression) ast.Statement {
				result := *e
				if first != nil {
					result.Function = values[0]
					if indexed {
						selector := *member
						selector.Left = values[0]
						result.Function = &selector
					}
					values = values[1:]
				}
				result.Arguments = values
				return returnExprStmt(&result)
			})
		}

	}
	return value
}

// The callback occupies the normal completion of a block or arm. An
// explicit return in that position retains the function's own result.
func (lr *returnLowering) withReturnValue(value ast.Expression, normal func(ast.Expression) ast.Statement) ast.Expression {
	switch e := value.(type) {
	case *ast.BlockExpression:
		if e.Block != nil && expressionReturns(e, true) {
			block := e.Block
			end := len(block.Statements)
			if block.DeferredFrom > 0 {
				end = block.DeferredFrom
			}
			if end > 0 {
				switch tail := block.Statements[end-1].(type) {
				case *ast.ExpressionStatement:
					block.Statements[end-1] = returnExprStmt(lr.withReturnValue(tail.Expression, normal))
					return e
				case *ast.ReturnStatement:
					return e
				}
				// A statement-terminated block completes with unit.
				unit := returnValueBlock(e.Token)
				tail := append([]ast.Statement{normal(unit)}, block.Statements[end:]...)
				block.Statements = append(block.Statements[:end:end], tail...)
				if block.DeferredFrom > 0 {
					block.DeferredFrom++
				}
				return e
			}
		}
	case *ast.MatchExpression:
		if expressionReturns(e, true) {
			for _, arm := range e.Arms {
				if arm != nil {
					arm.Body = lr.withReturnValue(arm.Body, normal)
				}
			}
			return e
		}
	}
	tok, _ := ast.ExpressionToken(value)
	return returnValueBlock(tok, normal(value))
}

// Earlier evaluated non-literals must retain their value across a later
// operand's effects. The continuation constructs the original operator or
// call only on a path that completes every operand.
func (lr *returnLowering) sequenceReturnValues(values []ast.Expression, start int, tok token.Token, normal func([]ast.Expression) ast.Statement) ast.Expression {
	index := start
	for index < len(values) && !expressionReturns(values[index], true) {
		index++
	}
	if index == len(values) {
		return returnValueBlock(tok, normal(values))
	}
	ready := slices.Clone(values)
	var statements []ast.Statement
	for i := start; i < index; i++ {
		switch ready[i].(type) {
		case *ast.IntegerLiteral, *ast.FloatLiteral, *ast.StringLiteral, *ast.Boolean:
			continue
		}
		lr.nextValue++
		name := fmt.Sprintf("return__operand_%d", lr.nextValue)
		statements = append(statements, &ast.VariableDeclaration{Token: tok, Name: lr.ident(name, tok), Value: ready[i]})
		ready[i] = lr.ident(name, tok)
	}
	choice := lr.withReturnValue(values[index], func(value ast.Expression) ast.Statement {
		branch := slices.Clone(ready)
		branch[index] = value
		return returnExprStmt(lr.sequenceReturnValues(branch, index, tok, normal))
	})
	return returnValueBlock(tok, append(statements, returnExprStmt(choice))...)
}

// A quantifier stops on false under forall and true under exists. A
// function return first saves its value and sets the enclosing function's
// exit flag, then supplies exactly that deciding Bool to the enumeration.
func (lr *returnLowering) prepareReturnQuantifier(q *ast.QuantifierExpression) ast.Expression {
	if q.Body == nil || q.Body.Block == nil {
		return q
	}
	body := q.Body.Block
	lr.prepareReturnBlock(body)
	if !blockReturns(body, true) {
		return q
	}
	if !lr.unit && lr.returnType == nil {
		lr.p.addErrorAtToken(&q.Token, "a value returned from quantified iteration needs the function's return type annotated")
		return q
	}
	lr.replaceQuantifierReturns(body, !q.Universal)
	lr.nextValue++
	id := lr.nextValue
	iter := &returnLowering{p: lr.p, returnType: lr.ident("Bool", q.Token), cellSuffix: fmt.Sprintf("_q%d", id)}
	iter.loops(body)
	iter.nest(body, nil)
	iter.declare(body)
	name := fmt.Sprintf("return__quantifier_%d", id)
	decl := &ast.VariableDeclaration{Token: q.Token, Name: lr.ident(name, q.Token), Type: lr.ident("Bool", q.Token), Value: q}
	return returnValueBlock(q.Token, decl, lr.propagatedReturn(q.Token), returnExprStmt(lr.ident(name, q.Token)))
}

func (lr *returnLowering) replaceQuantifierReturns(block *ast.BlockStatement, decision bool) {
	if block == nil {
		return
	}
	// Keep each replacement in one block so the outer block's defer
	// registration offsets continue to refer to the same statement.
	for i, s := range block.Statements {
		switch node := s.(type) {
		case *ast.ReturnStatement:
			var statements []ast.Statement
			if !node.Propagated && lr.checkValue(node) {
				if node.Value != nil {
					lr.usesCell = true
					statements = append(statements, &ast.AssignmentStatement{Token: node.Token, Name: lr.ident(returnCell, node.Token), Value: node.Value})
				}
				lr.usesFlag = true
				statements = append(statements, &ast.AssignmentStatement{Token: node.Token, Name: lr.ident(returnFlag, node.Token), Value: returnBool(node.Token, true)})
			}
			statements = append(statements, &ast.ReturnStatement{Token: node.Token, Value: returnBool(node.Token, decision), Propagated: true})
			block.Statements[i] = returnExprStmt(returnValueBlock(node.Token, statements...))
		case *ast.ExpressionStatement:
			lr.replaceQuantifierExpression(node.Expression, decision)
		case *ast.BlockStatement:
			lr.replaceQuantifierReturns(node, decision)
		case *ast.UnsafeBlock:
			lr.replaceQuantifierReturns(node.Body, decision)
		case *ast.WhileStatement:
			lr.replaceQuantifierReturns(node.Body, decision)
		case *ast.IfStatement:
			lr.replaceQuantifierReturns(node.Consequence, decision)
			if alt, ok := node.Alternative.(*ast.BlockStatement); ok {
				lr.replaceQuantifierReturns(alt, decision)
			}
		}
	}
}

func (lr *returnLowering) replaceQuantifierExpression(expr ast.Expression, decision bool) {
	switch node := expr.(type) {
	case *ast.BlockExpression:
		lr.replaceQuantifierReturns(node.Block, decision)
	case *ast.MatchExpression:
		for _, arm := range node.Arms {
			if arm != nil {
				lr.replaceQuantifierExpression(arm.Body, decision)
			}
		}
	}
}

// Adjacent tail blocks end at the same point. Expose the resulting tail
// match or declaration sequence to the ordinary function and arm lowering,
// retaining the inner cleanup boundary relative to the combined prefix.
func flattenReturnTails(block *ast.BlockStatement) {
	if block == nil {
		return
	}
	for _, stmt := range block.Statements {
		switch x := stmt.(type) {
		case *ast.BlockStatement:
			flattenReturnTails(x)
		case *ast.UnsafeBlock:
			flattenReturnTails(x.Body)
		case *ast.WhileStatement:
			flattenReturnTails(x.Body)
		case *ast.IfStatement:
			flattenReturnTails(x.Consequence)
			if alt, ok := x.Alternative.(*ast.BlockStatement); ok {
				flattenReturnTails(alt)
			}
		case *ast.ExpressionStatement:
			visitReturnBlocks(x.Expression, flattenReturnTails)
		case *ast.VariableDeclaration:
			visitReturnBlocks(x.Value, flattenReturnTails)
		case *ast.AssignmentStatement:
			visitReturnBlocks(x.Value, flattenReturnTails)
		}
	}
	// A continuation can bind a source declaration whose scope includes
	// the following statements. Only parser-generated wrappers share
	// that scope; an ordinary non-tail source block remains a scope.
	for i := 0; i < len(block.Statements); i++ {
		s, ok := block.Statements[i].(*ast.ExpressionStatement)
		if !ok || s.Discard {
			continue
		}
		e, ok := s.Expression.(*ast.BlockExpression)
		if !ok || !e.ReturnContinuation || e.Block == nil || e.Block.DeferredFrom != 0 || len(e.Block.DeferredAt) > 0 || e.Block.Order != "" {
			continue
		}
		if len(e.Block.Statements) == 0 {
			block.Statements[i] = returnUnitStatement(s.Token)
			continue
		}
		diff := len(e.Block.Statements) - 1
		out := make([]ast.Statement, 0, len(block.Statements)+diff)
		out = append(out, block.Statements[:i]...)
		out = append(out, e.Block.Statements...)
		out = append(out, block.Statements[i+1:]...)
		block.Statements = out
		if block.DeferredFrom > i {
			block.DeferredFrom += diff
		}
		for j, at := range block.DeferredAt {
			if at > i {
				block.DeferredAt[j] += diff
			}
		}
		i += diff
	}
	for len(block.Statements) > 0 && block.DeferredFrom == 0 && len(block.DeferredAt) == 0 {
		last := len(block.Statements) - 1
		tail, ok := block.Statements[last].(*ast.ExpressionStatement)
		if !ok || tail.Discard {
			return
		}
		expr, ok := tail.Expression.(*ast.BlockExpression)
		if !ok || expr.Block == nil || expr.Block.Order != "" {
			return
		}
		child := expr.Block
		// Empty is a unit result. Dropping its wrapper after a preceding
		// expression would make that expression the result instead.
		if len(child.Statements) == 0 {
			return
		}
		block.Statements = append(block.Statements[:last], child.Statements...)
		if child.DeferredFrom > 0 {
			block.DeferredFrom = last + child.DeferredFrom
			block.DeferredAt = slices.Clone(child.DeferredAt)
			for i := range block.DeferredAt {
				block.DeferredAt[i] += last
			}
		}
	}
}
