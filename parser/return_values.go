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
	lr.prepareReturnBlockTail(block, nil)
}

func (lr *returnLowering) prepareReturnBlockTail(block *ast.BlockStatement, tailType ast.Expression) {
	if block == nil {
		return
	}
	tail := len(block.Statements) - 1
	if block.DeferredFrom > 0 {
		tail = block.DeferredFrom - 1
	}
	for i, statement := range block.Statements {
		switch s := statement.(type) {
		case *ast.ExpressionStatement:
			var annotation ast.Expression
			if i == tail && !s.Discard {
				annotation = tailType
			}
			s.Expression = lr.prepareReturnInitializer(s.Expression, annotation, nil)
			if s.Discard && expressionReturns(s.Expression, true) {
				block.Statements[i] = returnExprStmt(lr.withReturnValue(s.Expression, func(value ast.Expression) ast.Statement {
					result := *s
					result.Expression = value
					return &result
				}))
			}
		case *ast.VariableDeclaration:
			s.Value = lr.prepareReturnInitializer(s.Value, s.Type, nil)
			if expressionReturns(s.Value, true) {
				block.Statements[i] = returnExprStmt(lr.withReturnValue(s.Value, func(value ast.Expression) ast.Statement {
					result := *s
					result.Value = value
					return &result
				}))
			}
		case *ast.AssignmentStatement:
			s.Value = lr.prepareReturnInitializer(s.Value, nil, s.Name)
			if expressionReturns(s.Value, true) {
				block.Statements[i] = returnExprStmt(lr.withReturnValue(s.Value, func(value ast.Expression) ast.Statement {
					result := *s
					result.Value = value
					return &result
				}))
			}
		case *ast.IndexAssignmentStatement:
			block.Statements[i] = lr.prepareReturnStore(s)
		case *ast.ReturnStatement:
			s.Value = lr.prepareReturnInitializer(s.Value, lr.returnType, nil)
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
			condition := lr.prepareReturnValue(s.Condition)
			if expressionReturns(condition, true) {
				// Re-enter the original test on every iteration. Its false
				// exit precedes the source body and its defer registrations.
				guard := lr.withReturnValue(condition, func(value ast.Expression) ast.Statement {
					return returnExprStmt(lr.conditional(value, nil, []ast.Statement{&ast.BreakStatement{Token: s.Token}}, s.Token))
				})
				s.Condition = returnBool(s.Token, true)
				s.Body = &ast.BlockStatement{Token: s.Token, Statements: []ast.Statement{returnExprStmt(guard), s.Body}}
			} else {
				s.Condition = condition
			}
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
	case *ast.IndexExpression:
		if e.TypeForm != ast.IndexValue {
			return e
		}
		e.Left = lr.prepareReturnValue(e.Left)
		if e.Dot {
			if expressionReturns(e.Left, true) {
				return lr.withReturnValue(e.Left, func(value ast.Expression) ast.Statement {
					result := *e
					result.Left = value
					return returnExprStmt(&result)
				})
			}
			return e
		}
		e.Index = lr.prepareReturnValue(e.Index)
		if expressionReturns(e.Left, true) || expressionReturns(e.Index, true) {
			return lr.sequenceReturnGroup([]ast.Expression{e.Left, e.Index}, e.Token, true, nil, func(values []ast.Expression) ast.Statement {
				result := *e
				result.Left, result.Index = values[0], values[1]
				return returnExprStmt(&result)
			})
		}
	case *ast.SliceExpression:
		e.Seq = lr.prepareReturnValue(e.Seq)
		e.Low = lr.prepareReturnValue(e.Low)
		e.High = lr.prepareReturnValue(e.High)
		if expressionReturns(e.Seq, true) || expressionReturns(e.Low, true) || expressionReturns(e.High, true) {
			return lr.sequenceReturnGroup([]ast.Expression{e.Seq, e.Low, e.High}, e.Token, true, nil, func(values []ast.Expression) ast.Statement {
				result := *e
				result.Seq, result.Low, result.High = values[0], values[1], values[2]
				return returnExprStmt(&result)
			})
		}
	case *ast.ArrayLiteral:
		return lr.prepareReturnArray(e, nil)
	case *ast.RecordLiteral:
		return lr.prepareReturnRecord(e, ast.ReturnFieldContext{})
	case *ast.VariantExpression:
		e.Payload = lr.prepareReturnValue(e.Payload)
		if expressionReturns(e.Payload, true) {
			return lr.withReturnValue(e.Payload, func(value ast.Expression) ast.Statement {
				result := *e
				result.Payload = value
				return returnExprStmt(&result)
			})
		}
	case *ast.QuantifierExpression:
		return lr.prepareReturnQuantifier(e)
	case *ast.BlockExpression:
		lr.prepareReturnBlock(e.Block)
	case *ast.MatchExpression:
		return lr.prepareReturnMatch(e, nil, nil)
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
		return lr.sequenceReturnValues([]ast.Expression{e.Left, e.Right}, e.Token, func(values []ast.Expression) ast.Statement {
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
			e.Arguments[i] = lr.prepareReturnCallArgument(arg, e.Function, i)
			found = found || expressionReturns(e.Arguments[i], true)
		}
		if found {
			operands := e.Arguments
			if first != nil {
				operands = append([]ast.Expression{first}, operands...)
			}
			return lr.sequenceReturnValues(operands, e.Token, func(values []ast.Expression) ast.Statement {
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

func (lr *returnLowering) prepareReturnMatch(e *ast.MatchExpression, annotation ast.Expression, assignment *ast.Identifier) ast.Expression {
	e.Scrutinee = lr.prepareReturnValue(e.Scrutinee)
	for _, arm := range e.Arms {
		if arm != nil {
			arm.Body = lr.prepareReturnInitializer(arm.Body, annotation, assignment)
		}
	}
	if expressionReturns(e.Scrutinee, true) {
		return lr.withReturnValue(e.Scrutinee, func(scrutinee ast.Expression) ast.Statement {
			result := *e
			result.Scrutinee = scrutinee
			return returnExprStmt(&result)
		})
	}
	return e
}

// An untyped array inherits the element type written by its enclosing
// declaration or result, including through nested array elements. Preserve
// a written fixed shape across inlining; the ordinary typed array checker
// still validates its element count and types.
func (lr *returnLowering) prepareReturnArray(e *ast.ArrayLiteral, annotation ast.Expression) ast.Expression {
	shape := e.Type
	if shape == nil {
		shape = annotation
	}
	var element ast.Expression
	if t, ok := shape.(*ast.IndexExpression); ok && t.TypeForm == ast.IndexArrayType {
		element = t.Left
		if _, fixed := t.Index.(*ast.IntegerLiteral); fixed && e.Type == nil {
			e.Type = t
		}
	}
	found := false
	for i, v := range e.Elements {
		e.Elements[i] = lr.prepareReturnInitializer(v, element, nil)
		found = found || expressionReturns(e.Elements[i], true)
	}
	if !found {
		return e
	}
	normal := func(values []ast.Expression) ast.Statement {
		result := *e
		result.Elements = values
		return returnExprStmt(&result)
	}
	if joined := lr.joinScalarReturnOperands(e.Elements, element, e.Token, normal); joined != nil {
		return joined
	}
	var hint returnOperandHint
	if element != nil {
		hint = func(_ int, decl *ast.VariableDeclaration) { decl.Type = element }
	}
	return lr.sequenceReturnGroup(e.Elements, e.Token, false, hint, normal)
}

// The callback occupies the normal completion of a block or arm. An
// explicit return in that position retains the function's own result.
func (lr *returnLowering) withReturnValue(value ast.Expression, normal func(ast.Expression) ast.Statement) ast.Expression {
	switch e := value.(type) {
	case *ast.BlockExpression:
		if e.Block != nil && expressionReturns(e, true) {
			// A later operand can be reached from multiple earlier arms.
			// Rebuild its control spine without changing the source tree.
			result := *e
			block := *e.Block
			block.Statements = slices.Clone(block.Statements)
			result.Block = &block
			end := len(block.Statements)
			if block.DeferredFrom > 0 {
				end = block.DeferredFrom
			}
			if end > 0 {
				switch tail := block.Statements[end-1].(type) {
				case *ast.ExpressionStatement:
					block.Statements[end-1] = returnExprStmt(lr.withReturnValue(tail.Expression, normal))
					return &result
				case *ast.ReturnStatement:
					return &result
				case *ast.BlockStatement, *ast.UnsafeBlock:
					// A block statement every path of which returns ends
					// the operand as a return does (return_blocks.go).
					if statementAlwaysReturns(tail) {
						return &result
					}
				}
				tail := append([]ast.Statement{normal(returnValueBlock(e.Token))}, block.Statements[end:]...)
				block.Statements = append(block.Statements[:end:end], tail...)
				if block.DeferredFrom > 0 {
					block.DeferredFrom++
				}
				return &result
			}
		}
	case *ast.MatchExpression:
		if expressionReturns(e, true) {
			result := *e
			result.Arms = slices.Clone(e.Arms)
			for i, arm := range e.Arms {
				if arm != nil {
					alternative := *arm
					alternative.Body = lr.withReturnValue(arm.Body, normal)
					result.Arms[i] = &alternative
				}
			}
			return &result
		}
	}
	tok, _ := ast.ExpressionToken(value)
	return returnValueBlock(tok, normal(value))
}

// Earlier evaluated non-literals must retain their value across a later
// operand's effects. The continuation constructs the original operator or
// call only on a path that completes every operand.
func (lr *returnLowering) sequenceReturnValues(values []ast.Expression, tok token.Token, normal func([]ast.Expression) ast.Statement) ast.Expression {
	return lr.sequenceReturnGroup(values, tok, false, nil, normal)
}

// A literal's declared element or field type is also the context of an
// operand evaluated into a temporary before a later return.
type returnOperandHint func(int, *ast.VariableDeclaration)

func (lr *returnLowering) sequenceReturnGroup(values []ast.Expression, tok token.Token, capturePlace bool, hint returnOperandHint, normal func([]ast.Expression) ast.Statement) ast.Expression {
	ready := slices.Clone(values)
	// Factor independent guarded exits before distributing continuations.
	// This also applies where the operand type is inferred or contains loans.
	for i, value := range ready {
		if expressionReturns(value, true) {
			ready[i] = lr.shareReturnGuards(value)
		}
	}
	var sequence func(int) ast.Expression
	sequence = func(start int) ast.Expression {
		// The continuation of each operand that returns holds the one of
		// the next, three nodes down at the least (the block expression,
		// its block and the statement): their nesting is counted
		// (return_depth.go).
		if !lr.descend(3) {
			lr.tooDeep(&tok)
			return returnValueBlock(tok)
		}
		defer lr.ascend(3)
		index := start
		for index < len(ready) && !expressionReturns(ready[index], true) {
			index++
		}
		if index == len(ready) {
			return returnValueBlock(tok, normal(slices.Clone(ready)))
		}

		var captured []ast.Statement
		var restore []struct {
			index int
			value ast.Expression
		}
		for i := start; i < index; i++ {
			switch ready[i].(type) {
			case nil, *ast.IntegerLiteral, *ast.FloatLiteral, *ast.StringLiteral, *ast.Boolean:
				continue
			}
			restore = append(restore, struct {
				index int
				value ast.Expression
			}{i, ready[i]})
			if capturePlace && i == 0 {
				ready[i] = lr.snapshotReturnPlace(tok, ready[i], &captured)
			} else if hint == nil {
				ready[i] = lr.snapshotReturnValue(tok, ready[i], &captured)
			} else {
				decl, id := lr.bindReturnOperand(tok, ready[i], false)
				hint(i, decl)
				captured = append(captured, decl)
				ready[i] = id
			}
		}
		operand := ready[index]
		choice := lr.withReturnValue(operand, func(value ast.Expression) ast.Statement {
			ready[index] = value
			return returnExprStmt(sequence(index))
		})
		ready[index] = operand
		for _, saved := range restore {
			ready[saved.index] = saved.value
		}
		return returnValueBlock(tok, append(captured, returnExprStmt(choice))...)
	}
	return sequence(0)
}

// An unqualified constructor or field accessor may require the type of
// its final argument/field position. Its tag and label are static; only
// the payload value is evaluated before entering a later operand.
func (lr *returnLowering) snapshotReturnValue(tok token.Token, value ast.Expression, prefix *[]ast.Statement) ast.Expression {
	switch x := value.(type) {
	case nil, *ast.IntegerLiteral, *ast.FloatLiteral, *ast.StringLiteral, *ast.Boolean, *ast.FieldAccessorExpression:
		return value
	case *ast.VariantExpression:
		if x.Payload == nil {
			return value
		}
		result := *x
		result.Payload = lr.snapshotReturnValue(tok, x.Payload, prefix)
		return &result
	}
	decl, id := lr.bindReturnOperand(tok, value, false)
	*prefix = append(*prefix, decl)
	return id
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
		lr.p.addCodedErrorAtToken(&q.Token, CodeReturnRule, "a value returned from quantified iteration needs the function's return type annotated")
		return q
	}
	lr.replaceQuantifierReturns(body, !q.Universal)
	lr.nextValue++
	id := lr.nextValue
	iter := &returnLowering{p: lr.p, depth: lr.depth, returnType: lr.ident("Bool", q.Token), cellSuffix: fmt.Sprintf("_q%d", id), body: body, copies: &loweringCopies{}}
	iter.loops(body)
	iter.nest(body)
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
