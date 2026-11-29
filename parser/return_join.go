package parser

import (
	"slices"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// Multiple operands can each return the function result or finish in
// several normal arms. Join those arms locally before evaluating the
// next operand; copying the whole suffix into each arm multiplies its size.
func (lr *returnLowering) joinScalarReturnOperands(values []ast.Expression, element ast.Expression, tok token.Token, normal func([]ast.Expression) ast.Statement) ast.Expression {
	if (!lr.unit && !scalarReturnJoinType(lr.returnType)) || !scalarReturnJoinType(element) {
		return nil
	}
	count, last := 0, -1
	for i, v := range values {
		if expressionReturns(v, true) {
			count++
			last = i
		}
	}
	if count < 2 {
		return nil
	}
	ready := slices.Clone(values)
	var prefix []ast.Statement
	guard := false
	for i, value := range values[:last+1] {
		switch value.(type) {
		case *ast.IntegerLiteral, *ast.FloatLiteral, *ast.Boolean:
			continue
		}
		decl, id := lr.bindReturnOperand(tok, nil, false)
		decl.Type = element
		prefix = append(prefix, decl)
		action := lr.bindReturnChoice(value, func(v ast.Expression) ast.Statement {
			return &ast.AssignmentStatement{Token: tok, Name: id, Value: v}
		})
		work := &ast.BlockStatement{Token: tok, Statements: []ast.Statement{action}}
		returns := expressionReturns(value, true)
		if returns {
			// Lower only this operand's normal continuation. Its original
			// break statements still target their source loops.
			lr.loops(work)
			previous := lr.joinExit
			lr.joinExit = lr.saveReturn
			lr.nest(work, nil)
			lr.joinExit = previous
		}
		if guard {
			prefix = append(prefix, returnExprStmt(lr.conditional(lr.ident(returnFlag, tok), nil, work.Statements, tok)))
		} else {
			prefix = append(prefix, work)
		}
		guard = guard || returns
		ready[i] = id
	}
	// Only the successful path consumes the staged values.
	return returnValueBlock(tok, append(prefix, lr.propagatedReturn(tok), normal(ready))...)
}

// These types have an ordinary zero-initialized slot and hold no loans.
func scalarReturnJoinType(typ ast.Expression) bool {
	t, ok := typ.(*ast.Identifier)
	if !ok {
		return false
	}
	switch t.Value {
	case "Bool", "int", "uint", "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64":
		return true
	}
	return false
}
