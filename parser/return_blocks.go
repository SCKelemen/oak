package parser

import (
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// Returns in block statements (docs/spec/10-syntax.md sections 2e, 4c and
// 10).
//
// A `{ ... }` on its own in statement position is a scope and a statement:
// its value is `()`, whatever its last expression is (section 2d). A return
// in one leaves the function with its value all the same (section 2e). The
// lowering threads what follows the block into the paths of the block that
// do not return, as it does for the arm of a conditional, so the block ends
// the block around it and every path through it ends in the function's
// value: the block is that block's value, and the lowering says so by
// making it the block's last expression. Left a statement, the body of
//
//	f: (x: u32): u32 {
//	  {
//	    return x + u32(1)
//	  }
//	}
//
// had the value `()`, and every lane refused the function ("expected return
// type u32, got ()").
//
// The block's own last expression stays what section 2d says it is, no
// value: where nothing follows the block, a path that leaves it without a
// return ends the function without a value. The lowering puts the unit
// value there, at the block, so the checker reports the function where it
// ends.
//
// An unsafe block is a statement as well, and it is more: it admits forms
// that the statements after it are not admitted to (section 10). What
// follows it is therefore not threaded into it. Its returns set the
// function's cell and flag, as a loop's do, the rest of the block is
// threaded into the paths of the block that do not return, and the exit
// test follows the block, where the block around it lowers it in turn.
// Threaded into the block, the statements after it were checked as unsafe
// code: `c.borrow_string(p)` after an unsafe block that held a guard was
// accepted outside any unsafe block.

// yieldsValue reports whether a return lowered here leaves its value as the
// value of the block it stands in: in a function that yields one, outside
// an operand or an unsafe block whose exits are saved to the function's
// cell (joinExit).
func (lr *returnLowering) yieldsValue() bool {
	return !lr.unit && lr.joinExit == nil
}

// blockContinuation is what a bare block that holds a return goes on with:
// the statements that follow it, or, where none do, the end of the function
// without a value.
func (lr *returnLowering) blockContinuation(block *ast.BlockStatement, k []ast.Statement) []ast.Statement {
	if len(k) > 0 || !lr.yieldsValue() {
		return k
	}
	return []ast.Statement{returnUnitStatement(block.Token)}
}

// blockValue is what a bare block that held a return stands as once the
// statements after it were threaded into it: the last expression of the
// block around it.
func (lr *returnLowering) blockValue(stmt ast.Statement) ast.Statement {
	block, bare := stmt.(*ast.BlockStatement)
	if !bare || !lr.yieldsValue() {
		return stmt
	}
	return returnExprStmt(&ast.BlockExpression{Token: block.Token, Block: block})
}

// leaveUnsafe lowers the returns of an unsafe block that stands outside
// any loop and gives the statement that follows the block: the return of
// the saved value where every path of the block returns, and the test of
// the flag where one does not.
func (lr *returnLowering) leaveUnsafe(block *ast.UnsafeBlock, owned bool) ast.Statement {
	always := blockAlwaysReturns(block.Body)
	outer, outerUnsafe := lr.joinExit, lr.savesUnsafe
	lr.joinExit, lr.savesUnsafe = lr.saveReturn, true
	lr.nestBlock(block.Body, nil, owned)
	lr.joinExit, lr.savesUnsafe = outer, outerUnsafe
	if !always {
		return lr.propagatedReturn(block.Token)
	}
	return lr.savedReturn(block.Token)
}

// savedReturn is the return of the value a block saved in the function's
// cell (`return` alone in a unit function), for a block every path of which
// returned.
func (lr *returnLowering) savedReturn(tok token.Token) ast.Statement {
	ret := &ast.ReturnStatement{Token: tok, Propagated: true}
	if !lr.unit {
		lr.usesCell = true
		ret.Value = lr.ident(returnCell, tok)
	}
	return ret
}

// blockAlwaysReturns reports a block every path through which ends in a
// return: it holds a return, a block that always returns, or a conditional
// whose every arm does. A loop is not followed, since its body may not run.
func blockAlwaysReturns(block *ast.BlockStatement) bool {
	if block == nil {
		return false
	}
	for _, stmt := range block.Statements {
		if statementAlwaysReturns(stmt) {
			return true
		}
	}
	return false
}

func statementAlwaysReturns(stmt ast.Statement) bool {
	switch s := stmt.(type) {
	case *ast.ReturnStatement:
		return true
	case *ast.BlockStatement:
		return blockAlwaysReturns(s)
	case *ast.UnsafeBlock:
		return blockAlwaysReturns(s.Body)
	case *ast.IfStatement:
		return s.Alternative != nil && blockAlwaysReturns(s.Consequence) && statementAlwaysReturns(s.Alternative)
	case *ast.ExpressionStatement:
		return expressionAlwaysReturns(s.Expression)
	}
	return false
}

func expressionAlwaysReturns(expr ast.Expression) bool {
	switch e := expr.(type) {
	case *ast.BlockExpression:
		return blockAlwaysReturns(e.Block)
	case *ast.MatchExpression:
		if len(e.Arms) == 0 {
			return false
		}
		for _, arm := range e.Arms {
			if arm == nil || !expressionAlwaysReturns(arm.Body) {
				return false
			}
		}
		return true
	}
	return false
}
