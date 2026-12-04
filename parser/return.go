package parser

// Early return (docs/spec/10-syntax.md section 2e). Functions are
// tail-expression valued; `return e` leaves the function with e from
// anywhere in its body, and `return` leaves a unit function. Like `defer`
// (parser/defer.go) it is a syntax-tree rewrite the parser performs when a
// function body is complete, so every later phase — the checker, the
// borrow checker, the interpreter, the backends, the native verifier —
// sees shapes it already handles:
//
//   - A return in a conditional's arm, outside any loop, nests the rest of
//     the block into the arm that did not return, and the conditional
//     becomes the block's value: `c ? { return e } | {}; rest; tail` is
//     `c ? { e } | { rest; tail }`. Statements after a return in its own
//     block are unreachable and dropped.
//   - A return inside a loop sets the function's value cell
//     (`return__value: T`) and flag (`return__done: Bool`), runs the
//     enclosing blocks' deferred statements, and breaks the innermost
//     loop; after the loop the lowering places `return__done ? { return
//     return__value }`, which the enclosing context lowers in turn — a
//     break again inside an outer loop, a nesting at the function level.
//     The body's declarations of the cell and the flag come first.
//
// The block's deferred statements stay at its end, so a return runs them
// after its value as the spec says (§4b); a break placed by the lowering
// is preceded by clones of the deferred statements of every block it
// leaves, as the parser places them before a written `break`.

import (
	"reflect"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

const (
	returnCell = "return__value"
	returnFlag = "return__done"
)

// Each nested callable owns its returns. A function without a return
// keyword bypasses expression traversal entirely.
func (p *Parser) enterReturnScope() func() {
	outer := p.sawReturn
	p.sawReturn = false
	p.functionDepth++
	return func() { p.sawReturn = outer; p.functionDepth-- }
}

// parseReturnStatement parses `return` or `return e`; the value must begin
// on the keyword's line (docs/spec/10-syntax.md section 4a).
func (p *Parser) parseReturnStatement() ast.Statement {
	tok := p.currentToken
	p.sawReturn = true
	if p.functionDepth == 0 {
		p.addCodedErrorAtToken(&p.currentToken, CodeReturnRule, "return is only allowed inside a function body")
	}
	if p.peekTokenIs(token.RBRACE) || p.peekTokenIs(token.PIPE) || p.peekTokenIs(token.SEMI) || p.peekTokenIs(token.EOF) || p.peekToken.Line != tok.Line {
		return &ast.ReturnStatement{Token: tok}
	}
	p.nextToken()
	// A token on the keyword's line that begins no expression (`return ,`)
	// is a syntax error at that token (OAK-P1002), never a return the tree
	// silently lacks (docs/spec/15-diagnostics.md section 10).
	value := p.parseRequiredExpression(LOWEST, p.currentToken, "expected a value after 'return'")
	if value == nil {
		return nil
	}
	return &ast.ReturnStatement{Token: tok, Value: value}
}

type returnLowering struct {
	// depth counts the continuations being built (return_depth.go).
	depth                 *loweringDepth
	stableGuardParameters map[string]bool
	joinExit              func(*ast.ReturnStatement) []ast.Statement
	dynamicNames          map[string]bool
	sourceDefers          map[*ast.BlockStatement]bool
	nextValue             int
	cellSuffix            string
	p                     *Parser
	returnType            ast.Expression // nil: unannotated (a literal), the type inferred
	unit                  bool
	usesCell              bool
	usesFlag              bool
	returnTok             token.Token
	// savesUnsafe is set while the returns of an unsafe block outside any
	// loop are saved to the function's cell (return_blocks.go).
	savesUnsafe bool
	// body is the body being lowered and copies what its conditionals may
	// still copy of it for the arms that go on (return_paths.go).
	body   *ast.BlockStatement
	copies *loweringCopies
}

// lowerReturns rewrites every `return` in a function body. annotated is
// false for a function literal without a return annotation, whose type
// is inferred: a value may be returned from a conditional (the nesting
// needs no type) but not from inside a loop (the cell needs one).
type pendingReturnBody struct {
	body      *ast.BlockStatement
	typ       ast.Expression
	annotated bool
	args      []*ast.Identifier
	params    []*ast.FunctionParameter
}

func (p *Parser) lowerReturns(body *ast.BlockStatement, typ ast.Expression, annotated bool, args []*ast.Identifier, params []*ast.FunctionParameter) {
	if body == nil || !p.sawReturn {
		return
	}
	pending := pendingReturnBody{body: body, typ: typ, annotated: annotated, args: args, params: params}
	if p.parsingProgram {
		p.pendingReturns = append(p.pendingReturns, pending)
		return
	}
	p.lowerReturnBody(pending)
}

// lowerReturnBody lowers the returns of one function body and holds the
// tree that comes of it to the limit on what early returns nest
// (return_depth.go).
func (p *Parser) lowerReturnBody(pending pendingReturnBody) {
	depth := &loweringDepth{limit: p.returnChainLimit()}
	p.rewriteReturns(pending, depth)
	p.holdLoweredDepth(pending.body, depth)
}

func (p *Parser) rewriteReturns(pending pendingReturnBody, depth *loweringDepth) {
	body, typ := pending.body, pending.typ
	lr := &returnLowering{p: p, depth: depth, returnType: typ, unit: isUnitTypeExpression(typ) || (typ == nil && pending.annotated), dynamicNames: make(map[string]bool)}
	if !pending.annotated {
		lr.returnType = nil
	}
	for _, id := range pending.args {
		if id != nil {
			lr.dynamicNames[id.Value] = true
		}
	}
	for _, param := range pending.params {
		if param != nil && param.Name != nil {
			lr.dynamicNames[param.Name.Value] = true
		}
	}
	lr.body, lr.copies = body, &loweringCopies{}
	lr.protectReturnBindings(body)
	lr.unwindSourceReturns(body, nil)
	lr.prepareReturnBlockTail(body, lr.returnType)
	if !blockReturns(body, true) {
		return
	}
	lr.loops(body)
	lr.nest(body)
	lr.declare(body)
	flattenReturnTails(body)
}

func isUnitTypeExpression(t ast.Expression) bool {
	ident, isIdent := t.(*ast.Identifier)
	return isIdent && ident.Value == "()"
}

// blockReturns reports a block holding a return: in its statements, its
// conditionals' arms, its bare and unsafe blocks, and — when intoLoops —
// its loops' bodies. A function literal is another body.
func blockReturns(block *ast.BlockStatement, intoLoops bool) bool {
	if block == nil {
		return false
	}
	for _, stmt := range block.Statements {
		if statementReturns(stmt, intoLoops) {
			return true
		}
	}
	return false
}

func statementReturns(stmt ast.Statement, intoLoops bool) bool {
	switch s := stmt.(type) {
	case *ast.ReturnStatement:
		return true
	case *ast.BlockStatement:
		return blockReturns(s, intoLoops)
	case *ast.UnsafeBlock:
		return blockReturns(s.Body, intoLoops)
	case *ast.IfStatement:
		if blockReturns(s.Consequence, intoLoops) {
			return true
		}
		if s.Alternative != nil {
			return statementReturns(s.Alternative, intoLoops)
		}
	case *ast.WhileStatement:
		return intoLoops && blockReturns(s.Body, true)
	case *ast.ExpressionStatement:
		return expressionReturns(s.Expression, intoLoops)
	}
	return false
}

func expressionReturns(expr ast.Expression, intoLoops bool) bool {
	switch e := expr.(type) {
	case *ast.BlockExpression:
		return blockReturns(e.Block, intoLoops)
	case *ast.MatchExpression:
		for _, arm := range e.Arms {
			if arm != nil && expressionReturns(arm.Body, intoLoops) {
				return true
			}
		}
	}
	return false
}

// ---- pass 1: returns inside loops --------------------------------------

// loops rewrites, in a statement list, every loop whose body returns
// (inner loops first) and places the propagating return after it.
func (lr *returnLowering) loops(block *ast.BlockStatement) {
	if block == nil {
		return
	}
	out := make([]ast.Statement, 0, len(block.Statements))
	for _, stmt := range block.Statements {
		lr.loopsInStatement(stmt)
		out = append(out, stmt)
		if loop, isLoop := stmt.(*ast.WhileStatement); isLoop && blockReturns(loop.Body, true) {
			lr.rewriteLoop(loop)
			// A source defer after the loop is reached only after its
			// synthesized exit test. Keep source registration boundaries
			// aligned when inserting that test before the remaining suffix.
			at := len(out)
			if block.DeferredFrom >= at {
				block.DeferredFrom++
			}
			for i, pos := range block.DeferredAt {
				if pos >= at {
					block.DeferredAt[i]++
				}
			}
			out = append(out, lr.propagatedReturn(loop.Token))
		}
	}
	block.Statements = out
}

func (lr *returnLowering) loopsInStatement(stmt ast.Statement) {
	switch s := stmt.(type) {
	case *ast.WhileStatement:
		lr.loops(s.Body)
	case *ast.BlockStatement:
		lr.loops(s)
	case *ast.UnsafeBlock:
		lr.loops(s.Body)
	case *ast.IfStatement:
		lr.loops(s.Consequence)
		lr.loopsInStatement(s.Alternative)
	case *ast.ExpressionStatement:
		lr.loopsInExpression(s.Expression)
	}
}

func (lr *returnLowering) loopsInExpression(expr ast.Expression) {
	switch e := expr.(type) {
	case *ast.BlockExpression:
		lr.loops(e.Block)
	case *ast.MatchExpression:
		for _, arm := range e.Arms {
			if arm != nil {
				lr.loopsInExpression(arm.Body)
			}
		}
	}
}

// deferredOf is a block's deferred statements (parser/defer.go places
// them at its end, from DeferredFrom).
func deferredOf(block *ast.BlockStatement) []ast.Statement {
	if block == nil || block.DeferredFrom <= 0 || block.DeferredFrom > len(block.Statements) {
		return nil
	}
	return block.Statements[block.DeferredFrom:]
}

// rewriteLoop turns every return in a loop body (not in a nested loop:
// those were rewritten already and left their propagating return in this
// body) into the cell and flag assignments, the deferred statements of
// the blocks left, and a break.
func (lr *returnLowering) rewriteLoop(loop *ast.WhileStatement) {
	lr.breakReturns(loop.Body, nil)
}

// breakReturns rewrites the returns of block, whose enclosing blocks
// inside the loop have the deferred statements deferredOuter (innermost
// last). A return's block ends at the break: the statements after it are
// unreachable.
type returnDeferFrame struct {
	block     *ast.BlockStatement
	statement int
}

func (lr *returnLowering) breakReturns(block *ast.BlockStatement, deferredOuter []returnDeferFrame) {
	if block == nil {
		return
	}
	inner := append(deferredOuter, returnDeferFrame{block: block})
	for i, stmt := range block.Statements {
		inner[len(inner)-1].statement = i
		if ret, isReturn := stmt.(*ast.ReturnStatement); isReturn {
			block.Statements = append(block.Statements[:i:i], lr.breakFrom(ret, inner)...)
			block.DeferredFrom = 0
			block.DeferredAt = nil
			return
		}
		lr.breakReturnsIn(stmt, inner)
	}
}

func (lr *returnLowering) breakReturnsIn(stmt ast.Statement, deferredOuter []returnDeferFrame) {
	switch s := stmt.(type) {
	case *ast.BlockStatement:
		lr.breakReturns(s, deferredOuter)
	case *ast.UnsafeBlock:
		lr.breakReturns(s.Body, deferredOuter)
	case *ast.IfStatement:
		lr.breakReturns(s.Consequence, deferredOuter)
		if s.Alternative != nil {
			lr.breakReturnsIn(s.Alternative, deferredOuter)
		}
	case *ast.ExpressionStatement:
		lr.breakReturnsInExpression(s.Expression, deferredOuter)
	}
}

func (lr *returnLowering) breakReturnsInExpression(expr ast.Expression, deferredOuter []returnDeferFrame) {
	switch e := expr.(type) {
	case *ast.BlockExpression:
		lr.breakReturns(e.Block, deferredOuter)
	case *ast.MatchExpression:
		for _, arm := range e.Arms {
			if arm != nil {
				lr.breakReturnsInExpression(arm.Body, deferredOuter)
			}
		}
	}
}

// breakFrom is what a return inside a loop becomes: `return__value = e`,
// `return__done = true`, the deferred statements of the blocks the break
// leaves (innermost first), `break`. A propagated return (an inner loop's)
// has set both already.
func (lr *returnLowering) breakFrom(ret *ast.ReturnStatement, deferred []returnDeferFrame) []ast.Statement {
	out := lr.saveReturn(ret)

	for k := len(deferred) - 1; k >= 0; k-- {
		frame := deferred[k]
		for i, d := range deferredOf(frame.block) {
			if i < len(frame.block.DeferredAt) && frame.block.DeferredAt[i] > frame.statement {
				continue
			}
			out = append(out, lr.copyStatement(d))
		}
	}
	return append(out, &ast.BreakStatement{Token: ret.Token})
}

// saveReturn records the result and the fact that the function has exited.
// A propagated exit from a nested operation already set both.
func (lr *returnLowering) saveReturn(ret *ast.ReturnStatement) []ast.Statement {
	var out []ast.Statement
	if !ret.Propagated {
		if !lr.checkValue(ret) {
			return nil
		}
		if ret.Value != nil {
			if lr.returnType == nil {
				where := "a loop"
				if lr.savesUnsafe {
					where = "an unsafe block"
				}
				lr.p.addCodedErrorAtToken(&ret.Token, CodeReturnRule, "a return with a value inside "+where+" needs the function's return type annotated")
			}
			lr.usesCell = true
			out = append(out, &ast.AssignmentStatement{Token: ret.Token, Name: lr.ident(returnCell, ret.Token), Value: ret.Value})
		}
		lr.usesFlag = true
		out = append(out, &ast.AssignmentStatement{Token: ret.Token, Name: lr.ident(returnFlag, ret.Token), Value: &ast.Boolean{Token: token.Token{TokenKind: token.TRUE, Literal: "true", Line: ret.Token.Line, Column: ret.Token.Column}, Value: true}})
	}
	return out
}

// propagatedReturn is the statement after a loop that returned:
// `return__done ? { return return__value } | {}` (a bare return in a unit
// function).
func (lr *returnLowering) propagatedReturn(tok token.Token) ast.Statement {
	lr.usesFlag = true
	ret := &ast.ReturnStatement{Token: tok, Propagated: true}
	if !lr.unit {
		lr.usesCell = true
		ret.Value = lr.ident(returnCell, tok)
	}
	return &ast.ExpressionStatement{Token: tok, Expression: lr.conditional(lr.ident(returnFlag, tok), []ast.Statement{ret}, nil, tok)}
}

// ---- pass 2: returns in conditionals, outside loops --------------------

// nest rewrites returns outside loops, retaining each block's deferred exits.
// block is the body the continuations are built in: the nodes counted on
// the way to each are the ones below it (return_depth.go).
func (lr *returnLowering) nest(block *ast.BlockStatement) {
	if block != nil {
		lr.nestBlockLevel(block, nil, false)
	}
}

// k belongs to this path. When owned is true the block also came from a
// deep copy, so its suffix can move to one normal successor. Additional
// normal successors get independent nodes for later per-node type checking.
//
// Every continuation is built through here, one inside another for each
// statement that returns, so this is where their nesting is counted
// (return_depth.go).
func (lr *returnLowering) nestBlock(block *ast.BlockStatement, k []ast.Statement, owned bool) {
	if block == nil {
		return
	}
	if !lr.descend(1) {
		lr.blockTooDeep(block)
		return
	}
	lr.nestBlockLevel(block, k, owned)
	lr.ascend(1)
}

// nestContinuation lowers the statements that follow a block, which join
// the block's own when it is done: they stand at the block's level, not
// one below it.
func (lr *returnLowering) nestContinuation(tail *ast.BlockStatement) {
	lr.ascend(1)
	lr.nestBlock(tail, nil, true)
	lr.depth.open++
}

func (lr *returnLowering) nestBlockLevel(block *ast.BlockStatement, k []ast.Statement, owned bool) {
	end := len(block.Statements)
	if block.DeferredFrom > 0 && block.DeferredFrom <= end {
		end = block.DeferredFrom
	}
	deferred := block.Statements[end:]
	relayout := func(kept []ast.Statement) {
		block.Statements = append(kept, deferred...)
		if len(deferred) > 0 {
			block.DeferredFrom = len(kept)
		} else {
			block.DeferredFrom = 0
		}
	}
	for i := 0; i < end; i++ {
		stmt := block.Statements[i]
		switch s := stmt.(type) {
		case *ast.ReturnStatement:
			kept := append([]ast.Statement{}, block.Statements[:i]...)
			if lr.joinExit != nil {
				kept = append(kept, lr.joinExit(s)...)
			} else if lr.checkValue(s) && s.Value != nil {
				kept = append(kept, &ast.ExpressionStatement{Token: s.Token, Expression: s.Value})
			}
			relayout(kept)
			return
		case *ast.UnsafeBlock:
			if !statementReturns(stmt, false) {
				continue
			}
			// What follows an unsafe block is not unsafe and stays outside
			// it, so an unsafe block never reaches nestInStatement: the
			// block saves its returns, and the statement placed after it,
			// the next of this loop, leaves the function (return_blocks.go).
			exit := lr.leaveUnsafe(s, owned)
			statements := make([]ast.Statement, 0, len(block.Statements)+1)
			statements = append(statements, block.Statements[:i+1]...)
			statements = append(statements, exit)
			block.Statements = append(statements, block.Statements[i+1:]...)
			end++
			if block.DeferredFrom > 0 {
				block.DeferredFrom++
			}
			for j, at := range block.DeferredAt {
				if at > i {
					block.DeferredAt[j]++
				}
			}
			deferred = block.Statements[end:]
		default:
			if !statementReturns(stmt, false) {
				continue
			}
			rest := block.Statements[i+1 : end : end]
			if !owned {
				rest = lr.copyStatements(rest)
			}
			// Where nothing of the block follows the statement, what
			// follows the block is the rest as it is: a list of it made
			// for each block of a row was the square of the row.
			if len(rest) == 0 {
				rest = k
			} else {
				rest = append(rest, k...)
			}
			lr.nestInStatement(stmt, rest, owned)
			// A bare block that held a return is now the value of this
			// block (return_blocks.go).
			kept := append([]ast.Statement{}, block.Statements[:i+1]...)
			kept[i] = lr.blockValue(stmt)
			relayout(kept)
			return
		}
	}
	if len(k) > 0 {
		// The continuation runs here; its own returns (a later guard, a
		// loop's propagated return) are lowered in their new place.
		// The source block finishes, including its cleanup, before k.
		// Its normal value is discarded in this statement position.
		pending := k
		if len(deferred) > 0 {
			actions := deferred[:len(deferred):len(deferred)]
			if !owned {
				actions = lr.copyStatements(actions)
			}
			pending = append(actions, k...)
		}
		tail := &ast.BlockStatement{Statements: pending}
		lr.nestContinuation(tail)
		block.Statements = append(block.Statements[:end:end], tail.Statements...)
		block.DeferredFrom = 0
		block.DeferredAt = nil
	}
}

func (lr *returnLowering) nestInStatement(stmt ast.Statement, k []ast.Statement, owned bool) {
	if stmt == nil {
		return
	}
	if !lr.descend(1) {
		lr.statementTooDeep(stmt)
		return
	}
	switch s := stmt.(type) {
	case *ast.BlockStatement:
		lr.nestBlock(s, lr.blockContinuation(s, k), owned)
	case *ast.IfStatement:
		// As for the arms of a conditional (nestInExpression): a branch
		// every path of which returns takes nothing, and k is copied only
		// where both branches go on.
		yes, no := k, k
		if s.Alternative != nil && len(k) > 0 {
			switch {
			case blockAlwaysReturns(s.Consequence):
				yes = nil
			case statementAlwaysReturns(s.Alternative):
				no = nil
			default:
				yes = lr.copyStatements(k)
			}
		}
		lr.nestBlock(s.Consequence, yes, owned)
		if s.Alternative != nil {
			lr.nestInStatement(s.Alternative, no, owned)
		}
	case *ast.ExpressionStatement:
		lr.nestInExpression(s.Expression, k, &s.Expression, owned)
	}
	lr.ascend(1)
}

// nestInExpression threads k into every arm of a conditional: an arm block
// gets nest (its own returns, or k appended), a chained conditional its
// arms, a bare expression arm becomes a block running it and then k.
func (lr *returnLowering) nestInExpression(expr ast.Expression, k []ast.Statement, slot *ast.Expression, owned bool) {
	if !lr.descend(1) {
		lr.expressionTooDeep(expr)
		return
	}
	switch e := expr.(type) {
	case *ast.BlockExpression:
		if e.Block == nil {
			e.Block = &ast.BlockStatement{Token: e.Token}
		}
		lr.nestBlock(e.Block, k, owned)
	case *ast.MatchExpression:
		// k goes to the arms that go on, and an arm every path of which
		// returns takes nothing: what follows a return is unreachable
		// (docs/spec/10-syntax.md section 2e). The last arm that goes on
		// takes the statements of k themselves and every other one a copy,
		// so a conditional with one such arm, a guard clause whichever of
		// its branches returns, copies nothing. Handing k to the last arm
		// whatever it held copied the rest of the body once for each
		// return that stood in a second branch, and dropped the original.
		last, goOn := -1, 0
		if len(k) > 0 {
			for i, arm := range e.Arms {
				if arm != nil && !expressionAlwaysReturns(arm.Body) {
					last = i
					goOn++
				}
			}
		}
		// Where the copies for the other arms would be more than the body
		// may copy, the conditional's returns are joined instead and k is
		// not copied at all (return_paths.go).
		if goOn > 1 && lr.joins(k, goOn-1) {
			lr.joinArms(e, k, slot, owned)
			break
		}
		for i, arm := range e.Arms {
			if arm == nil {
				continue
			}
			var next []ast.Statement
			switch {
			case i == last:
				next = k
			case i < last && !expressionAlwaysReturns(arm.Body):
				next = lr.copyStatements(k)
			}
			// The arm is a node between the conditional and its body.
			if !lr.descend(1) {
				lr.tooDeep(&arm.Token)
				break
			}
			lr.nestInExpression(arm.Body, next, &arm.Body, owned)
			lr.ascend(1)
		}
	default:
		if len(k) > 0 && slot != nil {
			tail := &ast.BlockStatement{Statements: k}
			lr.nestBlock(tail, nil, true)
			tail.Statements = append([]ast.Statement{&ast.ExpressionStatement{Expression: expr}}, tail.Statements...)
			*slot = &ast.BlockExpression{Block: tail}
		}
	}
	lr.ascend(1)
}

// ---- shared -------------------------------------------------------------

// checkValue diagnoses a value in a unit function and a bare return in a
// valued one; it reports whether the return is well formed.
func (lr *returnLowering) checkValue(ret *ast.ReturnStatement) bool {
	if ret.Propagated {
		return true
	}
	if lr.unit && ret.Value != nil {
		lr.p.addCodedErrorAtToken(&ret.Token, CodeReturnRule, "a unit function returns no value; write `return`")
		return false
	}
	if !lr.unit && ret.Value == nil {
		lr.p.addCodedErrorAtToken(&ret.Token, CodeReturnRule, "return needs the function's value; write `return e`")
		return false
	}
	return true
}

// Generated return names end in a letter or a digit. Appending underscores
// until the spelling is free keeps different generated names distinct even
// when a source parameter, local or global already uses the preferred name.
func (p *Parser) freshReturnName(name string) string {
	for p.returnSourceNames[name] {
		name += "_"
	}
	return name
}

func (lr *returnLowering) ident(name string, tok token.Token) *ast.Identifier {
	if name == returnCell || name == returnFlag {
		name += lr.cellSuffix
	}
	name = lr.p.freshReturnName(name)
	return &ast.Identifier{
		Token:  token.Token{TokenKind: token.IDENT, Literal: name, Line: tok.Line, Column: tok.Column},
		Value:  name,
		Origin: ast.GeneratedIdentifier,
	}
}

// conditional is `cond ? { whenTrue } | { whenFalse }` in the parser's own
// spelling (parseConditionSugarArms).
func (lr *returnLowering) conditional(cond ast.Expression, whenTrue, whenFalse []ast.Statement, tok token.Token) *ast.MatchExpression {
	qmark := token.Token{TokenKind: token.QMARK, Literal: "?", Line: tok.Line, Column: tok.Column}
	return &ast.MatchExpression{
		Token:     qmark,
		Scrutinee: cond,
		Arms: []*ast.MatchArm{
			{Token: qmark, Pattern: &ast.LiteralPattern{Token: qmark, Value: &ast.Boolean{Token: qmark, Value: true}}, Body: &ast.BlockExpression{Token: qmark, Block: &ast.BlockStatement{Token: qmark, Statements: whenTrue}}},
			{Token: qmark, Pattern: &ast.LiteralPattern{Token: qmark, Value: &ast.Boolean{Token: qmark, Value: false}}, Body: &ast.BlockExpression{Token: qmark, Block: &ast.BlockStatement{Token: qmark, Statements: whenFalse}}},
		},
	}
}

// declare places the cell and the flag at the body's start when a loop
// returned. A scalar cell starts at zero through its constructor, so the
// native lane lowers it; any other type is zero-initialized by declaration.
func (lr *returnLowering) declare(body *ast.BlockStatement) {
	var decls []ast.Statement
	tok := body.Token
	if lr.usesCell && lr.returnType != nil {
		decl := &ast.VariableDeclaration{Token: tok, Name: lr.ident(returnCell, tok), Type: cloneExpression(lr.returnType)}
		if ident, isIdent := lr.returnType.(*ast.Identifier); isIdent {
			switch ident.Value {
			case "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64":
				decl.Value = &ast.InvocationExpression{Token: tok, Function: lr.ident(ident.Value, tok), Arguments: []ast.Expression{&ast.IntegerLiteral{Token: token.Token{TokenKind: token.INT, Literal: "0", Line: tok.Line, Column: tok.Column}, Value: 0}}}
			case "f32", "f64":
				decl.Value = &ast.InvocationExpression{Token: tok, Function: lr.ident(ident.Value, tok), Arguments: []ast.Expression{&ast.FloatLiteral{Token: token.Token{TokenKind: token.FLOAT, Literal: "0.0", Line: tok.Line, Column: tok.Column}, Text: "0.0"}}}
			case "Bool":
				decl.Value = &ast.Boolean{Token: token.Token{TokenKind: token.FALSE, Literal: "false", Line: tok.Line, Column: tok.Column}, Value: false}
			}
		}
		decls = append(decls, decl)
	}
	if lr.usesFlag {
		decls = append(decls, &ast.VariableDeclaration{Token: tok, Name: lr.ident(returnFlag, tok), Type: lr.ident("Bool", tok), Value: &ast.Boolean{Token: token.Token{TokenKind: token.FALSE, Literal: "false", Line: tok.Line, Column: tok.Column}, Value: false}})
	}
	if len(decls) == 0 {
		return
	}
	body.Statements = append(decls, body.Statements...)
	if body.DeferredFrom > 0 {
		for i := range body.DeferredAt {
			body.DeferredAt[i] += len(decls)
		}
		body.DeferredFrom += len(decls)
	}
}

// copyStatements deep-copies statements for a second place of the lowered
// body: the deferred statements a return runs, the rest of a block for
// another arm that goes on. Every copy the lowering of returns makes comes
// through here or through copyStatement, which count the nodes copied
// (Parser.copied): what a body's returns copy is held to the size of the
// body by the tests of the lowering and of the compiler's counters.
func (lr *returnLowering) copyStatements(statements []ast.Statement) []ast.Statement {
	out := make([]ast.Statement, 0, len(statements))
	for _, stmt := range statements {
		out = append(out, lr.copyStatement(stmt))
	}
	return out
}

func (lr *returnLowering) copyStatement(stmt ast.Statement) ast.Statement {
	var c cloner
	cloned, ok := c.value(reflect.ValueOf(stmt)).Interface().(ast.Statement)
	lr.p.copied += c.nodes
	if !ok {
		return stmt
	}
	return cloned
}

func cloneExpression(expr ast.Expression) ast.Expression {
	if expr == nil {
		return nil
	}
	cloned, ok := cloneValue(reflect.ValueOf(expr)).Interface().(ast.Expression)
	if !ok {
		return expr
	}
	return cloned
}
