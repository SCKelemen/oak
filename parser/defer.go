package parser

import (
	"fmt"
	"reflect"
	"slices"

	"github.com/SCKelemen/oak/ast"
)

// Deferred statements (docs/spec/10-syntax.md section 4b). `defer s` runs s
// when the enclosing block ends — after the block's value is computed, in
// reverse order of appearance, at the end of every loop iteration, and
// before a `break` leaves the block. The statement is evaluated when it
// runs; nothing is captured or allocated. The parser performs the
// reordering, so every later phase sees ordinary statements exactly where
// they execute.

// parseDeferStatement parses `defer <statement>`.
func (p *Parser) parseDeferStatement() ast.Statement {
	deferToken := p.currentToken
	if p.blockDepth == 0 {
		p.addErrorAtCurrentToken("defer is only allowed inside a block")
		p.nextToken()
		p.parseStatement()
		return nil
	}
	p.nextToken()
	body := p.parseStatement()
	if body == nil {
		p.addErrorAtToken(&deferToken, "defer requires a statement to run at the end of the block")
		return nil
	}
	switch stmt := body.(type) {
	case *ast.DeferStatement:
		p.addErrorAtToken(&deferToken, "defer cannot be nested; write one defer per statement")
		return nil
	case *ast.AssignmentStatement, *ast.IndexAssignmentStatement:
		return &ast.DeferStatement{Token: deferToken, Body: body}
	case *ast.ExpressionStatement:
		if _, call := stmt.Expression.(*ast.InvocationExpression); stmt.Discard || call {
			return &ast.DeferStatement{Token: deferToken, Body: body}
		}
	}
	p.addErrorAtToken(&deferToken, fmt.Sprintf("defer takes a call, an assignment, or a discard, not %s", body.TokenLiteral()))
	return nil
}

// desugarDefers rewrites a block containing `defer` statements into the
// block that runs them: `{ a; defer d1; b; defer d2; tail }` becomes
// `{ a; b; tail; d2; d1 }` with DeferredFrom marking where d2 starts (the
// typechecker binds a valued tail to a temporary before d2 and yields it
// after d1), and the pending deferred statements are cloned in before
// every `break` a later statement reaches without crossing a nested loop
// or function literal.
func (p *Parser) desugarDefers(block *ast.BlockStatement) {
	if block == nil {
		return
	}
	hasDefer := false
	for _, stmt := range block.Statements {
		if _, isDefer := stmt.(*ast.DeferStatement); isDefer {
			hasDefer = true
			break
		}
	}
	if !hasDefer {
		return
	}
	out := make([]ast.Statement, 0, len(block.Statements))
	var pending []ast.Statement
	var registrations []int
	for _, stmt := range block.Statements {
		if deferred, isDefer := stmt.(*ast.DeferStatement); isDefer {
			pending = append(pending, deferred.Body)
			registrations = append(registrations, len(out))
			continue
		}
		if _, isBreak := stmt.(*ast.BreakStatement); isBreak {
			out = appendCleanup(out, pending)
		} else if len(pending) > 0 {
			insertBeforeBreaks(stmt, pending)
		}
		out = append(out, stmt)
	}
	// The deferred statements follow the original tail; the typechecker,
	// which knows whether the tail is a value, binds it before them.
	block.DeferredFrom = len(out)
	slices.Reverse(registrations)
	block.DeferredAt = registrations
	out = append(out, reverseStatements(pending)...)
	block.Statements = out
}

func reverseStatements(statements []ast.Statement) []ast.Statement {
	out := make([]ast.Statement, 0, len(statements))
	for i := len(statements) - 1; i >= 0; i-- {
		out = append(out, statements[i])
	}
	return out
}

// insertBeforeBreaks places clones of the pending deferred statements, in
// reverse order, immediately before every `break` inside stmt that leaves
// the block being rewritten: nested loops own their own breaks and
// function literals are other bodies, so neither is entered.
func insertBeforeBreaks(stmt ast.Statement, pending []ast.Statement) {
	switch s := stmt.(type) {
	case *ast.BlockStatement:
		insertInBlock(s, pending)
	case *ast.IfStatement:
		insertInBlock(s.Consequence, pending)
		switch alt := s.Alternative.(type) {
		case *ast.IfStatement:
			insertBeforeBreaks(alt, pending)
		case *ast.BlockStatement:
			insertInBlock(alt, pending)
		}
	case *ast.UnsafeBlock:
		insertInBlock(s.Body, pending)
	case *ast.ExpressionStatement:
		insertInExpression(s.Expression, pending)
	case *ast.VariableDeclaration:
		insertInExpression(s.Value, pending)
	case *ast.AssignmentStatement:
		insertInExpression(s.Value, pending)
	}
}

func appendCleanup(stmts, pending []ast.Statement) []ast.Statement {
	for i := len(pending) - 1; i >= 0; i-- {
		stmts = append(stmts, cloneStatement(pending[i]))
	}
	return stmts
}

func insertInBlock(block *ast.BlockStatement, pending []ast.Statement) {
	if block == nil {
		return
	}
	out := make([]ast.Statement, 0, len(block.Statements)+len(pending))
	for _, stmt := range block.Statements {
		if _, isBreak := stmt.(*ast.BreakStatement); isBreak {
			at := len(out)
			if block.DeferredFrom > at {
				block.DeferredFrom += len(pending)
			}
			for i, position := range block.DeferredAt {
				if position > at {
					block.DeferredAt[i] += len(pending)
				}
			}
			out = appendCleanup(out, pending)
			out = append(out, stmt)
			continue
		}
		insertBeforeBreaks(stmt, pending)
		out = append(out, stmt)
	}
	block.Statements = out
}

func insertInExpression(expr ast.Expression, pending []ast.Statement) {
	switch e := expr.(type) {
	case *ast.BlockExpression:
		insertInBlock(e.Block, pending)
	case *ast.MatchExpression:
		for _, arm := range e.Arms {
			if arm != nil {
				insertInExpression(arm.Body, pending)
			}
		}
	}
}

// cloneStatement deep-copies a statement so that a deferred statement
// placed before several exits is a distinct node at each: analyses that
// record facts per node never see one node in two places.
func cloneStatement(stmt ast.Statement) ast.Statement {
	cloned, ok := cloneValue(reflect.ValueOf(stmt)).Interface().(ast.Statement)
	if !ok {
		return stmt
	}
	return cloned
}

func cloneValue(v reflect.Value) reflect.Value {
	var c cloner
	return c.value(v)
}

// cloner deep-copies syntax and counts the nodes it copied: the values it
// reached through a pointer. A lowering that copies keeps the count
// (returnLowering.copyStatements), so that what it copies can be held to
// the size of the source (internal/stats: return-copies).
//
// A copy holds what its source holds, once each: a record literal has the
// value of a field in two views, the written order and the map a lookup
// reads, and the two are one node (ast.RecordLiteral.SplitFields,
// docs/spec/90-backend.md section 17a). So the copy's two views are given
// one copy of that node.
type cloner struct {
	nodes int
}

var recordLiteralType = reflect.TypeOf(ast.RecordLiteral{})

func (c *cloner) value(v reflect.Value) reflect.Value {
	switch v.Kind() {
	case reflect.Ptr:
		if v.IsNil() {
			return v
		}
		c.nodes++
		out := reflect.New(v.Elem().Type())
		if v.Elem().Type() == recordLiteralType {
			c.record(v.Interface().(*ast.RecordLiteral), out.Interface().(*ast.RecordLiteral))
			return out
		}
		out.Elem().Set(c.value(v.Elem()))
		return out
	case reflect.Interface:
		if v.IsNil() {
			return v
		}
		out := reflect.New(v.Type()).Elem()
		out.Set(c.value(v.Elem()))
		return out
	case reflect.Struct:
		out := reflect.New(v.Type()).Elem()
		for i := 0; i < v.NumField(); i++ {
			if !out.Field(i).CanSet() {
				continue
			}
			out.Field(i).Set(c.value(v.Field(i)))
		}
		return out
	case reflect.Slice:
		if v.IsNil() {
			return v
		}
		out := reflect.MakeSlice(v.Type(), v.Len(), v.Len())
		for i := 0; i < v.Len(); i++ {
			out.Index(i).Set(c.value(v.Index(i)))
		}
		return out
	case reflect.Map:
		if v.IsNil() {
			return v
		}
		out := reflect.MakeMapWithSize(v.Type(), v.Len())
		iter := v.MapRange()
		for iter.Next() {
			out.SetMapIndex(iter.Key(), c.value(iter.Value()))
		}
		return out
	default:
		return v
	}
}

// record copies a record literal into out. Everything but the fields is
// copied as any node's. A field's value is copied once and stands in both
// views of the copy: the node the map holds where the map has the field,
// which is the one the checker reads (ast.RecordLiteral.FieldValues), and
// the ordered node where it has not. A field that only the map holds is
// copied on its own.
func (c *cloner) record(literal, out *ast.RecordLiteral) {
	shell := *literal
	shell.Fields, shell.FieldOrder = nil, nil
	*out = c.value(reflect.ValueOf(shell)).Interface().(ast.RecordLiteral)
	if literal.Fields != nil {
		out.Fields = make(map[string]ast.Expression, len(literal.Fields))
	}
	if literal.FieldOrder != nil {
		out.FieldOrder = make([]ast.RecordField, len(literal.FieldOrder))
	}
	for i, field := range literal.FieldOrder {
		value := field.Value
		mapped, shared := literal.Fields[field.Name]
		if _, taken := out.Fields[field.Name]; taken {
			// A name the order repeats: the map's node went to the first.
			shared = false
		}
		if shared {
			value = mapped
		}
		field.Value = nil
		copied := c.value(reflect.ValueOf(field)).Interface().(ast.RecordField)
		copied.Value = c.expression(value)
		out.FieldOrder[i] = copied
		if shared {
			out.Fields[field.Name] = copied.Value
		}
	}
	for name, value := range literal.Fields {
		if _, held := out.Fields[name]; !held {
			out.Fields[name] = c.expression(value)
		}
	}
}

// expression copies one expression, which may be absent.
func (c *cloner) expression(expr ast.Expression) ast.Expression {
	if expr == nil {
		return nil
	}
	copied, _ := c.value(reflect.ValueOf(expr)).Interface().(ast.Expression)
	return copied
}
