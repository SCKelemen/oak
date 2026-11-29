package parser

import (
	"fmt"

	"github.com/SCKelemen/oak/ast"
)

// Threading a continuation into a match arm or block extends that arm's
// lexical scope over source text that originally lay outside it. Resolve
// the source bindings first. Only names belonging to multiple bindings
// need fresh spellings; unrelated names and outer references keep theirs.
type returnBinding struct {
	name string
	uses []*ast.Identifier
}

type returnScope struct {
	parent *returnScope
	names  map[string]*returnBinding
}

type returnBindings struct {
	outer     map[string]*returnBinding
	first     map[string]*returnBinding
	ambiguous map[string]bool
	locals    []*returnBinding
}

func newReturnScope(parent *returnScope) *returnScope {
	return &returnScope{parent: parent}
}

func (rb *returnBindings) note(b *returnBinding, id *ast.Identifier) {
	b.uses = append(b.uses, id)
	if first := rb.first[b.name]; first == nil {
		rb.first[b.name] = b
	} else if first != b {
		rb.ambiguous[b.name] = true
	}
}

func (rb *returnBindings) declare(scope *returnScope, id *ast.Identifier) *returnBinding {
	if id == nil || id.Value == "_" {
		return nil
	}
	if scope.names == nil {
		scope.names = make(map[string]*returnBinding)
	}
	b := scope.names[id.Value]
	if b == nil {
		b = &returnBinding{name: id.Value}
		scope.names[id.Value] = b
		rb.locals = append(rb.locals, b)
	}
	rb.note(b, id)
	return b
}

func (rb *returnBindings) read(scope *returnScope, id *ast.Identifier) {
	if id == nil || id.Value == "_" {
		return
	}
	for s := scope; s != nil; s = s.parent {
		if b := s.names[id.Value]; b != nil {
			rb.note(b, id)
			return
		}
	}
	b := rb.outer[id.Value]
	if b == nil {
		b = &returnBinding{name: id.Value}
		rb.outer[id.Value] = b
	}
	rb.note(b, id)
}

func (lr *returnLowering) protectReturnBindings(body *ast.BlockStatement) {
	rb := returnBindings{outer: map[string]*returnBinding{}, first: map[string]*returnBinding{}, ambiguous: map[string]bool{}}
	rb.block(nil, body)
	for _, b := range rb.locals {
		lr.dynamicNames[b.name] = true
		if !rb.ambiguous[b.name] {
			continue
		}
		lr.nextValue++
		name := lr.p.freshReturnName(fmt.Sprintf("return__binding_%d", lr.nextValue))
		lr.dynamicNames[name] = true
		for _, id := range b.uses {
			if id.Origin == ast.OriginalIdentifier {
				id.Token.Literal = b.name
				id.Origin = ast.RenamedSourceIdentifier
			}
			id.Value = name
		}
	}
}

func (rb *returnBindings) block(parent *returnScope, block *ast.BlockStatement) {
	if block == nil {
		return
	}
	scope := newReturnScope(parent)
	for _, stmt := range block.Statements {
		rb.statement(scope, stmt)
	}
}

func (rb *returnBindings) pattern(scope *returnScope, pat ast.Pattern) {
	switch x := pat.(type) {
	case *ast.BindingPattern:
		rb.declare(scope, x.Name)
	case *ast.VariantPattern:
		rb.pattern(scope, x.Payload)
	}
}

func (rb *returnBindings) statement(s *returnScope, stmt ast.Statement) {
	switch x := stmt.(type) {
	case *ast.VariableDeclaration:
		rb.expression(s, x.Type)
		rb.expression(s, x.Value)
		rb.declare(s, x.Name)
	case *ast.AssignmentStatement:
		rb.read(s, x.Name)
		rb.expression(s, x.Value)
	case *ast.IndexAssignmentStatement:
		rb.expression(s, x.Target)
		rb.expression(s, x.Value)
	case *ast.ReturnStatement:
		rb.expression(s, x.Value)
	case *ast.ExpressionStatement:
		rb.expression(s, x.Expression)
	case *ast.BlockStatement:
		rb.block(s, x)
	case *ast.UnsafeBlock:
		rb.block(s, x.Body)
	case *ast.WhileStatement:
		rb.expression(s, x.Condition)
		rb.block(s, x.Body)
	case *ast.IfStatement:
		rb.expression(s, x.Condition)
		rb.block(s, x.Consequence)
		rb.statement(s, x.Alternative)
	}
}

func (rb *returnBindings) expression(s *returnScope, expr ast.Expression) {
	switch x := expr.(type) {
	case *ast.Identifier:
		rb.read(s, x)
	case *ast.BlockExpression:
		rb.block(s, x.Block)
	case *ast.MatchExpression:
		rb.expression(s, x.Scrutinee)
		for _, arm := range x.Arms {
			if arm != nil {
				inner := newReturnScope(s)
				rb.pattern(inner, arm.Pattern)
				rb.expression(inner, arm.Body)
			}
		}
	case *ast.QuantifierExpression:
		inner := newReturnScope(s)
		for _, p := range x.Binders {
			if p != nil {
				rb.declare(inner, p.Name)
			}
		}
		rb.expression(inner, x.Body)
	case *ast.FunctionLiteral:
		inner := newReturnScope(s)
		for i, id := range x.Arguments {
			b := rb.declare(inner, id)
			if i < len(x.Parameters) && x.Parameters[i] != nil && x.Parameters[i].Name != id && b != nil {
				rb.note(b, x.Parameters[i].Name)
			}
		}
		rb.block(inner, x.Body)
	case *ast.InvocationExpression:
		rb.expression(s, x.Function)
		for _, arg := range x.Arguments {
			rb.expression(s, arg)
		}
	case *ast.PrefixExpression:
		rb.expression(s, x.Right)
	case *ast.InfixExpression:
		rb.expression(s, x.Left)
		rb.expression(s, x.Right)
	case *ast.IndexExpression:
		rb.expression(s, x.Left)
		if !x.Dot {
			rb.expression(s, x.Index)
		}
	case *ast.ArrayLiteral:
		for _, v := range x.Elements {
			rb.expression(s, v)
		}
	case *ast.RecordLiteral:
		for _, field := range x.OrderedFields() {
			rb.expression(s, field.Value)
		}
	case *ast.SliceExpression:
		rb.expression(s, x.Seq)
		rb.expression(s, x.Low)
		rb.expression(s, x.High)
	case *ast.TryExpression:
		rb.expression(s, x.Operand)
	case *ast.VariantExpression:
		rb.expression(s, x.Payload)
	}
}
