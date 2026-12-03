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
	otherUse bool
	name     string
	uses     []*ast.Identifier
}

type returnScope struct {
	parent *returnScope
	names  map[string]*returnBinding
}

type returnBindings struct {
	unknownUses bool
	outer       map[string]*returnBinding
	first       map[string]*returnBinding
	ambiguous   map[string]bool
	locals      []*returnBinding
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

// local declares a name that may not repeat one in scope: a local, and a
// parameter or the receiver of a function declared in the body. Oak has no
// shadowing (docs/spec/83-modules.md section 3.4), so such a declaration
// under a name that a scope around it binds is refused by the checker
// (OAK-T1003).
//
// The lowering gives fresh spellings to the bindings of a name that has
// more than one, so that the text it threads into an arm keeps what its
// names mean (docs/spec/10-syntax.md section 2e). That is for bindings
// whose scopes are apart in the source. A declaration that repeats a name
// in scope was taken for one more of them and spelled apart from the
// binding it repeats, so the checker never met the two under one name: in
// a function that holds an early return a local could repeat a binder of
// the arm it stands in, a local of a block around it, or a parameter of a
// function declared there, and every lane built the program. Such a
// declaration is no binding of its own here. It keeps the spelling of the
// binding it repeats, whatever that becomes, and the checker refuses it
// where the program wrote it, as it does without the return.
func (rb *returnBindings) local(scope *returnScope, id *ast.Identifier) *returnBinding {
	if id == nil || id.Value == "_" {
		return nil
	}
	for s := scope; s != nil; s = s.parent {
		if b := s.names[id.Value]; b != nil {
			rb.note(b, id)
			return b
		}
	}
	return rb.declare(scope, id)
}

func (rb *returnBindings) read(scope *returnScope, id *ast.Identifier, guard bool) {
	if id == nil || id.Value == "_" {
		return
	}
	for s := scope; s != nil; s = s.parent {
		if b := s.names[id.Value]; b != nil {
			b.otherUse = b.otherUse || !guard
			rb.note(b, id)
			return
		}
	}
	b := rb.outer[id.Value]
	if b == nil {
		b = &returnBinding{name: id.Value}
		rb.outer[id.Value] = b
	}
	b.otherUse = b.otherUse || !guard
	rb.note(b, id)
}

func (lr *returnLowering) protectReturnBindings(body *ast.BlockStatement) {
	rb := returnBindings{outer: map[string]*returnBinding{}, first: map[string]*returnBinding{}, ambiguous: map[string]bool{}}
	rb.block(nil, body)
	// At this point dynamicNames contains only this function's parameters.
	// A parameter used exclusively as a match discriminator cannot be
	// reassigned, addressed or passed to a mutating operation in the body.
	if !rb.unknownUses {
		for name := range lr.dynamicNames {
			if binding := rb.outer[name]; binding != nil && !binding.otherUse {
				if lr.stableGuardParameters == nil {
					lr.stableGuardParameters = make(map[string]bool)
				}
				lr.stableGuardParameters[name] = true
			}
		}
	}
	for _, b := range rb.locals {
		lr.dynamicNames[b.name] = true
		if !rb.ambiguous[b.name] {
			continue
		}
		lr.nextValue++
		name := lr.p.freshReturnName(fmt.Sprintf("%s%d", ast.ReturnBindingPrefix, lr.nextValue))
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
		rb.local(s, x.Name)
	case *ast.AssignmentStatement:
		rb.read(s, x.Name, false)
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
		rb.unknownUses = true
		rb.block(s, x.Body)
	case *ast.WhileStatement:
		rb.expression(s, x.Condition)
		rb.block(s, x.Body)
	case *ast.IfStatement:
		rb.expression(s, x.Condition)
		rb.block(s, x.Consequence)
		rb.statement(s, x.Alternative)
	case *ast.FunctionStatement:
		// A function declared in the body: its name is a binding of the
		// block from its statement on and in its own body, its parameters
		// are bindings of that body, and the names the body reads are read
		// through the scopes around it like any other
		// (docs/spec/10-syntax.md section 3). Left unread, a name it took
		// from the package was not seen to have a second binding in an
		// arm's binder, the binder kept its spelling, and the function,
		// threaded into the arm with the rest of the block, read the
		// binder: `use: (): u32 = k` after `.Some(k) => { }` read the
		// payload where the program reads the package's `k`.
		rb.unknownUses = true
		if x.Receiver == nil {
			rb.declare(s, x.Name)
		}
		inner := newReturnScope(s)
		if x.Receiver != nil {
			rb.local(inner, x.Receiver.Name)
		}
		for _, param := range x.Parameters {
			if param != nil {
				rb.expression(s, param.Type)
				rb.local(inner, param.Name)
			}
		}
		rb.expression(inner, x.Body)
	case nil, *ast.BreakStatement:
	default:
		rb.unknownUses = true
	}
}

func (rb *returnBindings) expression(s *returnScope, expr ast.Expression) {
	switch x := expr.(type) {
	case *ast.Identifier:
		rb.read(s, x, false)
	case *ast.BlockExpression:
		rb.block(s, x.Block)
	case *ast.MatchExpression:
		if id, ok := x.Scrutinee.(*ast.Identifier); ok {
			rb.read(s, id, true)
		} else {
			rb.expression(s, x.Scrutinee)
		}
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
		if len(x.OrderedFields()) != len(x.Fields) {
			rb.unknownUses = true
		}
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
	case nil, *ast.IntegerLiteral, *ast.FloatLiteral, *ast.StringLiteral, *ast.Boolean, *ast.FieldAccessorExpression:
	default:
		rb.unknownUses = true
	}
}
