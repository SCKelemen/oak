package compiler

import (
	"reflect"

	"github.com/SCKelemen/oak/ast"
)

// The names of a body (docs/spec/10-syntax.md section 3).
//
// An identifier carries no resolution: each stage finds what a name means
// by looking the spelling up where the identifier stands. A pass that
// writes a name, or moves syntax that holds one, therefore has to know
// what the spelling finds at the place it leaves and at the place it
// lands (compiler/moved_names.go). This file answers that question for
// the names a body binds, the way the checker's scope chain does:
//
//   - a parameter, a receiver and a type parameter, over the function's
//     body;
//   - a local, from the statement after its declaration to the end of its
//     block (its own initializer does not see it);
//   - a function declared in a body, in its own body and from its
//     statement to the end of its block;
//   - the binders of a match arm's pattern, over the arm's body;
//   - the binders of a quantifier and the parameters of a function
//     literal, over its body.
//
// A name none of these binds is the package's, a builtin's or nobody's:
// the walk reports no binder for it, and what it means does not depend on
// where in a body it stands.

// nameScope is the bindings visible at one place of a body, innermost
// first. A scope is never changed once made: a declaration makes a new one
// in front of it, so the scope at a place can be kept and asked later.
type nameScope struct {
	parent *nameScope
	name   string
	// binder is the node that binds the name: an *ast.FunctionParameter
	// (a parameter, a receiver, a quantifier's binder, a typed parameter
	// of a literal), an *ast.Identifier (an untyped parameter of a
	// literal), an *ast.VariableDeclaration, an *ast.BindingPattern, an
	// *ast.FunctionStatement declared in a body, an *ast.TypeParameter.
	binder ast.Node
}

// find returns the node that binds name at this place, nil when the body
// binds none.
func (s *nameScope) find(name string) ast.Node {
	for ; s != nil; s = s.parent {
		if s.name == name {
			return s.binder
		}
	}
	return nil
}

func (s *nameScope) bind(name *ast.Identifier, binder ast.Node) *nameScope {
	if name == nil || name.Value == "_" || name.Value == "" {
		return s
	}
	return &nameScope{parent: s, name: name.Value, binder: binder}
}

// nameWalk visits a body in evaluation order with the scope of each place.
type nameWalk struct {
	// use is told every identifier that is read as a name: not a label
	// after a dot, a field, a variant, a type. callee reports the callee
	// of a call, which the checker reads as a builtin or a conversion
	// before it asks the scope when it is spelled like one.
	use func(id *ast.Identifier, scope *nameScope, callee bool)
	// at, when set, is told every expression before its parts are walked.
	at func(expr ast.Expression, scope *nameScope)
	// bound, when set, is told every binder as it comes into scope.
	bound func(binder ast.Node)
}

// function walks a function: one of the package with scope nil, or one
// declared in a body with the scope it is declared in, its own name
// included.
func (w *nameWalk) function(fn *ast.FunctionStatement, scope *nameScope) {
	if fn == nil {
		return
	}
	for _, param := range fn.TypeParams {
		if param != nil {
			scope = w.declare(scope, param.Name, param)
		}
	}
	if fn.Receiver != nil {
		scope = w.declare(scope, fn.Receiver.Name, fn.Receiver)
	}
	for _, param := range fn.Parameters {
		if param != nil {
			scope = w.declare(scope, param.Name, param)
		}
	}
	w.expression(fn.Body, scope)
}

func (w *nameWalk) declare(scope *nameScope, name *ast.Identifier, binder ast.Node) *nameScope {
	next := scope.bind(name, binder)
	if next != scope && w.bound != nil {
		w.bound(binder)
	}
	return next
}

// block walks the statements of a block; what they declare ends with it.
func (w *nameWalk) block(block *ast.BlockStatement, scope *nameScope) {
	if block == nil {
		return
	}
	for _, stmt := range block.Statements {
		scope = w.statement(stmt, scope)
	}
}

// statement walks one statement and returns the scope of the statements
// after it in its block.
func (w *nameWalk) statement(stmt ast.Statement, scope *nameScope) *nameScope {
	switch s := stmt.(type) {
	case nil:
	case *ast.VariableDeclaration:
		w.expression(s.Value, scope)
		return w.declare(scope, s.Name, s)
	case *ast.AssignmentStatement:
		if s.Name != nil {
			w.use(s.Name, scope, false)
		}
		w.expression(s.Value, scope)
	case *ast.IndexAssignmentStatement:
		if s.Target != nil {
			w.expression(s.Target, scope)
		}
		w.expression(s.Value, scope)
	case *ast.ExpressionStatement:
		w.expression(s.Expression, scope)
	case *ast.ReturnStatement:
		w.expression(s.Value, scope)
	case *ast.WhileStatement:
		w.expression(s.Condition, scope)
		w.block(s.Body, scope)
	case *ast.IfStatement:
		w.expression(s.Condition, scope)
		w.block(s.Consequence, scope)
		w.statement(s.Alternative, scope)
	case *ast.BlockStatement:
		w.block(s, scope)
	case *ast.UnsafeBlock:
		w.block(s.Body, scope)
	case *ast.DeferStatement:
		w.statement(s.Body, scope)
	case *ast.FunctionStatement:
		if s.Receiver != nil {
			// A method is reached through its receiver: its name binds
			// nothing in the body that declares it.
			w.function(s, scope)
			return scope
		}
		after := w.declare(scope, s.Name, s)
		w.function(s, after)
		return after
	case *ast.BreakStatement, *ast.ADTType, *ast.ImportStatement:
	default:
		w.rest(reflect.ValueOf(stmt), scope)
	}
	return scope
}

func (w *nameWalk) expression(expr ast.Expression, scope *nameScope) {
	if expr == nil {
		return
	}
	if w.at != nil {
		w.at(expr, scope)
	}
	switch e := expr.(type) {
	case *ast.Identifier:
		w.use(e, scope, false)
	case *ast.IntegerLiteral, *ast.FloatLiteral, *ast.StringLiteral, *ast.Boolean,
		*ast.FieldAccessorExpression, *ast.FunctionTypeExpression:
	case *ast.PrefixExpression:
		w.expression(e.Right, scope)
	case *ast.InfixExpression:
		w.expression(e.Left, scope)
		w.expression(e.Right, scope)
	case *ast.IndexExpression:
		w.expression(e.Left, scope)
		if !e.Dot {
			w.expression(e.Index, scope)
		}
	case *ast.SliceExpression:
		w.expression(e.Seq, scope)
		w.expression(e.Low, scope)
		w.expression(e.High, scope)
	case *ast.ArrayLiteral:
		for _, element := range e.Elements {
			w.expression(element, scope)
		}
	case *ast.RecordLiteral:
		if e.Extension != nil {
			w.use(e.Extension, scope, false)
		}
		for _, field := range e.FieldOrder {
			w.expression(field.Value, scope)
		}
	case *ast.InvocationExpression:
		if callee, named := e.Function.(*ast.Identifier); named {
			if w.at != nil {
				w.at(callee, scope)
			}
			w.use(callee, scope, true)
		} else {
			w.expression(e.Function, scope)
		}
		for _, arg := range e.Arguments {
			w.expression(arg, scope)
		}
	case *ast.MatchExpression:
		w.expression(e.Scrutinee, scope)
		for _, arm := range e.Arms {
			if arm != nil {
				w.expression(arm.Body, w.pattern(arm.Pattern, scope))
			}
		}
	case *ast.BlockExpression:
		w.block(e.Block, scope)
	case *ast.FunctionLiteral:
		inner := scope
		for i, arg := range e.Arguments {
			var binder ast.Node = arg
			if i < len(e.Parameters) && e.Parameters[i] != nil {
				binder = e.Parameters[i]
			}
			inner = w.declare(inner, arg, binder)
		}
		if len(e.Arguments) == 0 {
			for _, param := range e.Parameters {
				if param != nil {
					inner = w.declare(inner, param.Name, param)
				}
			}
		}
		w.block(e.Body, inner)
	case *ast.QuantifierExpression:
		inner := scope
		for _, binder := range e.Binders {
			if binder != nil {
				inner = w.declare(inner, binder.Name, binder)
			}
		}
		w.expression(e.Body, inner)
	case *ast.VariantExpression:
		w.expression(e.Payload, scope)
	case *ast.TryExpression:
		w.expression(e.Operand, scope)
	default:
		w.rest(reflect.ValueOf(expr), scope)
	}
}

// pattern returns the scope of an arm's body: the arm's scope and the
// names its pattern binds.
func (w *nameWalk) pattern(pattern ast.Pattern, scope *nameScope) *nameScope {
	switch p := pattern.(type) {
	case *ast.BindingPattern:
		return w.declare(scope, p.Name, p)
	case *ast.VariantPattern:
		return w.pattern(p.Payload, scope)
	}
	return scope
}

// rest walks a node this file has no case for: the expressions and
// statements under it are read in the scope it stands in, and it binds
// nothing the walk knows of.
func (w *nameWalk) rest(node reflect.Value, scope *nameScope) {
	if node.Kind() == reflect.Interface {
		node = node.Elem()
	}
	if node.Kind() != reflect.Pointer || node.IsNil() {
		return
	}
	w.parts(node.Elem(), scope)
}

func (w *nameWalk) parts(v reflect.Value, scope *nameScope) {
	switch v.Kind() {
	case reflect.Interface, reflect.Pointer:
		if v.IsNil() {
			return
		}
		if v.CanInterface() {
			switch part := v.Interface().(type) {
			case ast.Expression:
				w.expression(part, scope)
				return
			case ast.Statement:
				w.statement(part, scope)
				return
			}
		}
		w.parts(v.Elem(), scope)
	case reflect.Struct:
		for _, i := range syntaxFields(v.Type()) {
			w.parts(v.Field(i), scope)
		}
	case reflect.Slice:
		for i := 0; i < v.Len(); i++ {
			w.parts(v.Index(i), scope)
		}
	}
}
