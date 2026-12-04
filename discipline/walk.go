package discipline

import (
	"reflect"
	"sync"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

var tokenType = reflect.TypeOf(token.Token{})

// syntaxFieldCache caches the exported reference-bearing field indices of
// each AST struct type so the unified walker visits every syntax node kind
// (present and future) without hand-written switches that drop expression
// positions.
var syntaxFieldCache sync.Map // reflect.Type -> []int

func syntaxFields(typ reflect.Type) []int {
	if cached, ok := syntaxFieldCache.Load(typ); ok {
		return cached.([]int)
	}
	var fields []int
	for i := 0; i < typ.NumField(); i++ {
		field := typ.Field(i)
		if field.IsExported() && syntaxHasReferences(field.Type) {
			fields = append(fields, i)
		}
	}
	cached, _ := syntaxFieldCache.LoadOrStore(typ, fields)
	return cached.([]int)
}

// A token is scalars and a record of what generated it (token.Generated),
// which is shared and never changed: no walk descends into a token.
func syntaxHasReferences(typ reflect.Type) bool {
	if typ == tokenType {
		return false
	}
	switch typ.Kind() {
	case reflect.Pointer, reflect.Interface, reflect.Slice, reflect.Map:
		return true
	case reflect.Struct:
		return len(syntaxFields(typ)) != 0
	default:
		return false
	}
}

// walkSyntax visits every AST node under root in deterministic pre-order.
// Returning false from visit prunes descent into that node's children.
// RecordLiteral and FunctionLiteral are traversed through their canonical
// single-occurrence fields so counts and diagnostics never see duplicates or
// depend on map iteration order.
//
// The walk does not enter the declaration of a template inside a body
// (templateOfBody): the analyses of this package are of what a lane
// lowers. walkDeclared enters it.
func walkSyntax(root ast.Node, visit func(node ast.Node) bool) {
	if root == nil {
		return
	}
	(&syntaxWalk{root: root, visit: visit}).value(reflect.ValueOf(root))
}

// walkSyntaxAll visits every AST node under root in deterministic pre-order.
func walkSyntaxAll(root ast.Node, visit func(node ast.Node)) {
	walkSyntax(root, func(node ast.Node) bool {
		visit(node)
		return true
	})
}

// walkDeclared is walkSyntax over a tree no checker has specialized: a
// template declared inside a body is entered like any function of a body,
// since its declaration is all there is of the function.
func walkDeclared(root ast.Node, visit func(node ast.Node) bool) {
	if root == nil {
		return
	}
	(&syntaxWalk{root: root, visit: visit, declared: true}).value(reflect.ValueOf(root))
}

// templateOfBody reports the declaration of a template met below the root
// of a walk: a generic function, or a function with an extensible-record
// parameter, declared inside a body (docs/spec/20-types.md section 11.2).
// The checker replaces a template by its instances, and one declared in a
// body stays in the body beside them, typed by no checker and lowered by
// no lane. It has no stack and no loop of its own: a call cycle, a loop or
// a store in it is the instance's, where an instance is made. The
// analyses read it with the body around it, as a function of that body,
// and so reported a recursion in a generic function that nothing
// instantiates, refused one whose own call is a tail call (a function of
// a body is not lowered to a loop), counted its loops for the function
// around it and again for each instance, and took a binding of the
// package for assigned where only the declaration assigned it.
func templateOfBody(node ast.Node) bool {
	fn, declared := node.(*ast.FunctionStatement)
	return declared && typechecker.DeclaresTemplate(fn)
}

// syntaxWalk is one walk of walkSyntax or walkDeclared.
type syntaxWalk struct {
	// root is the node the walk was asked for. It is visited whatever it
	// declares: a walk of a function statement is a walk of that function.
	root  ast.Node
	visit func(ast.Node) bool
	// declared says the walk enters the templates declared in bodies.
	declared bool
}

func (w *syntaxWalk) value(v reflect.Value) {
	if !v.IsValid() {
		return
	}
	switch v.Kind() {
	case reflect.Interface:
		if v.IsNil() {
			return
		}
		w.value(v.Elem())
	case reflect.Pointer:
		if v.IsNil() {
			return
		}
		if node, ok := v.Interface().(ast.Node); ok {
			if !w.declared && node != w.root && templateOfBody(node) {
				return
			}
			if !w.visit(node) {
				return
			}
			// Handle AST structs that mirror children in two fields
			// (Fields + FieldOrder, Arguments + Parameters) so each child
			// is visited once in deterministic source order.
			switch n := node.(type) {
			case *ast.RecordLiteral:
				if n.Extension != nil {
					w.value(reflect.ValueOf(n.Extension))
				}
				if n.TypeName != nil {
					w.value(reflect.ValueOf(n.TypeName))
				}
				for _, val := range n.FieldValues {
					if val != nil {
						w.value(reflect.ValueOf(val))
					}
				}
				return
			case *ast.FunctionLiteral:
				if len(n.Parameters) > 0 {
					for _, param := range n.Parameters {
						w.value(reflect.ValueOf(param))
					}
				} else {
					for _, arg := range n.Arguments {
						w.value(reflect.ValueOf(arg))
					}
				}
				if n.ReturnType != nil {
					w.value(reflect.ValueOf(n.ReturnType))
				}
				if n.Body != nil {
					w.value(reflect.ValueOf(n.Body))
				}
				return
			}
		}
		elem := v.Elem()
		if elem.Kind() == reflect.Struct {
			w.fields(elem)
			return
		}
		w.value(elem)
	case reflect.Struct:
		// Handle value-stored AST nodes (such as ast.InvocationExpression
		// whose Node methods have value receivers).
		if v.CanInterface() {
			if node, ok := v.Interface().(ast.Node); ok {
				if !w.visit(node) {
					return
				}
			}
		}
		w.fields(v)
	case reflect.Slice:
		for i := 0; i < v.Len(); i++ {
			w.value(v.Index(i))
		}
	case reflect.Map:
		iter := v.MapRange()
		for iter.Next() {
			w.value(iter.Value())
		}
	}
}

func (w *syntaxWalk) fields(v reflect.Value) {
	for _, i := range syntaxFields(v.Type()) {
		w.value(v.Field(i))
	}
}
