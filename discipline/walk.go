package discipline

import (
	"reflect"
	"sync"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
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
func walkSyntax(root ast.Node, visit func(node ast.Node) bool) {
	if root == nil {
		return
	}
	walkValue(reflect.ValueOf(root), visit)
}

// walkSyntaxAll visits every AST node under root in deterministic pre-order.
func walkSyntaxAll(root ast.Node, visit func(node ast.Node)) {
	walkSyntax(root, func(node ast.Node) bool {
		visit(node)
		return true
	})
}

func walkValue(v reflect.Value, visit func(ast.Node) bool) {
	if !v.IsValid() {
		return
	}
	switch v.Kind() {
	case reflect.Interface:
		if v.IsNil() {
			return
		}
		walkValue(v.Elem(), visit)
	case reflect.Pointer:
		if v.IsNil() {
			return
		}
		if node, ok := v.Interface().(ast.Node); ok {
			if !visit(node) {
				return
			}
			// Handle AST structs that mirror children in two fields
			// (Fields + FieldOrder, Arguments + Parameters) so each child
			// is visited once in deterministic source order.
			switch n := node.(type) {
			case *ast.RecordLiteral:
				if n.Extension != nil {
					walkValue(reflect.ValueOf(n.Extension), visit)
				}
				if n.TypeName != nil {
					walkValue(reflect.ValueOf(n.TypeName), visit)
				}
				for _, val := range n.FieldValues {
					if val != nil {
						walkValue(reflect.ValueOf(val), visit)
					}
				}
				return
			case *ast.FunctionLiteral:
				if len(n.Parameters) > 0 {
					for _, param := range n.Parameters {
						walkValue(reflect.ValueOf(param), visit)
					}
				} else {
					for _, arg := range n.Arguments {
						walkValue(reflect.ValueOf(arg), visit)
					}
				}
				if n.ReturnType != nil {
					walkValue(reflect.ValueOf(n.ReturnType), visit)
				}
				if n.Body != nil {
					walkValue(reflect.ValueOf(n.Body), visit)
				}
				return
			}
		}
		elem := v.Elem()
		if elem.Kind() == reflect.Struct {
			walkStructFields(elem, visit)
			return
		}
		walkValue(elem, visit)
	case reflect.Struct:
		// Handle value-stored AST nodes (such as ast.InvocationExpression
		// whose Node methods have value receivers).
		if v.CanInterface() {
			if node, ok := v.Interface().(ast.Node); ok {
				if !visit(node) {
					return
				}
			}
		}
		walkStructFields(v, visit)
	case reflect.Slice:
		for i := 0; i < v.Len(); i++ {
			walkValue(v.Index(i), visit)
		}
	case reflect.Map:
		iter := v.MapRange()
		for iter.Next() {
			walkValue(iter.Value(), visit)
		}
	}
}

func walkStructFields(v reflect.Value, visit func(ast.Node) bool) {
	for _, i := range syntaxFields(v.Type()) {
		walkValue(v.Field(i), visit)
	}
}
