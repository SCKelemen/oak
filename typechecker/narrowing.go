package typechecker

import (
	"reflect"

	"github.com/SCKelemen/oak/ast"
)

// Inside a constructor arm the scrutinee is known to be that constructor
// (docs/spec/30-adts-patterns.md section 8): where a match inspects a
// name, the arm reads the name at the sum type narrowed to the variant,
// and a match on it inside the arm needs no arm for another constructor
// and reports one written for it as impossible (OAK-T0203).
//
// That is a fact about the value the name held when the match ran, and
// it lasts while the name holds that value. An arm whose body may give
// the name another value does not narrow it. The narrowing was kept
// across `o = .None`: a match on `o` after the assignment with the one
// arm `.Some(j)` was accepted as exhaustive and trapped when it ran, and
// the arm `.None` was reported as impossible and was the one taken.

// narrowedNameMayChange reports whether the body of an arm may give the
// name the arm would narrow another value: the body assigns the name
// anywhere in it (a loop and a function it declares included), stores
// through it or takes its address, or the name is a binding of the
// package and the body calls a function, which may assign it.
func (tc *TypeChecker) narrowedNameMayChange(name string, body ast.Expression) bool {
	changes := false
	var walk func(value reflect.Value)
	walk = func(value reflect.Value) {
		if changes {
			return
		}
		switch value.Kind() {
		case reflect.Interface, reflect.Pointer:
			if value.IsNil() {
				return
			}
			if value.Kind() == reflect.Pointer {
				switch node := value.Interface().(type) {
				case *ast.AssignmentStatement:
					changes = node.Name != nil && node.Name.Value == name
				case *ast.IndexAssignmentStatement:
					changes = rootOfTarget(node.Target) == name
				case *ast.PrefixExpression:
					operand, named := node.Right.(*ast.Identifier)
					changes = node.Operator == "&" && named && operand.Value == name
				}
			}
			walk(value.Elem())
		case reflect.Struct:
			for i := 0; i < value.NumField(); i++ {
				walk(value.Field(i))
			}
		case reflect.Slice:
			for i := 0; i < value.Len(); i++ {
				walk(value.Index(i))
			}
		}
	}
	walk(reflect.ValueOf(body))
	if changes {
		return true
	}
	return tc.bindingOfThePackage(name) && tc.containsProgramCall(body)
}

// rootOfTarget is the name a store goes through: `b` in `b.o = v` and in
// `b[i].o = v`.
func rootOfTarget(target ast.Expression) string {
	for {
		switch at := target.(type) {
		case *ast.Identifier:
			return at.Value
		case *ast.IndexExpression:
			target = at.Left
		default:
			return ""
		}
	}
}

// bindingOfThePackage reports whether a name read here is a binding of
// the package: no scope of the function around it declares it.
func (tc *TypeChecker) bindingOfThePackage(name string) bool {
	for env := tc.env; env != nil; env = env.outer {
		if _, declared := env.store[name]; declared {
			return env == tc.globalEnv
		}
	}
	return false
}
