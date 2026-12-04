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

// A binding takes the narrowing with the value: `p := o` inside the arm,
// and a binder that binds the narrowed scrutinee whole, read the
// constructor too, and each is held to the same rule in its own scope.
// The copy kept the narrowed type as the type it was declared with, and
// `p = .None` was an assignment to it like any other.

// narrowedNameMayChange reports whether a piece of a body may give a
// narrowed name another value: it assigns the name anywhere in it (a
// loop and a function it declares included), stores through it or takes
// its address, or the name is a binding of the package and the piece
// calls a function, which may assign it.
func (tc *TypeChecker) narrowedNameMayChange(name string, body ast.Node) bool {
	if writesName(name, body) {
		return true
	}
	// A call may run a function that assigns the name: any function,
	// for a binding of the package, and for a local a function of its
	// body that captures it (noteNamesFunctionsChange).
	return (tc.bindingOfThePackage(name) || tc.changedByFunctions[name]) && tc.containsProgramCall(body)
}

// writesName reports whether a piece of syntax assigns a name, stores
// through it or takes its address, anywhere in it.
func writesName(name string, body ast.Node) bool {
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
	return changes
}

// noteNamesFunctionsChange records the bindings of the function around
// a function value that the value's body assigns: a function declared
// inside a body, or a literal, that captures a local and writes it. The
// compiled lanes refuse the capture (closures.go); a command that
// generates no code runs the function in the environment it was declared
// in, where a call of it changes the local. A local so recorded is not
// narrowed by an arm that calls a function.
func (tc *TypeChecker) noteNamesFunctionsChange(fn *ast.FunctionLiteral) {
	if fn == nil || fn.Body == nil || !tc.insideBody() {
		return
	}
	for _, name := range tc.closureCaptures(fn, tc.enclosingBinding) {
		if writesName(name, fn.Body) {
			if tc.changedByFunctions == nil {
				tc.changedByFunctions = map[string]bool{}
			}
			tc.changedByFunctions[name] = true
		}
	}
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

// sumTypeOf is the sum type a narrowed type is a variant of.
func sumTypeOf(narrowed *NarrowedADTVariantType) Type {
	if len(narrowed.TypeArgs) == 0 {
		return &ADTType{Name: narrowed.ADTName}
	}
	return &GenericType{Name: narrowed.ADTName, TypeArgs: narrowed.TypeArgs}
}

// widenBindingThatMayChange gives a binding that took a narrowed type
// from its initializer the sum type, where a statement after it in its
// block may give it another value. rest are those statements.
func (tc *TypeChecker) widenBindingThatMayChange(decl *ast.VariableDeclaration, rest []ast.Statement) {
	if decl == nil || decl.Name == nil {
		return
	}
	scheme, declared := tc.env.store[decl.Name.Value]
	if !declared || scheme == nil {
		return
	}
	narrowed, isNarrowed := scheme.Type.(*NarrowedADTVariantType)
	if !isNarrowed {
		return
	}
	for _, statement := range rest {
		if tc.narrowedNameMayChange(decl.Name.Value, statement) {
			tc.env.SetType(decl.Name.Value, sumTypeOf(narrowed))
			return
		}
	}
}

// widenBindersThatMayChange gives the binders of an arm's pattern that
// bound a narrowed scrutinee whole the sum type, where the arm's body
// may give them another value.
func (tc *TypeChecker) widenBindersThatMayChange(armEnv *TypeEnvironment, body ast.Expression) {
	var widened []string
	for name, scheme := range armEnv.store {
		if scheme == nil {
			continue
		}
		if _, isNarrowed := scheme.Type.(*NarrowedADTVariantType); isNarrowed && tc.narrowedNameMayChange(name, body) {
			widened = append(widened, name)
		}
	}
	for _, name := range widened {
		armEnv.SetType(name, sumTypeOf(armEnv.store[name].Type.(*NarrowedADTVariantType)))
	}
}
