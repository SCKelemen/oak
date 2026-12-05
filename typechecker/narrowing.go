package typechecker

import (
	"fmt"
	"reflect"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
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
	_, changes := tc.whatChangesNarrowedName(name, body)
	return changes
}

// whatChangesNarrowedName is narrowedNameMayChange with the place: the
// assignment, the store or the address-of that the piece holds, and nil
// where it is a call that may assign the name.
func (tc *TypeChecker) whatChangesNarrowedName(name string, body ast.Node) (at ast.Node, changes bool) {
	if write := writeOfName(name, body); write != nil {
		return write, true
	}
	// A call may run a function that assigns the name: any function,
	// for a binding of the package, and for a local a function of its
	// body that captures it (noteNamesFunctionsChange).
	return nil, (tc.bindingOfThePackage(name) || tc.changedByFunctions[name]) && tc.containsProgramCall(body)
}

// writesName reports whether a piece of syntax assigns a name, stores
// through it or takes its address, anywhere in it.
func writesName(name string, body ast.Node) bool {
	return writeOfName(name, body) != nil
}

// writeOfName is the first place, in the order of the text, where a
// piece of syntax assigns a name, stores through it or takes its
// address, and nil where it does none of them.
func writeOfName(name string, body ast.Node) ast.Node {
	var write ast.Node
	var walk func(value reflect.Value)
	walk = func(value reflect.Value) {
		if write != nil {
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
					if node.Name != nil && node.Name.Value == name {
						write = node
					}
				case *ast.IndexAssignmentStatement:
					if rootOfTarget(node.Target) == name {
						write = node
					}
				case *ast.PrefixExpression:
					if operand, named := node.Right.(*ast.Identifier); node.Operator == "&" && named && operand.Value == name {
						write = node
					}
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
	return write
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
		if at, changes := tc.whatChangesNarrowedName(decl.Name.Value, statement); changes {
			tc.env.SetType(decl.Name.Value, sumTypeOf(narrowed))
			if tc.widenedBindings == nil {
				tc.widenedBindings = map[string]endedNarrowing{}
			}
			tc.widenedBindings[decl.Name.Value] = endedNarrowing{name: decl.Name.Value, constructor: narrowed.VariantName, at: at, copied: true}
			return
		}
	}
}

// widenBindersThatMayChange gives the binders of an arm's pattern that
// bound a narrowed scrutinee whole the sum type, where the arm's body
// may give them another value.
func (tc *TypeChecker) widenBindersThatMayChange(armEnv *TypeEnvironment, body ast.Expression) {
	var widened []endedNarrowing
	for name, scheme := range armEnv.store {
		if scheme == nil {
			continue
		}
		narrowed, isNarrowed := scheme.Type.(*NarrowedADTVariantType)
		if !isNarrowed {
			continue
		}
		if at, changes := tc.whatChangesNarrowedName(name, body); changes {
			widened = append(widened, endedNarrowing{name: name, constructor: narrowed.VariantName, at: at, copied: true})
		}
	}
	for _, ended := range widened {
		armEnv.SetType(ended.name, sumTypeOf(armEnv.store[ended.name].Type.(*NarrowedADTVariantType)))
		tc.endedNarrowings = append(tc.endedNarrowings, ended)
	}
}

// endedNarrowing is a name that would read as one constructor and does
// not: the arm that matched it, or the scope of a binding that took the
// narrowing with its value, may give it another value.
type endedNarrowing struct {
	name, constructor string
	// at is the assignment, the store or the address-of that may change
	// the name, and nil where it is a call.
	at ast.Node
	// copied says the name is a binding that took the narrowing with
	// its value, and not the name the arm matched.
	copied bool
}

// noteEndedNarrowing says, on a match that is refused as not exhaustive,
// that the name it inspects is not narrowed where the author may expect
// it to be, and where the narrowing ended. An author who wrote the one
// arm for the constructor the enclosing arm matched reads "uncovered
// case" for a constructor that arm excluded; the cause is the
// assignment, which the diagnostic names.
func (tc *TypeChecker) noteEndedNarrowing(d *diagnostic.Diagnostic, expr *ast.MatchExpression) {
	scrutinee, named := expr.Scrutinee.(*ast.Identifier)
	if !named || d == nil {
		return
	}
	var ended *endedNarrowing
	for i := len(tc.endedNarrowings) - 1; i >= 0 && ended == nil; i-- {
		if tc.endedNarrowings[i].name == scrutinee.Value {
			ended = &tc.endedNarrowings[i]
		}
	}
	if ended == nil {
		if widened, recorded := tc.widenedBindings[scrutinee.Value]; recorded {
			ended = &widened
		}
	}
	if ended == nil {
		return
	}
	spelled := ast.SourceSpelling(ended.name)
	what := fmt.Sprintf("%s was matched as .%s by the arm around this match", spelled, ended.constructor)
	if ended.copied {
		what = fmt.Sprintf("%s took the value of a name that an arm had matched as .%s", spelled, ended.constructor)
	}
	if ended.at == nil {
		d.AddNote(what + ", and is not read as that constructor here: a call in its scope may assign it, and the narrowing ends where the name may change (docs/spec/30-adts-patterns.md section 8)")
		return
	}
	at := diagnostic.NodeToRange(ended.at)
	d.AddNote(fmt.Sprintf("%s, and is not read as that constructor here: it is assigned at line %d, column %d, and the narrowing ends where the name may change (docs/spec/30-adts-patterns.md section 8)", what, at.Start.Line+1, at.Start.Character+1))
	d.AddSecondary(at, fmt.Sprintf("%s is given another value here", spelled))
}
