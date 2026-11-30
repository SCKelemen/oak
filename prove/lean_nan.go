package prove

import (
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/typechecker"
)

// Lean checks a theorem's projection with Lean's own floats, and Lean's
// NaN for an operation is one implementation's: `0.0 / 0.0` is a pattern
// there, with a sign Lean can read (docs/spec/20-types.md section 11.3.3:
// the sign, quiet bit, and payload of an operation's NaN are the
// implementation's). Until the projection gives each application's NaN a
// free value, a Lean proof stands for the Oak source only where the source
// cannot read which NaN an operation yields.
//
// That is decided here by reading the source, with no claim of precision:
// the code a theorem reaches — its body, the bodies of the functions it
// names, the initializers of the globals it names, transitively — holds a
// use that can mint a NaN and a use whose outcome can depend on which NaN
// an operand is, anywhere, related or not. Which uses those are is the
// interpreter's one classification (evaluator.NaNRoleOf, the table the
// tracked evaluation counts by); a use the table does not classify, and a
// call this reading cannot resolve, is both.

// nanReading is what the code a theorem reaches can do with NaNs: the
// first use found that mints one, and the first that can read which.
type nanReading struct {
	mints    string
	observes string
}

func (r *nanReading) add(role evaluator.NaNRole, text string) {
	if role.Mints && r.mints == "" {
		r.mints = text
	}
	if role.Observes && r.observes == "" {
		r.observes = text
	}
}

// reads reports that both kinds occur.
func (r nanReading) reads() bool { return r.mints != "" && r.observes != "" }

// both is the role of code nothing is known of.
var bothRoles = evaluator.NaNRole{Mints: true, Observes: true}

// nanReadingOf reads the code root reaches. globals are the package's
// global initializers by name.
func nanReadingOf(root *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, globals map[string]ast.Expression, tc *typechecker.TypeChecker) nanReading {
	var reading nanReading
	visitedFunctions := map[*ast.FunctionStatement]bool{}
	visitedGlobals := map[string]bool{}
	type unit struct {
		fn   *ast.FunctionStatement // nil for a global's initializer
		body ast.Node
	}
	pending := []unit{{fn: root, body: root.Body}}
	enqueueFunction := func(fn *ast.FunctionStatement) {
		if fn != nil && !visitedFunctions[fn] {
			visitedFunctions[fn] = true
			pending = append(pending, unit{fn: fn, body: fn.Body})
		}
	}
	visitedFunctions[root] = true
	for len(pending) > 0 && !reading.reads() {
		at := pending[len(pending)-1]
		pending = pending[:len(pending)-1]
		if at.body == nil {
			continue
		}
		// The callee position of a call is classified by the call; every
		// other identifier that names a function or a global is followed.
		callees := map[*ast.Identifier]bool{}
		walkAST(at.body, func(n ast.Node) {
			switch e := n.(type) {
			case *ast.InfixExpression:
				switch e.Operator {
				case "+", "-", "*", "/":
					// Arithmetic the checker typed as an integer's makes
					// no NaN; any other is taken for a float's.
					if width, typed := tc.ArithmeticType(e.Token); !typed || typechecker.IsFloatName(width) {
						reading.add(evaluator.NaNRoleOf(e.Operator), e.String())
					}
				}
			case *ast.InvocationExpression:
				id, named := e.Function.(*ast.Identifier)
				if !named {
					// view_as[U](v) keeps its index form in an unchecked
					// tree; every other callee that is not a name — a
					// library member (c, simd, arm64), a method, a generic
					// application — is code this reading does not see.
					if index, isIndex := e.Function.(*ast.IndexExpression); isIndex {
						if base, isIdent := index.Left.(*ast.Identifier); isIdent && !index.Dot && (base.Value == "view_as" || base.Value == "span_as") {
							return
						}
					}
					reading.add(bothRoles, e.String())
					return
				}
				callees[id] = true
				if callee := functions[id.Value]; callee != nil {
					enqueueFunction(callee)
					return
				}
				if at.fn != nil && isFunctionParam(at.fn, id.Value) {
					// A callback: the function passed for it is named, or
					// written, at a call this reading also reaches, and
					// followed there.
					return
				}
				role, known := evaluator.NaNRoleOfCall(id.Value)
				if !known {
					reading.add(bothRoles, e.String())
					return
				}
				if typechecker.IsFloatName(id.Value) && len(e.Arguments) == 1 && floatConstructorCopies(id.Value, e.Arguments[0], tc) {
					return
				}
				reading.add(role, e.String())
			case *ast.Identifier:
				if callees[e] {
					return
				}
				if fn := functions[e.Value]; fn != nil {
					enqueueFunction(fn)
					return
				}
				if initializer, isGlobal := globals[e.Value]; isGlobal && !visitedGlobals[e.Value] {
					visitedGlobals[e.Value] = true
					pending = append(pending, unit{body: initializer})
				}
			}
		})
	}
	return reading
}

// floatConstructorCopies reports that f32(x) or f64(x) is known not to be
// the widening: its operand is a literal, which is a number, or is typed
// at the constructor's own width, which makes the call a copy.
func floatConstructorCopies(name string, operand ast.Expression, tc *typechecker.TypeChecker) bool {
	switch literal := operand.(type) {
	case *ast.FloatLiteral, *ast.IntegerLiteral:
		return true
	case *ast.PrefixExpression:
		if literal.Operator == "-" {
			if _, isFloat := literal.Right.(*ast.FloatLiteral); isFloat {
				return true
			}
		}
	}
	tok, ok := ast.ExpressionToken(operand)
	if !ok {
		return false
	}
	typ, typed := tc.ExpressionTypeAt(tok)
	if !typed {
		return false
	}
	prim, isPrim := typ.(*typechecker.PrimitiveType)
	return isPrim && prim.Name == name
}

// globalInitializers are the package's global declarations with an
// initializer, by name.
func globalInitializers(program *ast.Program) map[string]ast.Expression {
	out := map[string]ast.Expression{}
	for _, stmt := range program.Statements {
		if decl, isDecl := stmt.(*ast.VariableDeclaration); isDecl && decl.Name != nil && decl.Value != nil {
			out[decl.Name.Value] = decl.Value
		}
	}
	return out
}
