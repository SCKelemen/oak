package typechecker

import (
	"fmt"
	"sort"

	"github.com/SCKelemen/oak/ast"
)

// CodeClosureCaptureStorage rejects capturing closures until environment
// storage can be justified explicitly (docs/spec/05-ergonomics-and-cost.md,
// docs/spec/60-effects-allocation.md section 10): capturing a local must
// never silently heap-promote it, and the backend must never silently drop
// the environment. Captureless function literals are bare code pointers and
// remain legal.
const CodeClosureCaptureStorage = "OAK-T0401"

// closureBuiltins are callable names that are language builtins, not
// environment captures.
var closureBuiltins = map[string]bool{
	"view": true, "span": true, "subslice": true,
	"view_as": true, "span_as": true, "assert": true, "assert_eq": true, "assert_ne": true, "lane": true, "barrier": true, "simd_shuffle_xor": true,
	"len": true, "get": true, "try_slice": true,
	"is_valid_utf8": true,
	"volatile_zero": true,
}

// checkClosureCaptures reports OAK-T0401 when the function literal captures
// enclosing non-function bindings. Top-level function references are direct
// code pointers, not environment.
//
// A binding of the function around the literal that holds a function value
// is refused beside them for the compiled lanes alone
// (SetCompiledLaneChecks, docs/spec/90-backend.md section 5b):
// `g := fn(): (u32) -> u32 = f`, with f a parameter or a local, passed the
// check as a code pointer by its type, and the lifted function named a
// local of another function, which stopped the C compiler. A command that
// generates no code evaluates the literal in its environment, as it did,
// and what a capture means is not settled.
func (tc *TypeChecker) checkClosureCaptures(fn *ast.FunctionLiteral) {
	// What the literal assigns of the body around it, for every command
	// (narrowing.go).
	tc.noteNamesFunctionsChange(fn)
	captures := tc.closureCaptures(fn, tc.literalCaptures)
	compiledAlone := len(captures) == 0
	if tc.CompiledLaneChecks() {
		captures = tc.closureCaptures(fn, tc.compiledLaneCaptures)
	}
	if len(captures) == 0 {
		return
	}
	// A capture that a specialization of a generic function is left with
	// because its type is a type parameter has a diagnostic of its own
	// (genericfn.go).
	if !compiledAlone && tc.reportGenericCapture(fn, captures) {
		return
	}
	d := tc.addTypeDiagnostic(fn, CodeClosureCaptureStorage,
		fmt.Sprintf("closure captures %v without established environment storage", captures))
	if compiledAlone {
		d.AddNote("a function value that a function around the literal holds is known only where that function runs: no compiled lane has a place to keep it for the literal, and a command that generates no code evaluates the literal in its environment (docs/spec/60-effects-allocation.md section 11, docs/spec/90-backend.md section 5b)")
		d.AddHelp("pass the function value as a parameter of the literal")
		tc.noteCompiledLaneRefusal(d)
		return
	}
	d.AddNote("a capturing closure's environment must live in explicitly justified storage: a non-escaping stack frame, caller-owned storage, an arena/region, or static storage (Oak.ClosureCapture)")
	d.AddNote("capturing a local never silently heap-promotes it; storage justification surfaces are planned")
	d.AddNote("one shape is justified today (60-effects-allocation.md section 11): a literal passed — directly, or bound to a local used once — to a top-level, non-generic Oak function whose parameter only flows into calls (its own, or those of functions it forwards the parameter to), capturing parameters or annotated locals of scalar type (fixed-width and platform integers, Bool, f32, f64), string, a plain-data record or sum type, or a view or span of a scalar or named non-generic plain type, that the literal does not rebind — the compiler specializes the callee chain for the call site and passes the captured values as arguments")
	d.AddHelp("pass the value as a parameter, or use a captureless function value")
}

// checkLocalFunctionCaptures reports OAK-T0401, for the compiled lanes,
// when a function declared inside a body reads a binding of the function
// around it: a parameter, a local, the binder of a pattern. It is the
// literal's code for the declared form (docs/spec/60-effects-allocation.md
// section 11). The declaration was accepted with its capture: the
// interpreter ran it out of the enclosing environment, and no compiled
// lane had a place to keep one, so the program passed `oak vet` and
// stopped in the C compiler.
//
// It is a restriction of the compiled lanes and no rule of the language
// (SetCompiledLaneChecks, docs/spec/90-backend.md section 5b): a command
// that generates no code runs the function in the environment it was
// declared in, as it did. Whether a declared function may capture, and
// what a capture means, is not settled.
//
// What is not a capture needs no environment: the function's own name, a
// function of the package, a function declared before it inside the same
// body (each a code pointer), and a package-level binding, which is static
// storage. A literal is refused the last one on every lane
// (literalCaptures).
//
// A generic function declared inside a body is held to it where it is
// declared, as the function written at a type is, whether or not anything
// calls it: its instances are functions of the body then
// (typechecker/local_instances.go), and each would be refused for the
// same capture. The name of a type parameter is the function's own.
func (tc *TypeChecker) checkLocalFunctionCaptures(stmt *ast.FunctionStatement) {
	if stmt != nil && stmt.Name != nil && stmt.Body != nil {
		// What the function assigns of the body around it, for every
		// command (narrowing.go).
		tc.noteNamesFunctionsChange(functionAsLiteral(stmt))
	}
	if stmt == nil || stmt.Name == nil || stmt.Body == nil || !tc.insideBody() || !tc.CompiledLaneChecks() || tc.checkingSpecialization {
		return
	}
	captures := tc.closureCaptures(functionAsLiteral(stmt), tc.enclosingBinding)
	if len(captures) == 0 {
		return
	}
	d := tc.addTypeDiagnostic(stmt.Name, CodeClosureCaptureStorage,
		fmt.Sprintf("function %s captures %v without established environment storage", ast.SourceSpelling(stmt.Name.Value), captures))
	d.AddNote("a function declared inside a body is a code pointer for the compiled lanes, as a function literal is: it has no environment to keep a binding of the function around it in, and a command that generates no code runs it in the environment it was declared in (docs/spec/60-effects-allocation.md section 11, docs/spec/90-backend.md section 5b)")
	d.AddNote("capturing a local never silently heap-promotes it; storage justification surfaces are planned")
	d.AddHelp("pass the value as a parameter of the function")
	tc.noteCompiledLaneRefusal(d)
}

// insideBody reports whether the checker is inside the body of a function:
// a declaration met here is local to it.
func (tc *TypeChecker) insideBody() bool {
	return tc.globalEnv != nil && tc.env != nil && tc.env != tc.globalEnv
}

// enclosingBinding reports whether name is a binding of a function around
// the place the checker is at that holds a value there: a parameter, a
// local, a binder. A function declared inside a body, generic or not, and
// the name a function has in its own body, are functions and not values
// held.
func (tc *TypeChecker) enclosingBinding(name string) bool {
	if tc.globalEnv == nil {
		return false
	}
	for env := tc.env; env != nil && env != tc.globalEnv; env = env.outer {
		if scheme, bound := env.store[name]; bound {
			if _, template := tc.localTemplates[env][name]; template {
				return false
			}
			return !tc.declaredFunctions[scheme]
		}
	}
	return false
}

// literalCaptures is what a function literal captures on every lane: every
// binding in scope that is not a function, a package-level one included.
func (tc *TypeChecker) literalCaptures(name string) bool {
	scheme, ok := tc.env.Get(name)
	if !ok || scheme == nil {
		return false // undefined names are ordinary type errors, not captures
	}
	_, isFunction := scheme.Type.(*FunctionType)
	return !isFunction
}

// compiledLaneCaptures is what a function literal captures for the
// compiled lanes: what it captures on every lane, and a binding of a
// function around it that holds a function value. A function of the
// package and a function declared inside a body are code pointers.
func (tc *TypeChecker) compiledLaneCaptures(name string) bool {
	scheme, ok := tc.env.Get(name)
	if !ok || scheme == nil {
		return false
	}
	if _, isFunction := scheme.Type.(*FunctionType); isFunction {
		// A direct code pointer needs no environment; a function value
		// that a function around the literal holds does.
		return tc.enclosingBinding(name)
	}
	return true
}

// noteDeclaredFunction records that a binding is a declared function: a
// function of the package, the name a function has in its own body, and
// the name of a function declared inside a body. Reading one is no
// capture (closures.go); assigning to one is no store
// (typechecker.go).
func (tc *TypeChecker) noteDeclaredFunction(scheme *TypeScheme) {
	if scheme == nil {
		return
	}
	if tc.declaredFunctions == nil {
		tc.declaredFunctions = make(map[*TypeScheme]bool)
	}
	tc.declaredFunctions[scheme] = true
}

// closureCaptures computes the free variables of a function value that
// captured reports as captures, sorted for deterministic diagnostics. The
// value is a literal, or a function declared inside a body under the
// literal's shape (checkLocalFunctionCaptures).
func (tc *TypeChecker) closureCaptures(fn *ast.FunctionLiteral, captured func(name string) bool) []string {
	if fn == nil || fn.Body == nil {
		return nil
	}
	locals := make(map[string]bool)
	for _, param := range fn.Arguments {
		if param != nil {
			locals[param.Value] = true
		}
	}
	found := make(map[string]bool)

	var walkExpr func(expr ast.Expression, locals map[string]bool)
	var walkStmt func(stmt ast.Statement, locals map[string]bool)

	noteUse := func(name string, locals map[string]bool) {
		if locals[name] || closureBuiltins[name] || name == "()" {
			return
		}
		if captured(name) {
			found[name] = true
		}
	}

	walkExpr = func(expr ast.Expression, locals map[string]bool) {
		switch e := expr.(type) {
		case *ast.Identifier:
			noteUse(e.Value, locals)
		case *ast.InfixExpression:
			walkExpr(e.Left, locals)
			walkExpr(e.Right, locals)
		case *ast.PrefixExpression:
			walkExpr(e.Right, locals)
		case *ast.IndexExpression:
			walkExpr(e.Left, locals)
			// The name after a dot is the label of a member, and reads no
			// binding of that spelling: `p.x` beside a local `x` was a
			// capture of `x`. Where the dotted form is called the name
			// may be a function in scope (docs/spec/10-syntax.md section
			// 13), and the case of a call reads it.
			if _, label := e.Index.(*ast.Identifier); !e.Dot || !label {
				walkExpr(e.Index, locals)
			}
		case *ast.SliceExpression:
			walkExpr(e.Seq, locals)
			if e.Low != nil {
				walkExpr(e.Low, locals)
			}
			if e.High != nil {
				walkExpr(e.High, locals)
			}
		case *ast.InvocationExpression:
			// A refinement name in callee position denotes its checked
			// constructor. Only the arguments can capture values.
			callee, named := e.Function.(*ast.Identifier)
			if !named || tc.refinements[callee.Value] == nil {
				walkExpr(e.Function, locals)
			}
			if dotted, isDotted := e.Function.(*ast.IndexExpression); isDotted && dotted.Dot {
				if called, isName := dotted.Index.(*ast.Identifier); isName {
					noteUse(called.Value, locals)
				}
			}
			for _, arg := range e.Arguments {
				walkExpr(arg, locals)
			}
		case *ast.MatchExpression:
			walkExpr(e.Scrutinee, locals)
			for _, arm := range e.Arms {
				armLocals := copyLocals(locals)
				bindPatternNames(arm.Pattern, armLocals)
				walkExpr(arm.Body, armLocals)
			}
		case *ast.BlockExpression:
			if e.Block != nil {
				blockLocals := copyLocals(locals)
				for _, stmt := range e.Block.Statements {
					walkStmt(stmt, blockLocals)
				}
			}
		case *ast.QuantifierExpression:
			// The binders are the body's own locals, never captures.
			bodyLocals := copyLocals(locals)
			for _, binder := range e.Binders {
				if binder != nil && binder.Name != nil {
					bodyLocals[binder.Name.Value] = true
				}
			}
			walkExpr(e.Body, bodyLocals)
		case *ast.ArrayLiteral:
			for _, elem := range e.Elements {
				walkExpr(elem, locals)
			}
		case *ast.RecordLiteral:
			for _, field := range e.OrderedFields() {
				walkExpr(field.Value, locals)
			}
		case *ast.VariantExpression:
			if e.Payload != nil {
				walkExpr(e.Payload, locals)
			}
		case *ast.FunctionLiteral:
			nested := copyLocals(locals)
			for _, param := range e.Arguments {
				if param != nil {
					nested[param.Value] = true
				}
			}
			if e.Body != nil {
				for _, stmt := range e.Body.Statements {
					walkStmt(stmt, nested)
				}
			}
		}
	}

	walkStmt = func(stmt ast.Statement, locals map[string]bool) {
		switch s := stmt.(type) {
		case *ast.ExpressionStatement:
			walkExpr(s.Expression, locals)
		case *ast.VariableDeclaration:
			if s.Value != nil {
				walkExpr(s.Value, locals)
			}
			if s.Name != nil {
				locals[s.Name.Value] = true
			}
		case *ast.AssignmentStatement:
			walkExpr(s.Value, locals)
			if s.Name != nil {
				noteUse(s.Name.Value, locals)
			}
		case *ast.IndexAssignmentStatement:
			walkExpr(s.Target.Left, locals)
			walkExpr(s.Target.Index, locals)
			walkExpr(s.Value, locals)
		case *ast.WhileStatement:
			walkExpr(s.Condition, locals)
			if s.Body != nil {
				bodyLocals := copyLocals(locals)
				for _, inner := range s.Body.Statements {
					walkStmt(inner, bodyLocals)
				}
			}
		case *ast.IfStatement:
			walkExpr(s.Condition, locals)
			if s.Consequence != nil {
				branchLocals := copyLocals(locals)
				for _, inner := range s.Consequence.Statements {
					walkStmt(inner, branchLocals)
				}
			}
			if s.Alternative != nil {
				branchLocals := copyLocals(locals)
				walkStmt(s.Alternative, branchLocals)
			}
		case *ast.BlockStatement:
			blockLocals := copyLocals(locals)
			for _, inner := range s.Statements {
				walkStmt(inner, blockLocals)
			}
		case *ast.FunctionStatement:
			// A function declared inside the value: its name is a local
			// from here on, and its body reads what the value reads.
			if s.Name != nil {
				locals[s.Name.Value] = true
			}
			nested := copyLocals(locals)
			for _, param := range s.Parameters {
				if param != nil && param.Name != nil {
					nested[param.Name.Value] = true
				}
			}
			walkExpr(s.Body, nested)
		case *ast.UnsafeBlock:
			if s.Body != nil {
				blockLocals := copyLocals(locals)
				for _, inner := range s.Body.Statements {
					walkStmt(inner, blockLocals)
				}
			}
		}
	}

	for _, stmt := range fn.Body.Statements {
		walkStmt(stmt, locals)
	}

	names := make([]string, 0, len(found))
	for name := range found {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

func copyLocals(locals map[string]bool) map[string]bool {
	copied := make(map[string]bool, len(locals))
	for name := range locals {
		copied[name] = true
	}
	return copied
}

// bindPatternNames adds a match pattern's bindings to the local set.
func bindPatternNames(pattern ast.Node, locals map[string]bool) {
	switch p := pattern.(type) {
	case *ast.BindingPattern:
		if p.Name != nil {
			locals[p.Name.Value] = true
		}
	case *ast.VariantPattern:
		if p.Payload != nil {
			bindPatternNames(p.Payload, locals)
		}
	}
}
