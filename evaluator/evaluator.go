package evaluator

import (
	"fmt"
	"github.com/SCKelemen/oak/hostform"
	"github.com/SCKelemen/oak/token"
	"os"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/source"
	"github.com/SCKelemen/oak/typechecker"
)

var (
	NULL  = &object.Null{}
	TRUE  = &object.Boolean{Value: true}
	FALSE = &object.Boolean{Value: false}
)

func Eval(node ast.Node, env *object.Environment) object.Object {
	return eval(node, env, false)
}

// eval evaluates node in env. tail says that node's value is the result of
// the function body being run by applyFunction, with nothing left to do in
// that body once node has its value: node is the body's result expression,
// the trailing expression of a block there, or the body of a match arm
// there (docs/spec/85-discipline.md section 2). A call to an Oak function
// in that position is not made here: it is handed back to applyFunction as
// a tailCall, and runs after this body's scopes are released, so a chain of
// tail calls of any length uses no more of the interpreter's stack than one
// call does. Everything else ignores tail, and no caller but applyFunction
// passes it.
func eval(node ast.Node, env *object.Environment, tail bool) object.Object {
	if env == nil {
		env = object.NewEnvironment()
	}

	switch node := node.(type) {

	case *ast.Program:
		return evalProgram(node, env)

	case *ast.ExpressionStatement:
		if node.Discard {
			// `_ = expr` evaluates for its effects and yields nothing
			// (docs/spec/85-discipline.md section 6); errors still surface.
			result := Eval(node.Expression, env)
			if isAbrupt(result) {
				return result
			}
			return NULL
		}
		return eval(node.Expression, env, tail)

	case *ast.IntegerLiteral:
		if node.CheckedU128 {
			return &object.U128{Lo: node.Magnitude()}
		}
		return smallInt(node.Value)

	case *ast.FloatLiteral:
		return evalFloatLiteral(node, env)

	case *ast.StringLiteral:
		return &object.String{Value: node.Value}

	case *ast.RecordLiteral:
		return evalRecordLiteral(node, env)

	case *ast.ArrayLiteral:
		return evalArrayLiteral(node, env)

	case *ast.Boolean:
		return mapBooleans(node.Value)

	case *ast.Identifier:
		return evalIdentifier(node, env)

	case *ast.VariantExpression:
		return evalVariantExpression(node, env)

	case *ast.FieldAccessorExpression:
		return &object.FieldAccessor{Field: node.Field.Value}

	case *ast.PrefixExpression:
		right := Eval(node.Right, env)
		if isAbrupt(right) {
			return right
		}
		if n, ok := right.(*object.Integer); ok {
			width, _ := env.ArithmeticWidth(node.Token)
			if width == "u128" {
				right = &object.U128{Lo: uint64(n.Value)}
			}
			return wrapToWidth(evalPrefixExpression(node.Operator, right), width)
		}
		return evalPrefixExpression(node.Operator, right)

	case *ast.InfixExpression:
		left := Eval(node.Left, env)
		if isAbrupt(left) {
			return left
		}
		// Equatable aggregates are values. The right operand may mutate
		// the storage named on the left before equality is computed.
		if node.Operator == "==" || node.Operator == "!=" {
			if _, directRead := node.Right.(*ast.Identifier); !directRead {
				left = copyValue(left)
			}
		}
		// Short-circuit connectives (docs/spec/10-syntax.md): the right
		// operand evaluates only when the left leaves the result open.
		if node.Operator == "&&" || node.Operator == "||" {
			leftBool, ok := left.(*object.Boolean)
			if !ok {
				return newError("operator %s requires Bool operands, got %s", node.Operator, left.Type())
			}
			if node.Operator == "&&" && !leftBool.Value {
				return FALSE
			}
			if node.Operator == "||" && leftBool.Value {
				return TRUE
			}
			right := Eval(node.Right, env)
			if isAbrupt(right) {
				return right
			}
			rightBool, ok := right.(*object.Boolean)
			if !ok {
				return newError("operator %s requires Bool operands, got %s", node.Operator, right.Type())
			}
			return nativeBoolToBooleanObject(rightBool.Value)
		}
		right := Eval(node.Right, env)
		if isAbrupt(right) {
			return right
		}
		return evalInfixExpression(node.Operator, left, right, node.Token, env)

	case *ast.IndexAssignmentStatement:
		return evalIndexAssignmentStatement(node, env)

	case *ast.SliceExpression:
		return evalSliceExpression(node, env)

	case *ast.BlockStatement:
		return evalBlockStatement(node, env, tail)

	case *ast.BlockExpression:
		if node.Block == nil {
			return NULL
		}
		return evalBlockStatement(node.Block, env, tail)

	case *ast.VariableDeclaration:
		return evalVariableDeclaration(node, env)

	case *ast.AssignmentStatement:
		return evalAssignmentStatement(node, env)

	case *ast.FunctionLiteral:
		env.MarkCaptured()
		return &object.Function{
			Parameters: node.Arguments,
			Body:       node.Body,
			Env:        env,
		}

	case *ast.InvocationExpression:
		if node.CheckedBinding == ast.CallRefinement {
			id, named := node.Function.(*ast.Identifier)
			if !named || len(node.Arguments) != 1 {
				return newError("expected a checked refinement constructor and one argument")
			}
			constructor, ok := env.RefinementConstructor(id.Value)
			if !ok {
				return newError("refinement %s has no available constructor; static storage requires a constant predicate", id.Value)
			}
			value := Eval(node.Arguments[0], env)
			if isAbrupt(value) {
				return value
			}
			return applyFunction(constructor, []object.Object{value}, env.Evaluation())
		}
		// view_as[U](v) and span_as[U](s) name their target type in the
		// source (docs/spec/50-borrowing.md section 8d); the type checker
		// rewrites the callee to the bare name, and an unchecked program
		// reaches here with the index form.
		if idx, ok := node.Function.(*ast.IndexExpression); ok {
			if ident, isIdent := idx.Left.(*ast.Identifier); isIdent && (ident.Value == "view_as" || ident.Value == "span_as") {
				if result, recognized := evalBorrowInvocation(ident.Value, node, env); recognized {
					return result
				}
			}
		}
		// What the call is a call of is the checker's to say, and is read
		// in callee.go: a builtin's by the binding, and by the name only
		// for a call that carries none.
		if ident, ok := builtinCallee(node); ok {
			// Layout introspection (docs/spec/40-records.md section 6b):
			// the checker recorded the query at the callee and the
			// compiler's layout model answered it. Nothing is evaluated;
			// offset_of's argument is a field name.
			if value, answered := evalLayoutQuery(ident, env); answered {
				return value
			}
			if result, recognized := evalAtomicInvocation(ident.Value, node.Arguments, env, node.Token); recognized {
				return result
			}
			// Borrow construction and derivation (docs/spec/50-borrowing.md):
			// view(&owner), span(&owner), subslice(v, start, n).
			if result, recognized := evalBorrowInvocation(ident.Value, node, env); recognized {
				return result
			}
			// Sealed-boundary coercions (docs/spec/83-modules.md section
			// 6.3) are identities on values; the type checker has already
			// enforced them.
			if len(node.Arguments) == 1 && (strings.HasPrefix(ident.Value, "__abstract_") || strings.HasPrefix(ident.Value, "__concrete_")) {
				return Eval(node.Arguments[0], env)
			}
		}
		// Check if this is a primitive type constructor: u32(x), u64(y), etc.
		if ident, ok := builtinCallee(node); ok {
			if result := evalPrimitiveConstructor(ident.Value, node.Arguments, env); result != nil {
				return result
			}
			// Explicit integer conversions: {target}_{op}_{source}
			// (docs/spec/20-types.md), total two's-complement semantics.
			if result, isConversion := evalConversionCall(ident.Value, node.Arguments, env); isConversion {
				return result
			}
			// Checked and saturating arithmetic (docs/spec/20-types.md
			// section 11.1a).
			if result, isArithmetic := evalArithmeticCall(ident.Value, node.Arguments, env); isArithmetic {
				return result
			}
			// Floating-point intrinsics (docs/spec/20-types.md section
			// 11.3.5), unless a program binding shadows the name.
			if result, isIntrinsic := evalFloatIntrinsic(ident.Value, node, env); isIntrinsic {
				return result
			}
		}
		// Compiler-known library calls (docs/spec/92-ffi.md,
		// docs/spec/93-simd.md): arm64 instruction functions and simd
		// operations run natively in the interpreter; c conversions are
		// value-preserving; extern is native-backend only. A binding named
		// c/arm64/simd takes the library's name where it is in scope, and
		// whether one is where the call is written is the checker's to say
		// (callee.go): the scope the call runs in also holds what the body
		// around a function declares below it.
		if member, isForeign := foreignBorrowCallee(node, env); isForeign {
			// Inbound buffers (docs/spec/92-ffi.md section 2.7) address
			// runtime-owned memory, which the interpreter does not have.
			return newError("c.%s requires the native backend; the interpreter has no foreign memory to borrow", member)
		}
		if library, member, isLibrary := libraryCallee(node, env); isLibrary {
			return evalLibraryCall(library, member, node.Arguments, env)
		}
		// An Objective-C message send (docs/spec/92-ffi.md section 2.12)
		// calls the runtime's objc_msgSend; the interpreter has no runtime.
		if messageSendCallee(node, env) {
			return newError("c.msg_send requires the native backend; the interpreter cannot call the Objective-C runtime")
		}
		// Check if this is a method call: recv.method(args). The dotted
		// form is one; an index in callee position, `fs[i](x)`, is a call
		// of the element (docs/spec/10-syntax.md section 13).
		var function object.Object
		if indexExpr, ok := node.Function.(*ast.IndexExpression); ok {
			if methodName, ok := indexExpr.Index.(*ast.Identifier); ok {
				if indexExpr.Dot {
					// This is a method call: recv.method(args)
					return evalMethodCall(indexExpr.Left, methodName.Value, node.ResolvedMethod, node.Arguments, env, tail)
				}
				// A name in brackets. The interpreter read every such
				// callee as a method, from before the tree told a dot
				// from a bracket, and for one shape that reading ran: the
				// value is of a sum type that declares the method,
				// `s[weight](x)`. It still runs: whether it is a form is
				// not settled, and the compiled lanes refuse it
				// (typechecker, checkBracketedMethodCall). Anything else
				// in brackets is an index. The value is evaluated once.
				recv := Eval(indexExpr.Left, env)
				if isAbrupt(recv) {
					return recv
				}
				if sum, isSum := recv.(*object.ADTValue); isSum {
					key := sum.TypeName + "::" + methodName.Value
					if _, declared := env.Get(key); declared {
						return callMethod(recv, key, node.Arguments, env, tail)
					}
				}
				function = evalIndexOf(indexExpr, recv, env)
			}
		}
		// The checker selects some intrinsics (such as len) before lexical
		// value lookup. A first-class identifier still follows evalIdentifier.
		if id, named := node.Function.(*ast.Identifier); named && node.CheckedBinding == ast.CallIntrinsic {
			if builtin, found := getBuiltin(id.Value); found {
				function = builtin
			} else if unevaluatedBuiltin(id.Value) {
				return newError("%s(...) is the builtin's call here, and the interpreter has no evaluation of it", id.Value)
			}
		}
		if function == nil {
			function = Eval(node.Function, env)
		}
		if isAbrupt(function) {
			return function
		}
		args := evalExpressions(node.Arguments, env)
		if len(args) == 1 && isAbrupt(args[0]) {
			return args[0]
		}
		// assert_eq and assert_ne name both values where they fail, each as
		// its type reads it: the checker recorded the operands' type at the
		// callee (docs/spec/85-discipline.md section 5).
		if id, named := node.Function.(*ast.Identifier); named && node.CheckedBinding == ast.CallIntrinsic && (id.Value == "assert_eq" || id.Value == "assert_ne") {
			if operandType, recorded := env.ArithmeticWidth(id.Token); recorded {
				return evalAssertValues(id.Value, id.Value == "assert_eq", args, operandType)
			}
		}
		return call(function, args, env.Evaluation(), tail)

	case *ast.IndexExpression:
		return evalIndexExpression(node, env)

	case *ast.MatchExpression:
		scrutinee := Eval(node.Scrutinee, env)
		if isAbrupt(scrutinee) {
			return scrutinee
		}
		return evalMatchExpression(scrutinee, node.Arms, env, tail)

	case *ast.QuantifierExpression:
		return evalQuantifierExpression(node, env)

	case *ast.ADTType:
		return evalADTType(node, env)

	case *ast.FunctionStatement:
		return evalFunctionStatement(node, env)

	case *ast.PackageStatement:
		// Package statements are handled at top level, just return null
		return NULL

	case *ast.ImportStatement:
		// Import statements are handled at top level, just return null
		return NULL

	case *ast.TagDeclaration:
		// Tag schemas are compile-time metadata for projections; no
		// runtime existence at all.
		return NULL

	case *ast.InterfaceType:
		// An interface is a constraint the checker holds a type argument
		// to, and nothing at run time (docs/spec/20-types.md section 8).
		// The declaration had no case here, so a session and `oak prove`
		// stopped at a program that declares one ("unknown node type"),
		// which every build runs.
		return NULL

	case *ast.WhileStatement:
		return evalWhileStatement(node, env)

	case *ast.BreakStatement:
		return &object.BreakSignal{}

	case *ast.IfStatement:
		return evalIfStatement(node, env)

	case *ast.UnsafeBlock:
		return evalUnsafeBlock(node, env)

	case *ast.REPLCommand:
		// REPL commands are handled in the REPL itself, not here
		// They terminate execution, so we just return NULL
		// The REPL will check for these and handle them appropriately
		return NULL

	default:
		return newError("unknown node type: %T", node)
	}
}

func evalProgram(program *ast.Program, env *object.Environment) object.Object {
	var result object.Object
	// The checker resolves a package's types before checking its initializers.
	BindTypes(program, env)
	// It declares a package's functions before it checks any body, so they
	// do not depend on their order, and it appends the instances of a
	// generic function after the statements that call them. The functions
	// are therefore bound before the first statement runs: a session's
	// expression calls `plus[u8]` as a build does.
	var functions []object.Object
	for i, statement := range program.Statements {
		if fn, isFunction := statement.(*ast.FunctionStatement); isFunction && fn.Name != nil {
			if functions == nil {
				functions = make([]object.Object, len(program.Statements))
			}
			functions[i] = evalFunctionStatement(fn, env)
		}
	}
	for i, statement := range program.Statements {
		switch decl := statement.(type) {
		case *ast.REPLCommand:
			continue // handled by the REPL
		case *ast.ADTType:
			if decl.Name != nil {
				result = NULL // already bound above
				continue
			}
		case *ast.FunctionStatement:
			if functions != nil && functions[i] != nil {
				result = functions[i] // already bound above
				continue
			}
		}

		result = Eval(statement, env)

		switch result := result.(type) {
		case *object.Error:
			return result
		}
	}

	return result
}

// blockDeclares reports whether any statement of the block can bind a name
// or a type in the block's scope. Expression, assignment, loop, conditional
// and break statements cannot; everything else is taken to.
func blockDeclares(block *ast.BlockStatement) bool {
	for _, statement := range block.Statements {
		switch statement.(type) {
		case *ast.ExpressionStatement, *ast.AssignmentStatement, *ast.IndexAssignmentStatement,
			*ast.WhileStatement, *ast.IfStatement, *ast.BreakStatement:
		default:
			return true
		}
	}
	return false
}

// patternBinds reports whether matching the pattern binds a name.
func patternBinds(pattern ast.Pattern) bool {
	switch p := pattern.(type) {
	case *ast.BindingPattern:
		return true
	case *ast.VariantPattern:
		return p.Payload != nil && patternBinds(p.Payload)
	}
	return false
}

// evalBlockStatement runs the block's statements in order. In tail position
// (eval) the block's trailing expression is in tail position too: the last
// statement, when it is an expression whose value is the block's. It is not
// when deferred statements follow the block's value (ast.BlockStatement
// DeferredFrom), since the function still has those to run, and no other
// kind of last statement is, since its value is not the block's.
func evalBlockStatement(block *ast.BlockStatement, env *object.Environment, tail bool) object.Object {
	// A block that declares nothing binds nothing and needs no new scope.
	if blockDeclares(block) {
		env = object.NewEnclosedEnvironment(env)
		defer object.ReleaseEnvironment(env)
	}
	trailing := -1
	if tail && block.DeferredFrom == 0 && len(block.Statements) > 0 {
		if _, expression := block.Statements[len(block.Statements)-1].(*ast.ExpressionStatement); expression {
			trailing = len(block.Statements) - 1
		}
	}
	var result object.Object = NULL
	for i, statement := range block.Statements {
		// A function declared under a name that is already in scope hides
		// it from here to the end of the block, and not before
		// (docs/spec/10-syntax.md section 3): the rest of the block runs
		// in a scope of its own that holds the declaration. Bound in the
		// block's scope, the name was the new function in every function
		// the block had declared before it too, since each reads the
		// scope it was declared in when it runs: `a` that calls `pick`,
		// declared above a `pick` of the body, called that one where the
		// checker and the backends had read the package's.
		if hiding, hides := hidingScope(statement, env); hides {
			env = hiding
			defer object.ReleaseEnvironment(hiding)
		}
		result = eval(statement, env, i == trailing)
		if isAbrupt(result) {
			return result
		}
	}
	// A declaration, assignment or loop can produce an internal value for
	// the REPL. Only a tail expression supplies the block's Oak value.
	if len(block.Statements) > 0 {
		if _, expr := block.Statements[len(block.Statements)-1].(*ast.ExpressionStatement); !expr {
			return NULL
		}
	}
	return result
}

// hidingScope opens the scope of a function declared inside a body under
// a name that is in scope already, a function of the package or of a body
// around it, and reports whether the statement is such a declaration. A
// name that nothing holds yet is bound where the block is: no function
// declared before it could name it.
func hidingScope(statement ast.Statement, env *object.Environment) (*object.Environment, bool) {
	fn, declares := statement.(*ast.FunctionStatement)
	if !declares || fn.Name == nil || fn.Receiver != nil {
		return nil, false
	}
	if _, visible := env.Get(fn.Name.Value); !visible {
		return nil, false
	}
	return object.NewEnclosedEnvironment(env), true
}

func mapBooleans(val bool) *object.Boolean {
	if val {
		return TRUE
	}
	return FALSE
}

// lookupCached resolves an identifier through the location cached on its
// node (docs/notes/formal-methods-performance-2026-09.md, item 5): the
// scope distance and inline slot where the name was found last time,
// rechecked by name, so a hit is one walk of `hops` pointers and one
// string comparison instead of a search of every scope.
//
// This is the read of a name's value: an identifier that is evaluated
// goes through it, whatever it is evaluated for (an operand, an argument,
// the storage a field or an element is stored into, the operand of a
// borrow). So it is where a global that waits for its type gets its zero
// value (deferredZero): the caller is given the value, never the wait.
func lookupCached(node *ast.Identifier, env *object.Environment) (object.Object, bool) {
	value, ok := lookupBound(node, env)
	if !ok {
		return nil, false
	}
	return readBound(value), true
}

// lookupBound is the lookup itself, and gives what the name is bound to as
// it stands. A caller that does not read the value asks here: whether the
// name is bound at all, and what a store is about to replace.
func lookupBound(node *ast.Identifier, env *object.Environment) (object.Object, bool) {
	if cache := atomic.LoadUint32(&node.Cache); cache != 0 {
		if value, ok := env.At(int(cache>>16), int(cache&0xFFFF)-1, node.Value); ok {
			return value, true
		}
	}
	value, hops, slot, ok := env.Locate(node.Value)
	if ok && slot >= 0 && hops < 0xFFFF && slot < 0xFFFE {
		atomic.StoreUint32(&node.Cache, uint32(hops)<<16|uint32(slot+1))
	}
	return value, ok
}

// notTypeCached reports whether the identifier names no type. The answer
// is cached on the node with the type-declaration generation it was
// computed at, when every type lives in the root scope (so the answer
// does not depend on the asking scope); a declaration anywhere moves the
// generation and every cache is recomputed.
func notTypeCached(node *ast.Identifier, env *object.Environment) bool {
	generation := object.ADTGeneration()
	if atomic.LoadUint32(&node.NotType) == generation+1 {
		return true
	}
	if _, isType := env.GetADTType(node.Value); isType {
		return false
	}
	if env.TypesOnlyAtRoot() {
		atomic.StoreUint32(&node.NotType, generation+1)
	}
	return true
}

// lookupExists is lookupCached's answer to "is this name bound", for the
// declaration that may be an assignment.
func lookupExists(node *ast.Identifier, env *object.Environment) bool {
	_, ok := lookupBound(node, env)
	return ok
}

// assignCached updates an identifier's binding through the same cache.
func assignCached(node *ast.Identifier, env *object.Environment, val object.Object) bool {
	if cache := atomic.LoadUint32(&node.Cache); cache != 0 {
		if env.AssignAt(int(cache>>16), int(cache&0xFFFF)-1, node.Value, val) {
			return true
		}
	}
	return env.Assign(node.Value, val)
}

func evalIdentifier(node *ast.Identifier, env *object.Environment) object.Object {
	// A value position first selects its lexical binding, including a
	// quantifier binder whose spelling is also the name of a type.
	if value, found := lookupCached(node, env); found {
		observeGlobal(env, node.Value, value, false, node.Token)
		if nans := env.NaNs(); nans != nil && env.DerivedGlobal(node.Value) {
			// The global's value was computed from which NaN an
			// operation yielded: reading it observes that NaN, in the
			// reader's record (object.Environment.MarkDerivedGlobal).
			nans.ObserveGlobal(node.Value)
		}
		return value
	}
	if !notTypeCached(node, env) {
		return NULL
	}
	if builtin, found := getBuiltin(node.Value); found {
		return builtin
	}
	return newError("identifier not found: %s", node.Value)
}

// Built-in functions
// builtinTable is built once: the interpreter looks a builtin up on every
// identifier it cannot find in scope, and building the table of closures
// per lookup was a measurable share of the prover's enumeration.
var (
	builtinTable map[string]*object.Builtin
	builtinOnce  sync.Once
)

func getBuiltin(name string) (*object.Builtin, bool) {
	builtinOnce.Do(func() {
		builtinTable = make(map[string]*object.Builtin, len(builtinFunctions()))
		for name, fn := range builtinFunctions() {
			builtinTable[name] = &object.Builtin{Fn: fn}
		}
	})
	builtin, ok := builtinTable[name]
	return builtin, ok
}

// evalLayoutQuery answers size_of, align_of and offset_of from the layout
// numbers installed with the checker (object.Environment.SetCheckedTypes):
// one layout model for every lane, so the interpreter reads what a
// static_assert was decided with. It reports false for any other callee
// and for a query without an answer, which then reaches the builtin below.
func evalLayoutQuery(callee *ast.Identifier, env *object.Environment) (object.Object, bool) {
	switch callee.Value {
	case "size_of", "align_of", "offset_of":
		if value, answered := env.LayoutValue(callee.Token); answered {
			return &object.Integer{Value: int64(value)}, true
		}
	}
	return nil, false
}

func builtinFunctions() map[string]object.BuiltinFunction {
	return map[string]object.BuiltinFunction{
		// Layout introspection is answered before a call reaches here
		// (evalLayoutQuery). These remain for a program evaluated without
		// its checker, and for a type the layout model cannot place. Code
		// addresses exist only in a compiled backend.
		"size_of": func(args ...object.Object) object.Object {
			return newError("size_of has no answer in the interpreter: the layout model answers the queries of a checked program, for a type it can place")
		},
		"align_of": func(args ...object.Object) object.Object {
			return newError("align_of has no answer in the interpreter: the layout model answers the queries of a checked program, for a type it can place")
		},
		"offset_of": func(args ...object.Object) object.Object {
			return newError("offset_of has no answer in the interpreter: the layout model answers the queries of a checked program, for a type it can place")
		},
		"address_of": func(args ...object.Object) object.Object {
			return newError("address_of names a compiled code symbol; unavailable in the interpreter")
		},
		"static_assert": func(args ...object.Object) object.Object {
			return NULL
		},
		"assert": func(args ...object.Object) object.Object {
			// docs/spec/85-discipline.md section 5: assertions are always
			// checked, in every mode.
			if len(args) != 1 {
				return newError("assert expects exactly one Bool argument, got %d", len(args))
			}
			cond, ok := args[0].(*object.Boolean)
			if !ok {
				return newError("assert condition must be Bool, got %s", args[0].Type())
			}
			if !cond.Value {
				return newError("assertion failed")
			}
			return NULL
		},
		// assert_eq / assert_ne (docs/spec/85-discipline.md section 5): a
		// failure names both values, exactly as the compiled helper does.
		"assert_eq": func(args ...object.Object) object.Object {
			return evalAssertValues("assert_eq", true, args, "")
		},
		"assert_ne": func(args ...object.Object) object.Object {
			return evalAssertValues("assert_ne", false, args, "")
		},
		"is_valid_utf8": func(args ...object.Object) object.Object {
			// docs/spec/70-strings.md: validate bytes against the well-formed
			// UTF-8 sequences (Oak.Utf8Validity) before trusting them as text.
			if len(args) != 1 {
				return newError("is_valid_utf8 expects exactly one []u8 argument, got %d", len(args))
			}
			w, ok := elementWindow(args[0])
			if !ok {
				return newError("is_valid_utf8 requires a []u8 view, got %s", args[0].Type())
			}
			bytes, isBytes := w.bytes()
			if !isBytes {
				return newError("is_valid_utf8 requires byte elements")
			}
			_, valid := source.ValidateUTF8(string(bytes))
			return nativeBoolToBooleanObject(valid)
		},
		"volatile_zero": func(args ...object.Object) object.Object {
			if len(args) != 1 {
				return newError("volatile_zero expects exactly one writable span argument, got %d", len(args))
			}
			view, ok := args[0].(*object.View)
			if !ok || !view.Writable {
				return newError("volatile_zero requires a writable span, got %s", args[0].Type())
			}
			for i := 0; i < view.Len; i++ {
				view.Array.Elements[view.Start+i] = zeroObjectValue(view.Array.Elements[view.Start+i])
			}
			return NULL
		},
		"str_bytes": func(args ...object.Object) object.Object {
			// The bytes of a string as a read-only view
			// (docs/spec/70-strings.md): the same window the compiled
			// helper returns, over a copy the interpreter owns.
			if len(args) != 1 {
				return newError("str_bytes expects exactly one string argument, got %d", len(args))
			}
			text, ok := args[0].(*object.String)
			if !ok {
				return newError("str_bytes requires a string, got %s", args[0].Type())
			}
			elements := make([]object.Object, len(text.Value))
			for i := 0; i < len(text.Value); i++ {
				elements[i] = &object.Integer{Value: int64(text.Value[i])}
			}
			return &object.View{Array: &object.Array{Elements: elements}, Start: 0, Len: len(elements)}
		},
		"str_from_utf8": func(args ...object.Object) object.Object {
			// A string from a []u8 view: the compiled helper traps on
			// invalid UTF-8, the interpreter stops with an error.
			if len(args) != 1 {
				return newError("str_from_utf8 expects exactly one []u8 argument, got %d", len(args))
			}
			w, ok := elementWindow(args[0])
			if !ok {
				return newError("str_from_utf8 requires a []u8 view, got %s", args[0].Type())
			}
			bytes, isBytes := w.bytes()
			if !isBytes {
				return newError("str_from_utf8 requires byte elements")
			}
			if _, valid := source.ValidateUTF8(string(bytes)); !valid {
				return newError("str_from_utf8: the bytes are not valid UTF-8")
			}
			return &object.String{Value: string(bytes)}
		},
		"len": func(args ...object.Object) object.Object {
			if len(args) != 1 {
				return newError("wrong number of arguments. got=%d, want=1", len(args))
			}
			switch arg := args[0].(type) {
			case *object.Array:
				return &object.Integer{Value: int64(len(arg.Elements))}
			case *object.View:
				return &object.Integer{Value: int64(arg.Len)}
			case *object.String:
				return &object.Integer{Value: int64(len(arg.Value))}
			default:
				return newError("argument to `len` not supported, got %s", args[0].Type())
			}
		},
		"get": func(args ...object.Object) object.Object {
			if len(args) != 2 {
				return newError("wrong number of arguments. got=%d, want=2", len(args))
			}
			w, ok := elementWindow(args[0])
			if !ok {
				return newError("first argument to `get` must be array, got %s", args[0].Type())
			}
			idx, ok := args[1].(*object.Integer)
			if !ok {
				return newError("second argument to `get` must be integer, got %s", args[1].Type())
			}
			if idx.Value < 0 || int64(w.length) <= idx.Value {
				// Return None
				return makeOptionNone()
			}
			// Return Some(value)
			return makeOptionSome(w.get(int(idx.Value)))
		},
		"try_slice": func(args ...object.Object) object.Object {
			if len(args) != 3 {
				return newError("wrong number of arguments. got=%d, want=3", len(args))
			}
			arr, ok := args[0].(*object.Array)
			if !ok {
				return newError("first argument to `try_slice` must be array, got %s", args[0].Type())
			}
			start, ok := args[1].(*object.Integer)
			if !ok {
				return newError("second argument to `try_slice` must be integer, got %s", args[1].Type())
			}
			end, ok := args[2].(*object.Integer)
			if !ok {
				return newError("third argument to `try_slice` must be integer, got %s", args[2].Type())
			}
			if start.Value < 0 || end.Value < start.Value || int64(len(arr.Elements)) < end.Value {
				// Return None
				return makeOptionNone()
			}
			// Create slice
			slice := &object.Array{
				Elements: arr.Elements[start.Value:end.Value],
			}
			// Return Some(slice)
			return makeOptionSome(slice)
		},
	}
}

// evalPrimitiveConstructor evaluates primitive type constructors like u32(x), u64(y)
// These are widening conversions that are total and non-failing
// fieldTypeNames are the names of types that the fields of a record type
// hold where the type is evaluated as it stands (evalRecordLiteral).
var fieldTypeNames = map[string]bool{
	"i8": true, "i16": true, "i32": true, "i64": true,
	"u8": true, "u16": true, "u32": true, "u64": true, "u128": true,
	"string": true, "Bool": true, "byte": true, "()": true,
}

// isPrimitiveConstructorType reports whether typeName constructs a primitive
// value (fixed-width integers, platform types, byte/rune aliases, floats).
func isPrimitiveConstructorType(typeName string) bool {
	switch typeName {
	case "u8", "u16", "u32", "u64", "u128",
		"i8", "i16", "i32", "i64",
		"int", "uint", "ptr", "uptr",
		"byte", "rune", "f32", "f64":
		return true
	}
	return false
}

func evalPrimitiveConstructor(typeName string, args []ast.Expression, env *object.Environment) object.Object {
	// Check if it's a primitive type name (including aliases and platform types)
	if !isPrimitiveConstructorType(typeName) {
		return nil // Not a primitive constructor
	}

	// Constructors take exactly one argument
	if len(args) != 1 {
		return newError("primitive constructor %s expects 1 argument, got %d", typeName, len(args))
	}

	// Evaluate the argument
	arg := Eval(args[0], env)
	if isAbrupt(arg) {
		return arg
	}
	if typechecker.IsFloatName(typeName) {
		return evalFloatConstructor(typeName, arg, env)
	}
	if typeName == "u128" {
		// Widening from an unsigned type or a literal: the checker admits
		// only those, so the stored bits are the low half.
		if wide, ok := asU128(arg); ok {
			return wide
		}
		return newError("primitive constructor u128 requires an unsigned integer argument, got %s", arg.Type())
	}

	// Get the integer value
	switch v := arg.(type) {
	case *object.Integer:
		return v
	case *object.U128:
		return newError("primitive constructor %s cannot widen a u128; narrow explicitly with %s_trunc_u128, %s_saturating_u128, or %s_checked_u128", typeName, typeName, typeName, typeName)
	default:
		return newError("primitive constructor %s requires an integer argument, got %s", typeName, arg.Type())
	}
}

func evalPrefixExpression(operator string, right object.Object) object.Object {
	switch operator {
	case "!":
		return evalBangOperatorExpression(right)
	case "-":
		return evalMinusPrefixOperatorExpression(right)
	case "^":
		// Bitwise complement (Go-style unary ^), unsigned semantics.
		if integer, isInt := right.(*object.Integer); isInt {
			return &object.Integer{Value: int64(^uint64(integer.Value))}
		}
		if wide, isWide := right.(*object.U128); isWide {
			return &object.U128{Hi: ^wide.Hi, Lo: ^wide.Lo}
		}
		return newError("unknown operator: ^%s", right.Type())
	default:
		return newError("unknown operator: %s%s", operator, right.Type())
	}
}

func evalBangOperatorExpression(right object.Object) object.Object {
	switch right {
	case TRUE:
		return FALSE
	case FALSE:
		return TRUE
	case NULL:
		return TRUE
	default:
		return FALSE
	}
}

// evalUnsignedInfix evaluates division, modulo, shifts, and ordering in the
// unsigned width the checker recorded for the operator, so u64 values above
// 2^63 divide and compare as the compiled code does; it returns nil when the
// operator or the recorded width does not call for it.
func evalUnsignedInfix(operator string, l, r *object.Integer, width string) object.Object {
	switch operator {
	case "/", "%", "<", ">", "<=", ">=", "<<", ">>":
	default:
		return nil
	}
	if len(width) == 0 || width[0] != 'u' {
		return nil
	}
	bits, ok := primitiveWidthBits(width)
	if !ok {
		return nil
	}
	a, b := uint64(l.Value)&widthMask(bits), uint64(r.Value)&widthMask(bits)
	switch operator {
	case "<<", ">>":
		// The count retains its own checked value. Narrowing it to the
		// left operand's width before testing would hide oversized counts.
		count := uint64(r.Value)
		if count >= uint64(bits) {
			return newError("shift count out of range: %d", count)
		}
		if operator == "<<" {
			return &object.Integer{Value: int64((a << count) & widthMask(bits))}
		}
		return &object.Integer{Value: int64(a >> count)}
	case "/":
		if b == 0 {
			return newError("division by zero")
		}
		return &object.Integer{Value: int64(a / b)}
	case "%":
		if b == 0 {
			return newError("modulo by zero")
		}
		return &object.Integer{Value: int64(a % b)}
	case "<":
		return nativeBoolToBooleanObject(a < b)
	case ">":
		return nativeBoolToBooleanObject(a > b)
	case "<=":
		return nativeBoolToBooleanObject(a <= b)
	default:
		return nativeBoolToBooleanObject(a >= b)
	}
}

// shiftCountTrap traps a shift whose count reaches the operand width the
// checker recorded for the operator, as the compiled helpers do
// (`oak_shl_u8` traps on a count of 8; docs/spec/10-syntax.md section 3b).
// The untyped evaluator otherwise trapped only at 64, so a u8 shift by 8
// that traps when compiled evaluated to a value here, and the prover's
// exhaustive rung, which runs this evaluator, decided a theorem the program
// refutes by trapping.
func shiftCountTrap(operator string, count *object.Integer, width string) object.Object {
	if operator != "<<" && operator != ">>" {
		return nil
	}
	bits, ok := primitiveWidthBits(width)
	if !ok {
		return nil
	}
	if count.Value < 0 || uint64(count.Value) >= uint64(bits) {
		return newError("shift count out of range: %d (operand width %d)", count.Value, bits)
	}
	return nil
}

// wrapToWidth folds an integer result into the fixed width the checker
// recorded for this operator token (docs/spec/20-types.md section 11.1):
// unsigned by masking, signed by masking and sign extension. Without a
// record, or without an oracle, the value stays as computed.
func wrapToWidth(result object.Object, width string) object.Object {
	integer, isInt := result.(*object.Integer)
	if !isInt {
		return result
	}
	if len(width) < 2 {
		return result
	}
	bits, ok := primitiveWidthBits(width)
	if !ok {
		return result
	}
	pattern := uint64(integer.Value) & widthMask(bits)
	if width[0] == 'i' {
		return smallInt(signExtend(pattern, bits))
	}
	return smallInt(int64(pattern))
}

func primitiveWidthBits(width string) (uint, bool) {
	switch width {
	case "u8", "i8":
		return 8, true
	case "u16", "i16":
		return 16, true
	case "u32", "i32":
		return 32, true
	case "u64", "i64":
		return 64, true
	}
	return 0, false
}

func evalMinusPrefixOperatorExpression(right object.Object) object.Object {
	if f, isFloat := right.(*object.Float); isFloat {
		// Sign-bit flip, including of NaN and zero (docs/spec/20-types.md
		// section 11.3.5).
		return &object.Float{Value: -f.Value, Bits: f.Bits}
	}
	if some, isSome := right.(object.SomeNaN); isSome {
		return negateSomeNaN(some)
	}
	if wide, isWide := right.(*object.U128); isWide {
		// Total negation mod 2^128 (docs/spec/20-types.md section 11.1).
		return evalU128Infix("-", &object.U128{}, wide)
	}
	if right.Type() != object.INTEGER_OBJ {
		return newError("unknown operator: -%s", right.Type())
	}

	value := right.(*object.Integer).Value
	return &object.Integer{Value: -value}
}

func evalInfixExpression(operator string, left, right object.Object, tok token.Token, env *object.Environment) object.Object {
	// A u128 operand: the other side is a u128 too, or the literal the
	// checker typed as one (evaluator/u128.go).
	if wide, isWide := left.(*object.U128); isWide {
		if other, ok := asU128(right); ok {
			return evalU128Infix(operator, wide, other)
		}
	} else if wide, isWide := right.(*object.U128); isWide {
		if other, ok := asU128(left); ok {
			return evalU128Infix(operator, other, wide)
		}
	}
	switch {
	case left.Type() == object.INTEGER_OBJ && right.Type() == object.INTEGER_OBJ:
		l, r := left.(*object.Integer), right.(*object.Integer)
		width, _ := env.ArithmeticWidth(tok)
		// A value may widen implicitly on assignment or parameter binding.
		// Use the operation's checked width even when both incoming carriers
		// still contain only the low word.
		if width == "u128" {
			return evalU128Infix(operator, &object.U128{Lo: uint64(l.Value)}, &object.U128{Lo: uint64(r.Value)})
		}
		if unsigned := evalUnsignedInfix(operator, l, r, width); unsigned != nil {
			return unsigned
		}
		if trap := shiftCountTrap(operator, r, width); trap != nil {
			return trap
		}
		return wrapToWidth(evalIntegerInfixExpression(operator, l.Value, r.Value), width)
	case left.Type() == object.FLOAT_OBJ && right.Type() == object.FLOAT_OBJ:
		// Before the identity fallbacks below: float equality is IEEE
		// (NaN != NaN, +0.0 == -0.0), never object identity.
		// Either operand may be an operation's NaN (nan_observation.go).
		return evalFloatInfix(operator, left, right, env)
	case left.Type() == object.STRING_OBJ && right.Type() == object.STRING_OBJ:
		return evalStringInfixExpression(operator, left, right)
	case operator == "==":
		return nativeBoolToBooleanObject(valuesEqual(left, right))
	case operator == "!=":
		return nativeBoolToBooleanObject(!valuesEqual(left, right))
	case left.Type() != right.Type():
		return newError("type mismatch: %s %s %s", left.Type(), operator, right.Type())
	default:
		return newError("unknown operator: %s %s %s", left.Type(), operator, right.Type())
	}
}

func evalIntegerInfixExpression(operator string, leftVal, rightVal int64) object.Object {
	switch operator {
	case "+":
		return smallInt(leftVal + rightVal)
	case "-":
		return smallInt(leftVal - rightVal)
	case "*":
		return smallInt(leftVal * rightVal)
	case "/":
		if rightVal == 0 {
			return newError("division by zero")
		}
		return smallInt(leftVal / rightVal)
	case "%":
		if rightVal == 0 {
			return newError("modulo by zero")
		}
		return smallInt(leftVal % rightVal)
	case "&":
		return smallInt(int64(uint64(leftVal) & uint64(rightVal)))
	case "|":
		return smallInt(int64(uint64(leftVal) | uint64(rightVal)))
	case "^":
		return smallInt(int64(uint64(leftVal) ^ uint64(rightVal)))
	case "<<":
		// The checker bounds constant counts per operand width; the
		// evaluator's untyped integers enforce the 64-bit ceiling
		// (the compiled backend traps at the operand width).
		if rightVal < 0 || rightVal >= 64 {
			return newError("shift count out of range: %d", rightVal)
		}
		return smallInt(int64(uint64(leftVal) << uint64(rightVal)))
	case ">>":
		if rightVal < 0 || rightVal >= 64 {
			return newError("shift count out of range: %d", rightVal)
		}
		return smallInt(int64(uint64(leftVal) >> uint64(rightVal)))
	case "<":
		return nativeBoolToBooleanObject(leftVal < rightVal)
	case ">":
		return nativeBoolToBooleanObject(leftVal > rightVal)
	case "<=":
		return nativeBoolToBooleanObject(leftVal <= rightVal)
	case ">=":
		return nativeBoolToBooleanObject(leftVal >= rightVal)
	case "==":
		return nativeBoolToBooleanObject(leftVal == rightVal)
	case "!=":
		return nativeBoolToBooleanObject(leftVal != rightVal)
	default:
		return newError("unknown operator: %s %s %s", object.INTEGER_OBJ, operator, object.INTEGER_OBJ)
	}
}

func evalStringInfixExpression(operator string, left, right object.Object) object.Object {
	leftVal := left.(*object.String).Value
	rightVal := right.(*object.String).Value
	switch operator {
	case "+":
		return &object.String{Value: leftVal + rightVal}
	case "==":
		// Strings compare by their bytes (docs/spec/30-adts-patterns.md
		// section 14, docs/spec/70-strings.md), as the compiled
		// oak_eq_string does. Before this the interpreter had no `==` on
		// two strings, though it compared a string inside a record.
		return nativeBoolToBooleanObject(leftVal == rightVal)
	case "!=":
		return nativeBoolToBooleanObject(leftVal != rightVal)
	}
	return newError("unknown operator: %s %s %s", left.Type(), operator, right.Type())
}

// Bool is the interpreter's Boolean for a Go bool: the shared TRUE and
// FALSE values that `!`, conditionals, and matches recognize. The prover
// builds its Bool domains from it (docs/spec/125-verification.md).
func Bool(input bool) object.Object {
	return nativeBoolToBooleanObject(input)
}

// valuesEqual is `==` on values the integer, float, and string cases do not
// cover: Booleans by value, sum-type values by type, variant, and payload,
// records field by field, owned arrays element by element — the equality
// the compiled program computes (docs/spec/30-adts-patterns.md). Anything
// else compares by identity, as functions and cells do.
func valuesEqual(left, right object.Object) bool {
	switch l := left.(type) {
	case *object.Boolean:
		r, ok := right.(*object.Boolean)
		return ok && l.Value == r.Value
	case *object.Integer:
		switch r := right.(type) {
		case *object.Integer:
			return l.Value == r.Value
		case *object.U128:
			return r.Hi == 0 && r.Lo == uint64(l.Value)
		}
		return false
	case *object.U128:
		r, ok := asU128(right)
		return ok && l.Equal(r)
	case *object.Float:
		r, ok := right.(*object.Float)
		return ok && l.Value == r.Value
	case object.SomeNaN:
		// IEEE equality, field by field: a NaN equals nothing, whichever
		// NaN it is (nan_observation.go, useAggregateEqual). A Float on
		// the left beside one is not equal either, by the case above.
		return false
	case *object.String:
		r, ok := right.(*object.String)
		return ok && l.Value == r.Value
	case *object.ADTValue:
		r, ok := right.(*object.ADTValue)
		if !ok || l.TypeName != r.TypeName || l.Variant != r.Variant {
			return false
		}
		if l.Value == nil || r.Value == nil {
			return l.Value == nil && r.Value == nil
		}
		return valuesEqual(l.Value, r.Value)
	case *object.Record:
		r, ok := right.(*object.Record)
		if !ok || len(l.Fields) != len(r.Fields) {
			return false
		}
		for name, value := range l.Fields {
			other, found := r.Fields[name]
			if !found || !valuesEqual(value, other) {
				return false
			}
		}
		return true
	case *object.Array:
		r, ok := right.(*object.Array)
		if !ok || len(l.Elements) != len(r.Elements) {
			return false
		}
		for i := range l.Elements {
			if !valuesEqual(l.Elements[i], r.Elements[i]) {
				return false
			}
		}
		return true
	}
	return left == right
}

func nativeBoolToBooleanObject(input bool) *object.Boolean {
	if input {
		return TRUE
	}
	return FALSE
}

func isTruthy(obj object.Object) bool {
	switch obj {
	case NULL:
		return false
	case TRUE:
		return true
	case FALSE:
		return false
	default:
		return true
	}
}

// Capture each argument as it is evaluated. Evaluating a later argument
// can mutate the storage that an earlier aggregate expression read.
func evalExpressions(exps []ast.Expression, env *object.Environment) []object.Object {
	result := make([]object.Object, len(exps))
	for i, e := range exps {
		evaluated := Eval(e, env)
		if isAbrupt(evaluated) {
			return []object.Object{evaluated}
		}
		result[i] = copyValue(evaluated)
	}
	return result
}

// ApplyNoCopy calls a function value with evaluated arguments directly,
// without snapshotting aggregates. Callers must guarantee that fn does not
// mutate any aggregate in args that the caller retains (e.g. read-only
// protocol guards and invariant predicates).
func ApplyNoCopy(fn object.Object, args []object.Object) object.Object {
	return applyFunction(fn, args, object.Evaluation{})
}

// ApplyNoCopyCapture runs fn(args...) without snapshotting aggregates and,
// before releasing fn's scope, reads the named local binding from fn's frame.
// Used by the protocol explorer to receive a transition's updated local record
// without a redundant write-back copy through the span.
func ApplyNoCopyCapture(fnObj object.Object, args []object.Object, localName string) (object.Object, object.Object) {
	return applyNoCopyCapture(fnObj, args, localName, object.Evaluation{})
}

func applyNoCopyCapture(fnObj object.Object, args []object.Object, localName string, evaluation object.Evaluation) (object.Object, object.Object) {
	fn, ok := fnObj.(*object.Function)
	if !ok {
		return applyFunction(fnObj, args, evaluation), nil
	}
	if realization, selected := selectRealization(fn); selected {
		return applyNoCopyCapture(realization, args, localName, evaluation)
	}
	fixed := len(fn.Parameters)
	if fn.Variadic {
		fixed--
	}
	if len(args) < fixed || !fn.Variadic && len(args) != fixed {
		return newError("function expects %d fixed arguments, got %d", fixed, len(args)), nil
	}
	extendedEnv := extendFunctionEnv(fn, args, evaluation)
	var result object.Object = NULL
	for _, stmt := range fn.Body.Statements {
		result = Eval(stmt, extendedEnv)
		if isAbrupt(result) {
			break
		}
	}
	if len(fn.Body.Statements) > 0 && !isAbrupt(result) {
		if _, isExpr := fn.Body.Statements[len(fn.Body.Statements)-1].(*ast.ExpressionStatement); !isExpr {
			result = NULL
		}
	}
	// The name is read here, as lookupCached reads one: the callee's own
	// local where it has one, which is what a caller asks for.
	captured, _ := extendedEnv.Get(localName)
	captured = readBound(captured)
	object.ReleaseEnvironment(extendedEnv)
	return unwrapReturnValue(result), captured
}

// smallInts caches immutable Integer objects for [0, 256) to avoid heap
// allocations on hot interpreter paths (loop counters, u8/u32 indices).
var smallInts = func() [256]object.Integer {
	var table [256]object.Integer
	for i := range table {
		table[i].Value = int64(i)
	}
	return table
}()

func smallInt(v int64) *object.Integer {
	if uint64(v) < uint64(len(smallInts)) {
		return &smallInts[v]
	}
	return &object.Integer{Value: v}
}

// Apply calls a function value with evaluated arguments: the entry point
// the prover uses to run a theorem over concrete inputs
// (docs/spec/125-verification.md). Aggregates pass by value as in a call.
func Apply(fn object.Object, args []object.Object) object.Object {
	return applyFunction(fn, snapshotArguments(args), object.Evaluation{})
}

// snapshotArguments copies the aggregates among a direct caller's
// arguments. The caller retains its argument slice and values; scalar-only
// calls can reuse the slice because their snapshots are identical.
func snapshotArguments(args []object.Object) []object.Object {
	var snapshots []object.Object
	for i, arg := range args {
		if snapshot := copyValue(arg); isCopy(snapshot, arg) {
			if snapshots == nil {
				snapshots = append([]object.Object(nil), args...)
			}
			snapshots[i] = snapshot
		}
	}
	if snapshots != nil {
		return snapshots
	}
	return args
}

// tailCall is a call in tail position that has been decided and not yet
// made: the Oak function, its evaluated arguments, and what the scope the
// call was written in carries of its evaluation. Only eval makes one, only
// for a node in tail position, and only applyFunction, which asked for that
// position, receives it; it is never an Oak value.
type tailCall struct {
	function   *object.Function
	args       []object.Object
	evaluation object.Evaluation
}

func (*tailCall) Type() object.ObjectType { return "TAIL_CALL" }
func (*tailCall) Inspect() string         { return "tail call" }

// call applies function to args, or, in tail position (eval), hands the call
// of an Oak function back to the applyFunction that is running the body.
func call(function object.Object, args []object.Object, evaluation object.Evaluation, tail bool) object.Object {
	if tail {
		if callee, isFunction := function.(*object.Function); isFunction {
			return &tailCall{function: callee, args: args, evaluation: evaluation}
		}
	}
	return applyFunction(function, args, evaluation)
}

// applyFunction calls fn with args. evaluation is the caller's: its memory
// observer, which the callee's scope reports to, and its record of
// operation NaNs.
//
// A tail call costs no frame (docs/spec/85-discipline.md section 2). The
// body is evaluated in tail position; when its last action is a call to an
// Oak function, the body hands that call back instead of making it, its
// scopes are released, and the loop here runs the callee in their place,
// in the evaluation of the scope the call was written in. Self recursion,
// a cycle through several functions, a method and a call through a
// function value are all the same to it. The arguments were evaluated in
// the caller's scopes before those were released, and an interpreted value
// never points into a scope: a view holds its array, and a function value
// keeps the scope it closed over out of the pool
// (object.ReleaseEnvironment).
func applyFunction(fn object.Object, args []object.Object, evaluation object.Evaluation) object.Object {
	switch fn := fn.(type) {
	case *object.Function:
		// Under a session's Control (object.Control) this call takes one
		// of the frames the session admits and keeps it until it returns,
		// whatever chain of tail calls runs in it: the bound is on the
		// interpreter's stack, which a tail call does not use. And each
		// body is a point where the evaluation can be asked to stop, so
		// a tail recursion without an end stops as a loop does.
		control := fn.Env.Control()
		if control != nil {
			if !control.Enter() {
				return newError("%s", recursionMessage(control.MaxDepth))
			}
			defer control.Leave()
		}
		for {
			if control.Interrupted() {
				return newError(interruptedMessage)
			}
			if realization, selected := selectRealization(fn); selected {
				return applyFunction(realization, args, evaluation)
			}
			fixed := len(fn.Parameters)
			if fn.Variadic {
				fixed--
			}
			if len(args) < fixed || !fn.Variadic && len(args) != fixed {
				return newError("function expects %d fixed arguments, got %d", fixed, len(args))
			}
			extendedEnv := extendFunctionEnv(fn, args, evaluation)
			evaluated := eval(fn.Body, extendedEnv, true)
			object.ReleaseEnvironment(extendedEnv)
			next, pending := evaluated.(*tailCall)
			if !pending {
				return unwrapReturnValue(evaluated)
			}
			fn, args, evaluation = next.function, next.args, next.evaluation
		}
	case *object.Builtin:
		return fn.Fn(args...)
	case *object.FieldAccessor:
		if len(args) != 1 {
			return newError("field accessor .%s expects exactly one argument", fn.Field)
		}
		record, ok := args[0].(*object.Record)
		if !ok {
			return newError("field accessor .%s requires a record, got %s", fn.Field, args[0].Type())
		}
		value, found := record.Fields[fn.Field]
		if !found {
			return newError("field '%s' not found in record", fn.Field)
		}
		return value
	default:
		return newError("not a function: %s", fn.Type())
	}
}

// A session holds a Control over what it evaluates (object.Control). The
// evaluation can be asked to stop: a loop asks before each iteration, a
// call before each body it runs, a tail call's included, and a quantifier
// before each assignment, so that a loop or a tail recursion without an end
// and an enumeration of a wide domain stop. And calls nest only so deep: a
// call that is not in tail position runs on the interpreter's own stack
// (applyFunction), and the calls in progress there are bounded. Both end
// the evaluation with an error like any other, and it unwinds.
const interruptedMessage = "interrupted"

func recursionMessage(depth int) string {
	return fmt.Sprintf("recursion is more than %d calls deep, not counting the calls in tail position, which take no stack", depth)
}

func extendFunctionEnv(fn *object.Function, args []object.Object, evaluation object.Evaluation) *object.Environment {
	env := object.NewEnclosedEnvironment(fn.Env)
	env.SetEvaluation(evaluation)

	fixed := len(fn.Parameters)
	if fn.Variadic && fixed > 0 {
		fixed--
	}
	for i := 0; i < fixed && i < len(args); i++ {
		env.Set(fn.Parameters[i].Value, args[i])
	}
	if fn.Variadic && len(fn.Parameters) != 0 {
		// The caller's immutable tail view holds the evaluated snapshots.
		tail := append([]object.Object(nil), args[min(fixed, len(args)):]...)
		env.Set(fn.Parameters[fixed].Value, &object.Array{Elements: tail})
	}
	return env
}

func unwrapReturnValue(obj object.Object) object.Object {
	if returnValue, ok := obj.(*object.ReturnValue); ok {
		return returnValue.Value
	}
	return obj
}

// evalMatchExpression evaluates the body of the first arm whose pattern
// matches. The arm's body is in tail position when the match is (eval).
func evalMatchExpression(scrutinee object.Object, arms []*ast.MatchArm, env *object.Environment, tail bool) object.Object {
	for _, arm := range arms {
		if matchesPattern(scrutinee, arm.Pattern) {
			// The arm's bindings live in their own scope; an arm that binds
			// nothing evaluates in the enclosing one.
			if !patternBinds(arm.Pattern) {
				return eval(arm.Body, env, tail)
			}
			matchEnv := object.NewEnclosedEnvironment(env)
			bindPattern(scrutinee, arm.Pattern, matchEnv)
			result := eval(arm.Body, matchEnv, tail)
			object.ReleaseEnvironment(matchEnv)
			return result
		}
	}
	return newError("non-exhaustive pattern match")
}

func matchesPattern(obj object.Object, pattern ast.Pattern) bool {
	switch p := pattern.(type) {
	case *ast.WildcardPattern:
		return true
	case *ast.BindingPattern:
		return true
	case *ast.LiteralPattern:
		return matchesLiteral(obj, p.Value)
	case *ast.VariantPattern:
		return matchesVariant(obj, p)
	default:
		return false
	}
}

func matchesLiteral(obj object.Object, literal ast.Expression) bool {
	switch lit := literal.(type) {
	case *ast.IntegerLiteral:
		switch n := obj.(type) {
		case *object.Integer:
			return n.Value == lit.Value
		case *object.U128:
			// Source integer literals cover at most the low 64 bits.
			return n.Hi == 0 && n.Lo == lit.Magnitude()
		}
	case *ast.Boolean:
		if boolObj, ok := obj.(*object.Boolean); ok {
			return boolObj.Value == lit.Value
		}
	case *ast.StringLiteral:
		if strObj, ok := obj.(*object.String); ok {
			return strObj.Value == lit.Value
		}
	}
	return false
}

func matchesVariant(obj object.Object, pattern *ast.VariantPattern) bool {
	adtVal, ok := obj.(*object.ADTValue)
	if !ok {
		return false
	}

	// Simple variant name matching without allocating "."+patternName.
	patternName := pattern.Variant.Value
	if adtVal.Variant == patternName || (len(adtVal.Variant) == len(patternName)+1 && adtVal.Variant[0] == '.' && adtVal.Variant[1:] == patternName) {
		if pattern.Payload != nil {
			// Match payload
			return matchesPattern(adtVal.Value, pattern.Payload)
		}
		return true
	}

	return false
}

func bindPattern(obj object.Object, pattern ast.Pattern, env *object.Environment) {
	switch p := pattern.(type) {
	case *ast.BindingPattern:
		env.Set(p.Name.Value, copyValue(obj))
	case *ast.VariantPattern:
		if p.Payload != nil {
			if adtVal, ok := obj.(*object.ADTValue); ok && adtVal.Value != nil {
				bindPattern(adtVal.Value, p.Payload, env)
			}
		}
	}
}

// An expression can contain a block that leaves its source loop. Propagate
// that control result through enclosing operands without reading it as data.
func isAbrupt(obj object.Object) bool {
	switch obj.(type) {
	case *object.Error, *object.BreakSignal, *object.ReturnValue:
		return true
	default:
		return false
	}
}

func newError(format string, a ...interface{}) *object.Error {
	return &object.Error{Message: fmt.Sprintf(format, a...)}
}

// Helper functions for Option[T] values
// Since we don't have full generic support yet, we create Option values dynamically
func makeOptionNone() *object.ADTValue {
	return &object.ADTValue{
		TypeName: "Option",
		Variant:  "None",
		Value:    nil,
	}
}

func makeOptionSome(value object.Object) *object.ADTValue {
	return &object.ADTValue{
		TypeName: "Option",
		Variant:  "Some",
		Value:    value,
	}
}

// NewConstantEnvironment installs only constructors whose predicates can run
// in a static initializer. Dynamic predicates remain available in ordinary
// execution, where the complete program and its effects are present.
func NewConstantEnvironment(program *ast.Program, tc *typechecker.TypeChecker) *object.Environment {
	env := object.NewEnvironment()
	if tc != nil {
		env.SetCheckedTypes(tc)
		if len(tc.Refinements()) != 0 {
			bindRefinements(program, env, tc.IsConstantPredicate)
		}
	}
	return env
}

// BindTypes tells env every type the program declares at its top level,
// before any statement of the program is evaluated. The checker resolves a
// package's types before it checks an initializer, so a program may
// declare storage above the type it is of:
//
//	x: Color
//	Color: type = | Red | Green
//
// The interpreter learns a type where its declaration is evaluated, and
// until it has, the storage has no zero value (evaluator/zero.go). So a
// load that evaluates a package's statements itself calls this first, as
// evalProgram does; it may then evaluate the type declarations again where
// they stand, which changes nothing.
//
// The order is free because a type declaration reads no value of the
// program and no other type: it registers the type's shape as it is
// written, and a refinement binds the function that constructs it, whose
// predicate runs when a value is constructed (evalADTType).
// TestATypeDeclarationReadsNoValueOfTheProgram holds that.
func BindTypes(program *ast.Program, env *object.Environment) {
	if program == nil {
		return
	}
	for _, stmt := range program.Statements {
		if decl, isType := stmt.(*ast.ADTType); isType && decl.Name != nil {
			evalADTType(decl, env)
		}
	}
}

// bindRefinements binds the refinements of the program that admit takes,
// for an environment that evaluates static initializers and nothing else
// (NewConstantEnvironment).
func bindRefinements(program *ast.Program, env *object.Environment, admit func(ast.Expression) bool) {
	for _, stmt := range program.Statements {
		if decl, ok := stmt.(*ast.ADTType); ok && decl.Refinement != nil && (admit == nil || admit(decl.Refinement)) {
			evalADTType(decl, env)
		}
	}
}

// Evaluate ADT type definition
func evalADTType(adt *ast.ADTType, env *object.Environment) object.Object {
	// A refinement declaration binds its name to the checked construction:
	// assert the predicate over the value, then return the value
	// (typechecker/refinements.go, docs/spec/20-types.md section 12).
	if adt.Refinement != nil {
		value := &ast.Identifier{Token: adt.Name.Token, Value: "value"}
		check := &ast.InvocationExpression{Token: adt.Name.Token,
			Function:  &ast.Identifier{Token: adt.Name.Token, Value: "assert"},
			Arguments: []ast.Expression{adt.Refinement}, CheckedBinding: ast.CallIntrinsic}
		body := &ast.BlockStatement{Token: adt.Name.Token, Statements: []ast.Statement{
			&ast.ExpressionStatement{Token: adt.Name.Token, Expression: check},
			&ast.ExpressionStatement{Token: adt.Name.Token, Expression: value},
		}}
		env.MarkCaptured()
		env.Set(adt.Name.Value, &object.Function{Parameters: []*ast.Identifier{value}, Body: body, Env: env})
		if len(adt.Variants) == 1 && adt.Variants[0].Payload != nil {
			env.SetRefinementBase(adt.Name.Value, adt.Variants[0].Payload)
		}
		return NULL
	}
	adtType := &object.ADTType{
		Name:     adt.Name.Value,
		Variants: []*object.ADTVariantDef{},
	}
	// A generic sum keeps its parameter names, so the zero value of an
	// instantiation can bind a payload that is a parameter
	// (evaluator/zero.go).
	for _, param := range adt.TypeParams {
		if param != nil && param.Name != nil {
			adtType.TypeParams = append(adtType.TypeParams, param.Name.Value)
		}
	}

	for _, variant := range adt.Variants {
		variantDef := &object.ADTVariantDef{
			Name: variant.Name.Value,
		}

		if variant.Payload != nil {
			variantDef.PayloadType = variant.Payload
			if ident, ok := variant.Payload.(*ast.Identifier); ok {
				variantDef.Payload = ident.Value
			}
		}
		// The result a constructor states says which argument of an
		// instance each parameter takes in its payload, and the zero
		// value of an instance is built from it (evaluator/zero.go).
		variantDef.ResultIndices = typechecker.ConstructorResultIndices(variant.Result)

		if variant.Literal != nil {
			// Check if this is a record type definition (record literal in type context)
			// In that case, the literal contains type annotations, not values
			if recordLit, ok := variant.Literal.(*ast.RecordLiteral); ok {
				// This is a record type definition: { field: Type, ... }
				// Don't evaluate the field expressions as values - they're type annotations
				// Just store a marker that this is a record type
				variantDef.Literal = &object.Record{Fields: make(map[string]object.Object)}
				// Retain the field structure for zero-value construction;
				// generic records keep their parameter names for
				// instantiation (evaluator/zero.go).
				env.SetRecordDecl(adt.Name.Value, recordLit)
				if len(adt.TypeParams) > 0 {
					params := make([]string, 0, len(adt.TypeParams))
					for _, param := range adt.TypeParams {
						if param != nil && param.Name != nil {
							params = append(params, param.Name.Value)
						}
					}
					env.SetRecordTemplate(adt.Name.Value, params, recordLit)
				}
			} else if operands, composed := variant.Literal.(*ast.InfixExpression); composed && operands.Operator == "&" {
				// A composition, `Wide: type = Narrow & { z: u32 }`, is
				// a record type of the fields of its operands
				// (docs/spec/40-records.md section 10). The operands are
				// types and are kept as they are written: nothing of
				// them is evaluated as a value, and the zero value of
				// storage declared at the type is made from them when it
				// is asked for, whatever order the types are declared in
				// (evaluator/zero.go).
				variantDef.Literal = &composition{operands: operands}
			} else {
				// Regular literal (for ADT variants with literal tags)
				variantDef.Literal = Eval(variant.Literal, env)
			}
		}

		adtType.Variants = append(adtType.Variants, variantDef)
	}

	env.SetADTType(adt.Name.Value, adtType)
	return NULL
}

// Evaluate function statement (top-level function or method)
func evalFunctionStatement(fn *ast.FunctionStatement, env *object.Environment) object.Object {
	// A kernel with lanes, threadgroup memory, or barriers runs in its host
	// form (docs/spec/56-kernels.md section 2a), the same rewrite the C
	// backend applies, so the interpreter and the C agree lane for lane.
	if fn.Kernel {
		if host, err := hostform.Rewrite(fn); err == nil && host != nil {
			fn = host
		}
	}
	// Convert FunctionParameters to Identifiers
	params := make([]*ast.Identifier, 0, len(fn.Parameters)+1)
	if fn.Receiver != nil {
		params = append(params, fn.Receiver.Name)
	}
	for _, param := range fn.Parameters {
		params = append(params, param.Name)
	}

	env.MarkCaptured()
	function := &object.Function{
		Parameters: params,
		Body:       &ast.BlockStatement{Statements: []ast.Statement{&ast.ExpressionStatement{Expression: fn.Body}}},
		Env:        env,
		Variadic:   len(fn.Parameters) > 0 && fn.Parameters[len(fn.Parameters)-1].Variadic,
		Dispatch:   fn.Dispatch,
		Abstract:   fn.Body == nil,
	}

	// If this is a method (has a receiver), store it with a special key: TypeName::methodName
	if fn.Receiver != nil {
		receiverType := fn.Receiver.Type
		if receiverTypeIdent, ok := receiverType.(*ast.Identifier); ok {
			methodKey := fmt.Sprintf("%s::%s", receiverTypeIdent.Value, fn.Name.Value)
			env.Set(methodKey, function)
		}
	} else {
		env.Set(fn.Name.Value, function)
	}
	return function
}

// evalMethodCall evaluates a method call: recv.method(args)
func evalMethodCall(recvExpr ast.Expression, methodName, methodKey string, args []ast.Expression, env *object.Environment, tail bool) object.Object {
	// Evaluate receiver
	recv := Eval(recvExpr, env)
	if isAbrupt(recv) {
		return recv
	}

	// Checked calls carry the exact receiver-qualified binding. The bare
	// interpreter can also dispatch a sum value by its nominal type.
	if methodKey == "" {
		value, ok := recv.(*object.ADTValue)
		if !ok {
			return newError("cannot resolve method %s on receiver %s", methodName, recv.Type())
		}
		methodKey = value.TypeName + "::" + methodName
	}
	return callMethod(recv, methodKey, args, env, tail)
}

// callMethod calls the method bound as methodKey with the receiver, which
// is already evaluated, ahead of the arguments.
func callMethod(recv object.Object, methodKey string, args []ast.Expression, env *object.Environment, tail bool) object.Object {
	method, ok := env.Get(methodKey)
	if !ok {
		return newError("unknown method: %s", methodKey)
	}

	recv = copyValue(recv)
	// Evaluate method arguments
	methodArgs := evalExpressions(args, env)
	if len(methodArgs) == 1 && isAbrupt(methodArgs[0]) {
		return methodArgs[0]
	}

	// Prepend receiver as first argument
	allArgs := append([]object.Object{recv}, methodArgs...)

	// Call the method
	return call(method, allArgs, env.Evaluation(), tail)
}

// Evaluate while statement
func evalIfStatement(is *ast.IfStatement, env *object.Environment) object.Object {
	condition := Eval(is.Condition, env)
	if isAbrupt(condition) {
		return condition
	}
	if isTruthy(condition) {
		if is.Consequence == nil {
			return NULL
		}
		return Eval(is.Consequence, env)
	}
	if is.Alternative != nil {
		return Eval(is.Alternative, env)
	}
	return NULL
}

func evalWhileStatement(ws *ast.WhileStatement, env *object.Environment) object.Object {
	var result object.Object = NULL

	control := env.Control()
	for {
		if control.Interrupted() {
			return newError(interruptedMessage)
		}
		condition := Eval(ws.Condition, env)
		if isAbrupt(condition) {
			return condition
		}

		if !isTruthy(condition) {
			break
		}

		result = Eval(ws.Body, env)
		if _, stopped := result.(*object.BreakSignal); stopped {
			return NULL
		}
		if isAbrupt(result) {
			return result
		}
	}

	return result
}

// Evaluate unsafe block
func evalUnsafeBlock(ub *ast.UnsafeBlock, env *object.Environment) object.Object {
	// For now, unsafe blocks just evaluate normally
	// In a real implementation, this would bypass certain checks
	return Eval(ub.Body, env)
}

// Evaluate variable declaration: a: type = value or a: type
func evalVariableDeclaration(vd *ast.VariableDeclaration, env *object.Environment) object.Object {
	if vd.Value != nil && isAtomicTypeExpression(vd.Type) {
		return newError("Atomic[T] cells are zero-initialized in v1; initialize with atomic_store_*")
	}
	// Value-less typed declarations are zero-initialized storage, as in
	// the backend (evaluator/zero.go). Atomic-bearing storage (a cell,
	// records with cell fields, arrays of cells) is built by the same
	// routine, one cell object per cell, so storage paths resolve to
	// identities.
	if vd.Value == nil && vd.Type != nil {
		// A zero value is the one allocation a type sizes, and it has a
		// bound (ZeroValueLeaves). A local over it stops the evaluation
		// here. A global over it is a name without a value: the error is
		// what the name holds, so whatever reads the global fails with the
		// reason and the rest of the program is evaluated, which is how
		// the prover carries package state it cannot quantify
		// (prove.proofEnvironment).
		if tooLarge := zeroValueTooLarge(vd.Type, env); tooLarge != nil {
			return storageWithoutValue(vd, env, tooLarge)
		}
		// zeroValue is the one maker of the value, and a type it has no
		// zero value for is an error in the same two ways: the storage is
		// never bound to a value that stands for the missing one.
		var why noZero
		zero, known := zeroValue(vd.Type, env, &why)
		if !known {
			if why.undeclared != "" && env.IsRoot() {
				// A global above the declaration of its type, in a load
				// that evaluates a package's statements in the file's
				// order: the zero value is made at the first read, when
				// the type has been declared (deferredZero).
				return deferStorage(vd, env)
			}
			return storageWithoutValue(vd, env, why.problem(vd.Type))
		}
		env.Set(vd.Name.Value, zero)
		return zero
	}
	// Check if variable already exists - if so, treat as assignment. Only
	// an untyped declaration can be one, so a typed declaration — the
	// common case — skips the scope search.
	if vd.Type == nil && lookupExists(vd.Name, env) {
		// This is actually an assignment, not a declaration
		if vd.Value != nil {
			val := Eval(vd.Value, env)
			if isAbrupt(val) {
				return val
			}
			val = narrowInferredInt(val, vd, env)
			env.Set(vd.Name.Value, val)
			return val
		}
		return newError("assignment requires a value")
	}

	// New variable declaration. A declaration without a value has a type,
	// and was given its zero value above.
	if vd.Value == nil {
		return newError("variable %s: no type annotation and no initializer", vd.Name.Value)
	}
	// Declaration with initialization: a: type = value or a = value (type inference)
	val := Eval(vd.Value, env)
	if isAbrupt(val) {
		return val
	}
	val = narrowInferredInt(val, vd, env)
	if vd.Measured != nil {
		// A measured constant (docs/spec/60-effects-allocation.md
		// section 10b) takes the environment's value when one is set,
		// as the compiled program's hosted hook does, and stops on a
		// value outside its range.
		val = measuredValue(vd, val)
		if isAbrupt(val) {
			return val
		}
	}
	val = copyValue(val) // records and owned arrays are values
	env.Set(vd.Name.Value, val)
	return val
}

// deferStorage is the result of a global's declaration without a value
// whose type the environment has not been told yet. The name holds the
// wait for the zero value, which lookupCached turns into the value at the
// first read, and the declaration is no failure.
func deferStorage(vd *ast.VariableDeclaration, env *object.Environment) object.Object {
	env.Set(vd.Name.Value, &deferredZero{typ: vd.Type, scope: env})
	return NULL
}

// storageWithoutValue is the result of a declaration whose storage the
// interpreter has no value for, with the reason. A local stops the
// evaluation with it. A global is a name that holds it, and the
// declaration itself is no failure: what reads the global fails with the
// reason, and the rest of the package is evaluated.
func storageWithoutValue(vd *ast.VariableDeclaration, env *object.Environment, reason *object.Error) object.Object {
	if env.IsRoot() {
		env.Set(vd.Name.Value, reason)
		return NULL
	}
	return reason
}

// Evaluate assignment statement: a = b
func evalAssignmentStatement(as *ast.AssignmentStatement, env *object.Environment) object.Object {
	// Check if variable exists
	// What the store replaces is not read: a global that waits for its
	// type is replaced as any other is.
	existing, ok := lookupBound(as.Name, env)
	if !ok {
		return newError("variable not declared: %s", as.Name.Value)
	}
	if unavailable, failed := existing.(*object.Error); failed {
		return unavailable
	}
	if _, atomic := existing.(*object.AtomicCell); atomic {
		return newError("Atomic[T] cells are not directly assignable; use atomic_store_*")
	}

	val := Eval(as.Value, env)
	if isAbrupt(val) {
		return val
	}

	// Update the declaring scope: an assignment inside a match arm or loop
	// body must reach the outer variable, never shadow it. Records and
	// owned arrays are values: assignment copies (views alias by design).
	val = copyValue(val)
	if !assignCached(as.Name, env, val) {
		env.Set(as.Name.Value, val)
	}
	observeGlobal(env, as.Name.Value, val, true, as.Name.Token)
	return val
}

// Evaluate variant expression: .Ok or Status::Ok
func evalVariantExpression(ve *ast.VariantExpression, env *object.Environment) object.Object {
	variantName := ve.Variant.Value
	typeName := ""
	if ve.TypeName != nil {
		typeName = ve.TypeName.Value
	} else if resolved, ok := env.VariantResolution(ve); ok {
		typeName = resolved
	} else {
		typeName = findADTTypeForVariant(variantName, env)
	}
	if typeName == "" {
		return newError("cannot infer unique type for variant: .%s", variantName)
	}
	if _, ok := env.GetADTType(typeName); !ok {
		return newError("unknown ADT type: %s", typeName)
	}

	// Evaluate payload if present
	if ve.Payload == nil {
		return cachedUnitVariant(typeName, variantName)
	}
	payload := Eval(ve.Payload, env)
	if isAbrupt(payload) {
		return payload
	}
	payload = copyValue(payload) // an aggregate payload is a value

	// Create ADT value
	return &object.ADTValue{
		TypeName: typeName,
		Variant:  variantName,
		Value:    payload,
	}
}

type unitVariantKey struct {
	typeName string
	variant  string
}

var unitVariantCache sync.Map

func cachedUnitVariant(typeName, variant string) *object.ADTValue {
	key := unitVariantKey{typeName: typeName, variant: variant}
	if v, ok := unitVariantCache.Load(key); ok {
		return v.(*object.ADTValue)
	}
	val := &object.ADTValue{TypeName: typeName, Variant: variant}
	actual, _ := unitVariantCache.LoadOrStore(key, val)
	return actual.(*object.ADTValue)
}

// Find ADT type that contains the given variant name
func findADTTypeForVariant(variantName string, env *object.Environment) string {
	found := ""
	for name, adt := range env.GetAllADTTypes() {
		for _, variant := range adt.Variants {
			if variant.Name == variantName {
				if found != "" {
					return ""
				}
				found = name
				break
			}
		}
	}
	return found
}

// Evaluate record literal: { field1: value1, field2: value2, ... }
// Also handles type-qualified literals: TypeName{ field1: value1, ... }
func evalRecordLiteral(rl *ast.RecordLiteral, env *object.Environment) object.Object {
	fields := make(map[string]object.Object)

	// Fields evaluate in source order (docs/spec/10-syntax.md section 3d:
	// left to right, the order the C backend sequences), never in the Go
	// map's order: a side-effecting field expression must see the effects
	// of the fields written before it.
	for fieldName, fieldExpr := range rl.FieldValues {
		// A field's value is evaluated whatever it is spelled like: a
		// parameter, a local or the binder of a match arm may have the
		// name of a primitive type (docs/spec/83-modules.md section 3.4),
		// and `P { x: u8 }` then holds its value, as the checker types it
		// (typechecker.checkRecordLiteral). An identifier spelled like a
		// primitive type that no binding of the scope holds is left out,
		// as it was: the field of a record type that is evaluated where
		// it stands names a type. (An operand of a composition,
		// `Wide: type = Narrow & { z: u32 }`, was evaluated so; a
		// composition now keeps its operands as written, evalADTType.)
		if ident, ok := fieldExpr.(*ast.Identifier); ok && fieldTypeNames[ident.Value] {
			if _, bound := env.Get(ident.Value); !bound {
				continue
			}
		}

		fieldValue := Eval(fieldExpr, env)
		if isAbrupt(fieldValue) {
			return fieldValue
		}
		// Records and owned arrays are values: the field holds its own
		// copy, as the backend's struct member does.
		fields[fieldName] = copyValue(fieldValue)
	}

	// Evaluation follows the written order. Storage follows the declared
	// layout even when a literal initializes the last field first.
	name := rl.CheckedTypeName
	if name == "" && rl.TypeName != nil {
		name = rl.TypeName.Value
	}
	layout := rl.FieldOrder
	if name != "" {
		if decl, known := env.GetRecordDecl(name); known {
			layout = decl.FieldOrder
		}
	}
	order := make([]string, 0, len(layout))
	for _, field := range layout {
		if _, present := fields[field.Name]; present {
			order = append(order, field.Name)
		}
	}
	return &object.Record{Fields: fields, Order: order}
}

// Evaluate field access: record.field or array indexing: array[index]
// evalIndexAssignmentStatement mutates one element, bounds-checked: parity
// with the trapping C store semantics (error, never silent wrap).
func evalIndexAssignmentStatement(stmt *ast.IndexAssignmentStatement, env *object.Environment) object.Object {
	seq := Eval(stmt.Target.Left, env)
	if isAbrupt(seq) {
		return seq
	}
	// Record field store: p.x = v, pool[i].next.raw = v. The receiver
	// evaluates to the stored record itself (records live in their owner's
	// storage), so the field update is visible through the owner.
	if fieldName, isField := stmt.Target.Index.(*ast.Identifier); isField && (stmt.Target.Dot || isRecordObject(seq)) {
		record, isRecord := seq.(*object.Record)
		if !isRecord {
			return newError("field store into %s", seq.Type())
		}
		if _, exists := record.Fields[fieldName.Value]; !exists {
			return newError("field '%s' not found in record", fieldName.Value)
		}
		value := Eval(stmt.Value, env)
		if isAbrupt(value) {
			return value
		}
		if observer := memoryObserver(env); observer != nil {
			observer.Field(record, fieldName.Value, true, stmt.Target.Token)
		}
		record.Fields[fieldName.Value] = copyValue(value)
		return NULL
	}
	index := Eval(stmt.Target.Index, env)
	if isAbrupt(index) {
		return index
	}
	value := Eval(stmt.Value, env)
	if isAbrupt(value) {
		return value
	}
	idx, ok := sequenceBound(index)
	if !ok {
		return newError("index must be an integer, got %s", index.Type())
	}
	if view, isView := seq.(*object.View); isView {
		if !view.Writable {
			return newError("cannot store through a read-only view")
		}
		if idx >= uint64(view.Len) {
			return newError("span index out of bounds: %s (length: %d)", index.Inspect(), view.Len)
		}
		if observer := memoryObserver(env); observer != nil {
			observer.Element(view.Array, view.Start+int(idx), true, stmt.Target.Token)
		}
		view.Array.Elements[view.Start+int(idx)] = copyValue(value)
		return NULL
	}
	array, ok := seq.(*object.Array)
	if !ok {
		return newError("cannot index-assign into %s", seq.Type())
	}
	if idx >= uint64(len(array.Elements)) {
		return newError("array index out of bounds: %s (length: %d)", index.Inspect(), len(array.Elements))
	}
	if observer := memoryObserver(env); observer != nil {
		observer.Element(array, int(idx), true, stmt.Target.Token)
	}
	array.Elements[idx] = copyValue(value)
	return NULL
}

func evalIndexExpression(ie *ast.IndexExpression, env *object.Environment) object.Object {
	// A variant of a type without a payload, `Shape.Dot`, where the
	// checker read one (index_reading.go). The pass that rewrites the
	// variants of the program's types before the checker reads them
	// (compiler/variants.go) leaves the variant of a type declared in a
	// body, and a tree no checker read holds every one as it was written.
	if indexReading(ie, env) == ast.IndexVariant {
		typeName, named := ie.Left.(*ast.Identifier)
		variant, isVariant := ie.Index.(*ast.Identifier)
		if named && isVariant {
			return evalVariantExpression(&ast.VariantExpression{Token: ie.Token, TypeName: typeName, Variant: variant}, env)
		}
	}

	// An element or a field of a value: the name before the dot or the
	// bracket is a binding of the scope, whatever type has its name.
	left := Eval(ie.Left, env)
	if isAbrupt(left) {
		return left
	}
	return evalIndexOf(ie, left, env)
}

// evalIndexOf indexes left, the value of ie.Left, which is already
// evaluated: a field of a record, or an element of an array or a view.
func evalIndexOf(ie *ast.IndexExpression, left object.Object, env *object.Environment) object.Object {
	// A name after a dot is the name of a field. A name in brackets is an
	// expression, the index of an element, whatever it is spelled like
	// (indexedByName).
	if fieldName, ok := ie.Index.(*ast.Identifier); ok && !indexedByName(ie, left, env) {
		// Special case: raw() method on ADT values. A record may declare a
		// field of its own named raw (Idx[P]: type = struct { raw: u32 }),
		// which is plain field access.
		if fieldName.Value == "raw" {
			if adtValue, ok := left.(*object.ADTValue); ok {
				return evalRawAccessor(adtValue, env)
			}
			if _, isRecord := left.(*object.Record); !isRecord {
				return newError("raw() only works on ADT values, got %s", left.Type())
			}
		}

		// Record field access: record.field
		if record, ok := left.(*object.Record); ok {
			if fieldValue, exists := record.Fields[fieldName.Value]; exists {
				if observer := memoryObserver(env); observer != nil {
					observer.Field(record, fieldName.Value, false, ie.Token)
				}
				return fieldValue
			}
			return newError("field '%s' not found in record", fieldName.Value)
		}

		// Field lifting: ADT with literal tags - access fields from raw type
		if adtValue, ok := left.(*object.ADTValue); ok {
			return evalFieldLifting(adtValue, fieldName.Value, env)
		}

		// An identifier index into an array or view is a variable index
		// (v[i]), not a field: fall through to element indexing.
		_, isArray := left.(*object.Array)
		_, isView := left.(*object.View)
		if !isArray && !isView {
			return newError("field access not supported for type %s", left.Type())
		}
	}

	// Array indexing: array[index]
	indexObj := Eval(ie.Index, env)
	if isAbrupt(indexObj) {
		return indexObj
	}

	if array, ok := left.(*object.Array); ok {
		// Check if index is an integer
		idx, ok := sequenceBound(indexObj)
		if !ok {
			return newError("array index must be integer, got %s", indexObj.Type())
		}

		// Bounds check
		if idx >= uint64(len(array.Elements)) {
			return newError("array index out of bounds: %s (length: %d)", indexObj.Inspect(), len(array.Elements))
		}
		if observer := memoryObserver(env); observer != nil {
			observer.Element(array, int(idx), false, ie.Token)
		}

		return array.Elements[idx]
	}

	if view, ok := left.(*object.View); ok {
		idx, isInt := sequenceBound(indexObj)
		if !isInt {
			return newError("view index must be integer, got %s", indexObj.Type())
		}
		if idx >= uint64(view.Len) {
			return newError("view index out of bounds: %s (length: %d)", indexObj.Inspect(), view.Len)
		}
		if observer := memoryObserver(env); observer != nil {
			observer.Element(view.Array, view.Start+int(idx), false, ie.Token)
		}
		return view.Array.Elements[view.Start+int(idx)]
	}

	return newError("index operator not supported for type %s", left.Type())
}

// Evaluate array literal: [elem1, elem2, ...]
//
// A literal in an owned-array context is the array, a value. A literal in a
// view or span context is storage of its own, and its value is the view or
// span that selects all of it (docs/spec/10-syntax.md section 2c): a
// backend declares an unnamed array for it and a window over that
// (docs/spec/90-backend.md section 6a). So every copy of a span over a
// literal, an argument, a field, a second binding, selects the same
// elements, and a store through one is read through the others. Each
// evaluation of the literal is new storage, as each pass of a loop
// initializes the backend's array again.
func evalArrayLiteral(al *ast.ArrayLiteral, env *object.Environment) object.Object {
	elements := []object.Object{}

	for _, elemExpr := range al.Elements {
		elem := Eval(elemExpr, env)
		if isAbrupt(elem) {
			return elem
		}
		elements = append(elements, copyValue(elem)) // nested aggregates are values
	}

	storage := &object.Array{Elements: elements}
	if writable, borrowed := literalBorrow(al, env); borrowed {
		return &object.View{Array: storage, Start: 0, Len: len(elements), Writable: writable}
	}
	return storage
}

// literalBorrow reports whether a list literal is a view or a span of its
// own storage, and whether it is the span, which is writable. The shape on
// the literal says: `[]T{ ... }` as written, or the shape the checker
// stamped on a literal its context typed (typechecker.checkArrayLiteral),
// `[]T` for a view and `[*]T` for a span. A literal without a shape is one
// the checker could not spell or one no context typed, and the checker
// installed in the environment tells the two apart
// (typechecker.ListLiteralBorrow); without a checker it is an array.
func literalBorrow(al *ast.ArrayLiteral, env *object.Environment) (writable, borrowed bool) {
	if al.Type == nil {
		return env.ListLiteralBorrow(al)
	}
	shape, isShape := al.Type.(*ast.IndexExpression)
	if !isShape || shape.TypeForm != ast.IndexArrayType {
		return false, false
	}
	// The extent of a view is the empty name and that of a span is `*`,
	// as the parser and the checker's stamp write them; any other is the
	// length of an owned array, a number or a constant's name.
	extent, named := shape.Index.(*ast.Identifier)
	if !named {
		return false, false
	}
	switch extent.Value {
	case "":
		return false, true
	case "*":
		return true, true
	}
	return false, false
}

// evalRawAccessor implements the raw() accessor for ADT values with literal tags
func evalRawAccessor(adtValue *object.ADTValue, env *object.Environment) object.Object {
	// Get ADT type definition
	adtType, ok := env.GetADTType(adtValue.TypeName)
	if !ok {
		return newError("ADT type %s not found", adtValue.TypeName)
	}

	// Find the variant and its literal
	for _, variant := range adtType.Variants {
		if variant.Name == adtValue.Variant {
			if _, composed := variant.Literal.(*composition); variant.Literal != nil && !composed {
				// Return the literal value
				return variant.Literal
			}
			return newError("variant %s of ADT %s has no literal tag", adtValue.Variant, adtValue.TypeName)
		}
	}

	return newError("variant %s not found in ADT %s", adtValue.Variant, adtValue.TypeName)
}

// evalFieldLifting implements field lifting for ADT values with record literal tags
// e.g., if Status has { code: 200, status: "Ok" }, then s.code returns 200
func evalFieldLifting(adtValue *object.ADTValue, fieldName string, env *object.Environment) object.Object {
	// Get the raw value first
	rawValue := evalRawAccessor(adtValue, env)
	if isAbrupt(rawValue) {
		return rawValue
	}

	// If raw value is a record, access the field
	if record, ok := rawValue.(*object.Record); ok {
		if fieldValue, exists := record.Fields[fieldName]; exists {
			return fieldValue
		}
		return newError("field '%s' not found in raw type of ADT %s", fieldName, adtValue.TypeName)
	}

	// If raw value is not a record, field lifting doesn't apply
	return newError("field lifting only works when ADT has record literal tags, got %s", rawValue.Type())
}

// Features is the processor-feature set the interpreter mirrors
// (docs/spec/93-simd.md section 6): the interpreter has no processor, so a
// test or the REPL declares which features are "available", and a call to
// a dispatched function then runs the first realization whose feature is
// in the set — the differential check of the realization's claim against
// the body. Empty by default: the body runs.
var Features = map[string]bool{}

// selectRealization applies the dispatch clause the way the emitted C
// does (Oak.Dispatch.select): the first slot whose feature is available,
// resolved by name in the function's defining environment.
func selectRealization(fn *object.Function) (object.Object, bool) {
	if len(fn.Dispatch) == 0 || len(Features) == 0 {
		return nil, false
	}
	for _, slot := range fn.Dispatch {
		if !Features[slot.Feature] {
			continue
		}
		if realization, found := fn.Env.Get(slot.Realization); found {
			// An asm-unit realization has no Oak body: the interpreter
			// runs the dispatched function's own (the meaning).
			if target, isFn := realization.(*object.Function); isFn && target != fn && !target.Abstract {
				return target, true
			}
		}
	}
	return nil, false
}

// measuredValue is the value a measured constant runs with in the
// interpreter: OAK_MEASURED_<NAME> when set (a decimal integer inside the
// declared range), the pinned initializer otherwise. The name is the Oak
// declaration name, decoded only for a canonical package mangling, as the
// compiled program asks for it. A root name is already a source spelling.
func measuredValue(vd *ast.VariableDeclaration, pinned object.Object) object.Object {
	name := vd.Name.Value
	if _, declared, ok := modules.Demangle(name); ok {
		name = declared
	} else if written, givenUp := ast.GivenUp(name); givenUp {
		// A constant the root declares under a builtin type's name
		// (ast.GivenUpName) is asked for by the name the program gave it.
		name = written
	}
	text := os.Getenv("OAK_MEASURED_" + name)
	if text == "" {
		return pinned
	}
	value, err := strconv.ParseInt(text, 10, 64)
	if err != nil {
		return newError("measured constant %s: %s is not an integer", name, text)
	}
	if value < vd.Measured.Lo || value > vd.Measured.Hi {
		return newError("measured constant %s: %d is outside %d..%d", name, value, vd.Measured.Lo, vd.Measured.Hi)
	}
	integer, isInteger := pinned.(*object.Integer)
	if !isInteger {
		return newError("measured constant %s is not an integer", name)
	}
	supplied := *integer
	supplied.Value = value
	return &supplied
}
