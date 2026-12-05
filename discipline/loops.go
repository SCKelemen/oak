package discipline

import (
	"fmt"
	"math"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/typechecker"
)

// CodeUnboundedLoop records loops without a statically evident bound
// (docs/spec/85-discipline.md section 3, Power of Ten rule 2). The default
// profile surfaces the obligation; the strict profile rejects it.
const CodeUnboundedLoop diagnostic.Code = "OAK-D0103"

// analyzeLoops records an OAK-D0103 obligation for every while loop that
// does not match the canonical bounded counter shape proven by
// Oak.BoundedLoop: `while i < bound` (or wrap-free `<=`) advancing i
// unconditionally exactly once per iteration by a positive constant without
// wrapping the counter type, with the bound invariant across iterations.
// The bound fact is recognized, never assumed.
func (r *Result) analyzeLoops(program *ast.Program, tc *typechecker.TypeChecker) {
	if program == nil {
		return
	}
	ctx := newLoopContext(program, tc)
	forEachWhileInScope(program, func(loop *ast.WhileStatement, fn *ast.FunctionStatement, function string) {
		problem := boundedLoopProblem(loop, ctx, ctx.scopeFor(fn))
		if problem == "" {
			return
		}
		// The title names the enclosing function and the rendered
		// diagnostic carries the loop's position, so a rejected loop is
		// found by reading, not by bisection (docs/spec/85-discipline.md
		// section 3; ml finding F8).
		title := "loop has no statically evident bound"
		if function != "" {
			title = fmt.Sprintf("loop in %s has no statically evident bound", function)
		}
		d := diagnostic.NewDiagnosticFromNodeWithCode(loop, "discipline", string(CodeUnboundedLoop), title)
		d.Severity = diagnostic.SeverityWarning
		d.SetPrimary(diagnostic.NodeToRange(loop), problem)
		d.AddNote("the strict profile requires every loop to have a statically evident bound (docs/spec/85-discipline.md section 3)")
		d.AddHelp("use the canonical bounded shape — while i < bound with one unconditional `i = i + k` step (k a positive constant that cannot wrap the counter type) and an unmodified bound — or restructure into bounded tail recursion")
		r.diagnostics = append(r.diagnostics, d)
	})
}

// UnboundedLoop is one while loop recorded as an OAK-D0103 obligation: the
// loop and the top-level function enclosing it ("" outside any function).
type UnboundedLoop struct {
	Loop     *ast.WhileStatement
	Function string
}

// UnboundedLoops lists the loops analyzeLoops records, in source order, so a
// proof-aware tool can state each one's termination in Lean's terms
// (Oak.Loops) without re-deriving the shape rule.
func UnboundedLoops(program *ast.Program) []UnboundedLoop {
	return UnboundedLoopsWithTypes(program, nil)
}

// UnboundedLoopsWithTypes is UnboundedLoops with checked type information
// for counter widths and intrinsic resolution.
func UnboundedLoopsWithTypes(program *ast.Program, tc *typechecker.TypeChecker) []UnboundedLoop {
	var loops []UnboundedLoop
	if program == nil {
		return nil
	}
	ctx := newLoopContext(program, tc)
	forEachWhileInScope(program, func(loop *ast.WhileStatement, fn *ast.FunctionStatement, function string) {
		if boundedLoopProblem(loop, ctx, ctx.scopeFor(fn)) != "" {
			loops = append(loops, UnboundedLoop{Loop: loop, Function: function})
		}
	})
	return loops
}

// integerTypeNames are the constructor names accepted in a constant step or
// bound: `u32(1)` is the same constant as `1` (docs/spec/25-type-inference.md
// section 3a), and standalone discipline analysis runs before literal typing
// would fold it, so the shape check recognizes the constructor itself.
var integerTypeNames = map[string]bool{
	"u8": true, "u16": true, "u32": true, "u64": true, "u128": true,
	"i8": true, "i16": true, "i32": true, "i64": true,
	"int": true, "uint": true, "ptr": true, "uptr": true, "byte": true, "rune": true,
}

type intTypeInfo struct {
	known  bool
	name   string
	signed bool
	max    uint64
	u128   bool
}

func intTypeInfoFromName(name string, tc *typechecker.TypeChecker) (intTypeInfo, bool) {
	if tc != nil {
		if fixed := tc.FixedWidthName(name); fixed != "" {
			name = fixed
		}
	}
	switch name {
	case "u8", "byte":
		return intTypeInfo{known: true, name: name, max: math.MaxUint8}, true
	case "u16":
		return intTypeInfo{known: true, name: name, max: math.MaxUint16}, true
	case "u32", "rune":
		return intTypeInfo{known: true, name: name, max: math.MaxUint32}, true
	case "u64":
		return intTypeInfo{known: true, name: name, max: math.MaxUint64}, true
	case "u128":
		return intTypeInfo{known: true, name: name, u128: true}, true
	case "i8":
		return intTypeInfo{known: true, name: name, signed: true, max: math.MaxInt8}, true
	case "i16":
		return intTypeInfo{known: true, name: name, signed: true, max: math.MaxInt16}, true
	case "i32":
		return intTypeInfo{known: true, name: name, signed: true, max: math.MaxInt32}, true
	case "i64":
		return intTypeInfo{known: true, name: name, signed: true, max: math.MaxInt64}, true
	case "int", "ptr":
		// Without platform width info, conservatively assume 32-bit max.
		return intTypeInfo{known: true, name: name, signed: true, max: math.MaxInt32}, true
	case "uint", "uptr":
		return intTypeInfo{known: true, name: name, max: math.MaxUint32}, true
	}
	return intTypeInfo{}, false
}

// integerConstant extracts the unsigned magnitude and optional integer type
// constructor name of an integer constant expression: an integer literal, or
// an integer-type constructor applied to exactly one integer literal
// (`u32(1)`, `i64(8)`).
func integerConstant(expr ast.Expression) (uint64, string, bool) {
	switch e := expr.(type) {
	case *ast.IntegerLiteral:
		return e.Magnitude(), "", true
	case *ast.InvocationExpression:
		name, ok := builtinCallee(e)
		if !ok || !integerTypeNames[name] || len(e.Arguments) != 1 {
			return 0, "", false
		}
		literal, ok := e.Arguments[0].(*ast.IntegerLiteral)
		if !ok {
			return 0, "", false
		}
		return literal.Magnitude(), name, true
	}
	return 0, "", false
}

// loopContext holds whole-program facts used to prove loop bounds sound
// against wrap-around and mutation through globals or aliases.
type loopContext struct {
	tc              *typechecker.TypeChecker
	globalDecls     map[string]*ast.VariableDeclaration
	globalAssigned  map[string]bool
	globalAddressed map[string]bool
	globalConst     map[string]uint64
	userFunctions   map[string]bool
	scopes          map[*ast.FunctionStatement]*fnLoopScope
	topScope        *fnLoopScope
}

type fnLoopScope struct {
	enclosing      *ast.FunctionStatement
	locals         map[string]bool
	declTypes      map[string]ast.Expression
	localConst     map[string]uint64
	nonConstLocals map[string]bool
	assignCounts   map[string]int
	addressed      map[string]bool
}

func newLoopContext(program *ast.Program, tc *typechecker.TypeChecker) *loopContext {
	ctx := &loopContext{
		tc:              tc,
		globalDecls:     make(map[string]*ast.VariableDeclaration),
		globalAssigned:  make(map[string]bool),
		globalAddressed: make(map[string]bool),
		globalConst:     make(map[string]uint64),
		userFunctions:   make(map[string]bool),
		scopes:          make(map[*ast.FunctionStatement]*fnLoopScope),
	}
	if program == nil {
		return ctx
	}

	// Pass 1: collect package-level declarations and functions.
	for _, stmt := range program.Statements {
		switch s := stmt.(type) {
		case *ast.VariableDeclaration:
			if s.Name != nil {
				ctx.globalDecls[s.Name.Value] = s
			}
		case *ast.FunctionStatement:
			if s.Name != nil && s.Receiver == nil {
				ctx.userFunctions[s.Name.Value] = true
			}
		}
	}

	// Pass 2: record per-function scopes and program-wide global writes/addresses.
	ctx.topScope = &fnLoopScope{
		locals:         make(map[string]bool),
		declTypes:      make(map[string]ast.Expression),
		localConst:     make(map[string]uint64),
		nonConstLocals: make(map[string]bool),
		assignCounts:   make(map[string]int),
		addressed:      make(map[string]bool),
	}
	for name, decl := range ctx.globalDecls {
		if decl.Type != nil {
			ctx.topScope.declTypes[name] = decl.Type
		}
	}

	for _, stmt := range program.Statements {
		if fn, ok := stmt.(*ast.FunctionStatement); ok {
			scope := buildFnLoopScope(fn, ctx)
			ctx.scopes[fn] = scope
			for name, count := range scope.assignCounts {
				if count > 0 && !scope.locals[name] {
					ctx.globalAssigned[name] = true
				}
			}
			for name := range scope.addressed {
				if !scope.locals[name] {
					ctx.globalAddressed[name] = true
				}
			}
			continue
		}
		recordTopLevelFacts(stmt, ctx)
	}

	for name, decl := range ctx.globalDecls {
		if decl.Measured != nil || decl.Value == nil || ctx.globalAssigned[name] || ctx.globalAddressed[name] {
			continue
		}
		if val, _, ok := integerConstant(decl.Value); ok {
			ctx.globalConst[name] = val
		}
	}
	return ctx
}

func recordTopLevelFacts(stmt ast.Statement, ctx *loopContext) {
	walkSyntax(stmt, func(node ast.Node) bool {
		switch n := node.(type) {
		case *ast.FunctionStatement:
			// Nested functions inside top-level blocks (if any) are handled separately.
			return false
		case *ast.AssignmentStatement:
			if n.Name != nil {
				ctx.globalAssigned[n.Name.Value] = true
				ctx.topScope.assignCounts[n.Name.Value]++
			}
		case *ast.PrefixExpression:
			if n.Operator == "&" {
				if base := addressRootName(n.Right); base != "" {
					ctx.globalAddressed[base] = true
					ctx.topScope.addressed[base] = true
				}
			}
		case *ast.InvocationExpression:
			if outName := outCallTarget(n); outName != "" {
				ctx.globalAddressed[outName] = true
				ctx.topScope.addressed[outName] = true
			}
		}
		return true
	})
}

func buildFnLoopScope(fn *ast.FunctionStatement, ctx *loopContext) *fnLoopScope {
	scope := &fnLoopScope{
		enclosing:      fn,
		locals:         make(map[string]bool),
		declTypes:      make(map[string]ast.Expression),
		localConst:     make(map[string]uint64),
		nonConstLocals: make(map[string]bool),
		assignCounts:   make(map[string]int),
		addressed:      make(map[string]bool),
	}
	if fn == nil {
		return scope
	}
	if fn.Receiver != nil && fn.Receiver.Name != nil {
		name := fn.Receiver.Name.Value
		scope.locals[name] = true
		scope.nonConstLocals[name] = true
		if fn.Receiver.Type != nil {
			scope.declTypes[name] = fn.Receiver.Type
		}
	}
	for _, p := range fn.Parameters {
		if p == nil || p.Name == nil {
			continue
		}
		name := p.Name.Value
		scope.locals[name] = true
		scope.nonConstLocals[name] = true
		if p.Type != nil {
			scope.declTypes[name] = p.Type
		}
	}
	if fn.Body == nil {
		return scope
	}

	declCount := make(map[string]int)
	walkSyntaxAll(fn.Body, func(node ast.Node) {
		switch n := node.(type) {
		case *ast.VariableDeclaration:
			if n.Name == nil {
				return
			}
			name := n.Name.Value
			scope.locals[name] = true
			declCount[name]++
			if declCount[name] > 1 {
				scope.nonConstLocals[name] = true
				delete(scope.localConst, name)
				delete(scope.declTypes, name)
				return
			}
			if n.Type != nil {
				scope.declTypes[name] = n.Type
			}
			if n.Value != nil {
				if val, ctor, ok := integerConstant(n.Value); ok {
					scope.localConst[name] = val
					if n.Type == nil && ctor != "" {
						scope.declTypes[name] = &ast.Identifier{Value: ctor}
					}
				} else {
					scope.nonConstLocals[name] = true
				}
			} else {
				scope.nonConstLocals[name] = true
			}
		case *ast.BindingPattern:
			if n.Name != nil && n.Name.Value != "_" {
				scope.locals[n.Name.Value] = true
				scope.nonConstLocals[n.Name.Value] = true
			}
		case *ast.FunctionLiteral:
			for _, p := range n.Parameters {
				if p != nil && p.Name != nil {
					scope.locals[p.Name.Value] = true
					scope.nonConstLocals[p.Name.Value] = true
				}
			}
			for _, a := range n.Arguments {
				if a != nil {
					scope.locals[a.Value] = true
					scope.nonConstLocals[a.Value] = true
				}
			}
		case *ast.QuantifierExpression:
			for _, b := range n.Binders {
				if b.Name != nil {
					scope.locals[b.Name.Value] = true
					scope.nonConstLocals[b.Name.Value] = true
				}
			}
		case *ast.AssignmentStatement:
			if n.Name != nil {
				scope.assignCounts[n.Name.Value]++
			}
		case *ast.PrefixExpression:
			if n.Operator == "&" {
				if base := addressRootName(n.Right); base != "" {
					scope.addressed[base] = true
				}
			}
		case *ast.InvocationExpression:
			if outName := outCallTarget(n); outName != "" {
				scope.addressed[outName] = true
			}
		}
	})
	return scope
}

func (ctx *loopContext) scopeFor(fn *ast.FunctionStatement) *fnLoopScope {
	if fn != nil {
		if scope, ok := ctx.scopes[fn]; ok {
			return scope
		}
		scope := buildFnLoopScope(fn, ctx)
		ctx.scopes[fn] = scope
		return scope
	}
	return ctx.topScope
}

// addressRootName extracts the variable name whose storage address is taken
// by `&expr` (`&i`, `&arr[k]`, `&rec.field`). For `&arr[i]`, this returns
// `arr`, not the index `i`.
func addressRootName(expr ast.Expression) string {
	for expr != nil {
		switch e := expr.(type) {
		case *ast.Identifier:
			return e.Value
		case *ast.IndexExpression:
			expr = e.Left
		case *ast.PrefixExpression:
			expr = e.Right
		default:
			return ""
		}
	}
	return ""
}

// outCallTarget extracts the variable name passed to an FFI out-parameter
// (`c.out(x)`), which hands the foreign callee a writable pointer to `x`.
func outCallTarget(inv *ast.InvocationExpression) string {
	if inv == nil || len(inv.Arguments) != 1 {
		return ""
	}
	if member, isLibrary := libraryMember(inv, "c"); !isLibrary || member != "out" {
		return ""
	}
	return addressRootName(inv.Arguments[0])
}

func (ctx *loopContext) isGlobal(name string, scope *fnLoopScope) bool {
	if scope != nil && scope.enclosing != nil {
		return !scope.locals[name]
	}
	return true
}

func (ctx *loopContext) isAddressed(name string, scope *fnLoopScope) bool {
	if scope != nil && scope.addressed[name] {
		return true
	}
	if ctx.isGlobal(name, scope) && ctx.globalAddressed[name] {
		return true
	}
	return false
}

func (ctx *loopContext) knownConstValue(name string, scope *fnLoopScope) (uint64, bool) {
	if scope != nil && scope.enclosing != nil && scope.locals[name] {
		if scope.nonConstLocals[name] || scope.assignCounts[name] != 0 || scope.addressed[name] {
			return 0, false
		}
		val, ok := scope.localConst[name]
		return val, ok
	}
	val, ok := ctx.globalConst[name]
	return val, ok
}

func (ctx *loopContext) resolveCounterType(counter *ast.Identifier, stepExpr, boundExpr ast.Expression, scope *fnLoopScope) (intTypeInfo, string) {
	if ctx.tc != nil {
		if typ := ctx.tc.Env().CheckedExpressionType(counter); typ != nil {
			if prim, ok := typ.(*typechecker.PrimitiveType); ok {
				if info, ok := intTypeInfoFromName(prim.Name, ctx.tc); ok {
					return info, ""
				}
			}
			return intTypeInfo{}, fmt.Sprintf("the counter %s has non-integer type %s", counter.Value, typ.String())
		}
	}

	// Fallback when checked types are absent (AST-only analysis): consult the
	// counter's declared type, then constant constructors on step/bound.
	var typeExpr ast.Expression
	if scope != nil {
		typeExpr = scope.declTypes[counter.Value]
	}
	if typeExpr == nil {
		if decl := ctx.globalDecls[counter.Value]; decl != nil {
			typeExpr = decl.Type
			if typeExpr == nil && decl.Value != nil {
				if _, ctor, ok := integerConstant(decl.Value); ok && ctor != "" {
					typeExpr = &ast.Identifier{Value: ctor}
				}
			}
		}
	}
	if id, ok := typeExpr.(*ast.Identifier); ok {
		if info, ok := intTypeInfoFromName(id.Value, ctx.tc); ok {
			return info, ""
		}
		if id.Value == "f16" || id.Value == "bf16" || id.Value == "f32" || id.Value == "f64" || id.Value == "Bool" || id.Value == "string" {
			return intTypeInfo{}, fmt.Sprintf("the counter %s has non-integer type %s", counter.Value, id.Value)
		}
	}
	if _, ctor, ok := integerConstant(stepExpr); ok && ctor != "" {
		if info, ok := intTypeInfoFromName(ctor, ctx.tc); ok {
			return info, ""
		}
	}
	if _, ctor, ok := integerConstant(boundExpr); ok && ctor != "" {
		if info, ok := intTypeInfoFromName(ctor, ctx.tc); ok {
			return info, ""
		}
	}
	return intTypeInfo{}, ""
}

// boundedLoopProblem returns "" when loop satisfies the sound canonical
// bounded counter shape, or a programmer-facing explanation of the missing
// requirement (docs/spec/15-diagnostics.md section 4, 85-discipline.md §3).
func boundedLoopProblem(loop *ast.WhileStatement, ctx *loopContext, scope *fnLoopScope) string {
	if loop == nil || loop.Body == nil {
		return "the loop has no body"
	}
	condition, ok := loop.Condition.(*ast.InfixExpression)
	if !ok || (condition.Operator != "<" && condition.Operator != "<=") {
		return "the condition is not `counter < bound` or `counter <= bound`"
	}
	counter, ok := condition.Left.(*ast.Identifier)
	if !ok {
		return "the left side of the condition is not a counter variable"
	}
	if ctx.isAddressed(counter.Value, scope) {
		return fmt.Sprintf("the counter %s has its address taken and may be modified indirectly", counter.Value)
	}

	hasCall := loopContainsNonIntrinsicCall(loop, ctx)
	if ctx.isGlobal(counter.Value, scope) && hasCall {
		return fmt.Sprintf("the counter %s is a global variable and a call in the loop may modify it", counter.Value)
	}

	// Validate the bound and extract its provable constant/quotient facts.
	rawBound := condition.Right
	var divisor uint64 = 1
	if div, ok := rawBound.(*ast.InfixExpression); ok && div.Operator == "/" {
		denom, _, denomOK := integerConstant(div.Right)
		if !denomOK || denom == 0 {
			return "a quotient bound requires a positive literal divisor"
		}
		divisor = denom
		rawBound = div.Left
	}

	var constBound uint64
	hasConstBound := false
	var boundType intTypeInfo
	switch b := rawBound.(type) {
	case *ast.Identifier:
		if b.Value == counter.Value {
			return "the bound depends on the counter itself"
		}
		if countAssignmentsInNode(loop.Condition, b.Value) != 0 || countAssignmentsInNode(loop.Body, b.Value) != 0 {
			return fmt.Sprintf("the bound %s is reassigned inside the loop body", b.Value)
		}
		if ctx.isAddressed(b.Value, scope) {
			return fmt.Sprintf("the bound %s has its address taken and may be modified indirectly", b.Value)
		}
		if ctx.isGlobal(b.Value, scope) && ctx.globalAssigned[b.Value] && hasCall {
			return fmt.Sprintf("the bound %s is a global variable modified by another function and a call in the loop may change it", b.Value)
		}
		if val, ok := ctx.knownConstValue(b.Value, scope); ok {
			constBound = val / divisor
			hasConstBound = true
		}
		boundType, _ = ctx.resolveCounterType(b, nil, nil, scope)
	default:
		val, _, ok := integerConstant(rawBound)
		if !ok {
			return "the bound is neither a constant, an unmodified variable, nor their quotient by a positive literal"
		}
		constBound = val / divisor
		hasConstBound = true
	}

	// Counter must not be modified in the loop condition, and must be assigned
	// exactly once in the body — unconditionally on every iteration.
	if countAssignmentsInNode(loop.Condition, counter.Value) != 0 {
		return fmt.Sprintf("the counter %s is assigned inside the loop condition", counter.Value)
	}
	switch n := countAssignmentsInNode(loop.Body, counter.Value); {
	case n == 0:
		return fmt.Sprintf("the counter %s is never advanced in the loop body", counter.Value)
	case n > 1:
		return fmt.Sprintf("the counter %s is assigned %d times in the loop body; the canonical shape assigns it exactly once", counter.Value, n)
	}

	advance := findUnconditionalAssignment(loop.Body, counter.Value)
	if advance == nil {
		return fmt.Sprintf("the counter %s is not advanced unconditionally on every iteration of the loop body", counter.Value)
	}
	sum, ok := advance.Value.(*ast.InfixExpression)
	if !ok || sum.Operator != "+" {
		return fmt.Sprintf("the step is not `%s = %s + k` with k a positive constant", counter.Value, counter.Value)
	}
	left, ok := sum.Left.(*ast.Identifier)
	if !ok || left.Value != counter.Value {
		return fmt.Sprintf("the step is not `%s = %s + k` with k a positive constant", counter.Value, counter.Value)
	}
	step, _, stepOK := integerConstant(sum.Right)
	if !stepOK || step < 1 {
		return fmt.Sprintf("the step is not `%s = %s + k` with k a positive constant", counter.Value, counter.Value)
	}

	// Prove no wrap-around for the counter's fixed-width integer type.
	counterType, typeProblem := ctx.resolveCounterType(counter, sum.Right, condition.Right, scope)
	if typeProblem != "" {
		return typeProblem
	}

	// Strict inequality with unit step: i < bound <= MAX(T) implies
	// i <= MAX(T) - 1, so i + 1 cannot wrap for any fixed-width integer type.
	if condition.Operator == "<" && step == 1 {
		if counterType.known && !counterType.u128 {
			if hasConstBound && constBound > counterType.max {
				return fmt.Sprintf("the bound %d exceeds the maximum of %s", constBound, counterType.name)
			}
			if !hasConstBound && boundType.known {
				if boundType.u128 || (boundType.max/divisor) > counterType.max {
					return fmt.Sprintf("the bound of type %s can exceed the maximum of counter type %s and wrap", boundType.name, counterType.name)
				}
			}
		}
		return ""
	}

	// Inclusive `<=` or step > 1 requires proving (last_i + step) <= MAX(T)
	// so the counter can never wrap past the bound and diverge.
	if !counterType.known {
		if condition.Operator == "<=" {
			return fmt.Sprintf("inclusive bound `<=` on %s cannot be proven wrap-free without a known integer counter type", counter.Value)
		}
		return fmt.Sprintf("step %d on %s cannot be proven wrap-free without a known integer counter type", step, counter.Value)
	}

	if counterType.u128 {
		if hasConstBound || divisor >= 2 {
			return ""
		}
		if condition.Operator == "<=" {
			return fmt.Sprintf("inclusive bound `<=` on %s can wrap past the maximum of %s with step %d", counter.Value, counterType.name, step)
		}
		return fmt.Sprintf("the counter %s can wrap past the maximum of %s with step %d", counter.Value, counterType.name, step)
	}

	maxVal := counterType.max
	var upper uint64
	hasUpper := false
	if hasConstBound {
		upper = constBound
		hasUpper = true
	} else if divisor >= 2 {
		if boundType.known && boundType.u128 {
			hasUpper = false
		} else if boundType.known && boundType.max > maxVal {
			upper = boundType.max / divisor
			hasUpper = true
		} else {
			upper = maxVal / divisor
			hasUpper = true
		}
	}

	if condition.Operator == "<=" {
		if !hasUpper || step > maxVal || upper > maxVal-step {
			return fmt.Sprintf("inclusive bound `<=` on %s can wrap past the maximum of %s with step %d", counter.Value, counterType.name, step)
		}
		return ""
	}

	// condition.Operator == "<" && step > 1:
	// Largest counter entering the body is upper - 1; (upper - 1) + step <= maxVal
	// iff upper <= maxVal - (step - 1).
	if !hasUpper || step-1 > maxVal || upper > maxVal-(step-1) {
		return fmt.Sprintf("the counter %s can wrap past the maximum of %s with step %d", counter.Value, counterType.name, step)
	}
	return ""
}

// loopContainsNonIntrinsicCall reports whether the loop condition or body
// executes any call that could mutate package-level globals.
func loopContainsNonIntrinsicCall(loop *ast.WhileStatement, ctx *loopContext) bool {
	found := false
	check := func(root ast.Node) {
		if found || root == nil {
			return
		}
		walkSyntax(root, func(node ast.Node) bool {
			if found {
				return false
			}
			inv, ok := node.(*ast.InvocationExpression)
			if !ok {
				return true
			}
			if _, isAccessor := inv.Function.(*ast.FieldAccessorExpression); isAccessor {
				return true
			}
			if ctx.tc != nil && inv.CheckedBinding == ast.CallIntrinsic {
				return true
			}
			// A tree no checker typed is read by the names: a builtin is
			// what no function of the program is.
			if name, builtin := builtinCallee(inv); builtin && !ctx.userFunctions[name] && (builtinCallees[name] || integerTypeNames[name] || name == "len") {
				return true
			}
			if library, isLibrary := libraryCallee(inv, nil); isLibrary && library == "simd" {
				return true
			}
			found = true
			return false
		})
	}
	check(loop.Condition)
	check(loop.Body)
	return found
}

// forEachWhile visits every while statement in the program, including those
// nested in any expression or statement position.
func forEachWhile(program *ast.Program, visit func(*ast.WhileStatement)) {
	forEachWhileInScope(program, func(loop *ast.WhileStatement, _ *ast.FunctionStatement, _ string) {
		visit(loop)
	})
}

// forEachWhileInScope visits every while statement anywhere under program,
// tracking the enclosing FunctionStatement and its binding name. Because it
// builds on the unified reflective walkSyntax, every expression and statement
// position — conditionals, match scrutinees and arms, call callees and
// arguments, record and array literals, variant payloads, function literals,
// variable initializers, assignments, index assignments, defers, returns,
// unsafe blocks, and loop conditions — is examined.
func forEachWhileInScope(program *ast.Program, visit func(*ast.WhileStatement, *ast.FunctionStatement, string)) {
	if program == nil {
		return
	}
	var walk func(root ast.Node, fn *ast.FunctionStatement, fnName string)
	walk = func(root ast.Node, fn *ast.FunctionStatement, fnName string) {
		walkSyntax(root, func(node ast.Node) bool {
			switch n := node.(type) {
			case *ast.FunctionStatement:
				if n.Body != nil {
					walk(n.Body, n, n.BindingName())
				}
				return false
			case *ast.WhileStatement:
				visit(n, fn, fnName)
				return true
			}
			return true
		})
	}
	for _, stmt := range program.Statements {
		walk(stmt, nil, "")
	}
}

// countAssignmentsInNode counts every assignment statement targeting name
// anywhere under node, across all statement and expression positions.
func countAssignmentsInNode(node ast.Node, name string) int {
	if node == nil {
		return 0
	}
	count := 0
	walkSyntaxAll(node, func(n ast.Node) {
		if assign, ok := n.(*ast.AssignmentStatement); ok && assign.Name != nil && assign.Name.Value == name {
			count++
		}
	})
	return count
}

// findUnconditionalAssignment finds an assignment to name that executes
// unconditionally on every non-breaking iteration of block: directly in block,
// or inside an unconditional nested BlockStatement, UnsafeBlock, or
// statement-position BlockExpression. Assignments inside conditionals,
// matches, nested loops, or function literals are NOT unconditional.
func findUnconditionalAssignment(block *ast.BlockStatement, name string) *ast.AssignmentStatement {
	if block == nil {
		return nil
	}
	var walk func(stmts []ast.Statement) *ast.AssignmentStatement
	walk = func(stmts []ast.Statement) *ast.AssignmentStatement {
		for _, stmt := range stmts {
			switch s := stmt.(type) {
			case *ast.AssignmentStatement:
				if s.Name != nil && s.Name.Value == name {
					return s
				}
			case *ast.BlockStatement:
				if found := walk(s.Statements); found != nil {
					return found
				}
			case *ast.UnsafeBlock:
				if s.Body != nil {
					if found := walk(s.Body.Statements); found != nil {
						return found
					}
				}
			case *ast.ExpressionStatement:
				if be, ok := s.Expression.(*ast.BlockExpression); ok && be.Block != nil {
					if found := walk(be.Block.Statements); found != nil {
						return found
					}
				}
			case *ast.DeferStatement:
				if s.Body != nil {
					if found := walk([]ast.Statement{s.Body}); found != nil {
						return found
					}
				}
			}
		}
		return nil
	}
	return walk(block.Statements)
}
