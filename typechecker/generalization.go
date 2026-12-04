package typechecker

import (
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/internal/stats"
)

// GeneralizationBarrier records one reason a locally inferred type must remain
// monomorphic. Inference may still determine a precise type; this gate controls
// only whether free type variables may be universally quantified for reuse.
type GeneralizationBarrier uint32

const (
	GeneralizationMutableAuthority GeneralizationBarrier = 1 << iota
	GeneralizationUniqueAuthority
	GeneralizationRegionBound
	GeneralizationExternalAuthority
	GeneralizationEffectfulCapture
	GeneralizationUnsafeAssumption
	GeneralizationUnknownAuthority
)

// GeneralizationFacts are supplied by ownership/effect/region analysis. Keeping
// these facts separate from Type preserves Oak's orthogonal semantic axes: a
// semantic type does not become a different type merely because one expression
// captures authority that prevents polymorphic generalization.
type GeneralizationFacts struct {
	Barriers GeneralizationBarrier
}

func (facts GeneralizationFacts) Safe() bool {
	return facts.Barriers == 0
}

func (facts GeneralizationFacts) Has(barrier GeneralizationBarrier) bool {
	return facts.Barriers&barrier != 0
}

func (facts GeneralizationFacts) With(barrier GeneralizationBarrier) GeneralizationFacts {
	facts.Barriers |= barrier
	return facts
}

// Reasons returns stable human-facing barrier names for diagnostics/tooling.
func (facts GeneralizationFacts) Reasons() []string {
	var reasons []string
	for _, entry := range []struct {
		barrier GeneralizationBarrier
		name    string
	}{
		{GeneralizationMutableAuthority, "mutable authority"},
		{GeneralizationUniqueAuthority, "unique authority"},
		{GeneralizationRegionBound, "region-bound value"},
		{GeneralizationExternalAuthority, "external authority"},
		{GeneralizationEffectfulCapture, "effectful capture"},
		{GeneralizationUnsafeAssumption, "unsafe assumption"},
		{GeneralizationUnknownAuthority, "unresolved authority"},
	} {
		if facts.Has(entry.barrier) {
			reasons = append(reasons, entry.name)
		}
	}
	return reasons
}

func (facts GeneralizationFacts) String() string {
	if facts.Safe() {
		return "safe to generalize"
	}
	return "cannot generalize: " + strings.Join(facts.Reasons(), ", ")
}

// GeneralizeWithFacts performs ordinary free-variable generalization only when
// the authority/effect/region facts prove that universal quantification is safe.
// A blocked binding remains fully inferred but monomorphic.
func GeneralizeWithFacts(typ Type, env *TypeEnvironment, facts GeneralizationFacts) *TypeScheme {
	if facts.Safe() {
		return Generalize(typ, env)
	}
	scheme := makeMonomorphicSchemeInEnv(typ, nil, env)
	scheme.GeneralizationBarriers = facts.Barriers
	return scheme
}

// factsFromType conservatively extracts authority and region evidence already
// represented by the checker type. It recurses through data containers, but not
// through function parameters/results: accepting a function value does not
// acquire the authority that a future caller may pass to it.
func factsFromType(typ Type) GeneralizationFacts {
	facts := GeneralizationFacts{}
	var visit func(Type)
	visit = func(current Type) {
		switch t := current.(type) {
		case *AtomicType:
			facts = facts.With(GeneralizationMutableAuthority).With(GeneralizationUniqueAuthority)
		case *PrimitiveType:
			if t.Name == "ptr" || t.Name == "uptr" {
				facts = facts.With(GeneralizationExternalAuthority).With(GeneralizationUnknownAuthority)
			}
		case *ArrayType:
			visit(t.ElementType)
			if t.IsSpan {
				facts = facts.With(GeneralizationMutableAuthority).
					With(GeneralizationUniqueAuthority).
					With(GeneralizationRegionBound)
			} else if t.IsSlice {
				facts = facts.With(GeneralizationRegionBound)
			} else {
				facts = facts.With(GeneralizationMutableAuthority).
					With(GeneralizationUniqueAuthority)
			}
		case *RecordType:
			for _, field := range t.Fields {
				visit(field)
			}
		case *GenericType:
			for _, arg := range t.TypeArgs {
				visit(arg)
			}
			switch t.Name {
			case "Arena":
				facts = facts.With(GeneralizationUniqueAuthority).With(GeneralizationRegionBound)
			case "View":
				facts = facts.With(GeneralizationRegionBound)
			case "Span":
				facts = facts.With(GeneralizationMutableAuthority).
					With(GeneralizationUniqueAuthority).
					With(GeneralizationRegionBound)
			case "Mmio", "MMIO":
				facts = facts.With(GeneralizationExternalAuthority)
			}
		case *NarrowedADTVariantType:
			for _, arg := range t.TypeArgs {
				visit(arg)
			}
		case *UnionType:
			for _, member := range t.Types {
				visit(member)
			}
		case *IntersectionType:
			for _, member := range t.Types {
				visit(member)
			}
		}
	}
	if typ != nil {
		visit(typ)
	}
	return facts
}

// functionCaptureFacts identifies outer bindings referenced by a closure.
// Oak bindings are assignable, so capturing one preserves mutable authority;
// contained view/span/raw-pointer types add their more specific evidence.
// Unsafe assumptions are lexically visible in the captured function body.
func functionCaptureFacts(fn *ast.FunctionLiteral, env *TypeEnvironment) GeneralizationFacts {
	return functionCaptureFactsWithBound(fn, env, nil, nil)
}

// methodSelectorFacts propagates authority carried by the method implementation
// while keeping ordinary field selector names out of lexical binding lookup.
func methodSelectorFacts(selector *ast.IndexExpression, env *TypeEnvironment, observe func(*TypeScheme), known receiverTypes) GeneralizationFacts {
	if selector == nil || (!selector.Dot && selector.Token.Literal != ".") {
		return GeneralizationFacts{}
	}
	method, ok := selector.Index.(*ast.Identifier)
	if !ok {
		return GeneralizationFacts{Barriers: GeneralizationUnknownAuthority}
	}
	receiverType := generalizationExpressionType(selector.Left, env, known)
	adt, ok := receiverType.(*ADTType)
	if !ok {
		return GeneralizationFacts{Barriers: GeneralizationUnknownAuthority}
	}
	scheme, found := env.Get(adt.Name + "::" + method.Value)
	if !found || scheme == nil {
		return GeneralizationFacts{Barriers: GeneralizationUnknownAuthority}
	}
	if observe != nil {
		observe(scheme)
	}
	return GeneralizationFacts{Barriers: scheme.GeneralizationBarriers}
}

// receiverTypes is what one capture walk has found the calls it asked
// about to be typed as, by the call. The type of a call through a selector
// is asked of its receiver, and the receiver of `x.f().f().f()` is the
// line before it: asked afresh for each call of the line, the first call
// was typed once for every call after it, and 20,000 in a row took a
// quarter of a minute. A walk reads one environment, so what it found for
// a call it finds again.
type receiverTypes map[*ast.InvocationExpression]Type

func generalizationExpressionType(expr ast.Expression, env *TypeEnvironment, known receiverTypes) Type {
	switch e := expr.(type) {
	case *ast.Identifier:
		if scheme, found := env.Get(e.Value); found && scheme != nil {
			return scheme.Monomorphic.Apply(scheme.Type)
		}
		if typ, found := env.GetType(e.Value); found {
			return typ
		}
	case *ast.InvocationExpression:
		if typ, asked := known[e]; asked {
			return typ
		}
		typ := generalizationCallType(e, env, known)
		if known != nil {
			known[e] = typ
		}
		return typ
	}
	return nil
}

// generalizationCallType is generalizationExpressionType for a call.
func generalizationCallType(e *ast.InvocationExpression, env *TypeEnvironment, known receiverTypes) Type {
	if ident, ok := e.Function.(*ast.Identifier); ok {
		if scheme, found := env.Get(ident.Value); found && scheme != nil {
			if fn, ok := scheme.Monomorphic.Apply(scheme.Type).(*FunctionType); ok {
				return fn.ReturnType
			}
		}
	}
	if selector, ok := e.Function.(*ast.IndexExpression); ok {
		if receiver, ok := generalizationExpressionType(selector.Left, env, known).(*ADTType); ok {
			if method, ok := selector.Index.(*ast.Identifier); ok {
				if scheme, found := env.Get(receiver.Name + "::" + method.Value); found && scheme != nil {
					if fn, ok := scheme.Monomorphic.Apply(scheme.Type).(*FunctionType); ok {
						return fn.ReturnType
					}
				}
			}
		}
	}
	return nil
}

// captureBindings counts the names capture analysis has entered into a set of
// bound names. Like generalizationWalks, the count depends on the programs
// checked and not on the machine, so a test can hold the cost of the
// analysis to the size of the program without timing anything
// (TestCaptureAnalysisCostIsLinearInDeclarations). It is one of the
// process's counters (internal/stats).
var captureBindings = &stats.CaptureBindings

// boundNames is the set of names that are bound at a point of a capture walk.
// A walk never copies it. The names that were bound when the walk began are
// read where they already are: in outer, the set the caller passed (the
// package-level bindings, for the template pass of resolveTemplateBarriers),
// or through enclosing, the walk of the function this one is nested in. The
// names the walk binds itself are in own, and in order in the order they
// were bound, so that a block or a match arm releases what it bound when it
// ends: order is a stack, and own holds exactly the names on it.
//
// The walk used to copy the whole set for every block and once more for
// every function. With every package-level binding in the set, checking a
// package cost its bindings times its blocks: a quarter of the time and
// three fifths of the bytes of building the largest Oak package in the tree.
type boundNames struct {
	outer     map[string]bool
	enclosing *boundNames
	own       map[string]bool
	order     []string
}

// has reports whether name is bound here: by this walk, by a walk around it,
// or in a set a caller passed.
func (b *boundNames) has(name string) bool {
	for scope := b; scope != nil; scope = scope.enclosing {
		if scope.own[name] || scope.outer[name] {
			return true
		}
	}
	return false
}

// bind makes name bound until the scope that is open in this walk is
// released. A name that is bound already stays as it is, so that a scope
// does not release a binding it did not make.
func (b *boundNames) bind(name string) {
	if b.has(name) {
		return
	}
	if b.own == nil {
		b.own = make(map[string]bool)
	}
	b.own[name] = true
	b.order = append(b.order, name)
	captureBindings.Add(1)
}

// release withdraws every binding made since order had mark entries: the
// names a block or a match arm bound, when it ends.
func (b *boundNames) release(mark int) {
	for i := len(b.order) - 1; i >= mark; i-- {
		delete(b.own, b.order[i])
	}
	b.order = b.order[:mark]
}

// observe records every scheme whose barrier can affect the result,
// including a callee whose barrier is currently empty.
func functionCaptureFactsWithBound(fn *ast.FunctionLiteral, env *TypeEnvironment, outerBound map[string]bool, observe func(*TypeScheme)) GeneralizationFacts {
	return functionCaptureFactsIn(fn, env, &boundNames{outer: outerBound}, observe)
}

// functionCaptureFactsIn is functionCaptureFactsWithBound for a function
// whose surroundings are a walk in progress: around holds the names bound
// where fn stands, and is read, never written.
func functionCaptureFactsIn(fn *ast.FunctionLiteral, env *TypeEnvironment, around *boundNames, observe func(*TypeScheme)) GeneralizationFacts {
	facts := GeneralizationFacts{}
	if fn == nil || fn.Body == nil {
		return facts
	}
	bound := &boundNames{enclosing: around}
	for _, arg := range fn.Arguments {
		if arg != nil {
			bound.bind(arg.Value)
		}
	}
	referenced := make(map[string]bool)
	var receivers receiverTypes
	var walkExpr func(ast.Expression)
	var walkStmt func(ast.Statement)
	var walkBlock func(*ast.BlockStatement, ...*ast.FunctionParameter)
	walkExpr = func(expr ast.Expression) {
		switch e := expr.(type) {
		case *ast.Identifier:
			if !bound.has(e.Value) {
				referenced[e.Value] = true
			}
		case *ast.PrefixExpression:
			walkExpr(e.Right)
		case *ast.InfixExpression:
			walkExpr(e.Left)
			walkExpr(e.Right)
		case *ast.IndexExpression:
			walkExpr(e.Left)
			// The identifier after '.' is a selector name, not a lexical
			// variable. Computed array indices still participate in capture.
			if !e.Dot && e.Token.Literal != "." {
				walkExpr(e.Index)
			}
		case *ast.SliceExpression:
			walkExpr(e.Seq)
			walkExpr(e.Low)
			walkExpr(e.High)
		case *ast.ArrayLiteral:
			for _, element := range e.Elements {
				walkExpr(element)
			}
		case *ast.RecordLiteral:
			for _, field := range e.OrderedFields() {
				walkExpr(field.Value)
			}
		case *ast.InvocationExpression:
			if selector, ok := e.Function.(*ast.IndexExpression); ok &&
				(selector.Dot || selector.Token.Literal == ".") {
				if library, ok := selector.Left.(*ast.Identifier); ok && CompilerKnownLibrary(library.Value) {
					// Compiler libraries are namespaces, not captured values or
					// authority-bearing method receivers. Their arguments still
					// participate in ordinary capture analysis.
					for _, argument := range e.Arguments {
						walkExpr(argument)
					}
					return
				}
				if receivers == nil {
					receivers = make(receiverTypes)
				}
				facts.Barriers |= methodSelectorFacts(selector, env, observe, receivers).Barriers
			}
			// The bracket of a layout builtin holds a type, and the
			// argument of offset_of a field name (docs/spec/40-records.md
			// §6b): neither is a value the body captures, whatever names
			// the type is written with (size_of[[4]Opt[T]]()).
			if indexed, ok := e.Function.(*ast.IndexExpression); ok && !indexed.Dot {
				if callee, ok := indexed.Left.(*ast.Identifier); ok && layoutBuiltinNames[callee.Value] && !bound.has(callee.Value) {
					return
				}
			}
			walkExpr(e.Function)
			for _, argument := range e.Arguments {
				walkExpr(argument)
			}
		case *ast.QuantifierExpression:
			if e.Body != nil {
				walkBlock(e.Body.Block, e.Binders...)
			}
		case *ast.BlockExpression:
			walkBlock(e.Block)
		case *ast.MatchExpression:
			walkExpr(e.Scrutinee)
			for _, arm := range e.Arms {
				if arm == nil {
					continue
				}
				// A binder is in scope for its arm, and a name that was
				// bound before the arm is still bound after it.
				mark := len(bound.order)
				for _, name := range patternBindingNames(arm.Pattern) {
					bound.bind(name)
				}
				walkExpr(arm.Body)
				bound.release(mark)
			}
		case *ast.VariantExpression:
			walkExpr(e.Payload)
		case *ast.FunctionLiteral:
			nested := functionCaptureFactsIn(e, env, bound, observe)
			facts.Barriers |= nested.Barriers
		}
	}
	walkStmt = func(stmt ast.Statement) {
		switch s := stmt.(type) {
		case *ast.ExpressionStatement:
			walkExpr(s.Expression)
		case *ast.VariableDeclaration:
			walkExpr(s.Value)
			if s.Name != nil {
				bound.bind(s.Name.Value)
				if typ := generalizationDeclaredType(s.Type, env); typ != nil {
					env.SetType(s.Name.Value, typ)
				}
			}
		case *ast.AssignmentStatement:
			if s.Name != nil && !bound.has(s.Name.Value) {
				referenced[s.Name.Value] = true
			}
			walkExpr(s.Value)
		case *ast.IndexAssignmentStatement:
			// Writes through parameters or fresh locals do not capture storage.
			// Writes rooted outside this function retain the outer authority.
			if s.Target == nil || !locallyBoundStorage(s.Target.Left, bound) {
				facts = facts.With(GeneralizationMutableAuthority).With(GeneralizationEffectfulCapture)
			}
			if s.Target != nil {
				walkExpr(s.Target)
			}
			walkExpr(s.Value)
		case *ast.IfStatement:
			walkExpr(s.Condition)
			walkBlock(s.Consequence)
			if s.Alternative != nil {
				walkStmt(s.Alternative)
			}
		case *ast.WhileStatement:
			walkExpr(s.Condition)
			walkBlock(s.Body)
		case *ast.BlockStatement:
			walkBlock(s)
		case *ast.FunctionStatement:
			if s.Name != nil {
				bound.bind(s.Name.Value)
			}
			nested := functionStatementCaptureFactsIn(s, env, bound, observe)
			facts.Barriers |= nested.Barriers
		case *ast.UnsafeBlock:
			facts = facts.With(GeneralizationUnsafeAssumption)
			walkBlock(s.Body)
		}
	}
	walkBlock = func(block *ast.BlockStatement, binders ...*ast.FunctionParameter) {
		if block == nil {
			return
		}
		// What the block binds is bound until it ends, and nothing a
		// block does unbinds a name that was bound before it began.
		mark := len(bound.order)
		outerEnv := env
		env = NewEnclosedTypeEnvironment(outerEnv)
		for _, binder := range binders {
			if binder != nil && binder.Name != nil {
				bound.bind(binder.Name.Value)
				if typ := generalizationDeclaredType(binder.Type, outerEnv); typ != nil {
					env.SetType(binder.Name.Value, typ)
				}
			}
		}
		for _, statement := range block.Statements {
			walkStmt(statement)
		}
		env = outerEnv
		bound.release(mark)
	}
	walkBlock(fn.Body)
	for name := range referenced {
		scheme, ok := env.Get(name)
		if !ok || scheme == nil {
			// Type constructors and compiler intrinsics are stateless language
			// operations, not captured values. Other missing capture metadata
			// cannot prove safety during forward summary construction.
			if _, isType := env.GetType(name); isType || isNonCapturingBuiltin(name) {
				continue
			}
			facts = facts.With(GeneralizationUnknownAuthority)
			continue
		}
		if observe != nil {
			observe(scheme)
		}
		// An ordinary named function is a direct code pointer, not an
		// environment capture. A blocked function scheme remains
		// conservative because it may carry captured authority.
		if _, isFunction := scheme.Type.(*FunctionType); isFunction && scheme.GeneralizationBarriers == 0 {
			continue
		}
		facts = facts.With(GeneralizationMutableAuthority)
		facts.Barriers |= scheme.GeneralizationBarriers
		facts.Barriers |= factsFromType(scheme.Type).Barriers
	}
	return facts
}

func generalizationDeclaredType(expr ast.Expression, env *TypeEnvironment) Type {
	switch e := expr.(type) {
	case *ast.Identifier:
		if typ, ok := env.GetType(e.Value); ok {
			return typ
		}
		switch e.Value {
		case "string":
			return &StringType{}
		case "Bool":
			return &BoolType{}
		case "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "u128",
			"int", "uint", "ptr", "uptr", "byte", "rune", "f32", "f64", "f16", "bf16", "f8e4m3", "f8e5m2":
			return &PrimitiveType{Name: e.Value}
		default:
			if e.Value != "" {
				return &ADTType{Name: e.Value}
			}
		}
	case *ast.IndexExpression:
		element := generalizationDeclaredType(e.Left, env)
		if element == nil {
			return nil
		}
		switch marker := e.Index.(type) {
		case *ast.IntegerLiteral:
			return &ArrayType{Length: marker.Value, ElementType: element}
		case *ast.Identifier:
			if marker.Value == "" {
				return &ArrayType{Length: -1, IsSlice: true, ElementType: element}
			}
			if marker.Value == "*" {
				return &ArrayType{Length: -1, IsSpan: true, ElementType: element}
			}
		}
	}
	return nil
}

func isNonCapturingBuiltin(name string) bool {
	switch name {
	case "u8", "u16", "u32", "u64", "u128",
		"i8", "i16", "i32", "i64",
		"int", "uint", "ptr", "uptr", "byte", "rune", "string", "f32", "f64", "f16", "bf16", "f8e4m3", "f8e5m2",
		"view_as", "span_as", "view", "span", "subslice",
		"len", "is_valid_utf8", "volatile_zero", "assert", "assert_eq", "assert_ne", "lane", "barrier", "simd_shuffle_xor":
		return true
	}
	// Layout introspection and static_assert are compile-time facts of a
	// type (docs/spec/40-records.md §6b), not values a body captures
	// (docs/spec/25-type-inference.md §7): a template that asks
	// size_of[T]() stays generic and instantiates at a second type.
	if layoutBuiltinNames[name] || name == "static_assert" {
		return true
	}
	if FloatIntrinsicName(name) {
		return true
	}
	_, _, _, ok := splitNarrowingFunctionName(name)
	return ok
}

func patternBindingNames(pattern ast.Pattern) []string {
	var names []string
	var visit func(ast.Pattern)
	visit = func(current ast.Pattern) {
		switch p := current.(type) {
		case *ast.BindingPattern:
			if p.Name != nil {
				names = append(names, p.Name.Value)
			}
		case *ast.VariantPattern:
			visit(p.Payload)
		}
	}
	visit(pattern)
	return names
}

type functionCaptureSummary struct {
	fn     *ast.FunctionStatement
	scheme *TypeScheme
}

// Resolve the same finite, monotone barrier equations in declaration order
// initially. A later change can only affect functions that actually read
// that scheme's barrier. Lexical and method resolution depend on names and
// declared types, which are fixed throughout this pass.
func resolveCaptureSummaries(functions []functionCaptureSummary, env *TypeEnvironment, globals map[string]bool) {
	check := func(fn functionCaptureSummary, observe func(*TypeScheme)) bool {
		factsEnv := functionFactsEnv(fn.fn, fn.scheme, env)
		facts := functionStatementCaptureFactsWithBound(fn.fn, factsEnv, globals, observe)
		if facts.Barriers&^fn.scheme.GeneralizationBarriers == 0 {
			return false
		}
		fn.scheme.GeneralizationBarriers |= facts.Barriers
		return true
	}
	// Most packages reach the fixed point in a single pass. Allocate the
	// dependency graph only when at least one summary gained a barrier.
	changed := false
	for _, fn := range functions {
		if check(fn, nil) {
			changed = true
		}
	}
	if !changed {
		return
	}
	callers := make(map[*TypeScheme][]int, len(functions))
	for _, fn := range functions {
		callers[fn.scheme] = nil
	}
	var queue []int
	queued := make([]bool, len(functions))
	update := func(i int, observe func(*TypeScheme)) {
		fn := functions[i]
		if !check(fn, observe) {
			return
		}
		for _, caller := range callers[fn.scheme] {
			if !queued[caller] {
				queued[caller] = true
				queue = append(queue, caller)
			}
		}
	}
	for i := range functions {
		update(i, func(callee *TypeScheme) {
			list, tracked := callers[callee]
			if tracked && (len(list) == 0 || list[len(list)-1] != i) {
				callers[callee] = append(list, i)
			}
		})
	}
	for head := 0; head < len(queue); head++ {
		i := queue[head]
		queued[i] = false
		update(i, nil)
	}
}

// resolveTemplateBarriers computes, for every package-level function, the
// barriers that fix a generic function's own type parameters at their first
// instantiation (docs/spec/25-type-inference.md section 7: generalization
// may not duplicate or widen authority). They are the authority barriers
// without the evidence package-level bindings contribute. A global's type
// is declared or comes from its constant initializer, so reading or writing
// it cannot reach state at a type that depends on a type parameter, and
// each specialization's body is still checked at its concrete types. An
// unsafe block, an unresolved name or a method of unknown authority still
// binds, in the function and in every package-level function that reaches
// it. Barriers only accumulate, so the iteration terminates over the finite
// barrier bitset, as resolvePredeclaredFunctionBarriers does.
func (tc *TypeChecker) resolveTemplateBarriers(program *ast.Program) {
	tc.templateBarriers = make(map[string]GeneralizationBarrier)
	globals := make(map[string]bool)
	overlay := NewEnclosedTypeEnvironment(tc.env)
	var functions []functionCaptureSummary
	for _, statement := range program.Statements {
		switch s := statement.(type) {
		case *ast.VariableDeclaration:
			if s.Name != nil {
				globals[s.Name.Value] = true
			}
		case *ast.FunctionStatement:
			if s == nil || s.Name == nil || s.Receiver != nil {
				continue
			}
			scheme, found := tc.env.Get(s.Name.Value)
			if !found {
				continue
			}
			if scheme == nil {
				tc.templateBarriers[s.Name.Value] = 0
				continue
			}
			// Template summaries have their own fixed point, starting at zero.
			copied := *scheme
			copied.GeneralizationBarriers = 0
			overlay.Set(s.Name.Value, &copied)
			functions = append(functions, functionCaptureSummary{s, &copied})
		}
	}
	resolveCaptureSummaries(functions, overlay, globals)
	for _, fn := range functions {
		tc.templateBarriers[fn.fn.Name.Value] = fn.scheme.GeneralizationBarriers
	}
}

// functionFactsEnv scopes fn's parameters, at the types of its signature,
// over env for capture analysis.
func functionFactsEnv(fn *ast.FunctionStatement, scheme *TypeScheme, env *TypeEnvironment) *TypeEnvironment {
	factsEnv := NewEnclosedTypeEnvironment(env)
	if signature, ok := scheme.Type.(*FunctionType); ok && len(signature.Parameters) == len(fn.Parameters) {
		for i, parameter := range fn.Parameters {
			if parameter != nil && parameter.Name != nil {
				factsEnv.SetType(parameter.Name.Value, signature.Parameters[i])
			}
		}
	}
	if fn.Receiver != nil && fn.Receiver.Name != nil {
		if receiverName, ok := fn.Receiver.Type.(*ast.Identifier); ok {
			factsEnv.SetType(fn.Receiver.Name.Value, &ADTType{Name: receiverName.Value})
		}
	}
	return factsEnv
}

// functionStatementCaptureFacts treats a named function declaration as the
// closure value it creates. Its name, receiver, and parameters are local binders;
// references outside that set are captures from the surrounding environment.
func functionStatementCaptureFacts(fn *ast.FunctionStatement, env *TypeEnvironment) GeneralizationFacts {
	return functionStatementCaptureFactsWithBound(fn, env, nil, nil)
}

func functionStatementCaptureFactsWithBound(fn *ast.FunctionStatement, env *TypeEnvironment, outerBound map[string]bool, observe func(*TypeScheme)) GeneralizationFacts {
	return functionStatementCaptureFactsIn(fn, env, &boundNames{outer: outerBound}, observe)
}

// functionStatementCaptureFactsIn is functionStatementCaptureFactsWithBound
// for a declaration inside a walk in progress (functionCaptureFactsIn).
func functionStatementCaptureFactsIn(fn *ast.FunctionStatement, env *TypeEnvironment, around *boundNames, observe func(*TypeScheme)) GeneralizationFacts {
	if fn == nil {
		return GeneralizationFacts{}
	}
	arguments := make([]*ast.Identifier, 0, len(fn.Parameters)+2)
	if fn.Name != nil {
		arguments = append(arguments, fn.Name)
	}
	if fn.Receiver != nil && fn.Receiver.Name != nil {
		arguments = append(arguments, fn.Receiver.Name)
	}
	for _, parameter := range fn.Parameters {
		if parameter != nil && parameter.Name != nil {
			arguments = append(arguments, parameter.Name)
		}
	}
	// A type parameter named in an explicit instantiation (`inner[T](..)`)
	// is a type, not a captured value; treating it as an unknown free
	// variable would block generalization of every template that calls
	// another template.
	for _, parameter := range fn.TypeParams {
		if parameter != nil && parameter.Name != nil {
			arguments = append(arguments, parameter.Name)
		}
	}
	var body *ast.BlockStatement
	if block, ok := fn.Body.(*ast.BlockExpression); ok {
		body = block.Block
	} else if fn.Body != nil {
		body = &ast.BlockStatement{Statements: []ast.Statement{
			&ast.ExpressionStatement{Expression: fn.Body},
		}}
	}
	return functionCaptureFactsIn(&ast.FunctionLiteral{Arguments: arguments, Body: body}, env, around, observe)
}

func conservativePatternBindingFacts(pattern ast.Pattern) map[string]GeneralizationFacts {
	result := make(map[string]GeneralizationFacts)
	unknown := GeneralizationFacts{Barriers: GeneralizationUnknownAuthority}
	for _, name := range patternBindingNames(pattern) {
		result[name] = unknown
	}
	return result
}

func (tc *TypeChecker) valueAuthorityFacts(typ Type, visiting map[string]bool) GeneralizationFacts {
	facts := factsFromType(typ)
	adtName, _, arguments, ok := adtInstantiation(typ)
	if !ok {
		return facts
	}
	// Recursive definitions can change their type arguments on every step
	// (for example Nest[T] -> Nest[[]T]); bound traversal by definition.
	if visiting[adtName] {
		return facts
	}
	visiting[adtName] = true
	defer delete(visiting, adtName)
	adt := tc.adtTypes[adtName]
	if adt == nil {
		return facts.With(GeneralizationUnknownAuthority)
	}
	for _, variant := range adt.Variants {
		bindings, _, reachable := tc.variantIndexBindings(adt, variant, arguments)
		if !reachable {
			continue
		}
		if payload := tc.instantiatedVariantPayload(adtName, variant, bindings); payload != nil {
			facts.Barriers |= tc.valueAuthorityFacts(payload, visiting).Barriers
		}
	}
	return facts
}

func (tc *TypeChecker) generalizationPatternBindingFacts(pattern ast.Pattern, expected Type) map[string]GeneralizationFacts {
	if expected == nil {
		return conservativePatternBindingFacts(pattern)
	}
	result := make(map[string]GeneralizationFacts)
	var visit func(ast.Pattern, Type)
	visit = func(current ast.Pattern, currentType Type) {
		switch p := current.(type) {
		case *ast.BindingPattern:
			if p.Name != nil {
				result[p.Name.Value] = tc.valueAuthorityFacts(currentType, make(map[string]bool))
			}
		case *ast.VariantPattern:
			adtName, _, arguments, ok := adtInstantiation(currentType)
			if !ok || p.Variant == nil {
				return
			}
			adt := tc.adtTypes[adtName]
			variant, found := tc.findADTVariant(adtName, p.Variant.Value)
			if adt == nil || !found {
				return
			}
			bindings, _, reachable := tc.variantIndexBindings(adt, variant, arguments)
			if !reachable {
				return
			}
			if p.Payload != nil {
				visit(p.Payload, tc.instantiatedVariantPayload(adtName, variant, bindings))
			}
		}
	}
	visit(pattern, expected)
	return result
}

// deriveGeneralizationFacts joins evidence from the inferred value shape and
// initializer evaluation. Unknown calls fail closed until effect summaries are
// carried in TypeScheme; closure bodies contribute captured authority rather
// than being treated as immediately executed effects.
func deriveGeneralizationFacts(typ Type, initializer ast.Expression, env *TypeEnvironment, checkers ...*TypeChecker) GeneralizationFacts {
	facts := factsFromType(typ)
	var checker *TypeChecker
	if len(checkers) > 0 {
		checker = checkers[0]
	}
	metadataBound := make(map[string]bool)
	localFacts := make(map[string]GeneralizationFacts)
	var captureScope func() (*TypeEnvironment, map[string]bool)
	var matchPatternFacts func(*ast.MatchExpression, ast.Pattern) map[string]GeneralizationFacts
	var bindingFacts func(ast.Expression) GeneralizationFacts
	var statementBindingFacts func(ast.Statement) GeneralizationFacts
	var visitExpr func(ast.Expression)
	var visitStmt func(ast.Statement)
	var visitBlock func(*ast.BlockStatement, ...*ast.FunctionParameter)

	captureScope = func() (*TypeEnvironment, map[string]bool) {
		scopedEnv := NewEnclosedTypeEnvironment(env)
		bound := make(map[string]bool, len(metadataBound))
		for name, isBound := range metadataBound {
			bound[name] = isBound
		}
		for name, local := range localFacts {
			if local.Safe() {
				continue
			}
			// Authority-bearing locals are genuine captures. Expose their
			// facts through a scoped synthetic scheme and stop suppressing
			// their names as mere lexical shadows.
			scopedEnv.Set(name, &TypeScheme{
				Type:                   &UnitType{},
				GeneralizationBarriers: local.Barriers,
			})
			delete(bound, name)
		}
		return scopedEnv, bound
	}

	matchPatternFacts = func(match *ast.MatchExpression, pattern ast.Pattern) map[string]GeneralizationFacts {
		// The compatibility entry point without a checker preserves the original
		// lexical-shadow behavior used by isolated fact-analysis callers.
		if checker == nil {
			return map[string]GeneralizationFacts{}
		}
		if match == nil {
			return conservativePatternBindingFacts(pattern)
		}
		identifier, ok := match.Scrutinee.(*ast.Identifier)
		if !ok {
			return conservativePatternBindingFacts(pattern)
		}
		if metadataBound[identifier.Value] {
			// A current lexical binder shadows any homonymous outer scheme. Until
			// local semantic types are retained here, fail closed on its payload.
			return conservativePatternBindingFacts(pattern)
		}
		scheme, ok := env.Get(identifier.Value)
		if !ok || scheme == nil {
			return conservativePatternBindingFacts(pattern)
		}
		return checker.generalizationPatternBindingFacts(pattern, scheme.Type)
	}

	bindingFacts = func(expr ast.Expression) GeneralizationFacts {
		switch e := expr.(type) {
		case *ast.Identifier:
			if local, ok := localFacts[e.Value]; ok {
				return local
			}
			if metadataBound[e.Value] {
				return GeneralizationFacts{}
			}
			if scheme, ok := env.Get(e.Value); ok && scheme != nil {
				result := factsFromType(scheme.Type)
				result.Barriers |= scheme.GeneralizationBarriers
				return result
			}
		case *ast.ArrayLiteral:
			result := GeneralizationFacts{Barriers: GeneralizationMutableAuthority}
			for _, element := range e.Elements {
				result.Barriers |= bindingFacts(element).Barriers
			}
			return result
		case *ast.RecordLiteral:
			result := GeneralizationFacts{}
			for _, field := range e.OrderedFields() {
				result.Barriers |= bindingFacts(field.Value).Barriers
			}
			return result
		case *ast.BlockExpression:
			result := GeneralizationFacts{}
			if e.Block != nil {
				for _, statement := range e.Block.Statements {
					result.Barriers |= statementBindingFacts(statement).Barriers
				}
			}
			return result
		case *ast.MatchExpression:
			result := bindingFacts(e.Scrutinee)
			namesByArm := make([][]string, len(e.Arms))
			for i, arm := range e.Arms {
				if arm == nil {
					continue
				}
				namesByArm[i] = patternBindingNames(arm.Pattern)
				armFacts := matchPatternFacts(e, arm.Pattern)
				previous := make(map[string]bool, len(namesByArm[i]))
				previousFacts := make(map[string]GeneralizationFacts, len(namesByArm[i]))
				hadFacts := make(map[string]bool, len(namesByArm[i]))
				for _, name := range namesByArm[i] {
					previous[name] = metadataBound[name]
					previousFacts[name], hadFacts[name] = localFacts[name]
					metadataBound[name] = true
					if payloadFacts, ok := armFacts[name]; ok {
						localFacts[name] = payloadFacts
					} else {
						delete(localFacts, name)
					}
				}
				result.Barriers |= bindingFacts(arm.Body).Barriers
				for _, name := range namesByArm[i] {
					if previous[name] {
						metadataBound[name] = true
					} else {
						delete(metadataBound, name)
					}
					if hadFacts[name] {
						localFacts[name] = previousFacts[name]
					} else {
						delete(localFacts, name)
					}
				}
			}
			return result
		case *ast.VariantExpression:
			return bindingFacts(e.Payload)
		case *ast.IndexExpression:
			result := bindingFacts(e.Left)
			if !e.Dot && e.Token.Literal != "." {
				result.Barriers |= bindingFacts(e.Index).Barriers
			}
			return result
		case *ast.InfixExpression:
			result := bindingFacts(e.Left)
			result.Barriers |= bindingFacts(e.Right).Barriers
			return result
		case *ast.SliceExpression:
			result := bindingFacts(e.Seq)
			result.Barriers |= GeneralizationRegionBound
			return result
		case *ast.PrefixExpression:
			result := bindingFacts(e.Right)
			if e.Operator == "&" {
				result.Barriers |= GeneralizationExternalAuthority
			}
			return result
		case *ast.FunctionLiteral:
			scopedEnv, bound := captureScope()
			return functionCaptureFactsWithBound(e, scopedEnv, bound, nil)
		case *ast.InvocationExpression:
			return GeneralizationFacts{
				Barriers: GeneralizationEffectfulCapture | GeneralizationUnknownAuthority,
			}
		}
		return GeneralizationFacts{}
	}

	statementBindingFacts = func(stmt ast.Statement) GeneralizationFacts {
		switch s := stmt.(type) {
		case *ast.ExpressionStatement:
			return bindingFacts(s.Expression)
		case *ast.VariableDeclaration:
			return bindingFacts(s.Value)
		case *ast.AssignmentStatement:
			return bindingFacts(s.Value)
		case *ast.IndexAssignmentStatement:
			result := GeneralizationFacts{
				Barriers: GeneralizationMutableAuthority | GeneralizationEffectfulCapture,
			}
			if s.Target != nil {
				result.Barriers |= bindingFacts(s.Target).Barriers
			}
			result.Barriers |= bindingFacts(s.Value).Barriers
			return result
		case *ast.IfStatement:
			result := bindingFacts(s.Condition)
			if s.Consequence != nil {
				result.Barriers |= statementBindingFacts(s.Consequence).Barriers
			}
			if s.Alternative != nil {
				result.Barriers |= statementBindingFacts(s.Alternative).Barriers
			}
			return result
		case *ast.WhileStatement:
			result := bindingFacts(s.Condition)
			if s.Body != nil {
				for _, inner := range s.Body.Statements {
					result.Barriers |= statementBindingFacts(inner).Barriers
				}
			}
			return result
		case *ast.BlockStatement:
			result := GeneralizationFacts{}
			for _, inner := range s.Statements {
				result.Barriers |= statementBindingFacts(inner).Barriers
			}
			return result
		case *ast.UnsafeBlock:
			result := GeneralizationFacts{Barriers: GeneralizationUnsafeAssumption}
			if s.Body != nil {
				for _, inner := range s.Body.Statements {
					result.Barriers |= statementBindingFacts(inner).Barriers
				}
			}
			return result
		case *ast.FunctionStatement:
			scopedEnv, bound := captureScope()
			return functionStatementCaptureFactsWithBound(s, scopedEnv, bound, nil)
		}
		return GeneralizationFacts{}
	}

	visitExpr = func(expr ast.Expression) {
		switch e := expr.(type) {
		case nil:
			return
		case *ast.Identifier:
			if metadataBound[e.Value] {
				if local, ok := localFacts[e.Value]; ok {
					facts.Barriers |= local.Barriers
				}
				return
			}
			if scheme, ok := env.Get(e.Value); ok && scheme != nil {
				facts.Barriers |= scheme.GeneralizationBarriers
			}
		case *ast.FunctionLiteral:
			scopedEnv, bound := captureScope()
			facts.Barriers |= functionCaptureFactsWithBound(e, scopedEnv, bound, nil).Barriers
		case *ast.InvocationExpression:
			facts = facts.With(GeneralizationEffectfulCapture).With(GeneralizationUnknownAuthority)
			visitExpr(e.Function)
			for _, argument := range e.Arguments {
				visitExpr(argument)
			}
		case *ast.PrefixExpression:
			visitExpr(e.Right)
		case *ast.InfixExpression:
			visitExpr(e.Left)
			visitExpr(e.Right)
		case *ast.IndexExpression:
			visitExpr(e.Left)
			// A dotted identifier is a selector name, not a lexical binding.
			// Computed indices remain ordinary expressions and propagate metadata.
			if !e.Dot && e.Token.Literal != "." {
				visitExpr(e.Index)
			}
		case *ast.SliceExpression:
			visitExpr(e.Seq)
			visitExpr(e.Low)
			visitExpr(e.High)
		case *ast.ArrayLiteral:
			for _, element := range e.Elements {
				visitExpr(element)
			}
		case *ast.RecordLiteral:
			for _, field := range e.OrderedFields() {
				visitExpr(field.Value)
			}
		case *ast.QuantifierExpression:
			if e.Body != nil {
				visitBlock(e.Body.Block, e.Binders...)
			}
		case *ast.BlockExpression:
			visitBlock(e.Block)
		case *ast.MatchExpression:
			visitExpr(e.Scrutinee)
			for _, arm := range e.Arms {
				if arm == nil {
					continue
				}
				names := patternBindingNames(arm.Pattern)
				armFacts := matchPatternFacts(e, arm.Pattern)
				previousBound := make(map[string]bool, len(names))
				previousFacts := make(map[string]GeneralizationFacts, len(names))
				hadFacts := make(map[string]bool, len(names))
				for _, name := range names {
					previousBound[name] = metadataBound[name]
					previousFacts[name], hadFacts[name] = localFacts[name]
					metadataBound[name] = true
					if payloadFacts, ok := armFacts[name]; ok {
						localFacts[name] = payloadFacts
					} else {
						delete(localFacts, name)
					}
				}
				visitExpr(arm.Body)
				for _, name := range names {
					if previousBound[name] {
						metadataBound[name] = true
					} else {
						delete(metadataBound, name)
					}
					if hadFacts[name] {
						localFacts[name] = previousFacts[name]
					} else {
						delete(localFacts, name)
					}
				}
			}
		case *ast.VariantExpression:
			visitExpr(e.Payload)
		}
	}
	visitStmt = func(stmt ast.Statement) {
		switch s := stmt.(type) {
		case *ast.ExpressionStatement:
			visitExpr(s.Expression)
		case *ast.VariableDeclaration:
			visitExpr(s.Value)
			if s.Name != nil {
				metadataBound[s.Name.Value] = true
				localFacts[s.Name.Value] = bindingFacts(s.Value)
			}
		case *ast.AssignmentStatement:
			visitExpr(s.Value)
			assigned := bindingFacts(s.Value)
			if s.Name != nil && metadataBound[s.Name.Value] {
				local := localFacts[s.Name.Value]
				local.Barriers |= assigned.Barriers
				localFacts[s.Name.Value] = local
				break
			}
			if s.Name != nil {
				// Updating an outer binding is itself an effectful mutable
				// capture, independently of the authority carried by the RHS.
				facts = facts.With(GeneralizationMutableAuthority).With(GeneralizationEffectfulCapture)
				facts.Barriers |= assigned.Barriers
				if scheme, ok := env.Get(s.Name.Value); ok && scheme != nil {
					facts.Barriers |= scheme.GeneralizationBarriers
					facts.Barriers |= factsFromType(scheme.Type).Barriers
				}
			}
		case *ast.IndexAssignmentStatement:
			facts = facts.With(GeneralizationMutableAuthority).With(GeneralizationEffectfulCapture)
			if s.Target != nil {
				visitExpr(s.Target)
				facts.Barriers |= bindingFacts(s.Target).Barriers
			}
			visitExpr(s.Value)
			facts.Barriers |= bindingFacts(s.Value).Barriers
		case *ast.IfStatement:
			visitExpr(s.Condition)
			visitBlock(s.Consequence)
			if s.Alternative != nil {
				visitStmt(s.Alternative)
			}
		case *ast.WhileStatement:
			visitExpr(s.Condition)
			visitBlock(s.Body)
		case *ast.BlockStatement:
			visitBlock(s)
		case *ast.UnsafeBlock:
			facts = facts.With(GeneralizationUnsafeAssumption)
			visitBlock(s.Body)
		case *ast.FunctionStatement:
			scopedEnv, bound := captureScope()
			functionFacts := functionStatementCaptureFactsWithBound(s, scopedEnv, bound, nil)
			facts.Barriers |= functionFacts.Barriers
			if s.Name != nil {
				metadataBound[s.Name.Value] = true
				localFacts[s.Name.Value] = functionFacts
			}
		}
	}
	visitBlock = func(block *ast.BlockStatement, binders ...*ast.FunctionParameter) {
		if block == nil {
			return
		}
		outerBound := metadataBound
		outerFacts := localFacts
		metadataBound = make(map[string]bool, len(outerBound))
		localFacts = make(map[string]GeneralizationFacts, len(outerFacts))
		for name, isBound := range outerBound {
			metadataBound[name] = isBound
		}
		for name, local := range outerFacts {
			localFacts[name] = local
		}
		for _, binder := range binders {
			if binder != nil && binder.Name != nil {
				metadataBound[binder.Name.Value] = true
				delete(localFacts, binder.Name.Value)
			}
		}
		for _, statement := range block.Statements {
			visitStmt(statement)
		}
		for _, binder := range binders {
			if binder != nil && binder.Name != nil {
				// A quantifier binder can shadow an inherited local.
				delete(localFacts, binder.Name.Value)
			}
		}
		// New nested declarations leave with the block, but authority updates
		// to inherited locals are monotone dataflow facts and survive scope exit.
		for name := range outerBound {
			if updated, ok := localFacts[name]; ok {
				outerFacts[name] = updated
			}
		}
		metadataBound = outerBound
		localFacts = outerFacts
	}
	visitExpr(initializer)
	return facts
}

func locallyBoundStorage(expr ast.Expression, bound *boundNames) bool {
	switch e := expr.(type) {
	case *ast.Identifier:
		return bound.has(e.Value)
	case *ast.IndexExpression:
		return locallyBoundStorage(e.Left, bound)
	case *ast.SliceExpression:
		return locallyBoundStorage(e.Seq, bound)
	default:
		return false
	}
}
