// Package discipline implements the bounded-execution analyses of the strict
// discipline profile (docs/spec/85-discipline.md), targeting MISRA C, NASA
// Power of Ten, and TigerStyle program shapes.
//
// Oak does not ban recursion; it requires recursion to be safe. Call ranks
// must strictly decrease across stack-consuming calls and never increase
// across tail calls — Oak.Discipline (spec/lean/Oak/Discipline.lean) proves
// this certificate bounds stack depth by the start's rank and forces every
// call cycle to be tail-only, hence eliminable. Self tail recursion in
// loop-lowerable position compiles to a loop in the backend, and mutual tail
// recursion between functions that agree by position and type to a
// trampoline; remaining tail-only cycles are accepted with a recorded
// obligation (OAK-D0102); stack-consuming cycles are rejected (OAK-D0101).
package discipline

import (
	"fmt"
	"sort"
	"sync/atomic"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/callgraph"
	"github.com/SCKelemen/oak/internal/stats"
	"github.com/SCKelemen/oak/typechecker"
)

const (
	// CodeStackRecursion rejects call cycles that consume stack frames:
	// recursion without a tail-only shape (or a future declared bound) has
	// no static stack bound.
	CodeStackRecursion diagnostic.Code = "OAK-D0101"
	// CodeTailRecursionObligation records tail-only cycles the backend does
	// not lower (docs/spec/85-discipline.md section 2 lists them): their
	// tail calls stay calls, so the stack they use is bounded only where a
	// later stage eliminates them. `oak vet` lists the record and a build
	// prints it.
	CodeTailRecursionObligation diagnostic.Code = "OAK-D0102"
)

// builtin call targets that never form call-graph edges.
var builtinCallees = map[string]bool{
	"view": true, "span": true, "subslice": true,
	"view_as": true, "span_as": true, "assert": true, "assert_eq": true, "assert_ne": true,
	"is_valid_utf8": true,
	"address_of":    true, "size_of": true, "align_of": true, "offset_of": true, "static_assert": true,
}

type callEdge struct {
	callee   string
	tail     bool
	indirect bool
	site     ast.Node
}

// Result carries the analysis outcome.
type Result struct {
	// Ranks is the certificate: for every stack call rank(callee) < rank(caller),
	// for every tail call rank(callee) <= rank(caller) (Oak.Discipline.Ranked).
	Ranks map[string]int
	// LoopLowered names functions whose recursion is exactly self tail calls
	// in loop-lowerable position; the C backend compiles these to loops.
	LoopLowered map[string]bool
	// TrampolineGroups are all-tail cycles of two or more functions that
	// take the same parameter types in the same order and return the same
	// type, whose member calls all sit in result position;
	// the C backend merges each group into one state-machine loop, so the
	// whole cycle runs in a single frame. Members are sorted.
	TrampolineGroups [][]string
	// TailCycles are the all-tail call cycles recorded as OAK-D0102
	// obligations, in analysis order; the REPL states them in Lean's terms
	// (Oak.Discipline.Ranked over the cycle's edges).
	TailCycles  []TailCycle
	diagnostics []*diagnostic.Diagnostic
}

// TailCycle is one recorded tail-only cycle: its members (sorted) and the
// internal call edges, all of them tail calls.
type TailCycle struct {
	Members []string
	Edges   []CallEdge
	Site    ast.Node
}

// CallEdge is one call in a cycle: Caller invokes Callee; Tail reports tail
// position.
type CallEdge struct {
	Caller string
	Callee string
	Tail   bool
}

// Diagnostics returns the discipline findings, errors first.
func (r *Result) Diagnostics() []*diagnostic.Diagnostic {
	return r.diagnostics
}

// AnalyzeProgram checks the bounded-execution discipline of every callable
// and loop in the program.
func AnalyzeProgram(program *ast.Program) *Result {
	return AnalyzeProgramWithTypes(program, nil)
}

// AnalyzeProgramWithTypes checks bounded-execution discipline using checked
// expression types and resolved call bindings when available.
func AnalyzeProgramWithTypes(program *ast.Program, tc *typechecker.TypeChecker) *Result {
	result := analyzeCalls(program, tc)
	if program != nil {
		result.analyzeLoops(program, tc)
	}
	return result
}

// TrampolineGroups returns the tail cycles the C backend merges into one
// engine each (Result.TrampolineGroups). The backend asks with the checker's
// types, as the compile pipeline's gate does (AnalyzeProgramWithTypes): the
// call graph drawn without them gives a call through a function value an
// edge to every function of the right arity that is used as a value, which
// can join a cycle to functions that never reach it and keep the backend
// from lowering a cycle the gate accepted without a record
// (docs/spec/85-discipline.md section 2).
func TrampolineGroups(program *ast.Program, tc *typechecker.TypeChecker) [][]string {
	return analyzeCalls(program, tc).TrampolineGroups
}

// analyzeCalls ranks the call graph and applies the recursion policy to
// each of its cycles.
func analyzeCalls(program *ast.Program, tc *typechecker.TypeChecker) *Result {
	result := &Result{
		Ranks:       make(map[string]int),
		LoopLowered: make(map[string]bool),
	}
	if program == nil {
		return result
	}

	graph := buildCallGraph(program, tc)

	components := callgraph.Components(graph.order, func(name string) []callEdge { return graph.edges[name] },
		func(edge callEdge) string { return edge.callee })

	// Tarjan emits components callees-first, which is exactly the certificate
	// order: rank(callee SCC) < rank(caller SCC), equal ranks inside an SCC.
	for rank, component := range components {
		for _, name := range component {
			result.Ranks[name] = rank
		}
	}

	for _, component := range components {
		result.classifyComponent(component, graph.functions, graph.edges)
	}
	return result
}

// classifyComponent applies the recursion policy to one strongly connected
// component of the call graph.
func (r *Result) classifyComponent(component []string, functions map[string]*ast.FunctionStatement, edges map[string][]callEdge) {
	members := make(map[string]bool, len(component))
	for _, name := range component {
		members[name] = true
	}

	var internalStack, internalTail []struct {
		caller string
		edge   callEdge
	}
	for _, caller := range component {
		for _, edge := range edges[caller] {
			if !members[edge.callee] {
				continue
			}
			labeled := struct {
				caller string
				edge   callEdge
			}{caller, edge}
			if edge.tail {
				internalTail = append(internalTail, labeled)
			} else {
				internalStack = append(internalStack, labeled)
			}
		}
	}

	if len(internalStack) == 0 && len(internalTail) == 0 {
		return // not recursive
	}

	sorted := append([]string(nil), component...)
	sort.Strings(sorted)

	if len(internalStack) > 0 {
		first := internalStack[0]
		d := diagnostic.NewDiagnosticFromNodeWithCode(first.edge.site, "discipline", string(CodeStackRecursion),
			fmt.Sprintf("recursion through %v consumes stack frames without a static bound", sorted))
		for _, call := range internalStack {
			msg := fmt.Sprintf("%s calls %s outside tail position, so each iteration consumes a frame", call.caller, call.edge.callee)
			if call.edge.indirect {
				msg = fmt.Sprintf("%s may call %s indirectly through a function value, so each iteration consumes a frame", call.caller, call.edge.callee)
			}
			d.AddSecondary(diagnostic.NodeToRange(call.edge.site), msg)
		}
		d.AddNote("the strict profile requires statically bounded stack depth (docs/spec/85-discipline.md)")
		d.AddHelp("make the recursive calls tail calls so they compile to loops, or restructure into an explicit loop")
		r.diagnostics = append(r.diagnostics, d)
		return
	}

	// Tail-only cycle. A single function whose self tail calls all sit in
	// loop-lowerable position compiles to a loop: safe, silent.
	if len(component) == 1 && functions[component[0]] != nil && selfTailLoop(functions[component[0]]) {
		r.LoopLowered[component[0]] = true
		return
	}

	// A multi-function all-tail cycle with matching signatures and
	// result-position calls compiles to one trampoline: safe, silent.
	if len(component) >= 2 && TrampolineLowerable(sorted, functions) {
		r.TrampolineGroups = append(r.TrampolineGroups, sorted)
		return
	}

	first := internalTail[0]
	cycle := TailCycle{Members: sorted, Site: first.edge.site}
	for _, call := range internalTail {
		cycle.Edges = append(cycle.Edges, CallEdge{Caller: call.caller, Callee: call.edge.callee, Tail: true})
	}
	r.TailCycles = append(r.TailCycles, cycle)
	d := diagnostic.NewDiagnosticFromNodeWithCode(first.edge.site, "discipline", string(CodeTailRecursionObligation),
		fmt.Sprintf("tail recursion through %v relies on tail-call elimination the backend does not guarantee yet", sorted))
	d.Severity = diagnostic.SeverityWarning
	d.AddNote("every call in this cycle is a tail call, so the cycle is eliminable; direct self tail recursion in result position already compiles to a loop")
	help := "restructure into direct self tail recursion, a cycle of package functions that take and return the same types, or an explicit loop"
	explained := false
	for _, name := range sorted {
		if variadicParameter(functions[name]) {
			d.AddNote(fmt.Sprintf("%s takes a variadic parameter: its trailing arguments are a stack array of the calling frame, which a loop that reuses the frame cannot hold, so a tail call to it stays a call", name))
			help = fmt.Sprintf("write the iteration as an explicit loop, or give %s a fixed parameter list", name)
			explained = true
			break
		}
		if fn := functions[name]; fn != nil && tailCallBorrowsFrame(fn, lowerableTailInvocations(fn.Body)) {
			d.AddNote(fmt.Sprintf("%s passes a borrow of its own stack frame into a tail call, which a loop that reuses the frame would overwrite before the next iteration reads it, so the call stays a call", name))
			help = fmt.Sprintf("pass caller-owned storage or values by copy instead of borrowing a local of %s into the tail call", name)
			explained = true
			break
		}
	}
	if !explained {
		for _, name := range sorted {
			if fn := functions[name]; fn != nil && fn.Receiver != nil {
				d.AddNote(fmt.Sprintf("%s is a method: its own call is the dotted form, which would rebind the receiver too, so a tail call to it stays a call", name))
				help = "write the iteration as an explicit loop, or as package functions that take the receiver as a parameter"
				explained = true
				break
			}
		}
	}
	// Functions of one cycle share a loop when they agree by position and
	// type (sameSignature); what they call their parameters is their own.
	if reference := functions[sorted[0]]; !explained && reference != nil {
		for _, name := range sorted[1:] {
			other := functions[name]
			if other == nil {
				continue
			}
			if difference := signatureDifference(reference, other); difference != "" {
				d.AddNote(fmt.Sprintf("%s, so one loop cannot hold both: the functions of a cycle share a loop when they take the same parameter types in the same order and return the same type, whatever they name the parameters", difference))
				help = "give the functions of the cycle the same parameter types and the same result type, or write the iteration as an explicit loop"
				break
			}
		}
	}
	d.AddHelp(help)
	r.diagnostics = append(r.diagnostics, d)
}

// variadicParameter reports whether fn takes a variadic tail (`rest: ...T`).
// The backend lowers a tail call by copying each argument into a temporary
// of the parameter's type and rebinding the parameters in the frame it
// reuses. A variadic parameter is a view of a stack array that belongs to the
// calling frame (docs/spec/10-syntax.md §3, "Variadic trailing parameters"):
// a temporary would copy the view and not the array, and the array of one
// iteration would be gone when the next reads it. So a cycle through such a
// function is not lowered; its calls stay calls
// (docs/spec/85-discipline.md §2).
func variadicParameter(fn *ast.FunctionStatement) bool {
	if fn == nil {
		return false
	}
	for _, param := range fn.Parameters {
		if param != nil && param.Variadic {
			return true
		}
	}
	return false
}

// inlineShapeWork counts AST visits and function-table scans performed by
// InlineHelperShape and collectCallEdges so scaling tests can verify O(N)
// behavior deterministically without timing jitter.
var inlineShapeWork atomic.Uint64

// InlineHelperShape reports whether fn is a leaf without loops: it calls no
// user-defined function, method, function literal, or function value (so it
// sits in no call cycle) and contains no while statement. Together with a
// size bound this is the shape the backend emits as a forced-inline helper,
// so composing small named operations costs nothing at any optimization level.
//
// fn is a function of the checked program. A template its body declares is
// no part of its shape (templateOfBody): the loop of a generic function
// that nothing instantiates kept the function around it from being a
// helper, where the same generic function at package level did not.
func InlineHelperShape(fn *ast.FunctionStatement, functions map[string]*ast.FunctionStatement) bool {
	return inlineHelperShape(fn, functions, walkSyntax)
}

// DeclaredHelperShape is InlineHelperShape for a function of a program no
// checker has specialized, which the source inliner asks before it copies
// the function's body into a caller (compiler/inline.go). What is copied
// is the body as it is declared, the templates it declares among the rest,
// so the judgment is of all of it.
func DeclaredHelperShape(fn *ast.FunctionStatement, functions map[string]*ast.FunctionStatement) bool {
	return inlineHelperShape(fn, functions, walkDeclared)
}

func inlineHelperShape(fn *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, walk func(ast.Node, func(ast.Node) bool)) bool {
	if fn == nil || fn.Body == nil {
		return false
	}
	for _, slot := range fn.Dispatch {
		if functions[slot.Realization] != nil {
			return false
		}
	}
	if bodyHasLoopOrIndirectCall(fn, walk) {
		return false
	}
	return len(collectCallEdges(fn, functions)) == 0
}

// bodyHasLoopOrIndirectCall reports whether fn's body contains a while loop
// or invokes a method, function literal, or function value (anything other
// than a direct identifier call or field accessor). walk is the walk of the
// body: walkSyntax for the checked program, walkDeclared for a program no
// checker has specialized.
func bodyHasLoopOrIndirectCall(fn *ast.FunctionStatement, walk func(ast.Node, func(ast.Node) bool)) bool {
	found := false
	var localBuf [8]string
	locals := localBuf[:0]
	addLocal := func(name string) {
		for _, existing := range locals {
			if existing == name {
				return
			}
		}
		locals = append(locals, name)
	}
	isLocal := func(name string) bool {
		for _, existing := range locals {
			if existing == name {
				return true
			}
		}
		return false
	}
	if fn.Receiver != nil && fn.Receiver.Name != nil {
		addLocal(fn.Receiver.Name.Value)
	}
	for _, p := range fn.Parameters {
		if p != nil && p.Name != nil {
			addLocal(p.Name.Value)
		}
	}
	var visited uint64
	walk(fn.Body, func(node ast.Node) bool {
		if found {
			return false
		}
		visited++
		switch n := node.(type) {
		case *ast.WhileStatement:
			found = true
			return false
		case *ast.VariableDeclaration:
			if n.Name != nil {
				addLocal(n.Name.Value)
			}
		case *ast.BindingPattern:
			if n.Name != nil && n.Name.Value != "_" {
				addLocal(n.Name.Value)
			}
		case *ast.FunctionLiteral:
			found = true
			return false
		case *ast.InvocationExpression:
			if _, isAccessor := n.Function.(*ast.FieldAccessorExpression); isAccessor {
				return true
			}
			if n.ResolvedMethod != "" {
				found = true
				return false
			}
			switch callee := n.Function.(type) {
			case *ast.Identifier:
				if isLocal(callee.Value) || n.CheckedBinding == ast.CallValue {
					found = true
					return false
				}
			case *ast.IndexExpression:
				if callee.Dot {
					if base, ok := callee.Left.(*ast.Identifier); ok && !isLocal(base.Value) && (base.Value == "c" || base.Value == "simd" || base.Value == "arm64") {
						return true
					}
				}
				found = true
				return false
			default:
				found = true
				return false
			}
		}
		return true
	})
	inlineShapeWork.Add(visited)
	return found
}

// SelfTailLoop reports whether fn recurses exactly through self tail calls in
// loop-lowerable (body result) position. The C backend compiles such a
// function's body to a loop, reusing the frame (Oak.Discipline: tail steps
// consume no stack depth). Methods and functions with a variadic parameter
// are not lowered.
func SelfTailLoop(fn *ast.FunctionStatement) bool {
	return selfTailLoop(fn)
}

// TrampolineLowerable reports whether a group of mutually tail-recursive
// functions can be merged into one state-machine loop by the backend: every
// member exists, all take the same parameter types in the same order and
// return the same type (sameSignature; the names of the parameters are each
// member's own), none takes a variadic parameter (variadicParameter),
// and each member's calls to group members are exactly
// one invocation in its body's result position. This is the single decision
// procedure shared by the analyzer and the backend, so no cycle is accepted
// as lowered without actually being lowered.
func TrampolineLowerable(members []string, functions map[string]*ast.FunctionStatement) bool {
	if len(members) < 2 {
		return false
	}
	memberSet := make(map[string]bool, len(members))
	for _, name := range members {
		if functions[name] == nil || functions[name].Name == nil {
			return false
		}
		memberSet[name] = true
	}
	reference := functions[members[0]]
	for _, name := range members {
		fn := functions[name]
		if fn.Receiver != nil || len(fn.TypeParams) > 0 || variadicParameter(fn) {
			return false
		}
		if !sameSignature(reference, fn) {
			return false
		}
		// Every call to a group member must sit at a lowerable tail site.
		var memberTailCalls []*ast.InvocationExpression
		for _, inv := range lowerableTailInvocations(fn.Body) {
			if memberSet[declaredCallee(inv)] {
				memberTailCalls = append(memberTailCalls, inv)
			}
		}
		if len(memberTailCalls) == 0 {
			return false
		}
		if tailCallBorrowsFrame(fn, memberTailCalls) {
			return false
		}
		total := 0
		for member := range memberSet {
			total += countCalls(fn.Body, member)
		}
		if total != len(memberTailCalls) {
			return false
		}
	}
	return true
}

// sameSignature compares two functions by position and type: the same number
// of parameters, at each position the same type as written (equal syntax
// implies equal type) and the same variadic marker, and the same result
// type. The names of the parameters take no part. The trampoline engine
// keeps one slot for each position, and a member whose names differ from
// another's reads the slots under its own (codegen emitTrampolineGroup;
// docs/spec/85-discipline.md section 2), so two functions that differ only
// in what they call a parameter are lowered alike.
func sameSignature(a, b *ast.FunctionStatement) bool {
	return signatureDifference(a, b) == ""
}

// signatureDifference names the first thing that keeps two functions of a
// tail cycle from sharing one engine, in the words of the note OAK-D0102
// carries, or "" when sameSignature holds.
func signatureDifference(a, b *ast.FunctionStatement) string {
	first, second := functionName(a), functionName(b)
	if len(a.Parameters) != len(b.Parameters) {
		return fmt.Sprintf("%s and %s take different numbers of parameters (%d and %d)", first, second, len(a.Parameters), len(b.Parameters))
	}
	for i := range a.Parameters {
		mine, theirs := a.Parameters[i], b.Parameters[i]
		if mine == nil || theirs == nil || mine.Name == nil || theirs.Name == nil {
			return fmt.Sprintf("parameter %d of %s or of %s has no name", i+1, first, second)
		}
		if typeSyntax(mine.Type) != typeSyntax(theirs.Type) || mine.Variadic != theirs.Variadic {
			return fmt.Sprintf("parameter %d is %s in %s and %s in %s", i+1,
				parameterTypeSyntax(mine), first, parameterTypeSyntax(theirs), second)
		}
	}
	if typeSyntax(a.ReturnType) != typeSyntax(b.ReturnType) {
		return fmt.Sprintf("%s returns %s and %s returns %s", first, typeSyntax(a.ReturnType), second, typeSyntax(b.ReturnType))
	}
	return ""
}

func functionName(fn *ast.FunctionStatement) string {
	if fn == nil || fn.Name == nil {
		return "a function"
	}
	return fn.Name.Value
}

func parameterTypeSyntax(param *ast.FunctionParameter) string {
	if param.Variadic {
		return "..." + typeSyntax(param.Type)
	}
	return typeSyntax(param.Type)
}

func typeSyntax(expr ast.Expression) string {
	if expr == nil {
		return "()"
	}
	return expr.String()
}

// resultInvocationOfAny returns the invocation of any member sitting in the
// body's result position, if any.
func resultInvocationOfAny(body ast.Expression, members map[string]bool) *ast.InvocationExpression {
	expr := body
	if block, ok := body.(*ast.BlockExpression); ok {
		expr = block.Result()
	}
	inv, ok := expr.(*ast.InvocationExpression)
	if !ok || inv.ResolvedMethod != "" {
		return nil
	}
	if ident, ok := inv.Function.(*ast.Identifier); ok && members[ident.Value] {
		return inv
	}
	return nil
}

func selfTailLoop(fn *ast.FunctionStatement) bool {
	if fn == nil || fn.Name == nil || fn.Body == nil || fn.Receiver != nil || variadicParameter(fn) {
		return false
	}
	name := fn.Name.Value
	// Every self call must sit at a lowerable tail site, so the backend can
	// replace each with parameter rebinding plus continue.
	var selfTailCalls []*ast.InvocationExpression
	for _, inv := range lowerableTailInvocations(fn.Body) {
		if declaredCallee(inv) == name {
			selfTailCalls = append(selfTailCalls, inv)
		}
	}
	if len(selfTailCalls) == 0 || countCalls(fn.Body, name) != len(selfTailCalls) {
		return false
	}
	return !tailCallBorrowsFrame(fn, selfTailCalls)
}

// tailCallBorrowsFrame reports whether any tail call in fn passes a borrow
// (view, span, slice, stack compound literal, or pointer) backed by storage in
// fn's own stack frame. Reusing fn's frame in a loop would destroy or overwrite
// that local storage before the next iteration reads it, turning a valid call
// into stack-use-after-scope.
func tailCallBorrowsFrame(fn *ast.FunctionStatement, tailCalls []*ast.InvocationExpression) bool {
	if fn == nil || fn.Body == nil || len(tailCalls) == 0 {
		return false
	}
	// Where the borrow checker has seen a call, its answer stands
	// (ast.FrameBorrow, borrowchecker/frame_borrow.go). It traces each
	// argument's loan to the storage that owns it, so it follows a borrow
	// through a field, a binder or a call that the spelling does not show,
	// and it tells the caller's storage behind a parameter from this
	// frame's own. The scan below decides only the calls it has not seen.
	var unchecked []*ast.InvocationExpression
	for _, call := range tailCalls {
		switch call.FrameBorrow {
		case ast.FrameBorrowLocal:
			return true
		case ast.FrameBorrowUnchecked:
			unchecked = append(unchecked, call)
		}
	}
	if len(unchecked) == 0 {
		return false
	}
	tailCalls = unchecked
	frameVars := make(map[string]bool)
	viewLocals := make(map[string]bool)
	for _, p := range fn.Parameters {
		if p != nil && p.Name != nil {
			frameVars[p.Name.Value] = true
			if isCallerBorrowedType(p.Type) {
				viewLocals[p.Name.Value] = true
			}
		}
	}
	var collectDecls func(ast.Expression)
	var collectStmtDecls func(ast.Statement)
	var collectPatternDecls func(ast.Pattern)
	collectPatternDecls = func(pat ast.Pattern) {
		switch p := pat.(type) {
		case *ast.BindingPattern:
			if p.Name != nil && p.Name.Value != "_" {
				frameVars[p.Name.Value] = true
			}
		case *ast.VariantPattern:
			if p.Payload != nil {
				collectPatternDecls(p.Payload)
			}
		}
	}
	collectDecls = func(expr ast.Expression) {
		switch e := expr.(type) {
		case *ast.BlockExpression:
			if e.Block != nil {
				for _, s := range e.Block.Statements {
					collectStmtDecls(s)
				}
			}
		case *ast.MatchExpression:
			collectDecls(e.Scrutinee)
			for _, arm := range e.Arms {
				if arm != nil {
					collectPatternDecls(arm.Pattern)
					collectDecls(arm.Body)
				}
			}
		case *ast.InvocationExpression:
			collectDecls(e.Function)
			for _, a := range e.Arguments {
				collectDecls(a)
			}
		case *ast.InfixExpression:
			collectDecls(e.Left)
			collectDecls(e.Right)
		case *ast.PrefixExpression:
			collectDecls(e.Right)
		case *ast.IndexExpression:
			collectDecls(e.Left)
			collectDecls(e.Index)
		case *ast.SliceExpression:
			collectDecls(e.Seq)
			collectDecls(e.Low)
			collectDecls(e.High)
		case *ast.ArrayLiteral:
			for _, el := range e.Elements {
				collectDecls(el)
			}
		case *ast.RecordLiteral:
			for _, f := range e.OrderedFields() {
				collectDecls(f.Value)
			}
		case *ast.VariantExpression:
			collectDecls(e.Payload)
		}
	}
	collectStmtDecls = func(stmt ast.Statement) {
		switch s := stmt.(type) {
		case *ast.VariableDeclaration:
			if s.Name != nil {
				frameVars[s.Name.Value] = true
				if isCallerBorrowedType(s.Type) {
					viewLocals[s.Name.Value] = true
				}
			}
			collectDecls(s.Value)
		case *ast.AssignmentStatement:
			collectDecls(s.Value)
		case *ast.IndexAssignmentStatement:
			if s.Target != nil {
				collectDecls(s.Target.Left)
				collectDecls(s.Target.Index)
			}
			collectDecls(s.Value)
		case *ast.ExpressionStatement:
			collectDecls(s.Expression)
		case *ast.WhileStatement:
			collectDecls(s.Condition)
			if s.Body != nil {
				for _, inner := range s.Body.Statements {
					collectStmtDecls(inner)
				}
			}
		case *ast.IfStatement:
			collectDecls(s.Condition)
			if s.Consequence != nil {
				for _, inner := range s.Consequence.Statements {
					collectStmtDecls(inner)
				}
			}
			if s.Alternative != nil {
				collectStmtDecls(s.Alternative)
			}
		case *ast.BlockStatement:
			for _, inner := range s.Statements {
				collectStmtDecls(inner)
			}
		case *ast.UnsafeBlock:
			if s.Body != nil {
				for _, inner := range s.Body.Statements {
					collectStmtDecls(inner)
				}
			}
		}
	}
	collectDecls(fn.Body)

	// Propagate inferred view/span bindings and frame-borrow taint to a fixed point.
	tainted := make(map[string]bool)
	var exprBorrows func(ast.Expression) bool
	exprBorrows = func(expr ast.Expression) bool {
		switch e := expr.(type) {
		case nil:
			return false
		case *ast.Identifier:
			return tainted[e.Value]
		case *ast.PrefixExpression:
			if e.Operator == "&" {
				if root, ok := rootIdentOf(e.Right); ok && frameVars[root] {
					return true
				}
			}
			return exprBorrows(e.Right)
		case *ast.SliceExpression:
			if exprBorrows(e.Seq) {
				return true
			}
			if id, ok := e.Seq.(*ast.Identifier); ok && viewLocals[id.Value] {
				return false
			}
			if root, ok := rootIdentOf(e.Seq); ok && frameVars[root] {
				return true
			}
			return false
		case *ast.IndexExpression:
			// A field or an element of a value that carries a borrow
			// carries it: `c.data` of a local record over a local.
			return exprBorrows(e.Left)
		case *ast.ArrayLiteral:
			return isCallerBorrowedType(e.Type)
		case *ast.InvocationExpression:
			if id, ok := e.Function.(*ast.Identifier); ok {
				switch id.Value {
				case "address_of":
					if len(e.Arguments) > 0 {
						if root, ok := rootIdentOf(e.Arguments[0]); ok && frameVars[root] {
							return true
						}
					}
					return false
				case "core_slice":
					if len(e.Arguments) > 0 {
						seq := e.Arguments[0]
						if exprBorrows(seq) {
							return true
						}
						if sid, ok := seq.(*ast.Identifier); ok && viewLocals[sid.Value] {
							return false
						}
						if root, ok := rootIdentOf(seq); ok && frameVars[root] {
							return true
						}
					}
					return false
				}
			}
			for _, a := range e.Arguments {
				if exprBorrows(a) {
					return true
				}
			}
			return false
		case *ast.MatchExpression:
			for _, arm := range e.Arms {
				if arm != nil && exprBorrows(arm.Body) {
					return true
				}
			}
			return false
		case *ast.BlockExpression:
			if result := e.Result(); result != nil {
				return exprBorrows(result)
			}
			return false
		case *ast.RecordLiteral:
			for _, f := range e.OrderedFields() {
				if exprBorrows(f.Value) {
					return true
				}
			}
			return false
		case *ast.VariantExpression:
			return exprBorrows(e.Payload)
		}
		return false
	}

	var exprIsView func(ast.Expression) bool
	exprIsView = func(expr ast.Expression) bool {
		switch e := expr.(type) {
		case *ast.Identifier:
			return viewLocals[e.Value]
		case *ast.InvocationExpression:
			if id, ok := e.Function.(*ast.Identifier); ok {
				switch id.Value {
				case "subslice", "view_as", "span_as", "core_slice":
					return len(e.Arguments) > 0 && exprIsView(e.Arguments[0])
				}
			}
		case *ast.SliceExpression:
			return exprIsView(e.Seq)
		case *ast.BlockExpression:
			if result := e.Result(); result != nil {
				return exprIsView(result)
			}
		}
		return false
	}

	var scanStmt func(ast.Statement) bool
	var scanExpr func(ast.Expression) bool
	scanExpr = func(expr ast.Expression) bool {
		changed := false
		switch e := expr.(type) {
		case *ast.BlockExpression:
			if e.Block != nil {
				for _, s := range e.Block.Statements {
					if scanStmt(s) {
						changed = true
					}
				}
			}
		case *ast.MatchExpression:
			if scanExpr(e.Scrutinee) {
				changed = true
			}
			// A pattern's binder names the scrutinee or a part of it, so
			// it borrows what the scrutinee does.
			borrowed := exprBorrows(e.Scrutinee)
			for _, arm := range e.Arms {
				if arm == nil {
					continue
				}
				if borrowed {
					walkSyntaxAll(arm.Pattern, func(node ast.Node) {
						if b, ok := node.(*ast.BindingPattern); ok && b.Name != nil && !tainted[b.Name.Value] {
							tainted[b.Name.Value] = true
							changed = true
						}
					})
				}
				if scanExpr(arm.Body) {
					changed = true
				}
			}
		}
		return changed
	}
	scanStmt = func(stmt ast.Statement) bool {
		changed := false
		switch s := stmt.(type) {
		case *ast.VariableDeclaration:
			if s.Name != nil && s.Value != nil {
				if s.Type == nil && !viewLocals[s.Name.Value] && exprIsView(s.Value) {
					viewLocals[s.Name.Value] = true
					changed = true
				}
				if !isScalarTypeSyntax(s.Type) && !tainted[s.Name.Value] {
					if exprBorrows(s.Value) || (isCallerBorrowedType(s.Type) && containsArrayLiteral(s.Value)) {
						tainted[s.Name.Value] = true
						changed = true
					}
				}
			}
			if scanExpr(s.Value) {
				changed = true
			}
		case *ast.AssignmentStatement:
			if s.Name != nil && s.Value != nil && !tainted[s.Name.Value] && (exprBorrows(s.Value) || (viewLocals[s.Name.Value] && containsArrayLiteral(s.Value))) {
				tainted[s.Name.Value] = true
				changed = true
			}
			if scanExpr(s.Value) {
				changed = true
			}
		case *ast.ExpressionStatement:
			if scanExpr(s.Expression) {
				changed = true
			}
		case *ast.WhileStatement:
			if s.Body != nil {
				for _, inner := range s.Body.Statements {
					if scanStmt(inner) {
						changed = true
					}
				}
			}
		case *ast.IfStatement:
			if s.Consequence != nil {
				for _, inner := range s.Consequence.Statements {
					if scanStmt(inner) {
						changed = true
					}
				}
			}
			if s.Alternative != nil && scanStmt(s.Alternative) {
				changed = true
			}
		case *ast.BlockStatement:
			for _, inner := range s.Statements {
				if scanStmt(inner) {
					changed = true
				}
			}
		case *ast.UnsafeBlock:
			if s.Body != nil {
				for _, inner := range s.Body.Statements {
					if scanStmt(inner) {
						changed = true
					}
				}
			}
		}
		return changed
	}
	for scanExpr(fn.Body) {
	}

	for _, call := range tailCalls {
		for i, arg := range call.Arguments {
			if i >= len(fn.Parameters) || fn.Parameters[i] == nil {
				break
			}
			paramType := fn.Parameters[i].Type
			if isScalarTypeSyntax(paramType) {
				continue
			}
			if exprBorrows(arg) {
				return true
			}
			if isCallerBorrowedType(paramType) && containsArrayLiteral(arg) {
				return true
			}
		}
	}
	return false
}

func isScalarTypeSyntax(expr ast.Expression) bool {
	id, ok := expr.(*ast.Identifier)
	if !ok {
		return false
	}
	switch id.Value {
	case "u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64",
		"f16", "f32", "f64", "bf16", "f8e4m3", "f8e5m2", "Bool", "byte", "rune", "()":
		return true
	}
	return false
}

func isCallerBorrowedType(expr ast.Expression) bool {
	idx, ok := expr.(*ast.IndexExpression)
	if !ok {
		return false
	}
	if marker, ok := idx.Index.(*ast.Identifier); ok && (marker.Value == "" || marker.Value == "*") {
		return true
	}
	root := idx.Left
	for {
		nested, isIdx := root.(*ast.IndexExpression)
		if !isIdx {
			break
		}
		root = nested.Left
	}
	if id, ok := root.(*ast.Identifier); ok {
		switch id.Value {
		case "View", "Span", "Buffer":
			return true
		}
	}
	return false
}

func rootIdentOf(expr ast.Expression) (string, bool) {
	for {
		switch e := expr.(type) {
		case *ast.Identifier:
			return e.Value, true
		case *ast.IndexExpression:
			expr = e.Left
		case *ast.SliceExpression:
			expr = e.Seq
		case *ast.InvocationExpression:
			if id, ok := e.Function.(*ast.Identifier); ok && (id.Value == "core_index" || id.Value == "core_slice") && len(e.Arguments) > 0 {
				expr = e.Arguments[0]
				continue
			}
			return "", false
		default:
			return "", false
		}
	}
}

func containsArrayLiteral(expr ast.Expression) bool {
	switch e := expr.(type) {
	case *ast.ArrayLiteral:
		return true
	case *ast.BlockExpression:
		if result := e.Result(); result != nil {
			return containsArrayLiteral(result)
		}
	case *ast.MatchExpression:
		for _, arm := range e.Arms {
			if arm != nil && containsArrayLiteral(arm.Body) {
				return true
			}
		}
	case *ast.InvocationExpression:
		if id, ok := e.Function.(*ast.Identifier); ok {
			switch id.Value {
			case "view", "span", "subslice", "view_as", "span_as", "core_slice":
				if len(e.Arguments) > 0 {
					return containsArrayLiteral(e.Arguments[0])
				}
			}
		}
	}
	return false
}

// LowerableMatchShape reports whether the backend can lower this match to
// guarded statements in return position: a Boolean conditional evaluates its
// scrutinee once, and any other scrutinee is hoisted into a temporary when it
// is not an identifier, so every arm pattern the C emitter guards lowers cleanly.
// This is the single decision procedure shared by the analyzer and the backend.
func LowerableMatchShape(m *ast.MatchExpression) bool {
	if m == nil || m.Scrutinee == nil || len(m.Arms) == 0 {
		return false
	}
	if _, _, conditional := m.BoolBranches(); conditional {
		return true
	}
	for _, arm := range m.Arms {
		if arm == nil {
			return false
		}
		switch pattern := arm.Pattern.(type) {
		case *ast.LiteralPattern, *ast.WildcardPattern:
		case *ast.BindingPattern:
			// `_` parses as a binding named "_": semantically the wildcard.
			// A named catch-all (`| other => ...`) binds the scrutinee; the
			// backend declares it before the arm body (codegen
			// emitCatchAllBinding).
			if pattern.Name == nil {
				return false
			}
		case *ast.VariantPattern:
			// ADT arms lower when the payload pattern is absent, a plain
			// binding, a wildcard/literal, or a guardable nested variant;
			// nested bindings fail closed.
			switch payload := pattern.Payload.(type) {
			case nil:
			case *ast.BindingPattern:
				if payload.Name == nil {
					return false
				}
			case *ast.WildcardPattern, *ast.LiteralPattern:
				// A literal payload joins the tag guard (codegen
				// emitPayloadLiteralGuard).
			case *ast.VariantPattern:
				// A nested variant joins the guard as the payload's own tag,
				// with its literal and nested variant tests under it
				// (codegen emitPayloadGuardAt); a binding under it fails
				// closed.
				if !nestedPatternGuardable(payload) {
					return false
				}
			default:
				return false
			}
		default:
			return false
		}
	}
	return true
}

// nestedPatternGuardable reports a nested variant pattern the C guard can
// express: tags, literals and wildcards all the way down, no binding.
func nestedPatternGuardable(pattern *ast.VariantPattern) bool {
	switch inner := pattern.Payload.(type) {
	case nil, *ast.WildcardPattern, *ast.LiteralPattern:
		return true
	case *ast.BindingPattern:
		return inner.Name == nil || inner.Name.Value == "_"
	case *ast.VariantPattern:
		return nestedPatternGuardable(inner)
	}
	return false
}

// NestedBinding returns the name a variant pattern binds under a nested
// variant (`v` in `.Some(.Ok(v))`), or nil. It is the pattern shape that
// nestedPatternGuardable refuses: a nested variant joins the arm's guard as
// a test of the payload's tag, and a guard has nowhere to declare a name.
// The compiler reports it before any backend runs
// (compiler/match_lowering.go), with this procedure, so the report and the
// backend's guard cannot disagree.
func NestedBinding(pattern *ast.VariantPattern) *ast.BindingPattern {
	if pattern == nil {
		return nil
	}
	nested, isVariant := pattern.Payload.(*ast.VariantPattern)
	for isVariant && nested != nil {
		switch inner := nested.Payload.(type) {
		case *ast.BindingPattern:
			if inner != nil && inner.Name != nil && inner.Name.Value != "_" {
				return inner
			}
			return nil
		case *ast.VariantPattern:
			nested = inner
		default:
			return nil
		}
	}
	return nil
}

// lowerableTailInvocations returns the invocations at positions the backend
// lowers to rebind-plus-continue: the body result, block trailing
// expressions, and arm bodies of lowerable-shape matches in those positions.
func lowerableTailInvocations(body ast.Expression) []*ast.InvocationExpression {
	var out []*ast.InvocationExpression
	var visit func(expr ast.Expression)
	visit = func(expr ast.Expression) {
		switch e := expr.(type) {
		case *ast.InvocationExpression:
			out = append(out, e)
		case *ast.BlockExpression:
			if e.Block != nil && e.Block.DeferredFrom > 0 {
				return
			}
			if result := e.Result(); result != nil {
				visit(result)
			}
		case *ast.MatchExpression:
			if !LowerableMatchShape(e) {
				return
			}
			for _, arm := range e.Arms {
				visit(arm.Body)
			}
		}
	}
	visit(body)
	return out
}

// callGraph holds the whole-program callable graph covering free functions,
// receiver methods, nested functions, function literals, and indirect calls
// through function values.
type callGraph struct {
	tc             *typechecker.TypeChecker
	order          []string
	functions      map[string]*ast.FunctionStatement
	methodsByName  map[string][]string
	methodsIndexed bool
	nestedKey      map[*ast.FunctionStatement]string
	nestedScope    map[*ast.FunctionStatement]*nameScope
	literalKey     map[*ast.FunctionLiteral]string
	literals       map[string]*ast.FunctionLiteral
	literalScope   map[*ast.FunctionLiteral]*nameScope
	globalFuncVars map[string]bool
	valueTargets   map[string]*callableTarget
	sortedTargets  []*callableTarget
	exportedFns    []*callableTarget
	edges          map[string][]callEdge
}

type callableTarget struct {
	key      string
	fnType   *typechecker.FunctionType
	arity    int
	variadic bool
}

// nameScope tracks lexically bound identifiers (locals, parameters, pattern
// binders, and nested functions) inside a callable body.
type nameScope struct {
	name      string
	nestedKey string // non-empty when bound to a nested FunctionStatement
	outer     *nameScope
	// far is what a long walk from this binding found for a name: the
	// binding of it, or nil where nothing binds it (lookup).
	far map[string]*nameScope
}

// farScope is the number of bindings a lookup passes before what it finds
// is kept in the binding it started from, and countedScope the number it
// passes before they are counted (internal/stats: scope-steps).
const (
	farScope     = 32
	countedScope = 8
)

// lookup finds the nearest binding of name from s outward. A binding and
// what is around it never change once made, so what a walk found from a
// binding is what every later walk from it finds: a walk that passed more
// than farScope bindings leaves its answer where it started, and a walk
// that comes to such a binding ends there. The binders of a row of
// matches, one in the arm of another, are a chain as long as the row
// (docs/spec/10-syntax.md section 15), and every name read at its end
// walked it: the square of the row for the body.
func (s *nameScope) lookup(name string) (*nameScope, bool) {
	steps := 0
	for cur := s; cur != nil; cur = cur.outer {
		if cur.name == name {
			s.keep(name, cur, steps)
			return cur, true
		}
		if cur.far != nil {
			if found, kept := cur.far[name]; kept {
				s.keep(name, found, steps)
				return found, found != nil
			}
		}
		steps++
	}
	s.keep(name, nil, steps)
	return nil, false
}

// keep records what a walk of steps bindings from s found for name.
func (s *nameScope) keep(name string, found *nameScope, steps int) {
	if steps <= countedScope {
		return
	}
	stats.ScopeSteps.Add(uint64(steps))
	if steps <= farScope {
		return
	}
	if s.far == nil {
		s.far = make(map[string]*nameScope)
	}
	s.far[name] = found
}

func pushParams(scope *nameScope, receiver *ast.FunctionParameter, params []*ast.FunctionParameter) *nameScope {
	if receiver != nil && receiver.Name != nil {
		scope = &nameScope{name: receiver.Name.Value, outer: scope}
	}
	for _, p := range params {
		if p != nil && p.Name != nil {
			scope = &nameScope{name: p.Name.Value, outer: scope}
		}
	}
	return scope
}

func pushLiteralParams(scope *nameScope, lit *ast.FunctionLiteral) *nameScope {
	if len(lit.Parameters) > 0 {
		return pushParams(scope, nil, lit.Parameters)
	}
	for _, arg := range lit.Arguments {
		if arg != nil {
			scope = &nameScope{name: arg.Value, outer: scope}
		}
	}
	return scope
}

func pushPatternBinders(scope *nameScope, pattern ast.Pattern) *nameScope {
	if pattern == nil {
		return scope
	}
	walkSyntaxAll(pattern, func(node ast.Node) {
		if b, ok := node.(*ast.BindingPattern); ok && b.Name != nil && b.Name.Value != "_" {
			scope = &nameScope{name: b.Name.Value, outer: scope}
		}
	})
	return scope
}

func buildCallGraph(program *ast.Program, tc *typechecker.TypeChecker) *callGraph {
	g := &callGraph{
		tc:             tc,
		functions:      make(map[string]*ast.FunctionStatement),
		methodsByName:  make(map[string][]string),
		methodsIndexed: true,
		nestedKey:      make(map[*ast.FunctionStatement]string),
		nestedScope:    make(map[*ast.FunctionStatement]*nameScope),
		literalKey:     make(map[*ast.FunctionLiteral]string),
		literals:       make(map[string]*ast.FunctionLiteral),
		literalScope:   make(map[*ast.FunctionLiteral]*nameScope),
		globalFuncVars: make(map[string]bool),
		valueTargets:   make(map[string]*callableTarget),
		edges:          make(map[string][]callEdge),
	}

	// Pass 1: register top-level functions, methods, and global function variables.
	for _, stmt := range program.Statements {
		switch s := stmt.(type) {
		case *ast.FunctionStatement:
			key := s.BindingName()
			if key == "" {
				continue
			}
			if _, seen := g.functions[key]; !seen {
				g.order = append(g.order, key)
			}
			g.functions[key] = s
			if s.Receiver != nil && s.Name != nil {
				g.methodsByName[s.Name.Value] = append(g.methodsByName[s.Name.Value], key)
			}
			if s.ExportSymbol != "" && s.Receiver == nil {
				g.exportedFns = append(g.exportedFns, &callableTarget{
					key:      key,
					arity:    callableArity(s.Parameters),
					variadic: variadicParameter(s),
				})
			}
		case *ast.VariableDeclaration:
			if s.Name != nil && isFunctionValueDecl(s, tc) {
				g.globalFuncVars[s.Name.Value] = true
			}
		}
	}

	// Pass 2: discover every nested FunctionStatement and FunctionLiteral in
	// deterministic source order so each is a first-class node in the graph,
	// preserving enclosing nested-function scopes for self and mutual calls.
	litSeq := 0
	var discover func(root ast.Node, enclosing string, scope *nameScope)
	discover = func(root ast.Node, enclosing string, scope *nameScope) {
		walkSyntax(root, func(node ast.Node) bool {
			switch n := node.(type) {
			case *ast.BlockStatement:
				for _, stmt := range n.Statements {
					// A template declared in the block is no function of
					// it and no node of the graph: its instances are
					// (templateOfBody).
					if fnStmt, ok := stmt.(*ast.FunctionStatement); ok && fnStmt.Name != nil && !templateOfBody(fnStmt) {
						key := fmt.Sprintf("%s::%s@%d:%d", enclosing, fnStmt.Name.Value, fnStmt.Token.Line, fnStmt.Token.Column)
						if _, seen := g.functions[key]; !seen {
							g.order = append(g.order, key)
						}
						g.functions[key] = fnStmt
						g.nestedKey[fnStmt] = key
					}
				}
				// A function declared in a block is in scope from its
				// declaration to the end of the block, and in its own body
				// (docs/spec/10-syntax.md section 3): what the block
				// declares after it is not in scope in it. Every function
				// of the block was in scope in each of them, so a call in
				// `use` of a name the block declares below it was read as
				// a call of that declaration, where the checker and every
				// lane call the package's function of the name. A
				// recursion through the package's function was not seen.
				cur := scope
				for _, stmt := range n.Statements {
					if fnStmt, ok := stmt.(*ast.FunctionStatement); ok && fnStmt.Name != nil {
						if templateOfBody(fnStmt) {
							// The name is in scope and names no function:
							// the checker has made every call of it a call
							// of an instance.
							cur = &nameScope{name: fnStmt.Name.Value, outer: cur}
							continue
						}
						cur = &nameScope{name: fnStmt.Name.Value, nestedKey: g.nestedKey[fnStmt], outer: cur}
						g.nestedScope[fnStmt] = cur
						if fnStmt.Body != nil {
							discover(fnStmt.Body, g.nestedKey[fnStmt], pushParams(cur, fnStmt.Receiver, fnStmt.Parameters))
						}
						continue
					}
					discover(stmt, enclosing, cur)
				}
				return false
			case *ast.FunctionStatement:
				if n.Name == nil {
					return false
				}
				key := fmt.Sprintf("%s::%s@%d:%d", enclosing, n.Name.Value, n.Token.Line, n.Token.Column)
				if _, seen := g.functions[key]; !seen {
					g.order = append(g.order, key)
				}
				g.functions[key] = n
				g.nestedKey[n] = key
				fnScope := &nameScope{name: n.Name.Value, nestedKey: key, outer: scope}
				g.nestedScope[n] = fnScope
				if n.Body != nil {
					discover(n.Body, key, pushParams(fnScope, n.Receiver, n.Parameters))
				}
				return false
			case *ast.FunctionLiteral:
				key := fmt.Sprintf("fn@%d:%d#%d", n.Token.Line, n.Token.Column, litSeq)
				litSeq++
				g.literalKey[n] = key
				g.literals[key] = n
				g.literalScope[n] = scope
				g.order = append(g.order, key)
				if n.Body != nil {
					discover(n.Body, key, pushLiteralParams(scope, n))
				}
				return false
			}
			return true
		})
	}
	for _, stmt := range program.Statements {
		if fn, ok := stmt.(*ast.FunctionStatement); ok {
			if fn.Body != nil {
				discover(fn.Body, fn.BindingName(), pushParams(nil, fn.Receiver, fn.Parameters))
			}
			continue
		}
		discover(stmt, "top", nil)
	}

	// Pass 3: discover every callable referenced as a value (anywhere outside
	// direct call-head position) so indirect calls get conservative sound edges.
	g.collectValueTargets(program)
	g.sortedTargets = make([]*callableTarget, 0, len(g.valueTargets))
	for _, target := range g.valueTargets {
		g.sortedTargets = append(g.sortedTargets, target)
	}
	sort.Slice(g.sortedTargets, func(i, j int) bool {
		return g.sortedTargets[i].key < g.sortedTargets[j].key
	})

	// Pass 4: collect call edges for every node in the graph.
	for _, key := range g.order {
		if fn := g.functions[key]; fn != nil {
			g.edges[key] = g.collectFunctionEdges(fn)
		} else if lit := g.literals[key]; lit != nil {
			g.edges[key] = g.collectLiteralEdges(lit)
		}
	}
	return g
}

func callableArity(params []*ast.FunctionParameter) int {
	n := len(params)
	if n > 0 && params[n-1] != nil && params[n-1].Variadic {
		return n - 1
	}
	return n
}

func isFunctionTypeSyntax(expr ast.Expression) bool {
	if _, ok := expr.(*ast.FunctionTypeExpression); ok {
		return true
	}
	_, isCFn := typechecker.CFnTypeExpression(expr)
	return isCFn
}

func isCheckedFunctionType(typ typechecker.Type) bool {
	switch typ.(type) {
	case *typechecker.FunctionType, *typechecker.CFnType:
		return true
	}
	return false
}

func checkedFuncType(tc *typechecker.TypeChecker, expr ast.Expression) *typechecker.FunctionType {
	if tc == nil || expr == nil {
		return nil
	}
	ft, _ := tc.Env().CheckedExpressionType(expr).(*typechecker.FunctionType)
	return ft
}

func isFunctionValueDecl(decl *ast.VariableDeclaration, tc *typechecker.TypeChecker) bool {
	if decl == nil {
		return false
	}
	if isFunctionTypeSyntax(decl.Type) {
		return true
	}
	if _, isLit := decl.Value.(*ast.FunctionLiteral); isLit {
		return true
	}
	return decl.Type == nil && decl.Value != nil && tc != nil && isCheckedFunctionType(tc.Env().CheckedExpressionType(decl.Value))
}

func (g *callGraph) addValueTarget(key string, fnType *typechecker.FunctionType, arity int, variadic bool) {
	if existing, ok := g.valueTargets[key]; ok {
		if existing.fnType == nil && fnType != nil {
			existing.fnType = fnType
		}
		return
	}
	g.valueTargets[key] = &callableTarget{
		key:      key,
		fnType:   fnType,
		arity:    arity,
		variadic: variadic,
	}
}

func (g *callGraph) collectValueTargets(program *ast.Program) {
	var walk func(root ast.Node, scope *nameScope)
	walk = func(root ast.Node, scope *nameScope) {
		walkSyntax(root, func(node ast.Node) bool {
			switch n := node.(type) {
			case *ast.BlockStatement:
				cur := scope
				for _, stmt := range n.Statements {
					if fnStmt, ok := stmt.(*ast.FunctionStatement); ok && fnStmt.Name != nil {
						cur = &nameScope{name: fnStmt.Name.Value, nestedKey: g.nestedKey[fnStmt], outer: cur}
						// A function named as a value in a template
						// declared here is named by no lane: an instance
						// names it, where there is one (templateOfBody).
						if fnStmt.Body != nil && !templateOfBody(fnStmt) {
							walk(fnStmt.Body, pushParams(cur, fnStmt.Receiver, fnStmt.Parameters))
						}
						continue
					}
					if decl, ok := stmt.(*ast.VariableDeclaration); ok && decl.Name != nil {
						if decl.Value != nil {
							walk(decl.Value, cur)
						}
						cur = &nameScope{name: decl.Name.Value, outer: cur}
						continue
					}
					walk(stmt, cur)
				}
				return false
			case *ast.FunctionStatement:
				if n.Body != nil {
					walk(n.Body, pushParams(scope, n.Receiver, n.Parameters))
				}
				return false
			case *ast.FunctionLiteral:
				// Any FunctionLiteral reached here (outside direct IIFE callee
				// position) escapes as a function value.
				if key, ok := g.literalKey[n]; ok {
					arity := len(n.Arguments)
					variadic := false
					if len(n.Parameters) > 0 {
						arity = callableArity(n.Parameters)
						variadic = len(n.Parameters) > 0 && n.Parameters[len(n.Parameters)-1] != nil && n.Parameters[len(n.Parameters)-1].Variadic
					}
					g.addValueTarget(key, checkedFuncType(g.tc, n), arity, variadic)
				}
				if n.Body != nil {
					walk(n.Body, pushLiteralParams(scope, n))
				}
				return false
			case *ast.MatchExpression:
				if n.Scrutinee != nil {
					walk(n.Scrutinee, scope)
				}
				for _, arm := range n.Arms {
					armScope := pushPatternBinders(scope, arm.Pattern)
					if arm.Body != nil {
						walk(arm.Body, armScope)
					}
				}
				return false
			case *ast.QuantifierExpression:
				qScope := scope
				for _, b := range n.Binders {
					if b.Name != nil {
						qScope = &nameScope{name: b.Name.Value, outer: qScope}
					}
				}
				if n.Body != nil {
					walk(n.Body, qScope)
				}
				return false
			case *ast.VariableDeclaration:
				if n.Value != nil {
					walk(n.Value, scope)
				}
				return false
			case *ast.AssignmentStatement:
				if n.Value != nil {
					walk(n.Value, scope)
				}
				return false
			case *ast.VariantExpression:
				if n.Payload != nil {
					walk(n.Payload, scope)
				}
				return false
			case *ast.RecordLiteral:
				for _, val := range n.FieldValues {
					if val != nil {
						walk(val, scope)
					}
				}
				return false
			case *ast.IndexExpression:
				if n.Left != nil {
					walk(n.Left, scope)
				}
				if !n.Dot && n.Index != nil {
					walk(n.Index, scope)
				}
				return false
			case *ast.InvocationExpression:
				switch callee := n.Function.(type) {
				case *ast.FunctionLiteral:
					// Immediately invoked literal: walk its body without
					// marking the literal itself as an escaped value.
					if callee.Body != nil {
						walk(callee.Body, pushLiteralParams(scope, callee))
					}
				case *ast.Identifier:
					// Direct call to a named function does not take the
					// function as a value.
					if _, bound := scope.lookup(callee.Value); bound || g.functions[callee.Value] == nil {
						// Local/global variable or builtin: not a top-level function value.
					}
				case *ast.IndexExpression:
					if callee.Left != nil {
						walk(callee.Left, scope)
					}
					if !callee.Dot && callee.Index != nil {
						walk(callee.Index, scope)
					}
				case *ast.FieldAccessorExpression:
					// Field accessor: not a function value.
				default:
					if n.Function != nil {
						walk(n.Function, scope)
					}
				}
				for _, arg := range n.Arguments {
					if arg != nil {
						walk(arg, scope)
					}
				}
				return false
			case *ast.Identifier:
				if binding, shadowed := scope.lookup(n.Value); shadowed {
					if binding.nestedKey != "" {
						fn := g.functions[binding.nestedKey]
						if fn != nil {
							ft := checkedFuncType(g.tc, n)
							if g.tc == nil || g.tc.Env().CheckedExpressionType(n) == nil || ft != nil {
								g.addValueTarget(binding.nestedKey, ft, callableArity(fn.Parameters), variadicParameter(fn))
							}
						}
					}
					return false
				}
				if fn := g.functions[n.Value]; fn != nil && fn.Receiver == nil {
					ft := checkedFuncType(g.tc, n)
					if g.tc == nil || g.tc.Env().CheckedExpressionType(n) == nil || ft != nil {
						g.addValueTarget(n.Value, ft, callableArity(fn.Parameters), variadicParameter(fn))
					}
				}
				return false
			}
			return true
		})
	}
	for _, stmt := range program.Statements {
		walk(stmt, nil)
	}
}

func (g *callGraph) collectFunctionEdges(fn *ast.FunctionStatement) []callEdge {
	if fn == nil || fn.Body == nil {
		return nil
	}
	skipIndirect := g.tc != nil && len(fn.TypeParams) > 0
	var edges []callEdge
	scope := pushParams(g.nestedScope[fn], fn.Receiver, fn.Parameters)
	g.walkCallExpr(fn.Body, true, scope, skipIndirect, &edges)
	for _, slot := range fn.Dispatch {
		if g.functions[slot.Realization] != nil {
			edges = append(edges, callEdge{callee: slot.Realization, tail: false, site: fn.Name})
		}
	}
	return edges
}

func (g *callGraph) collectLiteralEdges(lit *ast.FunctionLiteral) []callEdge {
	if lit == nil || lit.Body == nil {
		return nil
	}
	var edges []callEdge
	scope := pushLiteralParams(g.literalScope[lit], lit)
	g.walkNonTailCalls(lit.Body, scope, false, &edges)
	return edges
}

func (g *callGraph) recordInvocation(inv *ast.InvocationExpression, tail bool, scope *nameScope, skipIndirect bool, edges *[]callEdge) {
	if _, isAccessor := inv.Function.(*ast.FieldAccessorExpression); isAccessor {
		return
	}
	// Resolved receiver method call (set by the type checker).
	if inv.ResolvedMethod != "" {
		if g.functions[inv.ResolvedMethod] != nil {
			*edges = append(*edges, callEdge{callee: inv.ResolvedMethod, tail: tail, site: inv})
		}
		return
	}

	// Immediately invoked function literal: direct stack edge to its graph node.
	if lit, isLit := inv.Function.(*ast.FunctionLiteral); isLit {
		if key, ok := g.literalKey[lit]; ok {
			*edges = append(*edges, callEdge{callee: key, tail: false, site: inv})
		}
		return
	}

	// Dotted call without ResolvedMethod: foreign/intrinsic namespace, untyped
	// method call (when tc == nil), or indirect call through a record field.
	if idx, isDot := inv.Function.(*ast.IndexExpression); isDot && idx.Dot {
		if base, isIdent := idx.Left.(*ast.Identifier); isIdent {
			if _, shadowed := scope.lookup(base.Value); !shadowed && (base.Value == "c" || base.Value == "simd" || base.Value == "arm64") {
				return
			}
		}
		if g.tc == nil {
			if member, ok := idx.Index.(*ast.Identifier); ok {
				if methods := g.methodsNamed(member.Value); len(methods) > 0 {
					for _, methodKey := range methods {
						*edges = append(*edges, callEdge{callee: methodKey, tail: tail, site: inv})
					}
					return
				}
			}
		}
		g.recordIndirectCall(inv, skipIndirect, edges)
		return
	}

	// Plain identifier callee: intrinsic, local/parameter/nested binding,
	// top-level function, or package-level function variable.
	if ident, isIdent := inv.Function.(*ast.Identifier); isIdent {
		if g.tc != nil && inv.CheckedBinding == ast.CallIntrinsic {
			return
		}
		if binding, shadowed := scope.lookup(ident.Value); shadowed {
			if binding.nestedKey != "" {
				*edges = append(*edges, callEdge{callee: binding.nestedKey, tail: false, site: inv})
				return
			}
			g.recordIndirectCall(inv, skipIndirect, edges)
			return
		}
		if g.functions[ident.Value] != nil && !builtinCallees[ident.Value] {
			*edges = append(*edges, callEdge{callee: ident.Value, tail: tail, site: inv})
			return
		}
		if g.globalFuncVars[ident.Value] || (g.tc != nil && (inv.CheckedBinding == ast.CallValue || isCheckedFunctionType(g.tc.Env().CheckedExpressionType(ident)))) {
			g.recordIndirectCall(inv, skipIndirect, edges)
			return
		}
		return
	}

	// Any other callee expression (array element `fs[0](x)`, conditional
	// `(cond ? f | g)(x)`, returned callable `get()(x)`, etc.) is an indirect call.
	g.recordIndirectCall(inv, skipIndirect, edges)
}

func (g *callGraph) recordIndirectCall(inv *ast.InvocationExpression, skipIndirect bool, edges *[]callEdge) {
	if skipIndirect {
		return
	}
	if g.tc != nil {
		if _, isForeign := g.tc.Env().CheckedExpressionType(inv.Function).(*typechecker.CFnType); isForeign {
			for _, target := range g.exportedFns {
				if arityMatches(len(inv.Arguments), target.arity, target.variadic) {
					*edges = append(*edges, callEdge{callee: target.key, tail: false, indirect: true, site: inv})
				}
			}
			return
		}
	}
	callType := checkedFuncType(g.tc, inv.Function)
	for _, target := range g.sortedTargets {
		if targetMatchesCall(callType, len(inv.Arguments), target) {
			*edges = append(*edges, callEdge{callee: target.key, tail: false, indirect: true, site: inv})
		}
	}
}

func targetMatchesCall(callType *typechecker.FunctionType, argCount int, target *callableTarget) bool {
	if callType != nil && target.fnType != nil {
		return funcTypesCompatible(callType, target.fnType)
	}
	return arityMatches(argCount, target.arity, target.variadic)
}

func arityMatches(argCount, paramArity int, variadic bool) bool {
	if variadic {
		return argCount >= paramArity
	}
	return argCount == paramArity
}

func funcTypesCompatible(a, b *typechecker.FunctionType) bool {
	if a.Variadic != b.Variadic || len(a.Parameters) != len(b.Parameters) {
		return false
	}
	if !typesCompatible(a.ReturnType, b.ReturnType) {
		return false
	}
	for i := range a.Parameters {
		if !typesCompatible(a.Parameters[i], b.Parameters[i]) {
			return false
		}
	}
	return true
}

func typesCompatible(a, b typechecker.Type) bool {
	if a == nil || b == nil {
		return true
	}
	if _, ok := a.(*typechecker.TypeVar); ok {
		return true
	}
	if _, ok := b.(*typechecker.TypeVar); ok {
		return true
	}
	if pa, ok := a.(*typechecker.PrimitiveType); ok {
		if pb, ok := b.(*typechecker.PrimitiveType); ok {
			// Ignore refinement tags so a refined function flows compatibly with its base.
			return normalizePrim(pa.Name) == normalizePrim(pb.Name)
		}
		return false
	}
	if fa, ok := a.(*typechecker.FunctionType); ok {
		if fb, ok := b.(*typechecker.FunctionType); ok {
			return funcTypesCompatible(fa, fb)
		}
		return false
	}
	return a.Equals(b)
}

func normalizePrim(name string) string {
	switch name {
	case "byte":
		return "u8"
	case "rune":
		return "u32"
	default:
		return name
	}
}

// walkCallExpr propagates tail position along body result expressions and
// delegates every non-tail position to the unified reflective walker
// walkNonTailCalls so no AST node kind can be overlooked.
func (g *callGraph) walkCallExpr(expr ast.Expression, tail bool, scope *nameScope, skipIndirect bool, edges *[]callEdge) {
	if expr == nil {
		return
	}
	switch e := expr.(type) {
	case *ast.InvocationExpression:
		g.recordInvocation(e, tail, scope, skipIndirect, edges)
		g.walkInvocationChildren(e, scope, skipIndirect, edges)
	case *ast.BlockExpression:
		if e.Block == nil {
			return
		}
		if e.Block.DeferredFrom > 0 {
			cur := scope
			for _, stmt := range e.Block.Statements {
				cur = g.walkBlockChild(stmt, cur, skipIndirect, edges)
			}
			return
		}
		result := e.Result()
		cur := scope
		for _, stmt := range e.Block.Statements {
			if exprStmt, ok := stmt.(*ast.ExpressionStatement); ok && exprStmt.Expression == result && result != nil {
				g.walkCallExpr(result, tail, cur, skipIndirect, edges)
				continue
			}
			cur = g.walkBlockChild(stmt, cur, skipIndirect, edges)
		}
	case *ast.MatchExpression:
		g.walkNonTailCalls(e.Scrutinee, scope, skipIndirect, edges)
		for _, arm := range e.Arms {
			armScope := pushPatternBinders(scope, arm.Pattern)
			g.walkCallExpr(arm.Body, tail, armScope, skipIndirect, edges)
		}
	default:
		g.walkNonTailCalls(expr, scope, skipIndirect, edges)
	}
}

func (g *callGraph) walkBlockChild(stmt ast.Statement, scope *nameScope, skipIndirect bool, edges *[]callEdge) *nameScope {
	switch s := stmt.(type) {
	case *ast.FunctionStatement:
		if s.Name != nil {
			return &nameScope{name: s.Name.Value, nestedKey: g.nestedKey[s], outer: scope}
		}
		return scope
	case *ast.VariableDeclaration:
		if s.Value != nil {
			g.walkNonTailCalls(s.Value, scope, skipIndirect, edges)
		}
		if s.Name != nil {
			return &nameScope{name: s.Name.Value, outer: scope}
		}
		return scope
	default:
		g.walkNonTailCalls(stmt, scope, skipIndirect, edges)
		return scope
	}
}

func (g *callGraph) walkInvocationChildren(inv *ast.InvocationExpression, scope *nameScope, skipIndirect bool, edges *[]callEdge) {
	switch callee := inv.Function.(type) {
	case *ast.FunctionLiteral:
		// Body is analyzed as its own call-graph node.
	case *ast.IndexExpression:
		g.walkNonTailCalls(callee.Left, scope, skipIndirect, edges)
		if !callee.Dot {
			g.walkNonTailCalls(callee.Index, scope, skipIndirect, edges)
		}
	case *ast.FieldAccessorExpression:
		// No subexpressions.
	default:
		g.walkNonTailCalls(inv.Function, scope, skipIndirect, edges)
	}
	for _, arg := range inv.Arguments {
		g.walkNonTailCalls(arg, scope, skipIndirect, edges)
	}
}

func (g *callGraph) walkNonTailCalls(root ast.Node, scope *nameScope, skipIndirect bool, edges *[]callEdge) {
	if root == nil {
		return
	}
	walkSyntax(root, func(node ast.Node) bool {
		switch n := node.(type) {
		case *ast.BlockStatement:
			cur := scope
			for _, stmt := range n.Statements {
				cur = g.walkBlockChild(stmt, cur, skipIndirect, edges)
			}
			return false
		case *ast.FunctionStatement, *ast.FunctionLiteral:
			// Nested functions and literals are analyzed as their own nodes.
			return false
		case *ast.MatchExpression:
			g.walkNonTailCalls(n.Scrutinee, scope, skipIndirect, edges)
			for _, arm := range n.Arms {
				armScope := pushPatternBinders(scope, arm.Pattern)
				g.walkNonTailCalls(arm.Body, armScope, skipIndirect, edges)
			}
			return false
		case *ast.QuantifierExpression:
			qScope := scope
			for _, b := range n.Binders {
				if b.Name != nil {
					qScope = &nameScope{name: b.Name.Value, outer: qScope}
				}
			}
			g.walkNonTailCalls(n.Body, qScope, skipIndirect, edges)
			return false
		case *ast.VariableDeclaration:
			g.walkNonTailCalls(n.Value, scope, skipIndirect, edges)
			return false
		case *ast.AssignmentStatement:
			g.walkNonTailCalls(n.Value, scope, skipIndirect, edges)
			return false
		case *ast.VariantExpression:
			g.walkNonTailCalls(n.Payload, scope, skipIndirect, edges)
			return false
		case *ast.RecordLiteral:
			for _, val := range n.FieldValues {
				g.walkNonTailCalls(val, scope, skipIndirect, edges)
			}
			return false
		case *ast.IndexExpression:
			g.walkNonTailCalls(n.Left, scope, skipIndirect, edges)
			if !n.Dot {
				g.walkNonTailCalls(n.Index, scope, skipIndirect, edges)
			}
			return false
		case *ast.InvocationExpression:
			g.recordInvocation(n, false, scope, skipIndirect, edges)
			g.walkInvocationChildren(n, scope, skipIndirect, edges)
			return false
		}
		return true
	})
}

func (g *callGraph) methodsNamed(name string) []string {
	if !g.methodsIndexed {
		g.methodsIndexed = true
		if len(g.functions) > 0 {
			inlineShapeWork.Add(uint64(len(g.functions)))
			for key, f := range g.functions {
				if f != nil && f.Receiver != nil && f.Name != nil {
					if g.methodsByName == nil {
						g.methodsByName = make(map[string][]string)
					}
					g.methodsByName[f.Name.Value] = append(g.methodsByName[f.Name.Value], key)
				}
			}
		}
	}
	return g.methodsByName[name]
}

// collectCallEdges walks one function body and records every direct call to
// another analyzed function, labeled tail or stack by position.
func collectCallEdges(fn *ast.FunctionStatement, functions map[string]*ast.FunctionStatement) []callEdge {
	if fn == nil || fn.Body == nil {
		return nil
	}
	g := &callGraph{
		functions: functions,
	}
	return g.collectFunctionEdges(fn)
}

// countCalls counts the calls that reach the package function name
// (declaredCallee) anywhere inside expr, across every expression and
// statement position.
func countCalls(expr ast.Expression, name string) int {
	if expr == nil {
		return 0
	}
	count := 0
	walkSyntaxAll(expr, func(node ast.Node) {
		if inv, ok := node.(*ast.InvocationExpression); ok && declaredCallee(inv) == name {
			count++
		}
	})
	return count
}
