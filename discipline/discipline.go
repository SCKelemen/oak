// Package discipline implements the bounded-execution analyses of the strict
// discipline profile (docs/spec/85-discipline.md), targeting MISRA C, NASA
// Power of Ten, and TigerStyle program shapes.
//
// Oak does not ban recursion; it requires recursion to be safe. Call ranks
// must strictly decrease across stack-consuming calls and never increase
// across tail calls — Oak.Discipline (spec/lean/Oak/Discipline.lean) proves
// this certificate bounds stack depth by the start's rank and forces every
// call cycle to be tail-only, hence eliminable. Self tail recursion in
// loop-lowerable position compiles to a loop in the backend; remaining
// tail-only cycles are accepted with a recorded obligation (OAK-D0102);
// stack-consuming cycles are rejected (OAK-D0101).
package discipline

import (
	"fmt"
	"sort"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/callgraph"
)

const (
	// CodeStackRecursion rejects call cycles that consume stack frames:
	// recursion without a tail-only shape (or a future declared bound) has
	// no static stack bound.
	CodeStackRecursion diagnostic.Code = "OAK-D0101"
	// CodeTailRecursionObligation records tail-only cycles the backend does
	// not yet lower to loops (mutual tail recursion, tail calls inside match
	// arms): safe only once tail-call elimination is guaranteed.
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
	callee string
	tail   bool
	site   ast.Node
}

// Result carries the analysis outcome.
type Result struct {
	// Ranks is the certificate: for every stack call rank(callee) < rank(caller),
	// for every tail call rank(callee) <= rank(caller) (Oak.Discipline.Ranked).
	Ranks map[string]int
	// LoopLowered names functions whose recursion is exactly self tail calls
	// in loop-lowerable position; the C backend compiles these to loops.
	LoopLowered map[string]bool
	// TrampolineGroups are all-tail cycles of two or more functions with
	// identical signatures whose member calls all sit in result position;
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

// AnalyzeProgram checks the bounded-execution discipline of every top-level
// function in the program.
func AnalyzeProgram(program *ast.Program) *Result {
	result := &Result{
		Ranks:       make(map[string]int),
		LoopLowered: make(map[string]bool),
	}
	if program == nil {
		return result
	}

	names := make([]string, 0)
	functions := make(map[string]*ast.FunctionStatement)
	for _, stmt := range program.Statements {
		fn, ok := stmt.(*ast.FunctionStatement)
		if !ok || fn.Name == nil {
			continue
		}
		if _, seen := functions[fn.Name.Value]; !seen {
			names = append(names, fn.Name.Value)
		}
		functions[fn.Name.Value] = fn
	}

	edges := make(map[string][]callEdge)
	for _, name := range names {
		edges[name] = collectCallEdges(functions[name], functions)
	}

	components := callgraph.Components(names, func(name string) []callEdge { return edges[name] },
		func(edge callEdge) string { return edge.callee })

	// Tarjan emits components callees-first, which is exactly the certificate
	// order: rank(callee SCC) < rank(caller SCC), equal ranks inside an SCC.
	for rank, component := range components {
		for _, name := range component {
			result.Ranks[name] = rank
		}
	}

	for _, component := range components {
		result.classifyComponent(component, functions, edges)
	}

	result.analyzeLoops(program)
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
			d.AddSecondary(diagnostic.NodeToRange(call.edge.site),
				fmt.Sprintf("%s calls %s outside tail position, so each iteration consumes a frame", call.caller, call.edge.callee))
		}
		d.AddNote("the strict profile requires statically bounded stack depth (docs/spec/85-discipline.md)")
		d.AddHelp("make the recursive calls tail calls so they compile to loops, or restructure into an explicit loop")
		r.diagnostics = append(r.diagnostics, d)
		return
	}

	// Tail-only cycle. A single function whose self tail calls all sit in
	// loop-lowerable position compiles to a loop: safe, silent.
	if len(component) == 1 && selfTailLoop(functions[component[0]]) {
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
	help := "restructure into direct self tail recursion or an explicit loop until mutual tail-call lowering lands"
	for _, name := range sorted {
		if variadicParameter(functions[name]) {
			d.AddNote(fmt.Sprintf("%s takes a variadic parameter: its trailing arguments are a stack array of the calling frame, which a loop that reuses the frame cannot hold, so a tail call to it stays a call", name))
			help = fmt.Sprintf("write the iteration as an explicit loop, or give %s a fixed parameter list", name)
			break
		}
		if fn := functions[name]; fn != nil && tailCallBorrowsFrame(fn, lowerableTailInvocations(fn.Body)) {
			d.AddNote(fmt.Sprintf("%s passes a borrow of its own stack frame into a tail call, which a loop that reuses the frame would overwrite before the next iteration reads it, so the call stays a call", name))
			help = fmt.Sprintf("pass caller-owned storage or values by copy instead of borrowing a local of %s into the tail call", name)
			break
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

// InlineHelperShape reports whether fn is a leaf without loops: it calls no
// user-defined function (so it sits in no call cycle) and contains no while
// statement. Together with a size bound this is the shape the backend emits
// as a forced-inline helper, so composing small named operations costs
// nothing at any optimization level.
func InlineHelperShape(fn *ast.FunctionStatement, functions map[string]*ast.FunctionStatement) bool {
	if fn == nil || fn.Body == nil {
		return false
	}
	if len(collectCallEdges(fn, functions)) > 0 {
		return false
	}
	loops := 0
	forEachWhile(&ast.Program{Statements: []ast.Statement{fn}}, func(*ast.WhileStatement) { loops++ })
	return loops == 0
}

// SelfTailLoop reports whether fn recurses exactly through self tail calls in
// loop-lowerable (body result) position. The C backend compiles such a
// function's body to a loop, reusing the frame (Oak.Discipline: tail steps
// consume no stack depth). A function with a variadic parameter is not
// lowered (variadicParameter).
func SelfTailLoop(fn *ast.FunctionStatement) bool {
	return selfTailLoop(fn)
}

// TrampolineLowerable reports whether a group of mutually tail-recursive
// functions can be merged into one state-machine loop by the backend: every
// member exists, all signatures are syntactically identical (equal syntax
// implies equal type), none takes a variadic parameter (variadicParameter),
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
			if ident, ok := inv.Function.(*ast.Identifier); ok && memberSet[ident.Value] {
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

// sameSignature compares parameter lists and return types syntactically.
// Parameter names must also match: the trampoline engine shares one set of
// parameter slots across all members' bodies.
func sameSignature(a, b *ast.FunctionStatement) bool {
	if len(a.Parameters) != len(b.Parameters) {
		return false
	}
	for i := range a.Parameters {
		if typeSyntax(a.Parameters[i].Type) != typeSyntax(b.Parameters[i].Type) {
			return false
		}
		if a.Parameters[i].Name == nil || b.Parameters[i].Name == nil ||
			a.Parameters[i].Name.Value != b.Parameters[i].Name.Value {
			return false
		}
		if a.Parameters[i].Variadic != b.Parameters[i].Variadic {
			return false
		}
	}
	return typeSyntax(a.ReturnType) == typeSyntax(b.ReturnType)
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
	if !ok {
		return nil
	}
	if ident, ok := inv.Function.(*ast.Identifier); ok && members[ident.Value] {
		return inv
	}
	return nil
}

func selfTailLoop(fn *ast.FunctionStatement) bool {
	if fn == nil || fn.Name == nil || fn.Body == nil || variadicParameter(fn) {
		return false
	}
	name := fn.Name.Value
	// Every self call must sit at a lowerable tail site, so the backend can
	// replace each with parameter rebinding plus continue.
	var selfTailCalls []*ast.InvocationExpression
	for _, inv := range lowerableTailInvocations(fn.Body) {
		if ident, ok := inv.Function.(*ast.Identifier); ok && ident.Value == name {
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
			for _, arm := range e.Arms {
				if arm != nil && scanExpr(arm.Body) {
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

// collectCallEdges walks one function body and records every call to another
// analyzed function, labeled tail or stack by position.
func collectCallEdges(fn *ast.FunctionStatement, functions map[string]*ast.FunctionStatement) []callEdge {
	var edges []callEdge
	if fn == nil || fn.Body == nil {
		return edges
	}

	record := func(inv *ast.InvocationExpression, tail bool) {
		ident, ok := inv.Function.(*ast.Identifier)
		if !ok {
			return
		}
		if builtinCallees[ident.Value] {
			return
		}
		if _, known := functions[ident.Value]; !known {
			return
		}
		edges = append(edges, callEdge{callee: ident.Value, tail: tail, site: inv})
	}

	var walkExpr func(expr ast.Expression, tail bool)
	var walkStmt func(stmt ast.Statement)

	walkExpr = func(expr ast.Expression, tail bool) {
		switch e := expr.(type) {
		case *ast.InvocationExpression:
			record(e, tail)
			walkExpr(e.Function, false)
			for _, arg := range e.Arguments {
				walkExpr(arg, false)
			}
		case *ast.BlockExpression:
			if e.Block == nil {
				return
			}
			if e.Block.DeferredFrom > 0 {
				for _, stmt := range e.Block.Statements {
					walkStmt(stmt)
				}
				return
			}
			result := e.Result()
			for _, stmt := range e.Block.Statements {
				if exprStmt, ok := stmt.(*ast.ExpressionStatement); ok && exprStmt.Expression == result && result != nil {
					walkExpr(result, tail)
					continue
				}
				walkStmt(stmt)
			}
		case *ast.MatchExpression:
			walkExpr(e.Scrutinee, false)
			for _, arm := range e.Arms {
				walkExpr(arm.Body, tail)
			}
		case *ast.QuantifierExpression:
			walkExpr(e.Body, false)
		case *ast.InfixExpression:
			walkExpr(e.Left, false)
			walkExpr(e.Right, false)
		case *ast.PrefixExpression:
			walkExpr(e.Right, false)
		case *ast.IndexExpression:
			walkExpr(e.Left, false)
			walkExpr(e.Index, false)
		case *ast.SliceExpression:
			walkExpr(e.Seq, false)
			if e.Low != nil {
				walkExpr(e.Low, false)
			}
			if e.High != nil {
				walkExpr(e.High, false)
			}
		case *ast.ArrayLiteral:
			for _, elem := range e.Elements {
				walkExpr(elem, false)
			}
		case *ast.RecordLiteral:
			for _, field := range e.OrderedFields() {
				walkExpr(field.Value, false)
			}
		}
	}

	walkStmt = func(stmt ast.Statement) {
		switch s := stmt.(type) {
		case *ast.ExpressionStatement:
			walkExpr(s.Expression, false)
		case *ast.VariableDeclaration:
			if s.Value != nil {
				walkExpr(s.Value, false)
			}
		case *ast.AssignmentStatement:
			walkExpr(s.Value, false)
		case *ast.IndexAssignmentStatement:
			walkExpr(s.Target.Left, false)
			walkExpr(s.Target.Index, false)
			walkExpr(s.Value, false)
		case *ast.WhileStatement:
			walkExpr(s.Condition, false)
			if s.Body != nil {
				for _, inner := range s.Body.Statements {
					walkStmt(inner)
				}
			}
		case *ast.IfStatement:
			walkExpr(s.Condition, false)
			if s.Consequence != nil {
				for _, inner := range s.Consequence.Statements {
					walkStmt(inner)
				}
			}
			if s.Alternative != nil {
				walkStmt(s.Alternative)
			}
		case *ast.BlockStatement:
			for _, inner := range s.Statements {
				walkStmt(inner)
			}
		case *ast.UnsafeBlock:
			if s.Body != nil {
				for _, inner := range s.Body.Statements {
					walkStmt(inner)
				}
			}
		}
	}

	walkExpr(fn.Body, true)
	return edges
}

// countCalls counts invocations of name anywhere inside expr.
func countCalls(expr ast.Expression, name string) int {
	count := 0
	var walkExpr func(ast.Expression)
	var walkStmt func(ast.Statement)
	walkExpr = func(e ast.Expression) {
		switch n := e.(type) {
		case *ast.InvocationExpression:
			if ident, ok := n.Function.(*ast.Identifier); ok && ident.Value == name {
				count++
			}
			walkExpr(n.Function)
			for _, arg := range n.Arguments {
				walkExpr(arg)
			}
		case *ast.BlockExpression:
			if n.Block != nil {
				for _, stmt := range n.Block.Statements {
					walkStmt(stmt)
				}
			}
		case *ast.MatchExpression:
			walkExpr(n.Scrutinee)
			for _, arm := range n.Arms {
				walkExpr(arm.Body)
			}
		case *ast.QuantifierExpression:
			walkExpr(n.Body)
		case *ast.InfixExpression:
			walkExpr(n.Left)
			walkExpr(n.Right)
		case *ast.PrefixExpression:
			walkExpr(n.Right)
		case *ast.IndexExpression:
			walkExpr(n.Left)
			walkExpr(n.Index)
		case *ast.SliceExpression:
			walkExpr(n.Seq)
			if n.Low != nil {
				walkExpr(n.Low)
			}
			if n.High != nil {
				walkExpr(n.High)
			}
		case *ast.ArrayLiteral:
			for _, elem := range n.Elements {
				walkExpr(elem)
			}
		case *ast.RecordLiteral:
			for _, field := range n.OrderedFields() {
				walkExpr(field.Value)
			}
		case *ast.VariantExpression:
			if n.Payload != nil {
				walkExpr(n.Payload)
			}
		}
	}
	walkStmt = func(s ast.Statement) {
		switch n := s.(type) {
		case *ast.ExpressionStatement:
			walkExpr(n.Expression)
		case *ast.VariableDeclaration:
			if n.Value != nil {
				walkExpr(n.Value)
			}
		case *ast.AssignmentStatement:
			walkExpr(n.Value)
		case *ast.IndexAssignmentStatement:
			if n.Target != nil {
				walkExpr(n.Target.Left)
				walkExpr(n.Target.Index)
			}
			walkExpr(n.Value)
		case *ast.WhileStatement:
			walkExpr(n.Condition)
			if n.Body != nil {
				for _, inner := range n.Body.Statements {
					walkStmt(inner)
				}
			}
		case *ast.IfStatement:
			walkExpr(n.Condition)
			if n.Consequence != nil {
				for _, inner := range n.Consequence.Statements {
					walkStmt(inner)
				}
			}
			if n.Alternative != nil {
				walkStmt(n.Alternative)
			}
		case *ast.BlockStatement:
			for _, inner := range n.Statements {
				walkStmt(inner)
			}
		case *ast.UnsafeBlock:
			if n.Body != nil {
				for _, inner := range n.Body.Statements {
					walkStmt(inner)
				}
			}
		}
	}
	if expr != nil {
		walkExpr(expr)
	}
	return count
}
