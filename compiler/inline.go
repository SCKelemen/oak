package compiler

// Proof-preserving inlining (docs/spec/90-backend.md section 9, "Inlining
// as a source transformation"). A private leaf helper of at most twelve
// lines is the shape the C backend already emits as a forced-inline
// function; this pass performs the same inlining on the source tree
// after checking the original calls, so the merged body carries the caller's
// extent facts into the callee's element accesses (typechecker/extents.go):
// a guard around the call proves the index inside the helper, and neither
// backend emits a bounds check for it. The rule is mechanical and visible:
// the same helpers are inlined at every optimization level, and a helper
// that is not inlined is exactly one the rule below excludes.
//
// The transformation is statement-level: the callee's statements are
// spliced before the statement holding the call, its declared names are
// renamed to fresh ones (Oak forbids shadowing), its parameters are bound
// to the arguments (a plain identifier argument substitutes directly when
// the callee never assigns the parameter, so the caller's facts about it
// apply unchanged; anything else is copied into a typed temporary), and
// its tail expression takes the call's place. A call in operand position
// binds the tail to a typed result temporary first. A unit helper whose
// body ends in a statement has no tail: its statements replace a call that
// stands as a statement, and a call whose value is stored stays a call.
//
// A call has two typed boundaries, and the expansion keeps both (seat,
// expand): an argument is checked against its parameter's declared type
// and converted to it, and the body's value against the declared result.
// So the tail takes the call's place only where the place holds its value
// to the helper's declared result: the initializer of a declaration
// annotated with it (an unannotated declaration is given the annotation),
// the value assigned to a name declared with it, the result of a function
// declared to return it, a typed result temporary. The tail of
// `wide: (v: u8): u32 = v` put into `n := wide(b)` as it stands would
// declare a u8, and the literal of `one: (): u64 = 1` an int. The pass
// names every such place (inlineSeam), and the compilation holds each to
// the declared type once the expanded program is checked
// (inline_validation.go).
//
// Nothing moves across a short-circuit operator, a match arm, a loop
// condition, or a function literal, and a helper that writes through a
// span parameter is inlined only where nothing else in the statement is
// evaluated.
//
// What is copied is statements, expressions and scalar locals, and no
// declaration of a function, of a method or of a type: a helper whose body
// declares one keeps its call (inlinableBodyWithScalarLocals). What a
// declaration means depends on the body it stands in, and a copy stands in
// another.

import (
	"fmt"
	"reflect"
	"sort"
	"strconv"
	"strings"
	"sync"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/discipline"
	"github.com/SCKelemen/oak/internal/stats"
	"github.com/SCKelemen/oak/opt"
	"github.com/SCKelemen/oak/token"
)

// Deterministic work counters for scaling tests (emit_scaling_perf_test.go,
// counters_test.go): the process's (internal/stats).
var (
	inlineCandidateChecks   = &stats.InlineCandidateChecks
	inlineCallerScopesBuilt = &stats.InlineCallerScopes
	inlineCallSiteScans     = &stats.InlineCallSiteScans
)

// inlineHelperLines is the C backend's bound on a forced-inline helper's
// source span (codegen.computeInlineHelpers); the two rules are one rule.
const inlineHelperLines = 12

type inlineCandidate struct {
	fn *ast.FunctionStatement
	// body is the helper's body as a block (an expression body wrapped).
	body *ast.BlockExpression
	// declared names the body introduces: locals and pattern bindings.
	declared map[string]bool
	// free names the body references without declaring (globals, types,
	// builtins); a caller declaring one of them cannot host the body.
	free map[string]bool
	// assigned parameters, which get a private copy instead of substitution.
	assigned map[string]bool
	// writtenParams are the parameters written through by element or member
	// assignment; only a span or view parameter may be, since the write
	// then reaches the same memory whether or not the call is inlined.
	writtenParams map[string]bool
	// writesThroughParam: an element or field write on a parameter, visible
	// to the caller when the parameter is a span.
	writesThroughParam bool
	// mayWriteCaller covers a global write, a write through a parameter or
	// an operation whose effects the source pass cannot establish.
	mayWriteCaller bool
	// types is the declared type of each local the body introduces.
	types map[string]ast.Expression
	// names is what the scope finds for each name of the body, resolved
	// when the helper is first expanded (moved_names.go), and recorded
	// counts the names of the body that are the package's.
	names    *bodyNames
	recorded int
	// unbound are the names the body declares and also reads where its
	// declaration of them is not in scope: above the declaration, or
	// outside the block that holds it. Such a use is not the helper's
	// local (resolve).
	unbound map[string]bool
	// valued: the body ends in an expression, which takes a call's place.
	// A body that ends in a statement (an assignment, a declaration, an
	// element write, a nested block, a discard) is a unit helper's in a
	// program the source check accepts, and only a call that stands as a
	// statement can be replaced by it.
	valued bool
}

type inliner struct {
	allows     func(*ast.InvocationExpression, string) bool
	functions  map[string]*ast.FunctionStatement
	operators  map[string]bool // an unresolved infix with this spelling may call user code
	candidates map[string]*inlineCandidate
	// transitions are the functions a protocol names as `via` callables
	// (docs/spec/112-protocols.md section 5): the resource analysis judges
	// a transition at its call, so the call must remain.
	transitions map[string]bool
	// refinements names the program's refinement types and templates
	// (`Small: type = u16 where value < 4`, `IrqId[N: u32]: type = …`): a
	// parameter of such a type keeps a typed temporary at its call, so the
	// checker still sees the argument flow into the refinement (renaming
	// the parameter to the argument would drop the declared type).
	refinements map[string]bool
	// globalTypes is the declared type of every package-level variable.
	globalTypes map[string]ast.Expression
	counter     int
	rewrites    int
	caller      string
	applied     map[inlineEdge]int
	// seams are the typed boundaries of the calls inlined so far.
	seams []inlineSeam
	// moved records what the names of the spliced bodies must mean in the
	// callers (moved_names.go).
	moved *movedNames
}

// inlineSeam is one typed boundary of an inlined call (docs/spec/90-backend.md
// section 9): the place that now holds the helper's value, or what now
// stands for one of its parameters. The compilation checks each against
// the helper's declared type once the expanded program is typed
// (inlineSeamFailures).
type inlineSeam struct {
	// callee is the inlined helper; caller is the function it was inlined
	// into and at the call's position, for the report.
	callee *ast.FunctionStatement
	caller string
	at     token.Token
	// param is the index of the parameter the node stands for, or -1 when
	// it is the helper's value.
	param int
	// node is the expression at the boundary. held reports one that the
	// place it stands in holds to the declared type: the tail in its slot,
	// an argument in the initializer of its temporary. Otherwise the node
	// itself has the declared type: a name or a literal substituted for a
	// parameter.
	node ast.Expression
	held bool
}

// slotUse is what a statement does with the value of a slot it holds. It
// decides how a helper's tail expression may take a call's place there
// (seat).
type slotUse struct {
	// typ is the declared type the slot's value is checked against and
	// converted to: a declaration's annotation, the declared type of the
	// name assigned to, the declared result of the function whose body
	// ends in the slot. Nil when no declaration gives one.
	typ ast.Expression
	// decl is the declaration the slot initializes, when it has no
	// annotation: it can take the helper's declared result as one.
	decl *ast.VariableDeclaration
	// unread reports a value nothing reads: a statement that is not its
	// block's value, and the value of a unit function's body.
	unread bool
}

// seatKind is how a helper's tail expression stands in for its call.
type seatKind int

const (
	// seatNone: the call stays a call.
	seatNone seatKind = iota
	// seatDirect: the tail takes the call's place as it is.
	seatDirect
	// seatAnnotated: the tail initializes a declaration that takes the
	// helper's declared result as its annotation.
	seatAnnotated
	// seatTemporary: the tail initializes a typed result temporary, and
	// the temporary takes the call's place.
	seatTemporary
)

// seat decides how the tail of cand may take the place of a call whose
// value is used as use says. The call's value was checked against the
// helper's declared result and converted to it (docs/spec/20-types.md
// section 3.1); the tail keeps both only in a place that holds it to that
// type. Checked against another type, or against none, a literal in the
// tail takes another type and the value another width: `n := wide(b)`
// with `wide: (v: u8): u32 = v` would declare a u8, `x := one()` with
// `one: (): u64 = 1` an int, and `k: u64 = sum()` with
// `sum: (): u8 = 200 + 100` would hold 300. The declared types are compared
// as they are spelled: caller and helper are functions of one package, so
// one spelling names one type in both.
func (in *inliner) seat(cand *inlineCandidate, use slotUse) seatKind {
	result := cand.fn.ReturnType
	switch {
	case use.unread && cand.tailTypedAlone():
		// Nothing reads the value, and no place types it: the tail stands
		// as it is where it has its type by itself. A tail that takes its
		// type from the declared result does not. The literal of
		// `one: (): u64 = 4294967295` standing alone in `_ = one()` is an
		// int that int does not hold, and `^3` there is the complement of
		// an int: the check of the expanded program refused both, and
		// every build of a program `oak vet` accepts ended on an internal
		// error. Such a tail initializes a typed result temporary, like
		// one in operand position, or the call stays.
		return seatDirect
	case result == nil:
		// A helper that declares no result yields the unit value, which
		// only a place declared `()` reads.
		if use.typ != nil && unitTypeSyntax(use.typ) {
			return seatDirect
		}
		return seatNone
	case sameTypeSyntax(use.typ, result):
		return seatDirect
	case use.decl != nil:
		return seatAnnotated
	case in.resultTemporary(result):
		return seatTemporary
	}
	return seatNone
}

// tailTypedAlone reports whether the helper's tail has its type whatever
// stands around it, read from its syntax: the body is not checked where
// it is spliced until the whole expansion is. It is the question the
// rewrites after the check ask of the checker's records (typedAlone,
// compiler/rewritten_types.go). A helper that yields no value has
// nothing a place could type, and a tail of Bools has no other type to
// take.
func (cand *inlineCandidate) tailTypedAlone() bool {
	if unitTypeSyntax(cand.fn.ReturnType) {
		return true
	}
	result, named := cand.fn.ReturnType.(*ast.Identifier)
	_, alone := syntaxTypedAlone(cand.body.Result(), named && result.Value == "Bool")
	return alone
}

// syntaxTypedAlone answers, of an expression no checker has typed yet,
// whether it is built from literals alone and whether it has a type of
// its own: a name, a call, an element or a field, a comparison or a
// Boolean operator, a record written with its type's name, and an
// arithmetic or bitwise operator whose operand the checker reads first
// has one. A literal has none, nor has a conditional, except one of
// Bools (boolean).
func syntaxTypedAlone(expression ast.Expression, boolean bool) (literalOnly, alone bool) {
	switch e := expression.(type) {
	case *ast.IntegerLiteral, *ast.FloatLiteral:
		return true, false
	case *ast.Identifier, *ast.InvocationExpression, *ast.IndexExpression, *ast.Boolean, *ast.StringLiteral, *ast.QuantifierExpression:
		return false, true
	case *ast.RecordLiteral:
		return false, e.TypeName != nil
	case *ast.PrefixExpression:
		switch e.Operator {
		case "!":
			return false, true
		case "-", "+", "^":
			literalOnly, alone = syntaxTypedAlone(e.Right, boolean)
			return literalOnly && e.Operator != "^", alone
		}
	case *ast.InfixExpression:
		switch e.Operator {
		case "==", "!=", "<", ">", "<=", ">=", "&&", "||":
			return false, true
		case "+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>":
			leftLiteral, leftAlone := syntaxTypedAlone(e.Left, boolean)
			rightLiteral, rightAlone := syntaxTypedAlone(e.Right, boolean)
			if leftLiteral && rightLiteral {
				return true, false
			}
			if leftLiteral && !rightLiteral {
				return false, rightAlone
			}
			return false, leftAlone
		}
	case *ast.MatchExpression:
		if !boolean || len(e.Arms) == 0 {
			return false, false
		}
		for _, arm := range e.Arms {
			if arm == nil || arm.Body == nil {
				return false, false
			}
			if _, armAlone := syntaxTypedAlone(arm.Body, boolean); !armAlone {
				return false, false
			}
		}
		return false, true
	case *ast.BlockExpression:
		_, alone = syntaxTypedAlone(e.Result(), boolean)
		return false, alone
	}
	return false, false
}

// resultTemporary reports a declared result a typed temporary can hold: a
// builtin scalar or a refinement of one. Any other value is an aggregate,
// and a temporary of it would be a binding with borrow consequences of
// its own (scalarTypeSyntax).
func (in *inliner) resultTemporary(typ ast.Expression) bool {
	if scalarTypeSyntax(typ) {
		return true
	}
	name, isName := typ.(*ast.Identifier)
	return isName && in.refinements[name.Value]
}

// unitTypeSyntax reports the type of a function that yields no value: no
// declared result, or `()`.
func unitTypeSyntax(typ ast.Expression) bool {
	return typ == nil || typ.String() == "()"
}

// sameTypeSyntax reports two declared types with one spelling.
func sameTypeSyntax(left, right ast.Expression) bool {
	return left != nil && right != nil && left.String() == right.String()
}

// resultUse is the use of the value of a function's body: checked against
// the declared result, or not read at all in a unit function.
func resultUse(fn *ast.FunctionStatement) slotUse {
	if unitTypeSyntax(fn.ReturnType) {
		return slotUse{unread: true}
	}
	return slotUse{typ: fn.ReturnType}
}

// assignedUse is the use of a value assigned to a name: checked against
// the type the caller declares the name with, when every declaration of
// the name spells one type (collectDeclaredScope).
func (in *inliner) assignedUse(name *ast.Identifier, scope *callerScope) slotUse {
	if name == nil {
		return slotUse{}
	}
	if typ, declared := scope.types[name.Value]; declared {
		return slotUse{typ: typ}
	}
	return slotUse{typ: in.globalTypes[name.Value]}
}

// refinedParameter reports a parameter type naming a refinement or a
// refinement template application (`Small`, `IrqId[4]`).
func (in *inliner) refinedParameter(typ ast.Expression) bool {
	switch t := typ.(type) {
	case *ast.Identifier:
		return in.refinements[t.Value]
	case *ast.IndexExpression:
		if ident, isIdent := t.Left.(*ast.Identifier); isIdent && !t.Dot {
			return in.refinements[ident.Value]
		}
	}
	return false
}

type inlineEdge struct {
	caller string
	callee string
}

// inlineHelpers rewrites every call to an inlinable helper in program. The
// pass runs in rounds: a helper that called only helpers becomes a leaf
// once those are spliced into it, and the next round inlines it in turn,
// so an accessor chain (`tkind` over `tword` over `term_at` over `state`)
// flattens to the element read it denotes. Rounds stop when a pass inlines
// nothing new; the bound keeps a pathological program from cycling.
//
// protocols are the program's protocol declarations (compiler/protocols.go
// lowers them out of the tree before this pass and keeps them beside it,
// Protocols(tree)); their via callables stay calls.
func inlineHelpers(program *ast.Program, protocols []*ast.ProtocolDeclaration, allows func(*ast.InvocationExpression, string) bool, moved *movedNames) (decisions []OptimizationDecision, seams []inlineSeam) {
	if program == nil {
		return nil, nil
	}
	in := &inliner{moved: moved, allows: allows, functions: map[string]*ast.FunctionStatement{}, candidates: map[string]*inlineCandidate{}, transitions: map[string]bool{}, applied: map[inlineEdge]int{}, refinements: map[string]bool{}, globalTypes: map[string]ast.Expression{}}
	for _, stmt := range program.Statements {
		switch decl := stmt.(type) {
		case *ast.ADTType:
			if decl.Refinement != nil && decl.Name != nil {
				in.refinements[decl.Name.Value] = true
				// The pass asks by the name a type or a callee is written
				// with whether it names a refinement, and holds a typed
				// temporary where it does. A refinement the root declares
				// under a name the language means stands under an
				// internal spelling (ast.GivenUpName): it is asked for
				// under the name the program wrote too, so that the
				// temporaries are the ones the same program had.
				if written, givenUp := ast.GivenUp(decl.Name.Value); givenUp {
					in.refinements[written] = true
				}
			}
		case *ast.VariableDeclaration:
			if decl.Name != nil {
				in.globalTypes[decl.Name.Value] = decl.Type
			}
		}
	}
	defer func() { decisions, seams = in.decisions(), in.seams }()
	duplicates := map[string]bool{}
	for _, stmt := range program.Statements {
		switch decl := stmt.(type) {
		case *ast.FunctionStatement:
			if decl.Operator != "" {
				if in.operators == nil {
					in.operators = map[string]bool{}
				}
				in.operators[decl.Operator] = true
			}
			if decl.Name != nil && decl.Receiver == nil {
				if in.functions[decl.Name.Value] != nil {
					duplicates[decl.Name.Value] = true
				}
				in.functions[decl.Name.Value] = decl
			}
		case *ast.ProtocolDeclaration:
			protocols = append(protocols, decl)
		}
	}
	for _, decl := range protocols {
		if decl == nil {
			continue
		}
		for _, transition := range decl.Transitions {
			if transition != nil && transition.Callable != nil {
				in.transitions[transition.Callable.Value] = true
			}
		}
	}
	// Collect eligible callers in program.Statements order and build a reverse
	// index from callee name to caller indices. Only functions actually called
	// in an inlinable position need candidate analysis, and only callers that
	// invoke a current candidate need scope construction or rewriting.
	var callers []*ast.FunctionStatement
	calledBy := map[string][]int{}
	for _, stmt := range program.Statements {
		fn, ok := stmt.(*ast.FunctionStatement)
		if !ok || fn.Body == nil || fn.ExternSymbol != "" || fn.Name == nil {
			continue
		}
		if fn.Kernel {
			// A kernel is analyzed and compiled as written
			// (docs/spec/56-kernels.md): its independence rule judges the
			// helper call, not an expansion the Metal emitter never sees.
			continue
		}
		idx := len(callers)
		callers = append(callers, fn)
		inlineCallSiteScans.Add(1)
		for _, target := range collectInlinableCallTargets(fn.Body, in.functions) {
			calledBy[target] = append(calledBy[target], idx)
		}
	}
	if len(calledBy) == 0 {
		return nil, nil
	}

	// Evaluate Round 0 candidates only for functions that are actually called.
	var initialCandidates []string
	for name := range calledBy {
		if duplicates[name] {
			continue
		}
		if fn := in.functions[name]; fn != nil {
			if cand := in.candidate(fn); cand != nil {
				in.candidates[name] = cand
				initialCandidates = append(initialCandidates, name)
			}
		}
	}
	if len(initialCandidates) == 0 {
		return nil, nil
	}

	active := make([]bool, len(callers))
	var activeCallers []int
	markCallers := func(names []string) {
		for _, name := range names {
			for _, idx := range calledBy[name] {
				if !active[idx] {
					active[idx] = true
					activeCallers = append(activeCallers, idx)
				}
			}
		}
	}
	markCallers(initialCandidates)
	sort.Ints(activeCallers)

	const maxRounds = 8
	for round := 0; round < maxRounds && len(activeCallers) > 0; round++ {
		before := in.rewrites
		var modified []int
		for _, idx := range activeCallers {
			active[idx] = false
			fn := callers[idx]
			if _, isLeaf := in.candidates[fn.Name.Value]; isLeaf && fn.Receiver == nil {
				continue // a leaf calls nothing
			}
			in.caller = fn.Name.Value
			body, wrapped := functionBlock(fn)
			if body == nil || body.Block == nil {
				continue
			}
			fnBefore := in.rewrites
			scope := collectCallerScope(fn, in.moved.repairs(passInline))
			in.inlineBlock(body.Block, scope, resultUse(fn))
			if wrapped {
				unchanged := len(body.Block.Statements) == 1
				if unchanged {
					only, isExpr := body.Block.Statements[0].(*ast.ExpressionStatement)
					unchanged = isExpr && only.Expression == fn.Body
				}
				if !unchanged {
					// An expression body (`f: (...) = expr`) that received hoisted
					// statements or expanded into non-expression statements becomes
					// the block it now is; one untouched stays as written.
					fn.Body = body
				}
			}
			if in.rewrites > fnBefore {
				modified = append(modified, idx)
			}
		}
		activeCallers = activeCallers[:0]
		if in.rewrites == before {
			return nil, nil
		}
		if round+1 >= maxRounds {
			break
		}
		// Only functions modified in this round can newly become leaf
		// candidates, and only callers of those new candidates (plus modified
		// callers that still invoke a candidate) need reconsideration next round.
		var newCandidates []string
		for _, idx := range modified {
			fn := callers[idx]
			if fn.Receiver == nil && !duplicates[fn.Name.Value] && in.candidates[fn.Name.Value] == nil {
				if _, isCalled := calledBy[fn.Name.Value]; isCalled {
					if cand := in.candidate(fn); cand != nil {
						in.candidates[fn.Name.Value] = cand
						newCandidates = append(newCandidates, fn.Name.Value)
					}
				}
			}
		}
		markCallers(newCandidates)
		for _, idx := range modified {
			if active[idx] {
				continue
			}
			fn := callers[idx]
			if _, isLeaf := in.candidates[fn.Name.Value]; isLeaf && fn.Receiver == nil {
				continue
			}
			inlineCallSiteScans.Add(1)
			for _, target := range collectInlinableCallTargets(fn.Body, in.functions) {
				if in.candidates[target] != nil {
					active[idx] = true
					activeCallers = append(activeCallers, idx)
					break
				}
			}
		}
		sort.Ints(activeCallers)
	}
	return nil, nil
}

// collectInlinableCallTargets returns the deduplicated names of top-level
// functions in functions that expr directly invokes in positions inlineBlock,
// rewriteSlot, and hoister can reach.
func collectInlinableCallTargets(expr ast.Expression, functions map[string]*ast.FunctionStatement) []string {
	var targets []string
	var seen map[string]struct{}
	add := func(name string) {
		if seen != nil {
			if _, dup := seen[name]; dup {
				return
			}
			seen[name] = struct{}{}
			targets = append(targets, name)
			return
		}
		for _, existing := range targets {
			if existing == name {
				return
			}
		}
		targets = append(targets, name)
		if len(targets) == 16 {
			seen = make(map[string]struct{}, 32)
			for _, existing := range targets {
				seen[existing] = struct{}{}
			}
		}
	}
	var walkExpr func(ast.Expression)
	var walkBlock func(*ast.BlockStatement)
	var walkStmt func(ast.Statement)
	walkBlock = func(block *ast.BlockStatement) {
		if block == nil || block.DeferredFrom > 0 {
			return
		}
		for _, stmt := range block.Statements {
			walkStmt(stmt)
		}
	}
	walkStmt = func(stmt ast.Statement) {
		switch s := stmt.(type) {
		case *ast.VariableDeclaration:
			walkExpr(s.Value)
		case *ast.AssignmentStatement:
			walkExpr(s.Value)
		case *ast.IndexAssignmentStatement:
			if s.Target != nil {
				walkExpr(s.Target)
			}
			walkExpr(s.Value)
		case *ast.ExpressionStatement:
			walkExpr(s.Expression)
		case *ast.WhileStatement:
			walkBlock(s.Body)
		case *ast.UnsafeBlock:
			walkBlock(s.Body)
		case *ast.BlockStatement:
			walkBlock(s)
		case *ast.IfStatement:
			walkBlock(s.Consequence)
			if s.Alternative != nil {
				walkStmt(s.Alternative)
			}
		}
	}
	walkExpr = func(e ast.Expression) {
		if e == nil {
			return
		}
		switch n := e.(type) {
		case *ast.InvocationExpression:
			if n.ResolvedMethod == "" {
				if id, ok := n.Function.(*ast.Identifier); ok && functions[id.Value] != nil {
					add(id.Value)
				}
			}
			for _, arg := range n.Arguments {
				walkExpr(arg)
			}
		case *ast.MatchExpression:
			walkExpr(n.Scrutinee)
			for _, arm := range n.Arms {
				if arm != nil {
					walkExpr(arm.Body)
				}
			}
		case *ast.BlockExpression:
			walkBlock(n.Block)
		case *ast.InfixExpression:
			walkExpr(n.Left)
			walkExpr(n.Right)
		case *ast.PrefixExpression:
			walkExpr(n.Right)
		case *ast.IndexExpression:
			walkExpr(n.Left)
			if !n.Dot {
				walkExpr(n.Index)
			}
		case *ast.ArrayLiteral:
			for _, elem := range n.Elements {
				walkExpr(elem)
			}
		case *ast.RecordLiteral:
			for _, field := range n.FieldOrder {
				walkExpr(field.Value)
			}
		case *ast.VariantExpression:
			walkExpr(n.Payload)
		}
	}
	walkExpr(expr)
	return targets
}

// accept checks the source binding before either splice site commits the
// proposed expansion. Only committed rewrites can make another helper a leaf.
// A committed expansion's parameter boundaries are noted with it.
func (in *inliner) accept(call *ast.InvocationExpression, cand *inlineCandidate, x expansion) bool {
	if !in.allows(call, cand.fn.Name.Value) {
		return false
	}
	in.applied[inlineEdge{caller: in.caller, callee: cand.fn.Name.Value}]++
	in.rewrites++
	for _, seam := range x.seams {
		seam.callee, seam.caller, seam.at = cand.fn, in.caller, call.Token
		in.seams = append(in.seams, seam)
	}
	for _, name := range x.names {
		in.moved.record(passInline, name, nil)
	}
	return true
}

// holdResult notes the place that holds the value of an inlined call: tail
// is the helper's tail expression where it now stands, in a slot that
// holds it to the declared result.
func (in *inliner) holdResult(call *ast.InvocationExpression, cand *inlineCandidate, tail ast.Expression) {
	in.seams = append(in.seams, inlineSeam{callee: cand.fn, caller: in.caller, at: call.Token, param: -1, node: tail, held: true})
}

func (in *inliner) decisions() []OptimizationDecision {
	edges := make([]inlineEdge, 0, len(in.applied))
	for edge := range in.applied {
		edges = append(edges, edge)
	}
	sort.Slice(edges, func(i, j int) bool {
		if edges[i].caller == edges[j].caller {
			return edges[i].callee < edges[j].callee
		}
		return edges[i].caller < edges[j].caller
	})
	out := make([]OptimizationDecision, 0, len(edges))
	for _, edge := range edges {
		count := in.applied[edge]
		out = append(out, OptimizationDecision{
			Kind:      opt.Passed,
			Transform: OptimizationInlineLeaf,
			Function:  edge.caller,
			Message:   fmt.Sprintf("inlined %s %d time(s); optimized program re-typechecked", edge.callee, count),
			Facts: []string{
				"private leaf helper within the inline shape bound",
				"effect, evaluation-order, and borrow shape preserved",
			},
		})
	}
	return out
}

// functionBlock is a function's body as a block: the block itself, or an
// expression body (`f: (...): T = expr`) wrapped as the one-statement block
// it denotes (wrapped reports the second case). The prover's accessor
// helpers are all of the second form, and they are exactly the calls whose
// prologue, record copy, and guard the native backend paid for at every
// element read.
func functionBlock(fn *ast.FunctionStatement) (*ast.BlockExpression, bool) {
	if fn.Body == nil {
		return nil, false
	}
	if block, isBlock := fn.Body.(*ast.BlockExpression); isBlock {
		return block, false
	}
	tok, _ := ast.ExpressionToken(fn.Body)
	return &ast.BlockExpression{Token: tok, Block: &ast.BlockStatement{Token: tok, Statements: []ast.Statement{&ast.ExpressionStatement{Token: tok, Expression: fn.Body}}}}, true
}

// candidate applies the forced-inline rule and the pass's own body
// restrictions; nil when fn is not inlined.
func (in *inliner) candidate(fn *ast.FunctionStatement) *inlineCandidate {
	inlineCandidateChecks.Add(1)
	if fn.Receiver != nil || fn.ExternSymbol != "" || fn.AsmBacked || fn.NativeBacked || fn.Body == nil ||
		fn.Exported || len(fn.TypeParams) > 0 || fn.Name.Value == "main" || len(fn.Dispatch) > 0 ||
		fn.Kernel || fn.Theorem {
		return nil
	}
	// The effect analysis judges rows at calls (docs/spec/60-effects-allocation.md
	// section 2, 2a): a helper declaring effects or forbids is a node of
	// the path a forbids report names, and a helper with a function-typed
	// parameter checks the argument's row against the parameter's at the
	// call. Splicing either away would remove the check, so neither is
	// inlined.
	if len(fn.Effects) > 0 || fn.EffectsDeclared || len(fn.Forbids) > 0 || in.transitions[fn.Name.Value] {
		return nil
	}
	for _, p := range fn.Parameters {
		if p != nil && functionTypedSyntax(p.Type) {
			return nil
		}
	}
	if fn.EndToken.Line <= 0 || fn.EndToken.Line-fn.Token.Line > inlineHelperLines {
		return nil
	}
	body, _ := functionBlock(fn)
	if body == nil || body.Block == nil || len(body.Block.Statements) == 0 || body.Block.DeferredFrom > 0 {
		return nil
	}
	// The shape is judged of the helper's own statements: what a function
	// it declares calls is no part of the judgment, and a helper that
	// declares one is no candidate (inlinableBodyWithScalarLocals).
	if !discipline.InlineHelperShape(fn, in.functions) {
		return nil
	}
	for _, p := range fn.Parameters {
		if p == nil || p.Name == nil || p.Variadic || p.Type == nil {
			return nil
		}
	}
	bodyVal := reflect.ValueOf(body)
	if !inlinableBodyWithScalarLocals(bodyVal) {
		return nil
	}
	cand := &inlineCandidate{fn: fn, body: body, valued: body.Result() != nil, declared: map[string]bool{}, free: map[string]bool{}, assigned: map[string]bool{}, writtenParams: map[string]bool{}, types: map[string]ast.Expression{}}
	params := map[string]bool{}
	for _, p := range fn.Parameters {
		params[p.Name.Value] = true
	}
	collectDeclaredScope(bodyVal, cand.declared, cand.types, nil)
	for name := range cand.declared {
		if params[name] {
			return nil // a parameter redeclared: not a shape the checker accepts anyway
		}
	}
	collectReferencedNames(bodyVal, cand.free)
	for name := range cand.declared {
		delete(cand.free, name)
	}
	for name := range params {
		delete(cand.free, name)
	}
	in.collectWrites(bodyVal, params, cand)
	paramTypes := map[string]ast.Expression{}
	for _, p := range fn.Parameters {
		paramTypes[p.Name.Value] = p.Type
	}
	for name := range cand.writtenParams {
		if !spanOrViewSyntax(paramTypes[name]) {
			return nil // a write into a by-value array or record copy
		}
	}
	return cand
}

// functionTypedSyntax reports whether a type expression is a function type
// (`(u32) -> u32 effects { }`), whose value carries an effect row.
func functionTypedSyntax(expr ast.Expression) bool {
	_, ok := expr.(*ast.FunctionTypeExpression)
	return ok
}

// scalarTypeSyntax reports whether a type expression names a builtin
// scalar. Only scalars are copied into temporaries: a span, view, array, or
// record temporary would be a new binding with borrow consequences of its
// own (a reborrow suspending its parent until the block ends, a copy of an
// aggregate), where the call it replaces held the value for the call alone.
func scalarTypeSyntax(expr ast.Expression) bool {
	ident, ok := expr.(*ast.Identifier)
	if !ok {
		return false
	}
	switch ident.Value {
	case "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "u128", "int", "uint", "usize", "isize",
		"f16", "bf16", "f32", "f64", "Bool", "byte", "char":
		return true
	}
	return false
}

// spanOrViewSyntax reports whether a type expression spells a span ([*]T)
// or a view ([]T): the two forms whose element writes reach the caller's
// memory (parser.parseArrayType).
func spanOrViewSyntax(expr ast.Expression) bool {
	index, ok := expr.(*ast.IndexExpression)
	if !ok || index.Dot {
		return false
	}
	marker, ok := index.Index.(*ast.Identifier)
	return ok && (marker.Value == "*" || marker.Value == "")
}

// inlinableBodyWithScalarLocals rejects bodies whose statements cannot be
// spliced into a caller: deferred statements, breaks (no loop to leave),
// function literals (their captures would need renaming), nested deferred
// blocks, pattern bindings, or locals of non-scalar type.
//
// A body that declares anything but a local is not spliced either: a
// type, a method, a function, a generic function, an extern binding. The
// declaration would stand in the caller's block, and what a declaration
// means depends on the body it stands in. A method is found by its
// receiver's type and a type by its name, and neither is a spelling the
// splice renames: a call in the caller that follows the splice would mean
// the helper's method, where the source means the package's
// (docs/spec/90-backend.md section 17). A function is a function of the
// body that holds it. A call of it is no tail call, so a cycle through it
// is refused (docs/spec/85-discipline.md section 2); a generic function
// that names the function around it has its instances in that body
// (docs/spec/20-types.md section 11.2); and a generic function does not
// hold a declaration yet (OAK-T1007), where a helper is expanded into one
// that has a constraint. The copy of a helper that declared `g[T]`,
// landed in a function `g[T]` calls, made a cycle of tail calls of
// package functions one through a function of a body: `oak vet` accepted
// the program and every build refused it (OAK-D0101). Landed in a generic
// function with a constraint, the copy of any declared function ended
// every build on an internal error. And the function that took the copy,
// judged a leaf in its turn, carried the declaration on into its own
// callers. The shape judgment (discipline.InlineHelperShape) is of the
// helper's own statements and never read what a function it declares
// calls, so "calls no function of the program" did not hold of what was
// copied.
func inlinableBodyWithScalarLocals(v reflect.Value) bool {
	ok := true
	walkSyntax(v, func(node any) bool {
		switch n := node.(type) {
		case *ast.BreakStatement, *ast.DeferStatement, *ast.FunctionLiteral, *ast.TryExpression, *ast.BindingPattern, *ast.ADTType, *ast.FunctionStatement:
			ok = false
			return false
		case *ast.BlockStatement:
			if n.DeferredFrom > 0 {
				ok = false
				return false
			}
		case *ast.VariableDeclaration:
			if n.Type == nil || !scalarTypeSyntax(n.Type) {
				ok = false
				return false
			}
		}
		return ok
	})
	return ok
}

type callerScope struct {
	declared map[string]bool
	// functions is the names of the functions the caller declares in its
	// body (docs/spec/10-syntax.md section 3). Each is in scope from its
	// statement to the end of its block, where its spelling no longer
	// finds the package's, so a helper that reads such a name is not
	// spliced into this caller (docs/spec/90-backend.md section 17). They
	// are kept apart from declared, which says where a name is a value the
	// caller holds.
	functions map[string]bool
	// types is the declared type of every name the caller binds, by name
	// (collectDeclaredTypes). A name it holds without a type is one the
	// inliner cannot type by name: a pattern binding, or a name that
	// scopes of the caller declare with different types. A name it lacks
	// is not the caller's.
	types map[string]ast.Expression
}

// A final element store checks bounds after evaluating its value. Hoisting
// a direct RHS helper past a local receiver and a local scalar index is safe
// when evaluating the actuals cannot rebind either name. A callee cannot
// access its caller's local bindings. A nested receiver could trap, and a
// global index could be changed in the helper, so both keep their order.
func (in *inliner) stableStoreOperands(s *ast.IndexAssignmentStatement, scope *callerScope) bool {
	if s.Target.Dot {
		return false
	}
	base, named := s.Target.Left.(*ast.Identifier)
	if !named {
		return false
	}
	if _, global := in.globalTypes[base.Value]; global || !scope.declared[base.Value] {
		return false
	}
	switch index := s.Target.Index.(type) {
	case *ast.IntegerLiteral:
	case *ast.Identifier:
		if _, global := in.globalTypes[index.Value]; global || !scope.declared[index.Value] {
			return false
		}
	default:
		return false
	}
	call, direct := s.Value.(*ast.InvocationExpression)
	if !direct || in.candidateOf(call) == nil {
		return false
	}
	for _, arg := range call.Arguments {
		if ast.ExpressionMayWrite(arg, in.readOnlyArgumentCall, in.operators) {
			return false
		}
	}
	return true
}

// A total integer helper can run before read-only store operands, even when
// an earlier array access can trap. Its private result is observed only at
// the original call site. An operand that writes could change what it reads.
func (h *hoister) totalStoreCall(slot *ast.Expression, earlier ast.Expression) {
	call, ok := (*slot).(*ast.InvocationExpression)
	if !ok {
		return
	}
	readOnly := func(call *ast.InvocationExpression) bool {
		if id, named := call.Function.(*ast.Identifier); named && h.scope.declared[id.Value] {
			return false
		}
		return h.in.readOnlyArgumentCall(call)
	}
	if ast.ExpressionMayWrite(earlier, readOnly, h.in.operators) {
		return
	}
	cand := h.in.candidateOf(call)
	if cand == nil || cand.mayWriteCaller || len(cand.body.Block.Statements) != 1 || !h.in.storeIntegerType(cand.fn.ReturnType) {
		return
	}
	result, ok := cand.body.Block.Statements[0].(*ast.ExpressionStatement)
	if !ok || !h.in.totalIntegerExpression(result.Expression) {
		return
	}
	for i, arg := range call.Arguments {
		if !h.in.storeIntegerType(cand.fn.Parameters[i].Type) {
			return
		}
		switch arg.(type) {
		case *ast.Identifier, *ast.IntegerLiteral:
		default:
			return
		}
	}
	total := hoister{in: h.in, scope: h.scope}
	total.walkCall(slot, call)
	h.hoisted = append(h.hoisted, total.hoisted...)
}

func (in *inliner) storeIntegerType(expr ast.Expression) bool {
	name, ok := expr.(*ast.Identifier)
	// A refinement can use a primitive spelling. Its construction runs the
	// declared predicate before producing a value of the base type.
	if ok && !in.refinements[name.Value] {
		switch name.Value {
		case "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64":
			return true
		}
	}
	return false
}

func (in *inliner) totalIntegerExpression(expr ast.Expression) bool {
	switch e := expr.(type) {
	case *ast.Identifier, *ast.IntegerLiteral:
		return true
	case *ast.InvocationExpression:
		name, ok := e.Function.(*ast.Identifier)
		if !ok || e.ResolvedMethod != "" || len(e.Arguments) != 1 || in.functions[name.Value] != nil || !in.storeIntegerType(name) {
			return false
		}
		_, global := in.globalTypes[name.Value]
		return !global && in.totalIntegerExpression(e.Arguments[0])
	case *ast.InfixExpression:
		if in.operators[e.Operator] {
			return false
		}
		switch e.Operator {
		case "+", "-", "*", "&", "|", "^":
			return in.totalIntegerExpression(e.Left) && in.totalIntegerExpression(e.Right)
		}
	}
	return false
}

// inlineBlock rewrites the statements of one block in place. result is the
// use of the block's value, which is the value of its last statement when
// that is an expression (ast.BlockExpression.Result); no other statement's
// value is read.
func (in *inliner) inlineBlock(block *ast.BlockStatement, scope *callerScope, result slotUse) {
	if block == nil || block.DeferredFrom > 0 {
		return
	}
	out := make([]ast.Statement, 0, len(block.Statements))
	for i, stmt := range block.Statements {
		use := slotUse{unread: true}
		if i == len(block.Statements)-1 {
			use = result
		}
		out = append(out, in.inlineStatement(stmt, scope, use)...)
	}
	block.Statements = out
}

// inlineStatement returns the statements that replace stmt: the hoisted
// callee statements followed by the rewritten statement, or nothing when
// the statement was a unit call whose body has no tail expression. use is
// the use of the statement's value when it is an expression: its block's
// (inlineBlock), or none.
func (in *inliner) inlineStatement(stmt ast.Statement, scope *callerScope, use slotUse) []ast.Statement {
	unread := slotUse{unread: true}
	switch s := stmt.(type) {
	case *ast.VariableDeclaration:
		if s.Value == nil {
			return []ast.Statement{s}
		}
		declared := slotUse{typ: s.Type}
		if s.Type == nil {
			declared.decl = s
		}
		hoisted, _ := in.rewriteSlot(&s.Value, scope, false, declared)
		return append(hoisted, s)
	case *ast.AssignmentStatement:
		if s.Value == nil {
			return []ast.Statement{s}
		}
		hoisted, _ := in.rewriteSlot(&s.Value, scope, false, in.assignedUse(s.Name, scope))
		return append(hoisted, s)
	case *ast.IndexAssignmentStatement:
		if s.Value == nil {
			return []ast.Statement{s}
		}
		// The target's operands first — a helper computing the element
		// index (`pages[cell(t, j)] = u64(0)`) is spliced before the
		// statement like one in the value, so neither backend keeps the
		// call in the loop — then the value's, in evaluation order.
		h := hoister{in: in, scope: scope}
		if s.Target != nil && !in.stableStoreOperands(s, scope) {
			var target ast.Expression = s.Target
			h.walk(&target)
			if rewritten, isIndex := target.(*ast.IndexExpression); isIndex {
				s.Target = rewritten
				if h.blocked && !s.Target.Dot {
					h.totalStoreCall(&s.Target.Index, s.Target.Left)
					// Keep a computed store's value call when building its address
					// already needs memory loads. Inlining there lengthens live
					// ranges and slowed complete native solver requests.
					if _, direct := s.Target.Left.(*ast.Identifier); direct && in.totalIntegerExpression(s.Target.Index) {
						h.totalStoreCall(&s.Value, s.Target)
					}
				}
			}
		}
		h.walk(&s.Value)
		return append(h.hoisted, s)
	case *ast.ExpressionStatement:
		if s.Expression == nil {
			return []ast.Statement{s}
		}
		if s.Discard {
			// `_ = expr` drops the value (docs/spec/85-discipline.md section 6).
			use = unread
		}
		hoisted, dropped := in.rewriteSlot(&s.Expression, scope, true, use)
		if dropped {
			return hoisted
		}
		return append(hoisted, s)
	case *ast.WhileStatement:
		in.inlineBlock(s.Body, scope, unread)
	case *ast.UnsafeBlock:
		in.inlineBlock(s.Body, scope, unread)
	case *ast.BlockStatement:
		in.inlineBlock(s, scope, unread)
	case *ast.IfStatement:
		in.inlineBlock(s.Consequence, scope, unread)
		if s.Alternative != nil {
			in.inlineStatement(s.Alternative, scope, unread)
		}
	}
	return []ast.Statement{stmt}
}

// rewriteSlot rewrites the whole value of a statement slot. A candidate
// call filling the slot is expanded in place: its tail expression becomes
// the slot's value. A helper whose body ends in a statement has no tail
// expression, and its call is expanded only in statement position: the
// helper's statements then stand in for the whole statement, which dropped
// reports. A stored slot (a declaration's initializer, an assignment's
// value) reads the call's value and there is nothing to put in its place,
// so the call stays a call with nothing spliced in front of it: `u: () =
// bump(3)` keeps its initializer. (The one other statement that reads its
// slot is the discard, and `_ = bump(3)` is an error the source check
// reports before any expansion is accepted.)
// A match filling the slot has its arms rewritten as
// slots of their own — in statement position every arm, since the backends
// lower a statement-position match to branches of statements; in a value
// position no arm is rewritten: even an already statement-bearing outer arm
// can end in a nested value match, and hoisting into that nested match would
// put declarations inside the C backend's ternary expression. Keeping the
// complete arm opaque preserves its conditional evaluation and the C99
// expression/statement boundary.
// Anything else is walked for calls in operand position.
//
// use is what the statement does with the slot's value, and decides how a
// tail stands in the slot (seat): as it is where the slot holds it to the
// helper's declared result or nothing reads it, as the initializer of a
// declaration that takes the result as its annotation, behind a typed
// result temporary, or not at all, and then the call stays. The arms of a
// conditional and the last statement of a block yield the value of the
// slot they stand in, so they are slots of the same use: the checker holds
// each arm of a conditional to the type it holds the conditional to
// (docs/spec/20-types.md section 3.1).
func (in *inliner) rewriteSlot(slot *ast.Expression, scope *callerScope, statement bool, use slotUse) (hoisted []ast.Statement, dropped bool) {
	switch e := (*slot).(type) {
	case *ast.InvocationExpression:
		if cand := in.candidateOf(e); cand != nil {
			h := hoister{in: in, scope: scope}
			for i := range e.Arguments {
				h.walk(&e.Arguments[i])
			}
			hoisted = h.hoisted
			if !cand.valued && !statement {
				return hoisted, false
			}
			kind := seatDirect
			if cand.valued {
				kind = in.seat(cand, use)
			}
			if kind == seatNone {
				return hoisted, false
			}
			x, ok := in.expand(e, cand, scope, true)
			// A tail that holds a block is lowered as a statement only: it
			// initializes no declaration, the caller's or a temporary.
			if !ok || containsBlock(x.tail) && (!statement || kind == seatTemporary) || !in.accept(e, cand, x) {
				return hoisted, false
			}
			hoisted = append(hoisted, x.stmts...)
			if x.tail == nil {
				return hoisted, true
			}
			if !use.unread || kind == seatTemporary {
				in.holdResult(e, cand, x.tail)
			}
			switch kind {
			case seatAnnotated:
				use.decl.Type = cloneExpression(cand.fn.ReturnType)
			case seatTemporary:
				result := in.resultName()
				hoisted = append(hoisted, &ast.VariableDeclaration{
					Token: e.Token, Name: identifierAt(e.Token, result),
					Type: cloneExpression(cand.fn.ReturnType), Value: x.tail,
				})
				*slot = identifierAt(e.Token, result)
				return hoisted, false
			}
			*slot = x.tail
			return hoisted, false
		}
	case *ast.MatchExpression:
		// Only a call that is the whole initializer gives a declaration its
		// annotation: an arm yields one of the values the declaration takes.
		use.decl = nil
		hoisted = in.hoistOperands(&e.Scrutinee, scope)
		for _, arm := range e.Arms {
			if arm == nil || arm.Body == nil {
				continue
			}
			if block, isBlock := arm.Body.(*ast.BlockExpression); isBlock {
				if statement {
					in.inlineBlock(block.Block, scope, use)
				}
				continue
			}
			if !statement {
				continue
			}
			armHoisted, armDropped := in.rewriteSlot(&arm.Body, scope, true, use)
			if len(armHoisted) == 0 {
				continue
			}
			stmts := armHoisted
			if !armDropped {
				tok, _ := ast.ExpressionToken(arm.Body)
				stmts = append(stmts, &ast.ExpressionStatement{Token: tok, Expression: arm.Body})
			}
			arm.Body = &ast.BlockExpression{Token: arm.Token, Block: &ast.BlockStatement{Token: arm.Token, Statements: stmts}}
		}
		return hoisted, false
	case *ast.BlockExpression:
		use.decl = nil
		if statement || (e.Block != nil && len(e.Block.Statements) > 1) {
			in.inlineBlock(e.Block, scope, use)
		}
		return nil, false
	}
	return in.hoistOperands(slot, scope), false
}

// hoistOperands walks an expression in evaluation order and hoists every
// candidate call in operand position into a typed result temporary.
func (in *inliner) hoistOperands(slot *ast.Expression, scope *callerScope) []ast.Statement {
	h := &hoister{in: in, scope: scope}
	h.walk(slot)
	return h.hoisted
}

type hoister struct {
	in      *inliner
	scope   *callerScope
	hoisted []ast.Statement
	// A prior operation remains in the expression. A possible write or
	// trap bars later hoists; a total read bars hoists that could change it.
	blocked   bool
	priorRead bool
}

func (h *hoister) walk(slot *ast.Expression) {
	if h.blocked || slot == nil || *slot == nil {
		return
	}
	switch e := (*slot).(type) {
	case *ast.InvocationExpression:
		h.walkCall(slot, e)
	case *ast.InfixExpression:
		h.walk(&e.Left)
		if e.Operator == "&&" || e.Operator == "||" {
			h.blocked = true // the unvisited right operand is conditional
			return
		}
		h.walk(&e.Right)
		if h.in.operators[e.Operator] {
			h.blocked = true
		}
		switch e.Operator {
		case "/", "%", "<<", ">>":
			h.blocked = true // the source operation can trap
		}
	case *ast.PrefixExpression:
		h.walk(&e.Right)
	case *ast.IndexExpression:
		h.walk(&e.Left)
		if !e.Dot {
			h.walk(&e.Index)
			h.blocked = true // the source bounds check precedes the next operand
		}
	case *ast.MatchExpression:
		h.walk(&e.Scrutinee)
		h.blocked = true // the selected arm runs before the next operand
	case *ast.ArrayLiteral:
		for i := range e.Elements {
			h.walk(&e.Elements[i])
		}
	case *ast.RecordLiteral:
		if len(e.FieldOrder) != len(e.Fields) {
			h.blocked = true
			return
		}
		for i := range e.FieldOrder {
			f := &e.FieldOrder[i]
			if e.Fields[f.Name] != f.Value {
				h.blocked = true
				return
			}
			h.walk(&f.Value)
			e.Fields[f.Name] = f.Value
		}
	case *ast.VariantExpression:
		h.walk(&e.Payload)
	case *ast.Identifier:
		h.priorRead = true
	case *ast.IntegerLiteral, *ast.FloatLiteral, *ast.StringLiteral, *ast.Boolean:
	default:
		h.blocked = true // an opaque operand may read, write, or trap
	}
}

func (h *hoister) walkCall(slot *ast.Expression, call *ast.InvocationExpression) {
	name, named := call.Function.(*ast.Identifier)
	if !named || call.ResolvedMethod != "" {
		h.blocked = true // evaluating a receiver or callable may have effects
		return
	}
	if h.scope.declared[name.Value] || h.in.globalTypes[name.Value] != nil {
		h.priorRead = true // the callable itself is evaluated before its arguments
	}
	readBeforeCall := h.priorRead
	for i := range call.Arguments {
		h.walk(&call.Arguments[i])
	}
	cand := h.in.candidateOf(call)
	if cand == nil {
		if !h.in.readOnlyArgumentCall(call) || name.Value == "subslice" {
			h.blocked = true
		}
		return
	}
	if h.blocked || readBeforeCall && cand.mayWriteCaller || !scalarTypeSyntax(cand.fn.ReturnType) {
		h.blocked = true
		return
	}
	x, ok := h.in.expand(call, cand, h.scope, false)
	if !ok || x.tail == nil || containsBlock(x.tail) || !h.in.accept(call, cand, x) {
		h.blocked = true
		return
	}
	result := h.in.resultName()
	h.hoisted = append(h.hoisted, x.stmts...)
	h.hoisted = append(h.hoisted, &ast.VariableDeclaration{
		Token: call.Token, Name: identifierAt(call.Token, result),
		Type: cloneExpression(cand.fn.ReturnType), Value: x.tail,
	})
	h.in.holdResult(call, cand, x.tail)
	*slot = identifierAt(call.Token, result)
	// Its actuals now execute in the hoisted statements. The expression
	// retains only a read of a fresh temporary unknown to source helpers.
	h.priorRead = readBeforeCall
}

// These builtins can inspect values or trap while evaluating actuals.
// A call through a value, an ordinary function, or another builtin
// conservatively requires earlier by-value arguments to be captured.
func (in *inliner) readOnlyArgumentCall(call *ast.InvocationExpression) bool {
	id, named := call.Function.(*ast.Identifier)
	if !named || call.ResolvedMethod != "" || in.functions[id.Value] != nil || in.refinements[id.Value] {
		return false
	}
	if _, global := in.globalTypes[id.Value]; global {
		return false
	}
	// Only the constructors and operations dispatched before callable-value
	// lookup are known here. A scalar type spelling such as Bool need not
	// be a constructor, and a function value with that name may write.
	if in.storeIntegerType(id) {
		return true
	}
	switch id.Value {
	case "u128", "int", "uint", "f16", "bf16", "f32", "f64", "byte",
		"len", "view", "span", "subslice":
		return true
	}
	return false
}

// resolve reads what each name of the helper's body means, once, where
// the helper is first proposed for a call.
//
// A declaration of a body is in scope from its statement to the end of its
// block, and not before (docs/spec/10-syntax.md section 3). So a body may
// read a name and declare it further down, or in a block beside the one
// that reads it: `a: f64 = min(4.5, 2.0)` above `min: f64 = 5.0` calls the
// intrinsic. The expansion renames the helper's declared names by their
// spelling, and took such a use with them: the expanded program read
// `__inl1_l_min(4.5, 2.0)`, a name nothing declares, and a build refused
// a program `oak vet` had accepted. A use the body does not bind is none
// of its locals, whatever it is spelled like. It keeps its spelling
// (unboundUses), and it is a free name of the body: a caller that declares
// the name cannot host the copy.
func (cand *inlineCandidate) resolve() {
	if cand.names != nil {
		return
	}
	var scope *nameScope
	for _, param := range cand.fn.Parameters {
		scope = scope.bind(param.Name, param, false)
	}
	cand.names = namesOf(cand.body, scope)
	for i, found := range cand.names.found {
		if found != nil {
			continue
		}
		use := cand.names.uses[i]
		if !(cand.names.callee[i] && spelledLikeBuiltin(use.Value)) {
			cand.recorded++
		}
		if cand.declared[use.Value] {
			if cand.unbound == nil {
				cand.unbound = map[string]bool{}
			}
			cand.unbound[use.Value] = true
			cand.free[use.Value] = true
		}
	}
}

// unboundUses returns the identifiers of a copy of the helper's body that
// are spelled like a name the body declares and that the body does not
// bind (resolve): the renaming of the helper's locals leaves them as they
// are. The copy is read in the order the body was, before anything in it
// is respelled.
func (cand *inlineCandidate) unboundUses(body *ast.BlockExpression) map[*ast.Identifier]bool {
	if len(cand.unbound) == 0 {
		return nil
	}
	var scope *nameScope
	for _, param := range cand.fn.Parameters {
		scope = scope.bind(param.Name, param, false)
	}
	copied := namesOf(body, scope)
	if len(copied.uses) != len(cand.names.uses) {
		panic("the source inliner: a copy of " + cand.fn.Name.Value + " does not have the names of its body")
	}
	kept := map[*ast.Identifier]bool{}
	for i, found := range cand.names.found {
		if found == nil && cand.unbound[cand.names.uses[i].Value] {
			kept[copied.uses[i]] = true
		}
	}
	return kept
}

func (in *inliner) candidateOf(call *ast.InvocationExpression) *inlineCandidate {
	ident, ok := call.Function.(*ast.Identifier)
	if !ok || call.ResolvedMethod != "" {
		return nil
	}
	cand := in.candidates[ident.Value]
	if cand == nil || len(call.Arguments) != len(cand.fn.Parameters) {
		return nil
	}
	return cand
}

func (in *inliner) resultName() string {
	in.counter++
	return inlinePrefix + strconv.Itoa(in.counter) + "_r"
}

// inlinedBinder is the name an expansion gives a binder of the helper: the
// segment of the expansion (its prefix, then `l_` for a local and `q_` for
// the binder of a quantifier) and the name the program wrote. A binder of
// the root's own text that is spelled like a declaration the root gave up
// carries that declaration's internal spelling (ast.GivenUpName,
// compiler/builtin_shadow.go), which no emitted text holds: made from it,
// the copied local of `len: u32 = 40` beside a sum type `len` of the root
// was `__inl1_l_0own_len` in the C of a build, where the same program had
// `__inl1_l_len`. One written name has one spelling in the root's text,
// so the names of two binders stay apart.
func inlinedBinder(segment, name string) string {
	if written, givenUp := ast.GivenUp(name); givenUp {
		name = written
	}
	return segment + name
}

// inlinePrefix begins every name an expansion makes: `__inl`, the number
// of the expansion and `_`, then `l_` and the helper's name for one of its
// locals, `q_` and the name for a binder of a quantifier, `arg` and an
// index for the temporary of an argument, `r` for the temporary of a
// result. It holds the reserved sequence, so no program writes one
// (docs/spec/83-modules.md section 7). A message spells them back
// (spellInlinedNames).
const inlinePrefix = "__inl"

// spellInlinedNames writes each name an expansion made, where it stands in
// text as a whole name, the way the program wrote what it stands for
// (docs/spec/15-diagnostics.md section 4): a local of the helper and the
// binder of a quantifier by the helper's own name for it, and the two
// temporaries, which the program did not name, by what they hold.
func spellInlinedNames(text string) string {
	if !strings.Contains(text, inlinePrefix) {
		return text
	}
	var out strings.Builder
	for i := 0; i < len(text); {
		if !nameByte(text[i]) {
			out.WriteByte(text[i])
			i++
			continue
		}
		end := i
		for end < len(text) && nameByte(text[end]) {
			end++
		}
		out.WriteString(inlinedName(text[i:end]))
		i = end
	}
	return out.String()
}

// inlinedName is what a name of an expansion stands for, and any other
// word as it is.
func inlinedName(word string) string {
	rest, made := strings.CutPrefix(word, inlinePrefix)
	if !made {
		return word
	}
	digits := 0
	for digits < len(rest) && rest[digits] >= '0' && rest[digits] <= '9' {
		digits++
	}
	if digits == 0 || digits >= len(rest) || rest[digits] != '_' {
		return word
	}
	rest = rest[digits+1:]
	if rest == "r" {
		return "the value of an inlined call"
	}
	if index, isArgument := strings.CutPrefix(rest, "arg"); isArgument && index != "" && strings.Trim(index, "0123456789") == "" {
		position, _ := strconv.Atoi(index)
		return "argument " + strconv.Itoa(position+1) + " of an inlined call"
	}
	if name, isLocal := strings.CutPrefix(rest, "l_"); isLocal && name != "" {
		return name
	}
	// The binder of a quantifier, `__inl1_q_x`, and of one inside it.
	bound := false
	for strings.HasPrefix(rest, "q_") {
		rest, bound = rest[len("q_"):], true
	}
	if bound && rest != "" {
		return rest
	}
	return word
}

// inlineContext is the context of the tokens of one expansion: the place
// the helper's own tokens name, and after it the expansion, so that the
// checker's records by position stay apart for each copy.
//
// The place is the helper's because the copy is the helper's text: a
// diagnostic about it, the file of an assertion that fails in it and its
// line in the debug information are where the program wrote the helper
// (token.Token.Origin reads what stands before the `|`). In a bare source
// a token names no file (a file given alone was one until it was loaded as
// its directory is, Compilation.WithFile), and the expansion used to stand
// where a file's name stands (`#inline:check:2`): a diagnostic about a
// copy was at `inline:check:2:3:12`, a built program stopped with
// `assertion failed at inline:check:2:2`, and `--lines` wrote `#line 2
// "inline:check:2"` (docs/spec/15-diagnostics.md section 10,
// docs/spec/90-backend.md section 10).
func inlineContext(owner, expansion string) string {
	return owner + "|" + expansion
}

// expansion is what expand makes of one call.
type expansion struct {
	// stmts stand in for the call: the argument temporaries and the
	// helper's statements.
	stmts []ast.Statement
	// tail is the helper's tail expression, nil when the body ends in a
	// statement.
	tail ast.Expression
	// seams are the parameter boundaries: what stands for each parameter
	// in the statements and the tail.
	seams []inlineSeam
	// names are the identifiers of the spliced body that are the
	// package's, and must be the package's where the copy lands
	// (moved_names.go).
	names []*ast.Identifier
}

// expand produces the statements standing in for call and the callee's
// tail expression (nil when the body ends in a statement). whole reports
// that the call is a statement's entire value, the only position where a
// helper writing through a parameter may be inlined.
//
// Every parameter is bound in one of three ways, and each keeps the
// argument at the parameter's declared type, as the call converted it
// (docs/spec/20-types.md section 3.1): a typed temporary, whose
// initializer the argument is; a name the caller declares with the
// parameter's type; an integer literal inside the conversion of a
// fixed-width parameter (literalArgument).
func (in *inliner) expand(call *ast.InvocationExpression, cand *inlineCandidate, scope *callerScope, whole bool) (expansion, bool) {
	if cand.writesThroughParam && !whole {
		return expansion{}, false
	}
	cand.resolve()
	for name := range cand.free {
		if scope.declared[name] || scope.functions[name] {
			return expansion{}, false
		}
	}
	lastWrite := ast.LastPotentialArgumentWrite(call.Arguments, in.readOnlyArgumentCall, in.operators)
	maySubstitute := func(i int, p *ast.FunctionParameter) bool {
		id, ok := call.Arguments[i].(*ast.Identifier)
		return ok && i >= lastWrite && (scope.declared[id.Value] || !cand.mayWriteCaller) &&
			!cand.assigned[p.Name.Value] && !cand.declared[id.Value] && !in.refinedParameter(p.Type) &&
			(!cand.writesThroughParam || scalarTypeSyntax(p.Type) || spanOrViewSyntax(p.Type)) &&
			in.declaredAs(scope, id.Value, p.Type)
	}
	for i, p := range cand.fn.Parameters {
		if !scalarTypeSyntax(p.Type) && !maySubstitute(i, p) {
			return expansion{}, false
		}
	}
	in.counter++
	prefix := inlinePrefix + strconv.Itoa(in.counter) + "_"
	context := inlineContext(cand.fn.Name.Token.SemanticContext, fmt.Sprintf("inline:%s:%d", cand.fn.Name.Value, in.counter))
	rename := map[string]string{}
	substitute := map[string]ast.Expression{}
	// byName and byLiteral are the parameters a name or a literal stands
	// for, by the parameter's name and by the name the literal is keyed
	// under.
	byName := map[string]int{}
	byLiteral := map[string]int{}
	var x expansion
	var stmts []ast.Statement
	for i, p := range cand.fn.Parameters {
		arg := call.Arguments[i]
		if maySubstitute(i, p) {
			rename[p.Name.Value] = arg.(*ast.Identifier).Value
			byName[p.Name.Value] = i
			continue
		}
		if literal, isLiteral := literalArgument(arg, p.Type); isLiteral && !cand.assigned[p.Name.Value] && !in.refinedParameter(p.Type) {
			// A literal argument to a parameter the callee never assigns
			// substitutes directly, as an identifier does: the merged body
			// then reads `v[u32(0) + u32(3)]` under `len(v) >= u32(0) + u32(8)`,
			// constants the extents checker folds and proves (a temporary
			// would leave `len(v) >= t + 8`, which proves nothing about
			// `v[t + 3]` since the sum may have wrapped). The literal is
			// cloned at every use after the renaming below.
			//
			// Not where the program names a refinement like the
			// parameter's type: `u8(3)` is then the construction of the
			// refinement and no conversion to the parameter's `u8`, so
			// the literal is copied into a typed temporary like any other
			// argument. The expansion wrote the construction, and the
			// check of its boundaries stopped every build of a program
			// `oak vet` accepts.
			temp := prefix + "arg" + strconv.Itoa(i)
			rename[p.Name.Value] = temp
			substitute[temp] = literal
			byLiteral[temp] = i
			continue
		}
		// Arguments take the segment "arg", renamed locals the segment "l_"
		// (below), so a local named a1 never meets the temporary of the
		// second argument (the stdlib's blake3_g).
		temp := prefix + "arg" + strconv.Itoa(i)
		typ := cloneExpression(p.Type)
		stampSemanticContext(reflect.ValueOf(typ), context)
		stmts = append(stmts, &ast.VariableDeclaration{Token: call.Token, Name: identifierAt(call.Token, temp), Type: typ, Value: arg})
		rename[p.Name.Value] = temp
		scope.types[temp] = typ
		x.seams = append(x.seams, inlineSeam{param: i, node: arg, held: true})
	}
	for name := range cand.declared {
		rename[name] = inlinedBinder(prefix+"l_", name)
		if typ := cand.types[name]; typ != nil {
			scope.types[inlinedBinder(prefix+"l_", name)] = typ
		}
	}
	body := cloneExpression(cand.body).(*ast.BlockExpression)
	kept := cand.unboundUses(body)
	x.names = in.splicedNames(cand, body)
	stampSemanticContext(reflect.ValueOf(body), context)
	renameBindings(reflect.ValueOf(body), rename, prefix, kept, func(use *ast.Identifier, from, to string) {
		// Every use of a parameter a name stands for is a use of that
		// name. A binder of a quantifier that shares the parameter's
		// spelling is renamed apart and is not one.
		if i, substituted := byName[from]; substituted && to == rename[from] {
			x.seams = append(x.seams, inlineSeam{param: i, node: use})
		}
	})
	if len(substitute) > 0 {
		substituteBindings(reflect.ValueOf(body), substitute, func(name string, made ast.Expression) {
			x.seams = append(x.seams, inlineSeam{param: byLiteral[name], node: made})
		})
	}
	bodyStmts := body.Block.Statements
	var tail ast.Expression
	if len(bodyStmts) > 0 {
		if last, ok := bodyStmts[len(bodyStmts)-1].(*ast.ExpressionStatement); ok && !last.Discard {
			tail = unwrapArms(last.Expression)
			bodyStmts = bodyStmts[:len(bodyStmts)-1]
		}
	}
	stmts = append(stmts, bodyStmts...)
	for name := range cand.declared {
		scope.declared[inlinedBinder(prefix+"l_", name)] = true
	}
	x.stmts, x.tail = stmts, tail
	return x, true
}

// splicedNames lists what a copy of the helper's body has to answer for
// where it lands (docs/spec/90-backend.md section 17): each name the body
// does not bind, which is the package's and must still be the package's
// in the caller.
//
// The helper's parameters and locals are not listed: the expansion gives
// each a spelling no program can write. And the body declares no function
// (inlinableBodyWithScalarLocals), so the copy puts no declaration into
// the caller's block that a name of the caller's could find.
func (in *inliner) splicedNames(cand *inlineCandidate, body *ast.BlockExpression) []*ast.Identifier {
	if in.moved == nil {
		return nil
	}
	cand.resolve()
	if cand.recorded == 0 {
		return nil
	}
	var scope *nameScope
	for _, param := range cand.fn.Parameters {
		scope = scope.bind(param.Name, param, false)
	}
	// The copy is read in the order the body was: its i-th name is the
	// copy of the body's i-th name.
	copied := namesOf(body, scope)
	if len(copied.uses) != len(cand.names.uses) {
		panic("the source inliner: a copy of " + cand.fn.Name.Value + " does not have the names of its body")
	}
	var names []*ast.Identifier
	for i, found := range cand.names.found {
		if use := copied.uses[i]; found == nil && !(cand.names.callee[i] && spelledLikeBuiltin(use.Value)) {
			names = append(names, use)
		}
	}
	return names
}

// containsBlock reports whether an expression holds a block anywhere — a
// match with block arms, typically. Such a value is only lowered in
// statement position (a statement-position match becomes branches of
// statements); in a declaration or operand it would have to be emitted as
// an expression, which the C backend cannot do for a block.
// unwrapArms rewrites, throughout a tail expression, every match arm whose
// body is a block holding exactly one expression and nothing else into
// that expression: `c ? { a } | { b }` is `c ? a | b`, the block only the
// source's habit. The tail then holds no block where the C form would need
// one, and the helper — `cache_get`, `mask64`, most one-line conditionals
// — inlines where it was refused before.
func unwrapArms(expr ast.Expression) ast.Expression {
	switch e := expr.(type) {
	case *ast.MatchExpression:
		for _, arm := range e.Arms {
			if arm == nil {
				continue
			}
			if block, isBlock := arm.Body.(*ast.BlockExpression); isBlock && block.Block != nil && len(block.Block.Statements) == 1 {
				if only, isExpr := block.Block.Statements[0].(*ast.ExpressionStatement); isExpr && !only.Discard && only.Expression != nil {
					arm.Body = only.Expression
				}
			}
			arm.Body = unwrapArms(arm.Body)
		}
		e.Scrutinee = unwrapArms(e.Scrutinee)
	case *ast.InfixExpression:
		e.Left = unwrapArms(e.Left)
		e.Right = unwrapArms(e.Right)
	case *ast.PrefixExpression:
		e.Right = unwrapArms(e.Right)
	case *ast.InvocationExpression:
		for i := range e.Arguments {
			e.Arguments[i] = unwrapArms(e.Arguments[i])
		}
	case *ast.IndexExpression:
		e.Left = unwrapArms(e.Left)
		if !e.Dot {
			e.Index = unwrapArms(e.Index)
		}
	}
	return expr
}

func containsBlock(expr ast.Expression) bool {
	if expr == nil {
		return false
	}
	found := false
	walkSyntax(reflect.ValueOf(expr), func(node any) bool {
		if _, isBlock := node.(*ast.BlockExpression); isBlock {
			found = true
		}
		return !found
	})
	return found
}

func identifierAt(tok token.Token, name string) *ast.Identifier {
	tok.Literal = name
	return &ast.Identifier{Token: tok, Value: name}
}

// Cache only immutable type metadata, never AST values or visitor results.
// Compilation rewrites nodes between walks; every walk still reads the current
// fields and visits each occurrence, including shared nodes. LoadOrStore lets
// independent compilations safely populate the same field plan concurrently.
var syntaxFieldCache sync.Map // reflect.Type -> []int, immutable after publication

func syntaxFields(typ reflect.Type) []int {
	if cached, ok := syntaxFieldCache.Load(typ); ok {
		return cached.([]int)
	}
	var fields []int
	for i := 0; i < typ.NumField(); i++ {
		field := typ.Field(i)
		if field.IsExported() && syntaxHasReferences(field.Type) {
			fields = append(fields, i)
		}
	}
	cached, _ := syntaxFieldCache.LoadOrStore(typ, fields)
	return cached.([]int)
}

// Scalars, including all the fields of a source token, need no recursive
// work during a walk or after a shallow copy. Unexported fields and arrays
// have always been opaque to both operations. A token's record of what
// generated it (token.Generated) is shared and never changed: no walk
// descends into it, and a copy of the token shares it.
func syntaxHasReferences(typ reflect.Type) bool {
	if typ == tokenType {
		return false
	}
	switch typ.Kind() {
	case reflect.Pointer, reflect.Interface, reflect.Slice, reflect.Map:
		return true
	case reflect.Struct:
		return len(syntaxFields(typ)) != 0
	default:
		return false
	}
}

// walkSyntax visits every pointer node in a syntax tree, pre-order; visit
// returns false to stop descending.
func walkSyntax(v reflect.Value, visit func(node any) bool) {
	switch v.Kind() {
	case reflect.Interface, reflect.Pointer:
		if v.IsNil() {
			return
		}
		if v.Kind() == reflect.Pointer {
			if !visit(v.Interface()) {
				return
			}
		}
		walkSyntax(v.Elem(), visit)
	case reflect.Struct:
		for _, i := range syntaxFields(v.Type()) {
			walkSyntax(v.Field(i), visit)
		}
	case reflect.Slice:
		for i := 0; i < v.Len(); i++ {
			walkSyntax(v.Index(i), visit)
		}
	case reflect.Map:
		iter := v.MapRange()
		for iter.Next() {
			walkSyntax(iter.Value(), visit)
		}
	}
}

// collectCallerScope gathers what a caller declares. functions is false
// only where a test runs the pass as it was (moved_names.go).
func collectCallerScope(fn *ast.FunctionStatement, functions bool) *callerScope {
	inlineCallerScopesBuilt.Add(1)
	scope := &callerScope{declared: map[string]bool{}, types: map[string]ast.Expression{}, functions: map[string]bool{}}
	var declared map[string]bool
	if functions {
		declared = scope.functions
	}
	collectDeclaredScope(reflect.ValueOf(fn), scope.declared, scope.types, declared)
	return scope
}

// collectDeclaredScope gathers every name a syntax tree binds (parameters,
// local declarations, pattern bindings, and function-literal arguments) and
// its unique declared type spelling in one walk. Oak forbids shadowing, so a
// name is declared once in a scope, but not once in a function: sibling
// blocks, match arms and loop bodies may reuse a name (docs/spec/10-syntax.md
// section 4c), a declaration may follow a block that used the name, and a
// function literal has parameters of its own. The types map is read by name
// alone, so a name has a type in it only when every declaration of the name
// spells that type. Every other name the tree binds is held with no type
// (nil): a name two declarations type differently, a pattern binding, an
// unannotated local, an untyped parameter of a function literal, and a
// variadic parameter, which the body sees as a slice of its spelled element
// type.
// collectDeclaredNames gathers every name a syntax tree binds: parameters,
// local declarations, pattern bindings, and function-literal arguments.
func collectDeclaredNames(v reflect.Value, into map[string]bool) {
	collectDeclaredScope(v, into, nil, nil)
}

// functions, when not nil, takes the names of the functions declared in
// the body, which are no values the body holds and are not in declared.
func collectDeclaredScope(v reflect.Value, declared map[string]bool, types map[string]ast.Expression, functions map[string]bool) {
	var root *ast.FunctionStatement
	if v.Kind() == reflect.Pointer && !v.IsNil() {
		root, _ = v.Interface().(*ast.FunctionStatement)
	}
	declare := func(name *ast.Identifier, typ ast.Expression) {
		if name == nil {
			return
		}
		if declared != nil {
			declared[name.Value] = true
		}
		if types != nil {
			if earlier, seen := types[name.Value]; seen && (earlier == nil || typ == nil || earlier.String() != typ.String()) {
				typ = nil
			}
			types[name.Value] = typ
		}
	}
	walkSyntax(v, func(node any) bool {
		switch n := node.(type) {
		case *ast.QuantifierExpression:
			// Quantifier binders exist only inside this body.
			collectDeclaredScope(reflect.ValueOf(n.Body), declared, types, functions)
			return false
		case *ast.FunctionStatement:
			if functions != nil && n != root && n.Receiver == nil && n.Name != nil {
				functions[n.Name.Value] = true
			}
		case *ast.FunctionParameter:
			if n.Variadic {
				declare(n.Name, nil)
			} else {
				declare(n.Name, n.Type)
			}
		case *ast.VariableDeclaration:
			declare(n.Name, n.Type)
		case *ast.BindingPattern:
			declare(n.Name, nil)
		case *ast.FunctionLiteral:
			for _, arg := range n.Arguments {
				declare(arg, nil)
			}
		}
		return true
	})
}

// declaredAs reports whether the caller's name is declared with exactly
// the parameter's type spelling — the condition for substituting it for
// the parameter. The source check has established assignability. The
// independent check of the expanded body must still see the representation
// and refinements the callee uses. Other scalar arguments retain a typed
// temporary, and aggregate arguments that cannot substitute retain the call.
// A name the caller declares in more than one scope has the parameter's
// spelling only when every declaration of it does (collectDeclaredTypes):
// an assignable `y: u32` substituted for a u64 parameter, because another
// block declares a u64 `y`, would compute the callee's `v + v` in 32 bits.
func (in *inliner) declaredAs(scope *callerScope, name string, typ ast.Expression) bool {
	declared, known := scope.types[name]
	if !known {
		declared, known = in.globalTypes[name]
	}
	if !known || declared == nil || typ == nil {
		return false
	}
	return declared.String() == typ.String()
}

// collectReferencedNames gathers every identifier used as a name (not a
// member label or a variant name) in a syntax tree.
func collectReferencedNames(v reflect.Value, into map[string]bool) {
	walkSyntax(v, func(node any) bool {
		switch n := node.(type) {
		case *ast.QuantifierExpression:
			body := map[string]bool{}
			collectReferencedNames(reflect.ValueOf(n.Body), body)
			for _, binder := range n.Binders {
				delete(body, binder.Name.Value)
				collectReferencedNames(reflect.ValueOf(binder.Type), into)
			}
			for name := range body {
				into[name] = true
			}
			return false
		case *ast.Identifier:
			into[n.Value] = true
		case *ast.IndexExpression:
			if n.Dot {
				collectReferencedNames(reflect.ValueOf(n.Left), into)
				return false
			}
		case *ast.FieldAccessorExpression:
			return false
		case *ast.VariantPattern:
			if n.Payload != nil {
				collectReferencedNames(reflect.ValueOf(n.Payload), into)
			}
			return false
		}
		return true
	})
}

// collectWrites records which parameters the body assigns and whether it
// writes an element or member through one.
func (in *inliner) collectWrites(v reflect.Value, params map[string]bool, cand *inlineCandidate) {
	walkSyntax(v, func(node any) bool {
		switch n := node.(type) {
		case *ast.AssignmentStatement:
			if n.Name == nil {
				cand.mayWriteCaller = true
			} else if params[n.Name.Value] {
				cand.assigned[n.Name.Value] = true
			} else if !cand.declared[n.Name.Value] {
				cand.mayWriteCaller = true
			}
		case *ast.IndexAssignmentStatement:
			root := indexRoot(n.Target)
			if root == nil || !cand.declared[root.Value] {
				cand.mayWriteCaller = true
			}
			if root != nil && params[root.Value] {
				cand.writesThroughParam = true
				cand.writtenParams[root.Value] = true
			}
		case *ast.InvocationExpression:
			if !in.readOnlyArgumentCall(n) {
				cand.mayWriteCaller = true
			}
		case *ast.InfixExpression:
			if in.operators[n.Operator] {
				cand.mayWriteCaller = true
			}
		case *ast.UnsafeBlock:
			cand.mayWriteCaller = true
		}
		return true
	})
}

func indexRoot(e ast.Expression) *ast.Identifier {
	for e != nil {
		switch n := e.(type) {
		case *ast.Identifier:
			return n
		case *ast.IndexExpression:
			e = n.Left
		default:
			return nil
		}
	}
	return nil
}

// literalArgument recognizes an argument the inliner substitutes for a
// parameter of scalar type typ instead of copying it into a temporary: an
// integer literal, wrapped in the parameter's type so the merged body types
// it as the callee did (`0` for `at: u32` becomes `u32(0)`), or a scalar
// conversion of one (`u32(0)` as written). The parameter's type is a
// fixed-width integer (literalConversion): for no other scalar name is the
// conversion of a literal a value of the parameter's type in every stage,
// and a literal for one of those is copied into a typed temporary like any
// other argument.
func literalArgument(arg ast.Expression, typ ast.Expression) (ast.Expression, bool) {
	typeName, isName := typ.(*ast.Identifier)
	if !isName || !literalConversion[typeName.Value] {
		return nil, false
	}
	switch a := arg.(type) {
	case *ast.IntegerLiteral:
		if a.Wide || a.Value < 0 {
			return nil, false
		}
		return &ast.InvocationExpression{Token: a.Token, Function: identifierAt(a.Token, typeName.Value), Arguments: []ast.Expression{a}}, true
	case *ast.InvocationExpression:
		conv, isIdent := a.Function.(*ast.Identifier)
		if !isIdent || len(a.Arguments) != 1 || conv.Value != typeName.Value {
			return nil, false
		}
		if lit, isLit := a.Arguments[0].(*ast.IntegerLiteral); isLit && !lit.Wide && lit.Value >= 0 {
			return a, true
		}
	}
	return nil, false
}

// literalConversion names the types whose conversion of a literal stands
// for a parameter of the type: the fixed-width integers. The other scalar
// names with a conversion do not qualify. `byte(21)` keeps the alias's name
// in its checked type, which arithmetic does not take: `byte(21) +
// byte(21)` is refused (OAK-T1103) where `x + x` with `x: byte` is a u8
// sum, so the expanded program was refused after `oak vet` had accepted
// the call. `int(21)` and `uint(21)` have no C (what `int` lowers to is
// undecided, docs/notes/v1-roadmap-2026-11.md section 6, Q4), so a program
// that builds with the call did not build with the expansion.
var literalConversion = map[string]bool{
	"u8": true, "u16": true, "u32": true, "u64": true, "u128": true,
	"i8": true, "i16": true, "i32": true, "i64": true,
}

// substituteBindings replaces every identifier occurrence in expression
// position that names a key of subst with a fresh copy of its expression.
// Names appear in expression position as the dynamic value of an
// Expression-typed field or slice element; declarations, patterns, member
// labels, and field accessors hold identifiers in typed fields and are
// left alone, as renameBindings leaves them.
// placed, when not nil, is told each copy and the name it replaces.
func substituteBindings(v reflect.Value, subst map[string]ast.Expression, placed func(name string, copy ast.Expression)) {
	expressionType := reflect.TypeOf((*ast.Expression)(nil)).Elem()
	// One clone per replaced identifier: a record literal's field map and
	// its FieldOrder name the same identifier node, and must keep naming
	// one node after the substitution (the typechecker annotates the node
	// it visits; the backends read the other reference).
	replacement := map[*ast.Identifier]ast.Expression{}
	replacementOf := func(ident *ast.Identifier) (ast.Expression, bool) {
		expr, named := subst[ident.Value]
		if !named {
			return nil, false
		}
		if made, done := replacement[ident]; done {
			return made, true
		}
		made := cloneExpression(expr)
		replacement[ident] = made
		if placed != nil {
			placed(ident.Value, made)
		}
		return made, true
	}
	var walk func(v reflect.Value)
	replace := func(slot reflect.Value) bool {
		if slot.Kind() != reflect.Interface || slot.Type() != expressionType || slot.IsNil() {
			return false
		}
		ident, isIdent := slot.Interface().(*ast.Identifier)
		if !isIdent {
			return false
		}
		made, named := replacementOf(ident)
		if !named || !slot.CanSet() {
			return false
		}
		slot.Set(reflect.ValueOf(made))
		return true
	}
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Interface, reflect.Pointer:
			if v.IsNil() {
				return
			}
			switch n := v.Interface().(type) {
			case *ast.FieldAccessorExpression:
				return
			case *ast.IndexExpression:
				if n.Dot {
					// `rec.field`: the label after the dot is not a binding.
					walk(reflect.ValueOf(&n.Left).Elem())
					return
				}
			case *ast.VariantPattern:
				return
			}
			walk(v.Elem())
		case reflect.Struct:
			for _, i := range syntaxFields(v.Type()) {
				field := v.Field(i)
				if replace(field) {
					continue
				}
				walk(field)
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				elem := v.Index(i)
				if replace(elem) {
					continue
				}
				walk(elem)
			}
		case reflect.Map:
			// A record literal names its field expressions twice: in
			// FieldOrder and in the Fields map. Map values cannot be set
			// through the iterator, so an identifier there is replaced by
			// storing the clone back under its key; the slice walk above
			// replaced the other reference.
			iter := v.MapRange()
			for iter.Next() {
				value := iter.Value()
				if value.Kind() == reflect.Interface && value.Type() == expressionType && !value.IsNil() {
					if ident, isIdent := value.Interface().(*ast.Identifier); isIdent {
						if made, named := replacementOf(ident); named {
							v.SetMapIndex(iter.Key(), reflect.ValueOf(made))
							continue
						}
					}
				}
				walk(value)
			}
		}
	}
	walk(v)
}

// renameBindings applies rename to every identifier occurrence that names a
// binding: member labels, variant names, field accessors, and the type
// annotations of declarations are left alone. kept are the identifiers
// that are spelled like a renamed name and name no binding of the body
// (inlineCandidate.unboundUses): they keep their spelling. renamed, when
// not nil, is told each identifier it renames, with the name it had and
// the one it takes.
func renameBindings(v reflect.Value, rename map[string]string, prefix string, kept map[*ast.Identifier]bool, renamed func(use *ast.Identifier, from, to string)) {
	walkSyntax(v, func(node any) bool {
		switch n := node.(type) {
		case *ast.QuantifierExpression:
			// The annotations are outside the binder scope. Only the body
			// sees the fresh names, including under another quantifier.
			inner := make(map[string]string, len(rename)+len(n.Binders))
			for name, target := range rename {
				inner[name] = target
			}
			nested := prefix + "q_"
			for _, binder := range n.Binders {
				from := binder.Name.Value
				to := inlinedBinder(nested, from)
				inner[from] = to
				binder.Name.Value, binder.Name.Token.Literal = to, to
			}
			renameBindings(reflect.ValueOf(n.Body), inner, nested, kept, renamed)
			return false
		case *ast.Identifier:
			if to, ok := rename[n.Value]; ok && !kept[n] {
				if renamed != nil {
					renamed(n, n.Value, to)
				}
				n.Value = to
				n.Token.Literal = to
			}
		case *ast.IndexExpression:
			if n.Dot {
				renameBindings(reflect.ValueOf(n.Left), rename, prefix, kept, renamed)
				return false
			}
		case *ast.FieldAccessorExpression:
			return false
		case *ast.VariantPattern:
			if n.Payload != nil {
				renameBindings(reflect.ValueOf(n.Payload), rename, prefix, kept, renamed)
			}
			return false
		case *ast.VariableDeclaration:
			if n.Name != nil {
				if to, ok := rename[n.Name.Value]; ok {
					n.Name.Value = to
					n.Name.Token.Literal = to
				}
			}
			renameBindings(reflect.ValueOf(n.Value), rename, prefix, kept, renamed)
			return false
		case *ast.BindingPattern:
			if n.Name != nil {
				if to, ok := rename[n.Name.Value]; ok {
					n.Name.Value = to
					n.Name.Token.Literal = to
				}
			}
			return false
		}
		return true
	})
}
