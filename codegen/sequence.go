package codegen

import (
	"fmt"
	"strings"
	"sync/atomic"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/semir"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

// sequenceEffectNodes counts compound AST nodes summarized by the sequencing
// pass so scaling tests can verify O(D) behavior on nested expressions.
var sequenceEffectNodes atomic.Uint64

// Left-to-right evaluation (docs/spec/10-syntax.md §3d, 90-backend.md
// "Evaluation order").
//
// Oak evaluates the operands of an operator, the arguments of a call, the
// elements of an array literal, the fields of a record literal, and the
// operands of an index or slice left to right; the interpreter does. C
// leaves every one of those orders unspecified, and gcc on x86-64 evaluates
// a call's arguments right to left — so `bump(..) + bump(..)`, lowered to
// `oak_add_u32( bump(..), bump(..) )`, ran backwards under gcc.
//
// This pass makes the emitted C realize the rule. At every statement
// position the backend sequences the statement's expression: each group of
// siblings C may reorder is examined, and when two or more of its members
// could observe the order — a member is *effectful* when it contains a call
// the C compiler is free to reorder (a program function, a method, an
// extern, an atomic builtin, a runtime builtin), and *sensitive* when it is
// effectful or reads a global or a variable an effectful sibling may write
// through a span or address argument — the sensitive members are evaluated
// into C temporaries in source order before the statement, and the
// statement reads the temporaries. Pure members (literals, arithmetic on
// locals, casts, conversions, `len`, borrow constructions, field reads no
// sibling can write) stay inline: C may evaluate them whenever it likes
// because nothing can tell.
//
// Conditional contexts are never hoisted out of. The arms of a match in
// expression position and the right operand of `&&`/`||` evaluate only when
// chosen, so when one of them needs sequencing the whole conditional is
// emitted in statement form (`T t; if ( c ) { ...; t = a; } else { t = b; }`)
// and the statement reads `t`. A while condition needing sequencing is
// emitted as `for (;;) { temporaries; if ( !( cond ) ) { break; } body }`,
// so the temporaries are re-evaluated on every iteration.
//
// The temporary's C type is the type the checker recorded for the member
// (tc.Env().CheckedExpressionType); when it has no C spelling the backend
// falls back to `__typeof__` (counted in seqTypeofFallbacks, which the
// golden corpus keeps at zero).

// effects summarizes what an expression does that C's unspecified order
// could reorder observably.
type effects struct {
	effectful bool            // may write observable state
	mayTrap   bool            // may stop before a later observable operand
	writesAny bool            // a statement block can assign an enclosing local
	global    bool            // reads a name that is not a local of the function
	hasReads  bool            // reads at least one local of the function
	reads     map[string]bool // roots of the locals it reads
	writes    map[string]bool // roots an effectful call may write through
}

type effectFlags struct {
	effectful bool
	mayTrap   bool
	writesAny bool
	global    bool
	hasReads  bool
	hasWrites bool
}

func (f *effectFlags) merge(other effectFlags) {
	f.effectful = f.effectful || other.effectful
	f.mayTrap = f.mayTrap || other.mayTrap
	f.writesAny = f.writesAny || other.writesAny
	f.global = f.global || other.global
	f.hasReads = f.hasReads || other.hasReads
	f.hasWrites = f.hasWrites || other.hasWrites
}

func (e *effects) read(name string) {
	e.hasReads = true
	if e.reads == nil {
		e.reads = map[string]bool{}
	}
	e.reads[name] = true
}

func (e *effects) write(name string) {
	if e.writes == nil {
		e.writes = map[string]bool{}
	}
	e.writes[name] = true
}

// A read that can trap must still run before a later trap or effect.
type callBehavior uint8

const (
	totalRead callBehavior = iota
	checkedRead
	effectfulCall
)

var totalReadCalls = map[string]bool{
	"len": true, "view": true, "span": true,
	"size_of": true, "align_of": true, "offset_of": true, "static_assert": true, "address_of": true,
	"str_bytes": true, "text_literal": true,
}

func (cg *CodeGenerator) callBehavior(call *ast.InvocationExpression, tc *typechecker.TypeChecker) callBehavior {
	if isCoreIndex(call) {
		if tc != nil && tc.IndexProven(call.Token) {
			return totalRead
		}
		return checkedRead
	}
	if isCoreSlice(call) {
		return checkedRead
	}
	if _, isAccessor := call.Function.(*ast.FieldAccessorExpression); isAccessor {
		return totalRead
	}
	if tc != nil {
		if name, refined := tc.RefinedConstruction(call.Token); refined && name != "" && len(call.Arguments) == 1 {
			if tc.RefinementDischarged(call.Token) {
				return totalRead
			}
			return checkedRead
		}
	}
	if cConversionCall(call) {
		// `c.T(x)` is a cast, as `u32(x)` is (docs/spec/92-ffi.md
		// section 2.2).
		return totalRead
	}
	ident, ok := call.Function.(*ast.Identifier)
	if !ok {
		return effectfulCall
	}
	name := ident.Value
	if cg.isLocalName(name) || cg.programFunctions[name] != nil {
		return effectfulCall
	}
	if _, atomic := semir.LookupAtomicBuiltin(name); atomic || runtimeBuiltins[name] != "" {
		return effectfulCall
	}
	switch name {
	case "subslice", "view_as", "span_as":
		return checkedRead
	}
	if totalReadCalls[name] || primitiveCasts[name] != "" || typechecker.FloatIntrinsicName(name) {
		return totalRead
	}
	if _, _, _, conversion := typechecker.ConversionParts(name); conversion {
		return totalRead
	}
	if _, op, _, arithmetic := typechecker.ArithmeticParts(name); arithmetic {
		if op == "trapping" {
			return checkedRead
		}
		return totalRead
	}
	if strings.HasPrefix(name, "__abstract_") || strings.HasPrefix(name, "__concrete_") {
		return totalRead
	}
	return effectfulCall
}

// unhoistable marks the argument shapes the call site expands itself
// (boundary spans, C strings, argv, out parameters), the library forms the
// emitter lowers where they stand, and the expressions with no value to
// hold: they are never moved into a temporary. A name is not one of them:
// a read of a global, or of a local an effectful sibling may write, holds
// the value it had in source order, so it is copied out before the call
// (`buf[cursor] = next_byte()` with next_byte advancing cursor read cursor
// after the call and stored past the array). A conversion `c.T(x)` is not
// one either: it is a cast, and is held like `u32(x)`.
//
// A member that is not moved still has operands. When its siblings are
// evaluated ahead of the statement, the operands of it that could tell
// are too (sequencer.holdOperands), so the member stays in its turn.
func (cg *CodeGenerator) unhoistable(expr ast.Expression) bool {
	switch e := expr.(type) {
	case *ast.FunctionLiteral, *ast.StringLiteral, *ast.IntegerLiteral, *ast.FloatLiteral, *ast.Boolean, *ast.FieldAccessorExpression:
		return true
	case *ast.BlockExpression:
		return e.Result() == nil
	case *ast.Identifier:
		// A program function named as a value has no state to read.
		return cg.programFunctions[e.Value] != nil && !cg.isLocalName(e.Value)
	case *ast.InvocationExpression:
		if _, ok := boundarySpanArgument(e); ok {
			return true
		}
		if _, ok := cStringArgument(e); ok {
			return true
		}
		if _, _, ok := argvArgument(e); ok {
			return true
		}
		if _, ok := outArgument(e); ok {
			return true
		}
		if _, _, ok := libraryCallTarget(e); ok {
			return !cConversionCall(e)
		}
		if cg.custodyTransitionOperand(e) != nil {
			return true
		}
	}
	return false
}

// writeRoot names the variable an argument lets the callee write through:
// `span(&x)` and `&x` name x, and a local that is itself a span or a
// buffer names that local.
func (cg *CodeGenerator) writeRoot(arg ast.Expression) (string, bool) {
	switch a := arg.(type) {
	case *ast.PrefixExpression:
		if a.Operator == "&" {
			if root, ok := rootIdentifier(a.Right); ok {
				return root, true
			}
		}
	case *ast.InvocationExpression:
		if ident, ok := a.Function.(*ast.Identifier); ok && (ident.Value == "span" || ident.Value == "span_as" || ident.Value == "subslice") && len(a.Arguments) >= 1 {
			return cg.writeRoot(a.Arguments[0])
		}
	case *ast.Identifier:
		switch cg.localTypes[a.Value].kind {
		case containerSpan, containerBuffer:
			return a.Value, true
		}
	case *ast.IndexExpression:
		if a.Dot {
			return cg.writeRoot(a.Left)
		}
	}
	return "", false
}

// rootIdentifier finds the variable at the base of an access path.
func rootIdentifier(expr ast.Expression) (string, bool) {
	for {
		switch e := expr.(type) {
		case *ast.Identifier:
			return e.Value, true
		case *ast.IndexExpression:
			expr = e.Left
		case *ast.SliceExpression:
			expr = e.Seq
		default:
			return "", false
		}
	}
}

// summarize computes the effects of an expression, conditional parts
// included (they may or may not run, so they count).
func (cg *CodeGenerator) summarize(expr ast.Expression, tc *typechecker.TypeChecker) effects {
	var e effects
	cg.collectEffects(expr, tc, &e)
	return e
}

func (cg *CodeGenerator) collectEffects(expr ast.Expression, tc *typechecker.TypeChecker, e *effects) {
	switch x := expr.(type) {
	case nil:
	case *ast.Identifier:
		if cg.isLocalName(x.Value) {
			e.read(x.Value)
		} else if cg.programFunctions[x.Value] == nil {
			e.global = true
		}
	case *ast.InvocationExpression:
		// The callee contributes what it evaluates: a receiver, or a
		// callee that is itself a value. The name of a form reads nothing.
		cg.collectEffects(cg.calleeOperand(x), tc, e)
		for _, arg := range x.Arguments {
			cg.collectEffects(arg, tc, e)
		}
		switch cg.callBehavior(x, tc) {
		case checkedRead:
			e.mayTrap = true
		case effectfulCall:
			e.effectful = true
			for _, arg := range x.Arguments {
				if root, ok := cg.writeRoot(arg); ok {
					e.write(root)
				}
			}
			if access, isDot := x.Function.(*ast.IndexExpression); isDot && access.Dot {
				// A method may write its receiver's state.
				if root, ok := rootIdentifier(access.Left); ok {
					e.write(root)
				}
			}
		}
	case *ast.InfixExpression:
		cg.collectEffects(x.Left, tc, e)
		cg.collectEffects(x.Right, tc, e)
		switch x.Operator {
		case "/", "%", "<<", ">>":
			// A well-typed constant shift count is in range. A nonzero
			// literal divisor cannot trigger the integer zero-divisor trap.
			literal, fixed := x.Right.(*ast.IntegerLiteral)
			if !fixed || ((x.Operator == "/" || x.Operator == "%") && literal.Value == 0) {
				e.mayTrap = true
			}
		}
	case *ast.IndexExpression:
		cg.collectEffects(x.Left, tc, e)
		if !x.Dot {
			cg.collectEffects(x.Index, tc, e)
			if tc == nil || !tc.IndexProven(x.Token) {
				e.mayTrap = true
			}
		}
	case *ast.QuantifierExpression:
		cg.collectEffects(x.Body, tc, e)
	case *ast.BlockExpression:
		if x.Block != nil && len(x.Block.Statements) == 1 && x.Result() != nil {
			cg.collectEffects(x.Result(), tc, e)
			return
		}
		// Statements can assign or pass any enclosing local by reference.
		// The block will run in its own scope at this point in source order.
		e.effectful, e.writesAny = true, true
	default:
		for _, child := range expressionChildren(expr) {
			cg.collectEffects(child, tc, e)
		}
	}
}

// expressionChildren lists every subexpression of a node, conditional
// parts included.
func expressionChildren(expr ast.Expression) []ast.Expression {
	switch x := expr.(type) {
	case *ast.InfixExpression:
		return []ast.Expression{x.Left, x.Right}
	case *ast.PrefixExpression:
		return []ast.Expression{x.Right}
	case *ast.IndexExpression:
		if x.Dot {
			return []ast.Expression{x.Left}
		}
		return []ast.Expression{x.Left, x.Index}
	case *ast.SliceExpression:
		return []ast.Expression{x.Seq, x.Low, x.High}
	case *ast.InvocationExpression:
		children := []ast.Expression{x.Function}
		return append(children, x.Arguments...)
	case *ast.ArrayLiteral:
		return x.Elements
	case *ast.RecordLiteral:
		children := make([]ast.Expression, 0, len(x.FieldOrder))
		for _, field := range x.FieldOrder {
			children = append(children, field.Value)
		}
		return children
	case *ast.VariantExpression:
		return []ast.Expression{x.Payload}
	case *ast.MatchExpression:
		children := []ast.Expression{x.Scrutinee}
		for _, arm := range x.Arms {
			children = append(children, arm.Body)
		}
		return children

	}
	return nil
}

// sequencer caches bottom-up effectFlags across one top-level sequence or
// needsSequencing traversal so deeply nested expressions stay O(D) instead
// of re-walking subtrees at every nesting level.
type sequencer struct {
	cg           *CodeGenerator
	tc           *typechecker.TypeChecker
	flags        map[ast.Expression]effectFlags
	needs        map[ast.Expression]bool
	nodesVisited uint64
}

func (s *sequencer) finish() {
	if s.nodesVisited != 0 {
		sequenceEffectNodes.Add(s.nodesVisited)
	}
}

func isLeafExpr(expr ast.Expression) bool {
	switch expr.(type) {
	case nil, *ast.Identifier, *ast.IntegerLiteral, *ast.FloatLiteral, *ast.StringLiteral, *ast.Boolean, *ast.FieldAccessorExpression:
		return true
	}
	return false
}

func (s *sequencer) summarizeFlags(expr ast.Expression) effectFlags {
	switch x := expr.(type) {
	case nil, *ast.IntegerLiteral, *ast.FloatLiteral, *ast.StringLiteral, *ast.Boolean, *ast.FieldAccessorExpression:
		return effectFlags{}
	case *ast.Identifier:
		if s.cg.isLocalName(x.Value) {
			return effectFlags{hasReads: true}
		}
		if s.cg.programFunctions[x.Value] == nil {
			return effectFlags{global: true}
		}
		return effectFlags{}
	}
	if s.flags != nil {
		if cached, ok := s.flags[expr]; ok {
			return cached
		}
	}
	s.nodesVisited++
	var f effectFlags
	hasCompoundChild := false
	visitChild := func(child ast.Expression) {
		if !isLeafExpr(child) {
			hasCompoundChild = true
		}
		f.merge(s.summarizeFlags(child))
	}
	switch x := expr.(type) {
	case *ast.InvocationExpression:
		if operand := s.cg.calleeOperand(x); operand != nil {
			visitChild(operand)
		}
		for _, arg := range x.Arguments {
			visitChild(arg)
		}
		switch s.cg.callBehavior(x, s.tc) {
		case checkedRead:
			f.mayTrap = true
		case effectfulCall:
			f.effectful = true
			for _, arg := range x.Arguments {
				if _, ok := s.cg.writeRoot(arg); ok {
					f.hasWrites = true
					break
				}
			}
			if !f.hasWrites {
				if access, isDot := x.Function.(*ast.IndexExpression); isDot && access.Dot {
					if _, ok := rootIdentifier(access.Left); ok {
						f.hasWrites = true
					}
				}
			}
		}
	case *ast.InfixExpression:
		visitChild(x.Left)
		visitChild(x.Right)
		switch x.Operator {
		case "/", "%", "<<", ">>":
			literal, fixed := x.Right.(*ast.IntegerLiteral)
			if !fixed || ((x.Operator == "/" || x.Operator == "%") && literal.Value == 0) {
				f.mayTrap = true
			}
		}
	case *ast.PrefixExpression:
		visitChild(x.Right)
	case *ast.IndexExpression:
		visitChild(x.Left)
		if !x.Dot {
			visitChild(x.Index)
			if s.tc == nil || !s.tc.IndexProven(x.Token) {
				f.mayTrap = true
			}
		}
	case *ast.SliceExpression:
		visitChild(x.Seq)
		visitChild(x.Low)
		visitChild(x.High)
	case *ast.ArrayLiteral:
		for _, elem := range x.Elements {
			visitChild(elem)
		}
	case *ast.RecordLiteral:
		for _, field := range x.FieldOrder {
			visitChild(field.Value)
		}
	case *ast.VariantExpression:
		visitChild(x.Payload)
	case *ast.MatchExpression:
		visitChild(x.Scrutinee)
		for _, arm := range x.Arms {
			visitChild(arm.Body)
		}
	case *ast.QuantifierExpression:
		visitChild(x.Body)
	case *ast.BlockExpression:
		if x.Block != nil && len(x.Block.Statements) == 1 && x.Result() != nil {
			visitChild(x.Result())
		} else {
			f.effectful, f.writesAny = true, true
		}
	default:
		for _, child := range expressionChildren(expr) {
			visitChild(child)
		}
	}
	if hasCompoundChild {
		if s.flags == nil {
			s.flags = make(map[ast.Expression]effectFlags, 8)
		}
		s.flags[expr] = f
	}
	return f
}

// sensitiveMembers returns a plan only when multiple operands can observe
// evaluation order. Names and constants alone cannot observe each other.
func (cg *CodeGenerator) sensitiveMembers(members []ast.Expression, tc *typechecker.TypeChecker) ([]bool, []effects) {
	s := sequencer{cg: cg, tc: tc}
	defer s.finish()
	return s.sensitiveMembers(members)
}

func (s *sequencer) sensitiveMembers(members []ast.Expression) ([]bool, []effects) {
	if len(members) < 2 {
		return nil, nil
	}
	hasComputation := false
	for _, m := range members {
		switch m.(type) {
		case nil, *ast.Identifier, *ast.IntegerLiteral, *ast.FloatLiteral, *ast.StringLiteral, *ast.Boolean:
		default:
			hasComputation = true
		}
		if hasComputation {
			break
		}
	}
	if !hasComputation {
		return nil, nil
	}

	var flagBuf [4]effectFlags
	var flags []effectFlags
	if len(members) <= len(flagBuf) {
		flags = flagBuf[:len(members)]
	} else {
		flags = make([]effectFlags, len(members))
	}

	anyEffectful := false
	anyWritesAny := false
	anyNamedWrites := false
	potentialSensitive := 0
	for i, m := range members {
		f := s.summarizeFlags(m)
		flags[i] = f
		if f.effectful {
			anyEffectful = true
			if f.writesAny {
				anyWritesAny = true
			}
			if f.hasWrites {
				anyNamedWrites = true
			}
		}
		if (f.effectful || f.mayTrap || f.global || f.hasReads) && !s.cg.unhoistable(m) {
			potentialSensitive++
		}
	}
	if potentialSensitive < 2 {
		return nil, nil
	}

	if !anyEffectful {
		var sensitive []bool
		count := 0
		for i, f := range flags {
			if f.mayTrap && !s.cg.unhoistable(members[i]) {
				if sensitive == nil {
					sensitive = make([]bool, len(members))
				}
				sensitive[i] = true
				count++
			}
		}
		if count < 2 {
			return nil, nil
		}
		summaries := make([]effects, len(members))
		for i, f := range flags {
			summaries[i] = effects{
				mayTrap:  f.mayTrap,
				global:   f.global,
				hasReads: f.hasReads,
			}
		}
		return sensitive, summaries
	}

	summaries := make([]effects, len(members))
	var writes effects
	writes.effectful = true
	writes.writesAny = anyWritesAny
	for i, m := range members {
		f := flags[i]
		if anyNamedWrites && (f.hasWrites || f.hasReads) {
			s.cg.collectEffects(m, s.tc, &summaries[i])
			if f.effectful {
				for name := range summaries[i].writes {
					writes.write(name)
				}
			}
		} else {
			summaries[i] = effects{
				effectful: f.effectful,
				mayTrap:   f.mayTrap,
				writesAny: f.writesAny,
				global:    f.global,
				hasReads:  f.hasReads,
			}
		}
	}
	var sensitive []bool
	count := 0
	for i, member := range summaries {
		if (member.effectful || member.mayTrap || readsWritten(member, writes)) && !s.cg.unhoistable(members[i]) {
			if sensitive == nil {
				sensitive = make([]bool, len(members))
			}
			sensitive[i] = true
			count++
		}
	}
	if count < 2 {
		return nil, nil
	}
	return sensitive, summaries
}

func readsWritten(member, writer effects) bool {
	if !writer.effectful {
		return false
	}
	if member.global || (writer.writesAny && (member.hasReads || len(member.reads) > 0)) {
		return true
	}
	for name := range member.reads {
		if writer.writes[name] {
			return true
		}
	}
	return false
}

// conflicts reports whether a member's reads could observe an effectful
// sibling: it reads a global, or a variable the sibling may write.
func (cg *CodeGenerator) conflicts(member effects, index int, summaries []effects) bool {
	for j, sibling := range summaries {
		if j != index && readsWritten(member, sibling) {
			return true
		}
	}
	return false
}

// groupNeedsSequencing reports whether a group has two or more sensitive
// members the pass can hoist.
func (cg *CodeGenerator) groupNeedsSequencing(members []ast.Expression, tc *typechecker.TypeChecker) bool {
	s := sequencer{cg: cg, tc: tc}
	defer s.finish()
	return s.groupNeedsSequencing(members)
}

func (s *sequencer) groupNeedsSequencing(members []ast.Expression) bool {
	sensitive, _ := s.sensitiveMembers(members)
	return sensitive != nil
}

// needsSequencing reports whether sequencing expr at a statement position
// would emit anything — the dry run the while and conditional lowerings
// decide their shape by.
func (cg *CodeGenerator) needsSequencing(expr ast.Expression, tc *typechecker.TypeChecker) bool {
	if cg.noSequence || expr == nil {
		return false
	}
	s := sequencer{cg: cg, tc: tc}
	defer s.finish()
	return s.needsSequencing(expr)
}

func (s *sequencer) needsSequencing(expr ast.Expression) bool {
	if s.cg.noSequence || expr == nil {
		return false
	}
	if s.needs != nil {
		if cached, ok := s.needs[expr]; ok {
			return cached
		}
	}
	result := s.computeNeedsSequencing(expr)
	if !isLeafExpr(expr) {
		if s.needs == nil {
			s.needs = make(map[ast.Expression]bool, 8)
		}
		s.needs[expr] = result
	}
	return result
}

func (s *sequencer) computeNeedsSequencing(expr ast.Expression) bool {
	switch e := expr.(type) {
	case nil:
		return false
	case *ast.InfixExpression:
		// A complete pack only reads one view and stable offset. Its helper
		// performs the bounds check before any load. Keep its lanes together.
		if _, ok := s.cg.matchBytePack(e, s.tc); ok {
			return false
		}
		if e.Operator == "&&" || e.Operator == "||" {
			return s.needsSequencing(e.Left) || s.needsSequencing(e.Right)
		}
	case *ast.MatchExpression:
		if !s.cg.scalarMatch(e) || s.cg.captureMatchScrutinee(e) || s.needsSequencing(e.Scrutinee) {
			return true
		}
		for _, arm := range e.Arms {
			if s.needsSequencing(arm.Body) {
				return true
			}
		}
		return false
	case *ast.BlockExpression:
		return e.Result() != nil && (len(e.Block.Statements) > 1 || s.needsSequencing(e.Result()))
	}
	members := s.cg.groupOf(expr)
	if len(members) > 1 && s.groupNeedsSequencing(members) {
		return true
	}
	for _, m := range members {
		if s.needsSequencing(m) {
			return true
		}
	}
	return false
}

// groupOf lists the siblings of a node that C may evaluate in any order:
// the unsequenced group. Conditional constructs return nothing here; they
// are handled by their own cases.
func (cg *CodeGenerator) groupOf(expr ast.Expression) []ast.Expression {
	switch x := expr.(type) {
	case *ast.InfixExpression:
		if x.Operator == "&&" || x.Operator == "||" {
			return nil
		}
		return []ast.Expression{x.Left, x.Right}
	case *ast.PrefixExpression:
		return []ast.Expression{x.Right}
	case *ast.IndexExpression:
		if x.Dot {
			return []ast.Expression{x.Left}
		}
		return []ast.Expression{x.Left, x.Index}
	case *ast.SliceExpression:
		return []ast.Expression{x.Seq, x.Low, x.High}
	case *ast.InvocationExpression:
		members := make([]ast.Expression, 0, len(x.Arguments)+1)
		members = append(members, cg.calleeOperand(x))
		return append(members, x.Arguments...)
	case *ast.ArrayLiteral:
		return x.Elements
	case *ast.RecordLiteral:
		members := make([]ast.Expression, 0, len(x.FieldOrder))
		for _, field := range x.FieldOrder {
			members = append(members, field.Value)
		}
		return members
	case *ast.VariantExpression:
		return []ast.Expression{x.Payload}
	}
	return nil
}

// calleeOperand is the part of a callee that is evaluated: the receiver of
// a method call, or a callee expression that is not a plain name. A named
// function is not an operand, and neither is the name of a library form,
// with its bracket or without: `c.own[u8]` and `c.msg_send[(c.Int) ->
// c.Ptr]` are spellings the emitter reads at the call (docs/spec/92-ffi.md
// sections 2.7, 2.8 and 2.12), C has no expression for them, and a call
// whose callee was replaced by a temporary is one the emitter no longer
// knows.
func (cg *CodeGenerator) calleeOperand(call *ast.InvocationExpression) ast.Expression {
	switch fn := call.Function.(type) {
	case *ast.Identifier, *ast.FieldAccessorExpression:
		return nil
	case *ast.IndexExpression:
		if fn.Dot {
			if _, _, isLibrary := libraryCallTarget(call); isLibrary {
				return nil
			}
			return fn.Left
		}
		if libraryFormCallee(fn) {
			return nil
		}
	}
	return call.Function
}

// sequence rewrites expr so that C evaluates its sensitive members left to
// right, writing the temporaries it needs at the current statement
// position. Nodes nothing was hoisted from are returned as they are.
func (cg *CodeGenerator) sequence(expr ast.Expression, tc *typechecker.TypeChecker) ast.Expression {
	if cg.noSequence || expr == nil {
		return expr
	}
	s := sequencer{cg: cg, tc: tc}
	defer s.finish()
	return s.sequence(expr)
}

func (s *sequencer) sequence(expr ast.Expression) ast.Expression {
	cg, tc := s.cg, s.tc
	if cg.noSequence || expr == nil {
		return expr
	}
	switch e := expr.(type) {
	case *ast.InfixExpression:
		// A complete pack only reads one view and stable offset. Its helper
		// performs the bounds check before any load. Keep its lanes together.
		if _, ok := cg.matchBytePack(e, tc); ok {
			return e
		}
		if e.Operator == "&&" || e.Operator == "||" {
			left := s.sequence(e.Left)
			if s.needsSequencing(e.Right) {
				rebuilt := *e
				rebuilt.Left = left
				return cg.hoistStatementForm(&rebuilt, e, tc)
			}
			if left == e.Left {
				return e
			}
			rebuilt := *e
			rebuilt.Left = left
			return &rebuilt
		}
		members := s.sequenceGroup([]ast.Expression{e.Left, e.Right})
		if members[0] == e.Left && members[1] == e.Right {
			return e
		}
		rebuilt := *e
		rebuilt.Left, rebuilt.Right = members[0], members[1]
		return &rebuilt
	case *ast.PrefixExpression:
		right := s.sequence(e.Right)
		if right == e.Right {
			return e
		}
		rebuilt := *e
		rebuilt.Right = right
		return &rebuilt
	case *ast.IndexExpression:
		if e.Dot {
			left := s.sequence(e.Left)
			if left == e.Left {
				return e
			}
			rebuilt := *e
			rebuilt.Left = left
			return &rebuilt
		}
		members := s.sequenceGroup([]ast.Expression{e.Left, e.Index})
		if members[0] == e.Left && members[1] == e.Index {
			return e
		}
		rebuilt := *e
		rebuilt.Left, rebuilt.Index = members[0], members[1]
		return &rebuilt
	case *ast.SliceExpression:
		members := s.sequenceGroup([]ast.Expression{e.Seq, e.Low, e.High})
		if members[0] == e.Seq && members[1] == e.Low && members[2] == e.High {
			return e
		}
		rebuilt := *e
		rebuilt.Seq, rebuilt.Low, rebuilt.High = members[0], members[1], members[2]
		return &rebuilt
	case *ast.InvocationExpression:
		if id, ok := e.Function.(*ast.Identifier); ok {
			if spec, atomic := semir.LookupAtomicBuiltin(id.Value); atomic && spec.Kind != semir.AtomicBuiltinFence && len(e.Arguments) > 0 && atomicPathShape(e.Arguments[0]) {
				return s.sequenceAtomic(e)
			}
		}
		operand := cg.calleeOperand(e)
		members := make([]ast.Expression, 0, len(e.Arguments)+1)
		members = append(members, operand)
		members = append(members, e.Arguments...)
		sequenced := s.sequenceGroup(members)
		changed := sequenced[0] != operand
		for i, arg := range e.Arguments {
			changed = changed || sequenced[i+1] != arg
		}
		if !changed {
			return e
		}
		rebuilt := *e
		rebuilt.Arguments = sequenced[1:]
		if sequenced[0] != operand {
			if access, isDot := e.Function.(*ast.IndexExpression); isDot && access.Dot {
				receiver := *access
				receiver.Left = sequenced[0]
				rebuilt.Function = &receiver
			} else {
				rebuilt.Function = sequenced[0]
			}
		}
		return &rebuilt
	case *ast.ArrayLiteral:
		sequenced := s.sequenceGroup(e.Elements)
		changed := false
		for i, elem := range e.Elements {
			changed = changed || sequenced[i] != elem
		}
		if !changed {
			return e
		}
		rebuilt := *e
		rebuilt.Elements = sequenced
		return &rebuilt
	case *ast.RecordLiteral:
		members := make([]ast.Expression, 0, len(e.FieldOrder))
		for _, field := range e.FieldOrder {
			members = append(members, field.Value)
		}
		sequenced := s.sequenceGroup(members)
		changed := false
		for i := range members {
			changed = changed || sequenced[i] != members[i]
		}
		if !changed {
			return e
		}
		rebuilt := *e
		rebuilt.FieldOrder = make([]ast.RecordField, len(e.FieldOrder))
		rebuilt.Fields = make(map[string]ast.Expression, len(e.Fields))
		for name, value := range e.Fields {
			rebuilt.Fields[name] = value
		}
		for i, field := range e.FieldOrder {
			field.Value = sequenced[i]
			rebuilt.FieldOrder[i] = field
			rebuilt.Fields[field.Name] = sequenced[i]
		}
		return &rebuilt
	case *ast.VariantExpression:
		if e.Payload == nil {
			return e
		}
		payload := s.sequence(e.Payload)
		if payload == e.Payload {
			return e
		}
		rebuilt := *e
		rebuilt.Payload = payload
		return &rebuilt
	case *ast.MatchExpression:
		scrutinee := s.sequence(e.Scrutinee)
		rebuilt := *e
		rebuilt.Scrutinee = scrutinee
		if !cg.scalarMatch(e) {
			return cg.hoistStatementForm(&rebuilt, e, tc)
		}
		for _, arm := range e.Arms {
			if s.needsSequencing(arm.Body) {
				return cg.hoistStatementForm(&rebuilt, e, tc)
			}
		}
		if cg.captureMatchScrutinee(&rebuilt) {
			rebuilt.Scrutinee = cg.hoist(scrutinee, e.Scrutinee, tc)
			return &rebuilt
		}
		if scrutinee == e.Scrutinee {
			return e
		}
		return &rebuilt
	case *ast.BlockExpression:
		if result := e.Result(); result != nil {
			if len(e.Block.Statements) > 1 {
				return cg.hoistStatementForm(e, e, tc)
			}
			if inner := s.sequence(result); inner != result {
				return inner
			}
		}
	}
	return expr
}

// A cell argument denotes storage. Evaluating it before the other arguments
// must capture its address, including any checked subscripts.
func (s *sequencer) sequenceAtomic(call *ast.InvocationExpression) ast.Expression {
	cell := call.Arguments[0]
	place := s.sequencePlace(cell)
	if indexedPlace(cell) && s.groupNeedsSequencing(call.Arguments) {
		place = s.cg.capturePlace(place, cell, s.tc)
	}
	args := s.sequenceGroup(call.Arguments[1:])
	if place == cell && sameExpressions(args, call.Arguments[1:]) {
		return call
	}
	rebuilt := *call
	rebuilt.Arguments = append([]ast.Expression{place}, args...)
	return &rebuilt
}

func sameExpressions(a, b []ast.Expression) bool {
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

func indexedPlace(expr ast.Expression) bool {
	switch e := expr.(type) {
	case *ast.IndexExpression:
		return !e.Dot || indexedPlace(e.Left)
	case *ast.InvocationExpression:
		return isCoreIndex(e)
	}
	return false
}

// Each earlier indexed projection is resolved before the next index runs.
// A captured pointer can be used for both the base and length of a span.
//
// This is the place a store assigns, and its root need not be a name: a
// conditional, a call's result. Where a step of the place selects through
// a span, the store reaches the span's storage whatever holds the span, so
// the root is evaluated into a temporary and the store is made through it:
// `rest(s)[i].n = v`. Written where it stood, the root had no lvalue and
// the store was a name the C compiler stops on (OAK_UNSUPPORTED_LVALUE).
//
// Where no step does, the root is held by value and the store would be
// made in a copy that no binding reaches. What that store means is not
// settled, and a compilation that generates code refuses it first
// (OAK-T1106, typechecker.CodeStoreIntoValue; docs/spec/90-backend.md
// section 5b). The root is left where it is written, so a tree that was
// checked without that refusal still stops on the marker and never stores
// into a copy.
func (cg *CodeGenerator) sequencePlace(expr ast.Expression, tc *typechecker.TypeChecker) ast.Expression {
	s := sequencer{cg: cg, tc: tc}
	defer s.finish()
	return s.place(expr, cg.placeReachesSpan(expr))
}

// placeReachesSpan reports whether a step of the place selects an element
// of a span. That element is the span's storage: the span is a descriptor,
// and a temporary that holds it, or a record that holds it, selects the
// same elements.
func (cg *CodeGenerator) placeReachesSpan(expr ast.Expression) bool {
	for {
		switch e := expr.(type) {
		case *ast.InvocationExpression:
			if !isCoreIndex(e) {
				return false
			}
			if cg.localContainerOf(e.Arguments[0]).kind == containerSpan {
				return true
			}
			expr = e.Arguments[0]
		case *ast.IndexExpression:
			if !e.Dot && cg.localContainerOf(e.Left).kind == containerSpan {
				return true
			}
			expr = e.Left
		default:
			return false
		}
	}
}

// sequencePlace is the place of an atomic cell (sequenceAtomic). A cell is
// storage and is never held by value: a root that is not a name stays
// where it is written, for the emitter to lower or to refuse.
func (s *sequencer) sequencePlace(expr ast.Expression) ast.Expression {
	return s.place(expr, false)
}

// place sequences the projections of a place. holdRoot says a root that is
// not a name is evaluated into a temporary, which is right for the target
// of a store that goes through a span and wrong for a cell and for a
// store into a value.
func (s *sequencer) place(expr ast.Expression, holdRoot bool) ast.Expression {
	switch e := expr.(type) {
	case *ast.InvocationExpression:
		if isCoreIndex(e) {
			return s.place(&ast.IndexExpression{Token: e.Token, Left: e.Arguments[0], Index: e.Arguments[1]}, holdRoot)
		}
	case *ast.IndexExpression:
		base := s.place(e.Left, holdRoot)
		index := e.Index
		if !e.Dot {
			if indexedPlace(e.Left) {
				base = s.cg.capturePlace(base, e.Left, s.tc)
			}
			index = s.sequence(index)
		}
		if base != e.Left || index != e.Index {
			r := *e
			r.Left, r.Index = base, index
			return &r
		}
		return expr
	case *ast.Identifier, nil:
		return expr
	}
	if !holdRoot {
		return expr
	}
	root := s.sequence(expr)
	if _, held := root.(*ast.Identifier); held {
		return root
	}
	return s.cg.hoist(root, expr, s.tc)
}

func (cg *CodeGenerator) capturePlace(value, original ast.Expression, tc *typechecker.TypeChecker) ast.Expression {
	name := fmt.Sprintf("oak__place_%d", len(cg.capturedPlaces))
	ctype := cg.temporaryType(name, value, original, false, tc)
	if cg.placeInPackedRecord(original) {
		// The address need not be a multiple of the type's alignment: the
		// pointer's target is the type at alignment 1 (packed_places.go).
		ctype = cg.unalignedPlaceType(ctype)
	}
	cg.write(fmt.Sprintf("  %s *%s = &(", ctype, name))
	cg.emitLvaluePath(value, tc)
	cg.output.WriteString(");\n")
	id := &ast.Identifier{Token: tokenOf(original), Value: name}
	if cg.capturedPlaces == nil {
		cg.capturedPlaces = make(map[*ast.Identifier]bool)
	}
	cg.capturedPlaces[id] = true
	return id
}

// sequenceGroup sequences the members of one unsequenced group: when two
// or more are sensitive, each sensitive member is hoisted in order (its own
// inner groups first, so nested temporaries precede it); otherwise the
// members are sequenced individually and stay in place.
func (cg *CodeGenerator) sequenceGroup(members []ast.Expression, tc *typechecker.TypeChecker) []ast.Expression {
	s := sequencer{cg: cg, tc: tc}
	defer s.finish()
	return s.sequenceGroup(members)
}

func (s *sequencer) sequenceGroup(members []ast.Expression) []ast.Expression {
	cg, tc := s.cg, s.tc
	sensitive, summaries := s.sensitiveMembers(members)
	var out []ast.Expression
	for i, original := range members {
		inner := s.sequence(original)
		if sensitive != nil && sensitive[i] {
			if inner == original {
				inner = cg.hoist(inner, original, tc)
			} else if _, alreadyHoisted := inner.(*ast.Identifier); !alreadyHoisted {
				residual := cg.summarize(inner, tc)
				if residual.effectful || residual.mayTrap || cg.conflicts(residual, i, summaries) {
					inner = cg.hoist(inner, original, tc)
				}
			}
		} else if sensitive != nil {
			inner = s.holdOperands(inner, original, i, summaries)
		}
		if inner != original {
			if out == nil {
				out = append([]ast.Expression(nil), members...)
			}
			out[i] = inner
		}
	}
	if out == nil {
		return members
	}
	return out
}

// holdOperands keeps a library form in its turn. The form is lowered where
// it stands (unhoistable), so once the members after it are evaluated
// ahead of the statement it would run after them: `three(a(), arm64.clz32(
// b()), d())` ran a, d, b. Its operands are what can tell, so each operand
// that has an effect, can trap, or reads what a sibling of the form may
// write is evaluated here, in the form's place among its siblings, and
// the form reads the temporaries. written is the member before its own
// groups were sequenced: an operand that is already a temporary of those
// is left alone.
func (s *sequencer) holdOperands(member, written ast.Expression, index int, summaries []effects) ast.Expression {
	call, isCall := member.(*ast.InvocationExpression)
	source, wasCall := written.(*ast.InvocationExpression)
	if !isCall || !wasCall || len(source.Arguments) != len(call.Arguments) || !libraryValueCall(call) {
		return member
	}
	cg, tc := s.cg, s.tc
	var held []ast.Expression
	for i, arg := range call.Arguments {
		operand := arg
		_, named := arg.(*ast.Identifier)
		switch {
		case named && arg != source.Arguments[i]:
			// A temporary of the form's own group.
		case cg.unhoistable(arg):
			operand = s.holdOperands(arg, source.Arguments[i], index, summaries)
		default:
			residual := cg.summarize(arg, tc)
			if residual.effectful || residual.mayTrap || cg.conflicts(residual, index, summaries) {
				operand = cg.hoist(arg, source.Arguments[i], tc)
			}
		}
		if operand != arg {
			if held == nil {
				held = append([]ast.Expression(nil), call.Arguments...)
			}
			held[i] = operand
		}
	}
	if held == nil {
		return member
	}
	rebuilt := *call
	rebuilt.Arguments = held
	return &rebuilt
}

// hoist evaluates a member into a fresh temporary at the current statement
// position and returns the temporary's name as the expression to read.
func (cg *CodeGenerator) hoist(value, original ast.Expression, tc *typechecker.TypeChecker) ast.Expression {
	if cg.refuseHeldFormName(value, tc) {
		return value
	}
	name, declaration := cg.sequenceTemporary(value, original, false, tc)
	cg.write(fmt.Sprintf("  %s = ", declaration))
	cg.emitExpressionFragment(value, tc)
	cg.output.WriteString(";\n")
	return &ast.Identifier{Token: tokenOf(original), Value: name}
}

// refuseHeldFormName is the pass's guard on its own groups: the name of a
// library form, `c.disown` or `c.own[u8]`, is never a member (calleeOperand)
// and has no C expression to hold. Before calleeOperand knew the bracketed
// names, the C compiler was handed `__typeof__( c.own[ u8 ] ) oak__seq_0 =
// c.own[ u8 ];` for a program `oak vet` had accepted. A name that reaches
// a temporary all the same is a defect of this pass, so the build stops
// with the form's place, as it does for a value with no statement position
// (docs/spec/90-backend.md section 15), and the C compiler never sees it.
// A local or a global named like a library is a value and is not refused,
// and neither is anything the checker gave a type: a form's name has none.
func (cg *CodeGenerator) refuseHeldFormName(value ast.Expression, tc *typechecker.TypeChecker) bool {
	name := value
	if bracketed, isIndex := value.(*ast.IndexExpression); isIndex && !bracketed.Dot {
		name = bracketed.Left
	}
	access, isAccess := name.(*ast.IndexExpression)
	if !isAccess || !access.Dot {
		return false
	}
	base, isIdent := access.Left.(*ast.Identifier)
	if !isIdent || !typechecker.CompilerKnownLibrary(base.Value) || cg.isLocalName(base.Value) {
		return false
	}
	if _, global := cg.globalTypes[base.Value]; global {
		return false
	}
	if _, isMember := access.Index.(*ast.Identifier); !isMember {
		return false
	}
	if tc != nil && tc.Env() != nil && tc.Env().CheckedExpressionType(value) != nil {
		return false
	}
	at := tokenOf(value)
	cg.globalErrors = append(cg.globalErrors, fmt.Errorf("codegen: %d:%d: internal error: the sequencing pass took the name of the form %s for a value to evaluate ahead of its statement; this is a defect of the compiler, not of the program", at.Line, at.Column, value.String()))
	return true
}

// hoistStatementForm evaluates a conditional construct whose chosen part
// needs sequencing: the temporary is declared, then assigned inside the
// branch structure, so hoisted operands run only when their arm does.
func (cg *CodeGenerator) hoistStatementForm(value, original ast.Expression, tc *typechecker.TypeChecker) ast.Expression {
	name, declaration := cg.sequenceTemporary(value, original, true, tc)
	cg.write(fmt.Sprintf("  %s;\n", declaration))
	cg.assignTo(name, value, tc)
	return &ast.Identifier{Token: tokenOf(original), Value: name}
}

// assignTo emits `name = expr` as statements, descending into conditional
// constructs so that each arm sequences its own operands.
func (cg *CodeGenerator) assignTo(name string, expr ast.Expression, tc *typechecker.TypeChecker) {
	switch e := expr.(type) {
	case *ast.MatchExpression:
		cg.emitMatchBranches(e, tc, func(body ast.Expression) {
			cg.assignTo(name, body, tc)
		})
		return
	case *ast.InfixExpression:
		if e.Operator == "&&" || e.Operator == "||" {
			left := cg.sequence(e.Left, tc)
			cg.write(fmt.Sprintf("  %s = ", name))
			cg.emitExpressionFragment(left, tc)
			cg.output.WriteString(";\n")
			if e.Operator == "&&" {
				cg.write(fmt.Sprintf("  if ( %s ) {\n", name))
			} else {
				cg.write(fmt.Sprintf("  if ( !%s ) {\n", name))
			}
			cg.indentLevel++
			cg.assignTo(name, e.Right, tc)
			cg.indentLevel--
			cg.write("  }\n")
			return
		}
	case *ast.BlockExpression:
		if e.Block != nil && len(e.Block.Statements) > 0 {
			if len(e.Block.Statements) == 1 && e.Result() != nil {
				cg.assignTo(name, e.Result(), tc)
				return
			}
			outer := cg.localTypes
			cg.localTypes = make(map[string]localContainer, len(outer))
			for n, info := range outer {
				cg.localTypes[n] = info
			}
			defer func() { cg.localTypes = outer }()
			statements := e.Block.Statements
			if len(statements) > 1 {
				cg.write("  {\n")
				cg.indentLevel++
				defer func() {
					cg.indentLevel--
					cg.write("  }\n")
				}()
			}
			for _, stmt := range statements[:len(statements)-1] {
				cg.emitStatement(stmt, tc, false)
			}
			if last, isExpr := statements[len(statements)-1].(*ast.ExpressionStatement); isExpr && !last.Discard {
				cg.assignTo(name, last.Expression, tc)
				return
			}
			cg.emitStatement(statements[len(statements)-1], tc, false)
			return
		}
	}
	value := cg.sequence(expr, tc)
	cg.write(fmt.Sprintf("  %s = ", name))
	cg.emitExpressionFragment(value, tc)
	cg.output.WriteString(";\n")
}

// Tag and literal guards can read the scrutinee several times, or skip it
// for a wildcard. A Boolean conditional already evaluates it exactly once.
func (cg *CodeGenerator) captureMatchScrutinee(match *ast.MatchExpression) bool {
	if _, _, conditional := match.BoolBranches(); conditional {
		return false
	}
	switch match.Scrutinee.(type) {
	case *ast.Identifier, *ast.IntegerLiteral, *ast.Boolean:
		return false
	}
	return true
}

// scalarMatch reports a match whose arms are literal or wildcard patterns —
// the shape the inline ternary chain lowers.
func (cg *CodeGenerator) scalarMatch(match *ast.MatchExpression) bool {
	for _, arm := range match.Arms {
		switch arm.Pattern.(type) {
		case *ast.LiteralPattern, *ast.WildcardPattern:
		default:
			return false
		}
	}
	return len(match.Arms) > 0
}

// sequenceTemporary names a fresh temporary for a member and declares it:
// its C type, spelled from the checker's recorded type, and its name. The
// type falls back to __typeof__ of the member when it has no C spelling.
// statements says the member is assigned by statements
// (hoistStatementForm), so that no C expression holds it.
//
// A function value is a pointer whose declarator holds the name
// (cFunctionPointer), so its temporary is declared that way and not as a
// type and a name. It had no declaration before: a match on a sum type
// whose value is a function, called where it stands or passed, has no
// expression for __typeof__ to read, and the build stopped on "no
// statement position" for a program `oak vet` had accepted.
func (cg *CodeGenerator) sequenceTemporary(value, original ast.Expression, statements bool, tc *typechecker.TypeChecker) (name, declaration string) {
	name = fmt.Sprintf("oak__seq_%d", cg.seqCounter)
	cg.seqCounter++
	if function, isFunction := cg.checkedTemporaryType(original, tc).(*typechecker.FunctionType); isFunction {
		if signature, spelled := callableTypeExpression(function); spelled {
			if cg.localTypes == nil {
				cg.localTypes = map[string]localContainer{}
			}
			cg.localTypes[name] = localContainer{kind: containerUnknown}
			return name, cg.cFunctionPointer(signature.(*ast.FunctionTypeExpression), name)
		}
	}
	return name, cg.temporaryType(name, value, original, statements, tc) + " " + name
}

// checkedTemporaryType is the type the checker recorded for the member a
// temporary holds, by its place and then by the expression.
func (cg *CodeGenerator) checkedTemporaryType(original ast.Expression, tc *typechecker.TypeChecker) typechecker.Type {
	if tc == nil {
		return nil
	}
	var checked typechecker.Type
	if tok, positioned := ast.ExpressionToken(original); positioned {
		checked, _ = tc.ExpressionTypeAt(tok)
	}
	if checked == nil && tc.Env() != nil {
		checked = tc.Env().CheckedExpressionType(original)
	}
	return checked
}

func (cg *CodeGenerator) temporaryType(name string, value, original ast.Expression, statements bool, tc *typechecker.TypeChecker) string {
	if cg.localTypes == nil {
		cg.localTypes = map[string]localContainer{}
	}
	checked := cg.checkedTemporaryType(original, tc)
	// `int` has no C spelling: which C type the platform names lower to is
	// undecided (docs/notes/v1-roadmap-2026-11.md section 6, Q4). A member
	// of that type takes the fallback below (docs/spec/90-backend.md
	// section 15): the temporary has the C type of the member's own
	// expression, the type the member has where it stays inline.
	//
	// An alias has a C spelling, its carrier's: a `byte` member is held as
	// `u8` and a `rune` member as `u32`, the types their constructors cast
	// to (primitiveCasts).
	if primitive, isPrimitive := checked.(*typechecker.PrimitiveType); isPrimitive {
		if primitive.Name == "int" {
			checked = nil
		} else if carrier := primitiveCasts[primitive.Name]; carrier != "" && carrier != primitive.Name {
			checked = &typechecker.PrimitiveType{Name: carrier}
		}
	}
	if typeExpr, ok := checkedTypeExpression(checked); ok {
		cg.localTypes[name] = cg.classifyContainer(typeExpr)
		return cg.parseTypeExpression(typeExpr)
	}
	// A member that takes the statement form has no C expression for
	// __typeof__ to read. When its value is a generic instantiation the
	// temporary takes the monomorphized name (typechecker/mono.go), the
	// name its C typedef carries. When it is an array, a view or a span
	// whose element has no name above (a function type, an instance of a
	// generic sum), it takes the container's, spelled as the access that
	// reads the temporary classifies it (checkedContainerOf). Such a
	// conditional was declared with the __typeof__ of its arms' statements
	// when an arm held any, and a match on a sum type was refused as a
	// match with no statement position. Every other value keeps __typeof__.
	//
	// A match on a sum type never has a C expression, whoever holds it, so
	// it is spelled the same way where the caller did not say.
	match, isMatch := value.(*ast.MatchExpression)
	if statements || isMatch && !cg.scalarMatch(match) {
		var typeExpr ast.Expression
		spelled := false
		switch t := checked.(type) {
		case *typechecker.GenericType:
			typeExpr, spelled = typechecker.ArgumentSpelling(t)
		case *typechecker.ArrayType:
			typeExpr, spelled = callableTypeExpression(t)
		}
		if spelled {
			cg.localTypes[name] = cg.classifyContainer(typeExpr)
			return cg.parseTypeExpression(typeExpr)
		}
	}
	cg.seqTypeofFallbacks++
	cg.localTypes[name] = localContainer{kind: containerUnknown}
	return fmt.Sprintf("__typeof__( %s )", cg.fragmentText(value, tc))
}

// checkedTypeExpression spells a checked type as the type AST the C type
// mapping reads: names for scalars, strings, records and sum types; the
// parser's index forms for arrays, views and spans.
func checkedTypeExpression(typ typechecker.Type) (ast.Expression, bool) {
	switch t := typ.(type) {
	case *typechecker.PrimitiveType:
		return &ast.Identifier{Value: t.String()}, true
	case *typechecker.SimdType, *typechecker.CType:
		return &ast.Identifier{Value: t.String()}, true
	case *typechecker.AtomicType:
		carrier, ok := checkedTypeExpression(t.Element)
		if !ok {
			return nil, false
		}
		return &ast.IndexExpression{Left: &ast.Identifier{Value: "Atomic"}, Index: carrier}, true
	case *typechecker.BoolType:
		return &ast.Identifier{Value: "Bool"}, true
	case *typechecker.StringType:
		return &ast.Identifier{Value: "string"}, true
	case *typechecker.ADTType:
		if t.Name != "" && !strings.ContainsAny(t.Name, "[] ,") {
			return &ast.Identifier{Value: t.Name}, true
		}
	case *typechecker.RecordType:
		if t.Name != "" && !strings.ContainsAny(t.Name, "[] ,") {
			return &ast.Identifier{Value: t.Name}, true
		}
	case *typechecker.ArrayType:
		element, ok := checkedTypeExpression(t.ElementType)
		if !ok {
			return nil, false
		}
		switch {
		case t.IsSpan:
			return &ast.IndexExpression{Left: element, Index: &ast.Identifier{Value: "*"}}, true
		case t.IsSlice:
			return &ast.IndexExpression{Left: element, Index: &ast.Identifier{Value: ""}}, true
		case t.Length >= 0:
			return &ast.IndexExpression{Left: element, Index: &ast.IntegerLiteral{Value: t.Length}}, true
		}
	}
	return nil, false
}

// fragmentText renders an expression fragment to a string without
// disturbing the output.
func (cg *CodeGenerator) fragmentText(expr ast.Expression, tc *typechecker.TypeChecker) string {
	start := cg.output.Len()
	cg.emitExpressionFragment(expr, tc)
	whole := cg.output.String()
	cg.output.Reset()
	cg.output.WriteString(whole[:start])
	return whole[start:]
}

// tokenOf is the position a rewritten node keeps, so position-keyed
// recordings still resolve.
func tokenOf(expr ast.Expression) token.Token {
	switch e := expr.(type) {
	case *ast.Identifier:
		return e.Token
	case *ast.InvocationExpression:
		return e.Token
	case *ast.InfixExpression:
		return e.Token
	case *ast.PrefixExpression:
		return e.Token
	case *ast.IndexExpression:
		return e.Token
	case *ast.SliceExpression:
		return e.Token
	case *ast.MatchExpression:
		return e.Token
	case *ast.RecordLiteral:
		return e.Token
	case *ast.ArrayLiteral:
		return e.Token
	case *ast.VariantExpression:
		return e.Token
	case *ast.BlockExpression:
		return e.Token
	}
	return token.Token{}
}
