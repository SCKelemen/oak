package asm

import (
	"fmt"
	"maps"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/semir"
	"github.com/SCKelemen/oak/typechecker"
)

// callApplicationInputBits is a profitability boundary, not a semantic one.
// A fixed aggregate is a finite value and may therefore be an application
// argument, but flattening an enormous value would merely move the verifier's
// work from the callee body into the Ackermann input vector.
const (
	callApplicationInputBits = 4096
	callApplicationMinBits   = 512
)

// callApplicationArguments returns the complete finite semantic input of a
// callee after its ABI arguments have been bound in lo.locals. It deliberately
// refuses every source of externally changing state: borrowed memory, mutable
// globals, effectful or foreign calls, atomics, methods, and unknown
// invocations. The ordinary expanded call summary remains the fallback.
func (lo *oakLowering) callApplicationArguments(callee *ast.FunctionStatement) ([]*term, bool) {
	// Witness runs must execute the callee: an application's evidence
	// interpretation is not the source function's result.
	if lo.concrete != nil || lo.expandCallApplications || !lo.finiteCallApplication(callee, map[string]bool{}) {
		return nil, false
	}
	name := callee.Name.Value
	if lo.allowedApplications != nil && !lo.allowedApplications[name] {
		return nil, false
	}
	var args []*term
	bits := 0
	for _, param := range callee.Parameters {
		if param == nil || param.Name == nil {
			return nil, false
		}
		typ, ok := lo.oakTypeOf(param.Type)
		if !ok {
			return nil, false
		}
		local := lo.locals[param.Name.Value]
		if local == nil {
			return nil, false
		}
		if typ.kind == oakScalar {
			if local.value == nil {
				return nil, false
			}
			args = append(args, truncate(local.value, typ.width))
			bits += typ.width
		} else {
			if local.agg == nil || local.agg.hasSpan() || !appendApplicationLeaves(local.agg, typ, &args, &bits) {
				return nil, false
			}
		}
		if bits > callApplicationInputBits {
			return nil, false
		}
	}
	result, ok := lo.oakTypeOf(callee.ReturnType)
	resultBits, ok := applicationTypeBits(result)
	if !ok || resultBits > callApplicationInputBits {
		return nil, false
	}
	// When compositional call summaries are active (Tier 1 of verifyChunk),
	// every pure finite callee is abstracted as an uninterpreted application so
	// verification of a call chain is O(1) per function rather than re-inlining
	// the entire transitive call graph. Outside Tier 1 (including the Tier 2
	// fallback when an optimization relies on a small callee's body or a
	// concrete mismatch must be witnessed), small straight-line bodies expand
	// as before while loops and wide value boundaries stay compact.
	if !lo.abstractAllPureCalls && !bodyHasLoop(callee.Body, lo.functions) && bits+resultBits < callApplicationMinBits {
		return nil, false
	}
	if lo.recordApplications != nil {
		lo.recordApplications[name] = true
	}
	if lo.trapDomainTracked && !lo.calleeNeverTraps(callee) {
		// The argument tuple determines whether this pure call returns
		// normally as well as its result. Its trap bit is uninterpreted:
		// equal calls share it, and a speculated call must still justify it.
		// A callee whose body holds no trap at all has the constant-false
		// bit (calleeNeverTraps), on both sides alike.
		lo.addTrap(applyTerm("call:"+name+":trap", 1, args...))
	}
	return args, true
}

// calleeNeverTraps reports a pure finite callee whose body, lowered on its
// own with every call expanded and every trap collected, collects none: no
// input makes it trap, so its uninterpreted trap bit is the constant false.
// The two-way trap-domain obligation needs this where the machine inlines
// such a call the Oak side summarizes: the Oak side's trap bit then has no
// machine trap to cover it, though the call cannot trap (`step` in
// compiler/e2e_native_aggregate_inline_test.go). Anything the isolated
// lowering declines, a loop, or a trap that is not the constant false
// leaves the bit in place. The answer is the callee's alone and is shared
// through the purity memo; without one the bit is kept.
//
// The isolated lowering is compositional: a nested call to a pure finite
// callee is an application whose trap bit is dropped only where that
// callee never traps by this same judgment (callApplicationArguments), so
// each callee's body is lowered once. Expanding nested calls instead costs
// the number of call paths, which a diamond call graph of depth n makes
// 2^n. An application's result is unconstrained, which admits every value
// the callee returns, so a body that collects no trap over unconstrained
// results collects none over the real ones; a trap that only the callee's
// actual result would rule out keeps the bit.
func (lo *oakLowering) calleeNeverTraps(callee *ast.FunctionStatement) bool {
	if lo.pureMemo == nil || callee == nil || callee.Name == nil || callee.Body == nil {
		return false
	}
	key := pureCallKey{name: "\x00never-traps:" + callee.Name.Value}
	if cached, known := lo.pureMemo[key]; known {
		return cached
	}
	lo.pureMemo[key] = false // a recursive callee keeps its bit
	sub := newLowering(callee)
	sub.arch = lo.arch
	sub.records, sub.adts, sub.constants = lo.records, lo.adts, lo.constants
	sub.checkedTypes = lo.checkedTypes
	sub.applicationName = lo.applicationName
	sub.functions = lo.functions
	sub.pureMemo = lo.pureMemo
	sub.inlining = map[string]bool{callee.Name.Value: true}
	sub.trapDomainTracked = true
	sub.abstractAllPureCalls = true
	sub.bindAggregateParams(callee)
	ok := false
	if width, _, scalar := contractBits(callee.ReturnType); scalar {
		_, _, ok = sub.lower(callee.Body, width)
	} else if typ, modeled := sub.oakTypeOf(callee.ReturnType); modeled && typ.kind != oakScalar {
		_, _, ok = sub.aggregateValue(callee.Body, typ)
	}
	if !ok || len(sub.loops) != 0 || len(sub.writes) != 0 || len(sub.writtenCells()) != 0 {
		return false
	}
	for _, trap := range sub.traps {
		if trap.kind != termConst || trap.value&1 != 0 {
			return false
		}
	}
	lo.pureMemo[key] = true
	return true
}

// appendApplicationLeaves follows the declared type, never map iteration, so
// the machine and Oak lowerings use the same stable argument order.
func appendApplicationLeaves(value *oakValue, typ *oakType, into *[]*term, bits *int) bool {
	if value == nil || typ == nil {
		return false
	}
	switch typ.kind {
	case oakScalar:
		if value.scalar == nil {
			return false
		}
		*into = append(*into, truncate(value.scalar, typ.width))
		*bits += typ.width
		return *bits <= callApplicationInputBits
	case oakRecord:
		for _, field := range typ.fields {
			if !appendApplicationLeaves(value.fields[field.name], field.typ, into, bits) {
				return false
			}
		}
		return true
	case oakADT:
		if !appendApplicationLeaves(value.fields["tag"], &oakType{kind: oakScalar, width: 32}, into, bits) {
			return false
		}
		for _, variant := range typ.variants {
			if variant.payload != nil && !appendApplicationLeaves(value.fields[variant.name], variant.payload, into, bits) {
				return false
			}
		}
		return true
	case oakArray:
		if int64(len(value.elems)) != typ.length {
			return false
		}
		for _, elem := range value.elems {
			if !appendApplicationLeaves(elem, typ.elem, into, bits) {
				return false
			}
		}
		return true
	}
	return false
}

type pureCallKey struct {
	name               string
	allowReadOnlyViews bool
	conditionalOperand bool
}

func (lo *oakLowering) finiteCallApplication(callee *ast.FunctionStatement, visiting map[string]bool) bool {
	memo := lo.pureMemo
	if memo == nil {
		memo = map[pureCallKey]bool{}
	}
	return lo.pureCallWithMemo(callee, visiting, false, memo)
}

// A replayed header may read borrowed input through a helper. Its result is
// expanded in the original memory domain. An opaque value application needs
// finite arguments instead. Neither mode admits external effects.
func (lo *oakLowering) pureCall(callee *ast.FunctionStatement, visiting map[string]bool, allowReadOnlyViews bool) bool {
	memo := lo.pureMemo
	if memo == nil || allowReadOnlyViews {
		memo = map[pureCallKey]bool{}
	}
	return lo.pureCallWithMemo(callee, visiting, allowReadOnlyViews, memo)
}

func (lo *oakLowering) pureCallWithMemo(callee *ast.FunctionStatement, visiting map[string]bool, allowReadOnlyViews bool, memo map[pureCallKey]bool) bool {
	if callee == nil || callee.Name == nil || callee.Name.Value == "" || callee.Body == nil ||
		callee.ExternSymbol != "" || callee.Receiver != nil || len(callee.TypeParams) != 0 ||
		len(callee.Effects) != 0 || unitFunction(callee) {
		return false
	}
	name := callee.Name.Value
	key := pureCallKey{
		name:               name,
		allowReadOnlyViews: allowReadOnlyViews,
		conditionalOperand: allowReadOnlyViews && lo.conditionalOperand,
	}
	if cached, ok := memo[key]; ok {
		return cached
	}
	if visiting[name] {
		return false
	}
	visiting[name] = true
	defer delete(visiting, name)
	record := func(safe bool) bool {
		memo[key] = safe
		return safe
	}

	// A local's presence establishes its lexical binding. The bool records
	// whether a helper reading borrowed input can reassign it privately.
	locals := map[string]bool{}
	for _, param := range callee.Parameters {
		if param == nil || param.Name == nil || param.Variadic {
			return record(false)
		}
		_, _, scalar := contractBits(param.Type)
		locals[param.Name.Value] = scalar
		if isBorrowType(param.Type) {
			if allowReadOnlyViews && !isWritableSpan(param.Type) {
				continue
			}
			return record(false)
		}
		typ, ok := lo.oakTypeOf(param.Type)
		if !ok || !finiteApplicationType(typ) {
			return record(false)
		}
	}
	result, ok := lo.oakTypeOf(callee.ReturnType)
	if !ok || !finiteApplicationType(result) {
		return record(false)
	}

	call := func(node *ast.InvocationExpression) bool {
		if node.ResolvedMethod != "" {
			return false
		}
		if member, simd := simdMember(node); simd {
			_, scalar := simdScalarWidth(member)
			return readOnlyHeaderSIMD(member) || !allowReadOnlyViews && scalar
		}
		if _, _, instruction := instructionFunction(node); instruction {
			return true
		}
		if _, _, instruction := binaryInstructionFunction(node); instruction {
			return true
		}
		ident, direct := node.Function.(*ast.Identifier)
		if !direct {
			return false
		}
		if _, atomic := semir.LookupAtomicBuiltin(ident.Value); atomic {
			return false
		}
		if nested := lo.functions[ident.Value]; nested != nil {
			return lo.pureCallWithMemo(nested, visiting, allowReadOnlyViews, memo)
		}
		return lo.externs[ident.Value] == nil && !lo.refinementCall(node) && finiteApplicationBuiltin(ident.Value, node)
	}

	return record(lo.pureCallBody(callee.Body, locals, allowReadOnlyViews, call))
}

func (lo *oakLowering) pureCallBody(body ast.Expression, locals map[string]bool, allowReadOnlyViews bool, call func(*ast.InvocationExpression) bool) bool {
	// The caller may expose only the globals selected by a memory summary.
	// Absence from lo.globals cannot establish that a free name is pure.
	// Resolve evaluated names against the callee's own lexical scopes.
	var pure func(ast.Node, map[string]bool) bool
	pure = func(node ast.Node, scope map[string]bool) bool {
		switch n := node.(type) {
		case nil, *ast.Boolean, *ast.IntegerLiteral, *ast.FloatLiteral, *ast.StringLiteral, *ast.BreakStatement, *ast.WildcardPattern:
			return true
		case *ast.Identifier:
			if _, bound := scope[n.Value]; bound {
				return true
			}
			if _, mutable := lo.globals[n.Value]; mutable && !lo.declaredTables[n.Value] {
				return false
			}
			_, constant := lo.constants[n.Value]
			_, table := lo.constantTables[n.Value]
			return constant || table || lo.declaredTables[n.Value]
		case *ast.BlockExpression:
			return n.Block != nil && pure(n.Block, scope)
		case *ast.BlockStatement:
			inner := maps.Clone(scope)
			for _, stmt := range n.Statements {
				if !pure(stmt, inner) {
					return false
				}
			}
			return true
		case *ast.VariableDeclaration:
			if n.Name == nil || !pure(n.Value, scope) {
				return false
			}
			_, _, scalar := contractBits(n.Type)
			scope[n.Name.Value] = scalar
			return true
		case *ast.AssignmentStatement:
			if n.Name == nil {
				return false
			}
			scalar, bound := scope[n.Name.Value]
			return bound && (!allowReadOnlyViews || scalar) && pure(n.Value, scope)
		case *ast.IndexAssignmentStatement:
			if allowReadOnlyViews || n.Target == nil {
				return false
			}
			_, local := scope[indexRootIdent(n.Target)]
			return local && pure(n.Target, scope) && pure(n.Value, scope)
		case *ast.IndexExpression:
			if n.Dot {
				_, field := n.Index.(*ast.Identifier)
				return field && pure(n.Left, scope)
			}
			return pure(n.Left, scope) && pure(n.Index, scope)
		case *ast.SliceExpression:
			return pure(n.Seq, scope) && pure(n.Low, scope) && pure(n.High, scope)
		case *ast.PrefixExpression:
			return pure(n.Right, scope)
		case *ast.InfixExpression:
			return pure(n.Left, scope) && pure(n.Right, scope)
		case *ast.InvocationExpression:
			if _, local := scope[indexRootIdent(n.Function)]; local || n.CheckedBinding == ast.CallValue || !call(n) {
				return false
			}
			for _, arg := range n.Arguments {
				if !pure(arg, scope) {
					return false
				}
			}
			return true
		case *ast.WhileStatement:
			return !(allowReadOnlyViews && lo.conditionalOperand) && pure(n.Condition, scope) && n.Body != nil && pure(n.Body, scope)
		case *ast.IfStatement:
			return pure(n.Condition, scope) && n.Consequence != nil && pure(n.Consequence, scope) && pure(n.Alternative, scope)
		case *ast.QuantifierExpression:
			inner := maps.Clone(scope)
			for _, binder := range n.Binders {
				if binder == nil || binder.Name == nil {
					return false
				}
				_, _, scalar := contractBits(binder.Type)
				inner[binder.Name.Value] = scalar
			}
			return n.Body != nil && pure(n.Body, inner)
		case *ast.MatchExpression:
			if !pure(n.Scrutinee, scope) {
				return false
			}
			for _, arm := range n.Arms {
				inner := maps.Clone(scope)
				if arm == nil || !pure(arm.Pattern, inner) || !pure(arm.Body, inner) {
					return false
				}
			}
			return true
		case *ast.BindingPattern:
			if n.Name == nil {
				return false
			}
			scope[n.Name.Value] = false
			return true
		case *ast.VariantPattern:
			return pure(n.Payload, scope)
		case *ast.LiteralPattern:
			return pure(n.Value, scope)
		case *ast.VariantExpression:
			return pure(n.Payload, scope)
		case *ast.RecordLiteral:
			if len(n.FieldOrder) != len(n.Fields) {
				return false
			}
			seen := map[string]bool{}
			for _, field := range n.FieldOrder {
				value, exists := n.Fields[field.Name]
				if seen[field.Name] || !exists || value != field.Value || !pure(value, scope) {
					return false
				}
				seen[field.Name] = true
			}
			return true
		case *ast.ArrayLiteral:
			for _, element := range n.Elements {
				if !pure(element, scope) {
					return false
				}
			}
			return true
		case *ast.ReturnStatement:
			return pure(n.Value, scope)
		case *ast.ExpressionStatement:
			return pure(n.Expression, scope)
		}
		return false
	}
	return pure(body, locals)
}

func readOnlyHeaderSIMD(member string) bool {
	op, _, known := simdOpShape(member)
	return known && op != "store" && (simdIntegerOps[op] || simdFloatOps[op])
}

func finiteApplicationType(typ *oakType) bool {
	if typ == nil || strings.HasPrefix(typ.name, "simd.") {
		return false
	}
	switch typ.kind {
	case oakScalar:
		return !typ.float
	case oakRecord:
		for _, field := range typ.fields {
			if !finiteApplicationType(field.typ) {
				return false
			}
		}
		return true
	case oakADT:
		for _, variant := range typ.variants {
			if variant.payload != nil && !finiteApplicationType(variant.payload) {
				return false
			}
		}
		return true
	case oakArray:
		return typ.length > 0 && finiteApplicationType(typ.elem)
	}
	return false
}

func applicationTypeBits(typ *oakType) (int, bool) {
	if typ == nil {
		return 0, false
	}
	switch typ.kind {
	case oakScalar:
		return typ.width, typ.width > 0 && typ.width <= 64
	case oakRecord:
		total := 0
		for _, field := range typ.fields {
			bits, ok := applicationTypeBits(field.typ)
			if !ok || total > callApplicationInputBits-bits {
				return 0, false
			}
			total += bits
		}
		return total, true
	case oakADT:
		total := 32
		for _, variant := range typ.variants {
			if variant.payload == nil {
				continue
			}
			bits, ok := applicationTypeBits(variant.payload)
			if !ok || total > callApplicationInputBits-bits {
				return 0, false
			}
			total += bits
		}
		return total, true
	case oakArray:
		bits, ok := applicationTypeBits(typ.elem)
		if !ok || typ.length <= 0 || typ.length > int64(callApplicationInputBits) || bits > callApplicationInputBits/int(typ.length) {
			return 0, false
		}
		return int(typ.length) * bits, true
	}
	return 0, false
}

func finiteApplicationBuiltin(name string, call *ast.InvocationExpression) bool {
	switch name {
	case "assert", "len", "span", "view", "subslice":
		return true
	case "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "f32", "f64":
		return len(call.Arguments) == 1
	}
	if _, _, _, conversion := typechecker.ConversionParts(name); conversion {
		return len(call.Arguments) == 1
	}
	return typechecker.FloatIntrinsicName(name)
}

func callApplicationName(callee string, leaf string) string {
	if leaf == "" {
		return "call:" + callee + ":result"
	}
	return fmt.Sprintf("call:%s:result%s", callee, leaf)
}

func callApplicationValue(callee string, typ *oakType, args []*term) (*oakValue, bool) {
	return aggregateFrom(typ, "", func(path string, leaf *oakType) *term {
		return applyTerm(callApplicationName(callee, path), leaf.width, args...)
	})
}
