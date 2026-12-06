package asm

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/semir"
)

// Atomics under the verifier's sequential model (docs/spec/65-machine-memory.md
// section 7a). A cell is a span element reached by storage path; an atomic
// operation on it is a read of the element and a write into the span's log,
// on both sides:
//
//   - the Oak side lowers `atomic_load_*(v[i])` as the element's value,
//     `atomic_store_*(v[i], x)` as the write of x, `atomic_fetch_add_*` and
//     `atomic_exchange_*` as the write of `old + x` / `x` with the old
//     value as the result, and `atomic_compare_exchange_*` as the write of
//     the desired value under the guard `old = expected`, the old value as
//     the result (the strong CAS's observed value);
//   - the machine side executes the LSE forms (`cas*`, `ldadd*`, `swp*`,
//     `ldset*`, `ldclr*`, `ldeor*` and their `st*` variants) as the same
//     read and write, and the exclusive loop's `stxr`/`stlxr` as the store
//     with its status register zero: in the sequential model the exclusive
//     store succeeds, so the retry branch is decided and the loop runs once.
//     `clrex` is a no-op.
//
// The values are these terms. What an ordering means is the memory-model
// chapters' (65 §7a, 69); that each access's form is at least the order
// its Oak operation asks is held beside the values (asm/ordering.go).

// atomicPlace is the cell an atomic builtin names, after its storage path
// has been evaluated: the span, and the element's index in the root span.
type atomicPlace struct {
	root     string
	contract spanContract
	index    *term
	// element is the element parameter's name when the index is a constant
	// of a span that is not derived: the entry value of `v[k]` is that
	// parameter, as spanElementTerm reads it.
	element string
}

// atomicCell evaluates the cell argument `v[i]` of an atomic builtin, an
// element of a span parameter of cells, exactly once: the index, and the
// bounds check of the path, which Oak performs when it evaluates the path —
// before the value operands, whatever the operation (evaluator/memory.go,
// evalAtomicInvocation; docs/spec/65-machine-memory.md section 1). An index
// with an effect (`cells[next(count)]`) is therefore counted once, and a
// store past the span traps as a load or a read-modify-write there does.
func (lo *oakLowering) atomicCell(arg ast.Expression) (place atomicPlace, reason string, ok bool) {
	cell, isIndex := arg.(*ast.IndexExpression)
	if !isIndex || cell.Dot {
		return atomicPlace{}, "an atomic on a cell that is not a span element", false
	}
	ident, isIdent := cell.Left.(*ast.Identifier)
	if !isIdent {
		return atomicPlace{}, "an atomic on a cell that is not a span element", false
	}
	if _, shadowed := lo.locals[ident.Value]; shadowed {
		return atomicPlace{}, fmt.Sprintf("an atomic on %s (a local, not a span parameter)", ident.Value), false
	}
	contract, isSpan := lo.spans[ident.Value]
	if !isSpan {
		return atomicPlace{}, fmt.Sprintf("an atomic on %s (not a span parameter)", ident.Value), false
	}
	place = atomicPlace{root: lo.spanRoot(ident.Value), contract: contract}
	var index *term
	if name, _, isConst := lo.spanElement(cell); isConst && lo.spanOffset[ident.Value] == nil {
		_, k, _ := elementParam(name)
		place.element = name
		index = constTerm(k, 32)
	} else {
		index, reason, ok = lo.elementIndex(cell.Index)
		if !ok {
			return atomicPlace{}, reason, false
		}
	}
	if lo.concrete != nil || lo.trapDomainTracked {
		// Past the span's own length (a derived span's, when derived): Oak
		// traps on this input, which the witness run notes under the path.
		lo.addTrap(cmpTerm("hs", index, lo.witnessBound(ident.Value)))
		if lo.witnessTrapped {
			return atomicPlace{}, fmt.Sprintf("an index past len(%s) on this input", ident.Value), false
		}
	}
	if place.element == "" {
		index = lo.spanIndex(ident.Value, index) // a derived span: start + i in the root
	}
	place.index = index
	return place, "", true
}

// atomicValue reads the cell at an evaluated place: the element over the
// writes so far, as spanElementTerm reads `v[i]`, without evaluating the
// path again.
func (lo *oakLowering) atomicValue(place atomicPlace) *term {
	span, index, w := place.root, place.index, place.contract.elemWidth
	var entry *term
	switch {
	case lo.zeroSpans[span]:
		entry = constTerm(0, w)
	case place.element != "" && lo.concrete != nil, lo.concrete != nil && index.kind == termConst:
		entry = constTerm(witnessElement(lo.concrete, span, index.value, w), w)
	case place.element != "":
		entry = paramTerm(place.element, w)
	case !lo.trapsTracked:
		// The asm verifier's side: reads split over a conditional in the
		// index, as the machine's branches read (selectSplit).
		entry = selectSplit(span, index, w, 0)
	default:
		entry = selectTerm(span, index, w)
	}
	return lo.noteRead(span, len(lo.writes[span]), index, lo.spanReader.memoryAt(lo.writes[span], index, entry))
}

// lowerAtomic lowers an atomic builtin call: its write into the span's log
// under the path condition, and the value it returns at width — the cell's
// value before the operation (nil for a store or a fence).
//
// The order is the source's: the storage path and its bounds check, then
// the value operands, then the operation, which reads the cell as the
// operands left it.
func (lo *oakLowering) lowerAtomic(spec semir.AtomicBuiltinSpec, call *ast.InvocationExpression, width int) (*term, string, bool) {
	if spec.Kind == semir.AtomicBuiltinFence {
		// A fence has no value and no store. Among the top-level
		// statements of the verified body it is a system effect
		// (lowerSystemEffect, which never reaches here); anywhere else it
		// is passed over as before, and the lowering says so: a machine
		// body that performs the barrier itself is then not compared
		// against an event list that lacks it (verifySystemEffects).
		lo.sysSkipped = true
		lo.passedFences = append(lo.passedFences, passedFence{call: lo.fenceCall, callee: lo.fenceCallee, key: fenceKey(spec.Order)})
		return nil, "", true
	}
	lo.noteAtomicDemand(spec, call)
	if len(call.Arguments) != int(spec.Arity) {
		return nil, "the atomic " + spec.Name + " with the wrong number of arguments", false
	}
	if spec.Kind == semir.AtomicBuiltinLoad {
		lo.lastRead = spanRead{}
		value, reason, ok := lo.lower(call.Arguments[0], width)
		if ok {
			lo.noteAtomicLoad(spec, call.Arguments[0])
		}
		return value, reason, ok
	}
	place, reason, ok := lo.atomicCell(call.Arguments[0])
	if !ok {
		return nil, reason, false
	}
	w := place.contract.elemWidth
	operands := make([]*term, 0, 2)
	for _, argument := range call.Arguments[1:] {
		v, reason, ok := lo.lower(argument, w)
		if !ok {
			return nil, reason, false
		}
		operands = append(operands, v)
	}
	var old *term
	if spec.Kind != semir.AtomicBuiltinStore {
		old = lo.atomicValue(place)
	}
	guard := lo.path
	var value *term
	switch spec.Kind {
	case semir.AtomicBuiltinStore, semir.AtomicBuiltinExchange:
		value = operands[0]
	case semir.AtomicBuiltinFetchAdd, semir.AtomicBuiltinFetchSub, semir.AtomicBuiltinFetchAnd, semir.AtomicBuiltinFetchOr, semir.AtomicBuiltinFetchXor:
		// The fetch operator's name is the term operator's.
		operator, _ := spec.Kind.FetchOperator()
		value = binaryTerm(operator, old, operands[0])
	case semir.AtomicBuiltinCompareExchange:
		value = operands[1]
		equal := truncate(cmpTerm("eq", old, operands[0]), 1)
		if guard == nil {
			guard = equal
		} else {
			guard = binaryTerm("and", guard, equal)
		}
	default:
		return nil, "the atomic " + spec.Name, false
	}
	lo.noteAtomicAccesses(spec, place, guard)
	lo.writes = appendWrite(lo.writes, place.root, place.index, truncate(value, w), guard)
	if old == nil {
		return nil, "", true
	}
	return adaptWidth(old, width), "", true
}

// cellAddress reads a register's term as a span element's address: the
// span base itself (element 0, or a constant offset's element) or an
// element address formed under the length guard (`add xE, xB, wI, uxtw #s`,
// elementBaseOf), as the checker's atomicAccess admits.
func (x *pathExecutor) cellAddress(base *term) (span string, index *term, elem int64, reason string, ok bool) {
	if param, offset, isSpan := spanBaseOf(base); isSpan {
		if _, isRecord := x.records[param]; isRecord {
			return "", nil, 0, "an atomic on a record argument", false
		}
		elem = x.spans[param]
		if elem == 0 || offset < 0 || offset%elem != 0 {
			return "", nil, 0, "an atomic at an address not aligned to an element", false
		}
		return param, constTerm(uint64(offset/elem), 32), elem, "", true
	}
	name, offset, idx, shift, isElement := elementBaseOf(base)
	if !isElement {
		return "", nil, 0, "an atomic through a register that is not a span base or an element address", false
	}
	if _, isRecord := x.records[name]; isRecord {
		return "", nil, 0, "an atomic on a record argument", false
	}
	elem = x.spans[name]
	if elem == 0 || int64(1)<<uint(shift) != elem || offset%elem != 0 {
		return "", nil, 0, "an atomic through an element address not aligned to an element", false
	}
	at := truncate(idx, 32)
	if extra := offset / elem; extra != 0 {
		at = binaryTerm("add", at, constTerm(uint64(extra), 32))
	}
	return name, at, elem, "", true
}

// atomicInstruction executes an exclusive store, an LSE atomic, or clrex
// through a span element (see the file comment). Reports whether the
// instruction was one of them.
func (x *pathExecutor) atomicInstruction(instr Instruction, state *symbolicState) (handled bool, reason string, ok bool) {
	name := instr.Mnemonic
	if name == "clrex" {
		return true, "", true
	}
	if !isAtomic(name) && !isExclusiveStore(name) {
		return false, "", false
	}
	if len(x.loopStack) > 0 {
		return true, "an atomic in a data-dependent loop body", false
	}
	mem, isMem := instr.Operands[len(instr.Operands)-1].(Memory)
	if !isMem || mem.Base.Class != ClassX || mem.Index != nil || mem.Mode != MemOffset || mem.Offset != 0 {
		return true, "an atomic whose address is not a bare span element", false
	}
	regs := registerOperands(instr.Operands[:len(instr.Operands)-1])
	if len(regs) != 2 && !(len(regs) == 1 && strings.HasPrefix(atomicBase(name), "st")) {
		return true, "an atomic pair (" + name + ")", false
	}
	for _, reg := range regs {
		if reg.Class == ClassV {
			return true, "a vector-register atomic", false
		}
	}
	base, bound := state.regs[mem.Base.Num]
	if !bound {
		return true, "an atomic through a register that is not a span base", false
	}
	span, index, elem, reason, ok := x.cellAddress(base)
	if !ok {
		return true, reason, false
	}
	if size := memorySize(name, regs[len(regs)-1].Class); size != elem {
		return true, fmt.Sprintf("a %d-byte atomic over %d-byte elements", size, elem), false
	}
	w := int(elem) * 8
	x.accessMnemonic = name
	old := x.elementIn(state, span, index, w)
	x.accessMnemonic = ""
	x.noteStoreStrength(state, span, index, name)
	if isExclusiveStore(name) {
		// stxr Ws, Wt, [Xn]: the store of Wt, the status Ws zero.
		value, okValue := state.read(regs[1])
		if !okValue {
			return true, "unbound register read", false
		}
		state.writes = appendWrite(state.writes, span, index, truncate(value, w), nil)
		state.write(regs[0], constTerm(0, widthOf(regs[0].Class)))
		return true, "", true
	}
	source, okSource := state.read(regs[0])
	if !okSource {
		return true, "unbound register read", false
	}
	source = truncate(source, w)
	base_ := atomicBase(name)
	switch base_ {
	case "cas":
		// cas Ws, Wt, [Xn]: Wt stored when the cell held Ws; Ws receives
		// the value observed either way.
		desired, okDesired := state.read(regs[1])
		if !okDesired {
			return true, "unbound register read", false
		}
		guard := truncate(cmpTerm("eq", old, source), 1)
		state.writes = appendWrite(state.writes, span, index, truncate(desired, w), guard)
		state.write(regs[0], zeroExtend(old, widthOf(regs[0].Class)))
		return true, "", true
	}
	var value *term
	switch strings.TrimPrefix(strings.TrimPrefix(base_, "ld"), "st") {
	case "add":
		value = binaryTerm("add", old, source)
	case "set":
		value = binaryTerm("or", old, source)
	case "clr":
		value = binaryTerm("and", old, binaryTerm("xor", source, constTerm(mask(w), w)))
	case "eor":
		value = binaryTerm("xor", old, source)
	default:
		if base_ == "swp" {
			value = source
		} else {
			return true, "the atomic " + name + " (a minimum or maximum, not modeled)", false
		}
	}
	state.writes = appendWrite(state.writes, span, index, truncate(value, w), nil)
	if !strings.HasPrefix(base_, "st") {
		state.write(regs[1], zeroExtend(old, widthOf(regs[1].Class)))
	}
	return true, "", true
}
