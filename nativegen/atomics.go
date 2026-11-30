package nativegen

import (
	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/semir"
	"github.com/SCKelemen/oak/token"
)

// The atomics of the native subset (docs/spec/65-machine-memory.md; the OS
// pilot's N7). A cell is reached by storage path through a writable span
// — an element of `[*]Atomic[T]`, or an atomic field of a `[*]Record`
// element — and its address is computed into a register the checker
// knows as an element region (`add xE, xB, wI, uxtw #s`, then `add xC,
// xE, #off`); the operation is then one instruction on that base, or the
// exclusive loop for a read-modify-write:
//
//	load   relaxed → ldr      acquire, seq-cst → ldar
//	store  relaxed → str      release, seq-cst → stlr
//	fence  acquire → dmb ishld   release, acq-rel, seq-cst → dmb ish
//	rmw    ldxr/ldaxr (acquire when the order acquires) … stxr/stlxr
//	       (release when the order releases), retried on the status
//
// The b/h forms serve the one- and two-byte carriers. A stronger form than
// the order asks for is never chosen except for compare-exchange, whose
// one load serves both the success and the failure order and takes the
// acquire form when either acquires (a refinement of the weaker order).
// Local cells and the rv64 lane are left to the C backend.

// atomicCarrier reads `Atomic[T]` as its carrier scalar.
func atomicCarrier(expr ast.Expression) (scalar, bool) {
	index, ok := expr.(*ast.IndexExpression)
	if !ok || index.Dot {
		return scalar{}, false
	}
	head, isIdent := index.Left.(*ast.Identifier)
	if !isIdent || head.Value != "Atomic" {
		return scalar{}, false
	}
	carrier, ok := scalarOf(index.Index)
	if !ok || carrier.isBool || carrier.isFloat {
		return scalar{}, false
	}
	return carrier, true
}

// atomicCellType is the carrier of the cell a storage path names, resolved
// without emitting code (typeOf runs before lowering).
func (g *generator) atomicCellType(path ast.Expression) (scalar, error) {
	e, isIndex := path.(*ast.IndexExpression)
	if !isIndex {
		return scalar{}, unsupported("the atomic cell %s (a local cell is outside the native subset; atomics reach cells through a span)", path.String())
	}
	if !e.Dot {
		if ident, isIdent := e.Left.(*ast.Identifier); isIdent {
			if sp, isSpan := g.spans[ident.Value]; isSpan && sp.atomic {
				return sp.elem, nil
			}
		}
		return scalar{}, unsupported("the atomic cell %s (cells are reached through a span of cells or a span element's field)", path.String())
	}
	layout, err := g.recordLayoutOfExpr(e.Left)
	if err != nil {
		return scalar{}, err
	}
	name, isName := e.Index.(*ast.Identifier)
	if !isName {
		return scalar{}, unsupported("the atomic cell %s", path.String())
	}
	field, has := layout.fields[name.Value]
	if !has || !field.atomic {
		return scalar{}, unsupported("the field %s of %s is not an atomic cell", name.Value, layout.name)
	}
	return field.typ, nil
}

// atomicAddress computes a cell's address into an x register: the span
// element's, or the element's plus the field offset. The returned temps
// are released by the caller after the operation.
func (g *generator) atomicAddress(path ast.Expression) (addr int, elem scalar, temps []int, err error) {
	e, isIndex := path.(*ast.IndexExpression)
	if !isIndex {
		return 0, scalar{}, nil, unsupported("the atomic cell %s (a local cell is outside the native subset; atomics reach cells through a span)", path.String())
	}
	if !e.Dot {
		ident, isIdent := e.Left.(*ast.Identifier)
		sp, isSpan := span{}, false
		if isIdent {
			sp, isSpan = g.spans[ident.Value]
		}
		if !isSpan || !sp.atomic {
			return 0, scalar{}, nil, unsupported("the atomic cell %s (cells are reached through a span of cells or a span element's field)", path.String())
		}
		if !sp.writable {
			return 0, scalar{}, nil, unsupported("an atomic through the view %s", ident.Value)
		}
		r, err := g.guardedIndex(sp, e.Index)
		if err != nil {
			return 0, scalar{}, nil, err
		}
		addr, err = g.alloc(scalars["u64"])
		if err != nil {
			return 0, scalar{}, nil, err
		}
		g.emit("add", xr(addr), xr(sp.baseReg), asm.Extended{Reg: wr(r), Kind: "uxtw", Amount: int64(log2Bytes(sp.elem.bits / 8))})
		g.release(r)
		return addr, sp.elem, []int{addr}, nil
	}
	elem, err = g.atomicCellType(path)
	if err != nil {
		return 0, scalar{}, nil, err
	}
	p, err := g.placeOf(path)
	if err != nil {
		return 0, scalar{}, nil, err
	}
	if p.sc == nil {
		return 0, scalar{}, nil, unsupported("the atomic cell %s", path.String())
	}
	if !p.sc.inReg {
		return 0, scalar{}, nil, unsupported("the atomic cell %s in the frame (atomics reach cells through a span)", path.String())
	}
	if p.sc.readOnly {
		return 0, scalar{}, nil, unsupported("an atomic through a view element (%s)", path.String())
	}
	addr, err = g.alloc(scalars["u64"])
	if err != nil {
		return 0, scalar{}, nil, err
	}
	g.emit("add", xr(addr), xr(p.sc.reg), imm(p.sc.offset))
	return addr, elem, append(append([]int{}, p.sc.temps...), addr), nil
}

// atomicOperandsCall reports a value operand that calls a program function.
// The cell's address is an element region to the checker only in the
// register the guarded element idiom wrote: a `bl` gives the scratch
// registers to the callee, and the address reloaded from its spill slot is
// a 64-bit value of no provenance, which no load or exclusive store may go
// through. So the path is lowered first as written — its bounds checks trap
// before the operands run, the source order — and its address is released
// unused; the operands are evaluated once, into scratch registers no call
// follows; then the path is lowered again, from the root binding and the
// local indices the calls cannot have changed (refreshableArray) or the
// index captured before them (rewriteCapturedIndex), right before the
// access. The exclusive sequence holds no call and reads only
// registers written after the last one.
func (g *generator) atomicOperandsCall(operands []ast.Expression) bool {
	for _, operand := range operands {
		if g.callsProgramFunction(operand) {
			return true
		}
	}
	return false
}

// capturedIndexName is the name the captured index of a storage path goes by
// while the path is lowered; `$` cannot occur in a source identifier.
const capturedIndexName = "$path_index"

// rewriteCapturedIndex serves a storage path the calls of the value operands
// could change: `cells[next()]`, `cursors[slots[0]].tail`. The index is
// evaluated exactly once, before the operands, into a scratch register
// that holds a plain value — the call spill keeps it, and nothing of the
// checker's rests on it until it is compared again. The path is then
// lowered, both times, with that register standing for the index, so the
// cell is the one the index named before the calls and each address rests
// on its own length guard.
//
// The index must be the first the path evaluates (the element index of the
// root span or array) and every later one a local the calls leave alone:
// then lowering the rewritten path after the capture runs the path's
// bounds checks in the source's order. A path with an earlier index would
// run that index's bounds check after this one's evaluation, so it is
// refused here and the function is left to the C backend.
func (g *generator) rewriteCapturedIndex(path ast.Expression, operands []ast.Expression) (rewritten, index ast.Expression, ok bool) {
	var spine []*ast.IndexExpression
	for at := path; ; {
		node, isIndex := at.(*ast.IndexExpression)
		if !isIndex {
			if _, named := at.(*ast.Identifier); !named {
				return nil, nil, false
			}
			break
		}
		spine = append(spine, node)
		at = node.Left
	}
	// The spine runs from the cell to the root; evaluation runs the other
	// way.
	first := -1
	for i := len(spine) - 1; i >= 0; i-- {
		if !spine[i].Dot {
			first = i
			break
		}
	}
	if first < 0 {
		return nil, nil, false
	}
	index = spine[first].Index
	element := *spine[first]
	// No source token: nothing the type checker proved about the index
	// expression is claimed for the register that stands for it.
	element.Token = token.Token{}
	element.Index = &ast.Identifier{Value: capturedIndexName}
	rewritten = &element
	for i := first - 1; i >= 0; i-- {
		outer := *spine[i]
		outer.Left = rewritten
		rewritten = &outer
	}
	g.types[capturedIndexName] = scalars["u32"]
	defer delete(g.types, capturedIndexName)
	return rewritten, index, g.refreshableArray(rewritten, operands...)
}

// Bind a captured scalar only while reconstructing its path. The index
// stays live across calls as data, without carrying address provenance.
func (g *generator) bindCapturedIndex(r int) func() {
	g.types[capturedIndexName], g.regs[capturedIndexName] = scalars["u32"], r
	return func() {
		delete(g.types, capturedIndexName)
		delete(g.regs, capturedIndexName)
	}
}

func (g *generator) capturePathIndex(index ast.Expression) (int, error) {
	r, typ, err := g.rawIndexValue(index)
	if err != nil {
		return -1, err
	}
	return r, g.checkIndexRange(r, typ, 0)
}

func (g *generator) atomicAddressWith(path ast.Expression, captured int) (addr int, elem scalar, temps []int, err error) {
	if captured >= 0 {
		defer g.bindCapturedIndex(captured)()
	}
	return g.atomicAddress(path)
}

func acquires(order semir.MemoryOrder) bool {
	return order == semir.MemoryOrderAcquire || order == semir.MemoryOrderAcqRel || order == semir.MemoryOrderSeqCst
}

func releases(order semir.MemoryOrder) bool {
	return order == semir.MemoryOrderRelease || order == semir.MemoryOrderAcqRel || order == semir.MemoryOrderSeqCst
}

// signExtendCell restores the register convention after a byte or
// halfword load of a signed cell: ldrh/ldarh/ldxrh zero-extend, and a
// narrow signed value sits in its W register sign-extended (normalize), so
// an `Atomic[i16]` holding -16 compared as 65520 against zero.
func (g *generator) signExtendCell(r int, elem scalar) {
	if elem.signed && elem.bits < 32 {
		g.normalize(r, elem)
	}
}

// widthSuffix is the b/h suffix of the one- and two-byte carriers.
func widthSuffix(elem scalar) string {
	switch elem.bits {
	case 8:
		return "b"
	case 16:
		return "h"
	}
	return ""
}

// atomic lowers one atomic builtin; the result register (the loaded or
// prior value) is returned, or -1 for a store or fence. With discard the
// prior value of a read-modify-write is still produced (the exclusive
// loop needs it) and released by the caller.
func (g *generator) atomic(e *ast.InvocationExpression, spec semir.AtomicBuiltinSpec, discard bool) (int, error) {
	if g.rvLane {
		return -1, unsupported("the atomic %s on the rv64 lane", spec.Name)
	}
	if len(e.Arguments) != int(spec.Arity) {
		return -1, unsupported("the atomic %s with %d arguments", spec.Name, len(e.Arguments))
	}
	if spec.Kind == semir.AtomicBuiltinFence {
		option := "ish"
		if spec.Order == semir.MemoryOrderAcquire {
			option = "ishld"
		}
		g.emit("dmb", asm.Option{Name: option})
		return -1, nil
	}
	path, operands := e.Arguments[0], e.Arguments[1:]
	calls := g.atomicOperandsCall(operands)
	// captured holds the value of an index the calls could change, read
	// once before anything else of the builtin runs (rewriteCapturedIndex).
	captured := -1
	if calls && !g.refreshableArray(path, operands...) {
		rewritten, index, ok := g.rewriteCapturedIndex(path, operands)
		if !ok {
			return -1, unsupported("the atomic %s with an operand that calls, on the cell %s (an index the call may change that is not the path's first)", spec.Name, path.String())
		}
		r, err := g.capturePathIndex(index)
		if err != nil {
			return -1, err
		}
		path, captured = rewritten, r
	}
	addr, elem, temps, err := g.atomicAddressWith(path, captured)
	if err != nil {
		return -1, err
	}
	// rebase forms the cell's address again once the value operands are in
	// their registers, when one of them calls (atomicOperandsCall).
	rebase := func() error { return nil }
	if calls {
		g.releaseTemps(temps)
		addr, temps = -1, nil
		rebase = func() error {
			addr, _, temps, err = g.atomicAddressWith(path, captured)
			if captured >= 0 {
				temps = append(temps, captured)
			}
			return err
		}
	}
	sfx := widthSuffix(elem)
	switch spec.Kind {
	case semir.AtomicBuiltinLoad:
		dst, err := g.alloc(elem)
		if err != nil {
			return -1, err
		}
		mnemonic := "ldr"
		if acquires(spec.Order) {
			mnemonic = "ldar"
		}
		g.emit(mnemonic+sfx, reg(dst, elem), asm.Memory{Base: xr(addr)})
		g.signExtendCell(dst, elem)
		g.releaseTemps(temps)
		return dst, nil
	case semir.AtomicBuiltinStore:
		value, err := g.expr(e.Arguments[1], &elem)
		if err != nil {
			return -1, err
		}
		if err := rebase(); err != nil {
			return -1, err
		}
		mnemonic := "str"
		if releases(spec.Order) {
			mnemonic = "stlr"
		}
		g.emit(mnemonic+sfx, reg(value, elem), asm.Memory{Base: xr(addr)})
		g.release(value)
		g.releaseTemps(temps)
		return -1, nil
	case semir.AtomicBuiltinFetchAdd, semir.AtomicBuiltinExchange,
		semir.AtomicBuiltinFetchSub, semir.AtomicBuiltinFetchAnd, semir.AtomicBuiltinFetchOr, semir.AtomicBuiltinFetchXor:
		// The fetch family differs only in the instruction between the
		// exclusive load and the exclusive store.
		fetch := ""
		if operator, isFetch := spec.Kind.FetchOperator(); isFetch {
			fetch = map[string]string{"add": "add", "sub": "sub", "and": "and", "or": "orr", "xor": "eor"}[operator]
		}
		value, err := g.expr(e.Arguments[1], &elem)
		if err != nil {
			return -1, err
		}
		if err := rebase(); err != nil {
			return -1, err
		}
		mem := asm.Memory{Base: xr(addr)}
		prior, err := g.alloc(elem)
		if err != nil {
			return -1, err
		}
		status, err := g.alloc(scalars["u32"])
		if err != nil {
			return -1, err
		}
		next := value
		if fetch != "" {
			if next, err = g.alloc(elem); err != nil {
				return -1, err
			}
		}
		load, store := "ldxr", "stxr"
		if acquires(spec.Order) {
			load = "ldaxr"
		}
		if releases(spec.Order) {
			store = "stlxr"
		}
		retry := g.newLabel("atomic")
		g.label(retry)
		g.emit(load+sfx, reg(prior, elem), mem)
		if fetch != "" {
			g.emit(fetch, reg(next, elem), reg(prior, elem), reg(value, elem))
		}
		g.emit(store+sfx, wr(status), reg(next, elem), mem)
		g.emit("cbnz", wr(status), asm.Symbol{Name: retry})
		g.release(status)
		if next != value {
			g.release(next)
		}
		g.release(value)
		g.releaseTemps(temps)
		g.signExtendCell(prior, elem)
		return prior, nil
	case semir.AtomicBuiltinCompareExchange:
		expected, err := g.expr(e.Arguments[1], &elem)
		if err != nil {
			return -1, err
		}
		desired, err := g.expr(e.Arguments[2], &elem)
		if err != nil {
			return -1, err
		}
		if err := rebase(); err != nil {
			return -1, err
		}
		mem := asm.Memory{Base: xr(addr)}
		observed, err := g.alloc(elem)
		if err != nil {
			return -1, err
		}
		status, err := g.alloc(scalars["u32"])
		if err != nil {
			return -1, err
		}
		load, store := "ldxr", "stxr"
		if acquires(spec.Order) || acquires(spec.FailureOrder) {
			load = "ldaxr"
		}
		if releases(spec.Order) {
			store = "stlxr"
		}
		if elem.signed && elem.bits < 32 {
			// The exclusive load zero-extends the cell; a signed expected
			// value sits sign-extended in its register (normalize), so -16
			// never compared equal to the cell holding it. Compare the low
			// bits alone.
			g.emit("and", wr(expected), wr(expected), imm(int64(1)<<uint(elem.bits)-1))
		}
		retry, done := g.newLabel("cas"), g.newLabel("cas_done")
		g.label(retry)
		g.emit(load+sfx, reg(observed, elem), mem)
		g.emit("cmp", reg(observed, elem), reg(expected, elem))
		g.branch("ne", done)
		g.emit(store+sfx, wr(status), reg(desired, elem), mem)
		g.emit("cbnz", wr(status), asm.Symbol{Name: retry})
		g.label(done)
		g.release(status)
		g.release(desired)
		g.release(expected)
		g.releaseTemps(temps)
		g.signExtendCell(observed, elem)
		return observed, nil
	}
	return -1, unsupported("the atomic %s", spec.Name)
}
