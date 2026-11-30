package asm

import (
	"fmt"
	"os"
	"reflect"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/semir"
)

// Ordering strength of atomic accesses, and fences off the top level
// (docs/spec/65-machine-memory.md section 7a, docs/spec/94-assembler.md §8
// "System effects").
//
// The verifier's memory model is sequential: an atomic load is the cell's
// value and an atomic store a write, whatever instruction performs them.
// Under that model alone a plain `ldr` is "equal" to `atomic_load_acquire`.
// The instruction's ordering is therefore held separately, to the table of
// 65 §7a: every machine access of a span's cells must be at least as
// strong as the strongest order any Oak atomic operation asks of that
// span. Nothing is claimed about what an ordering means; only that the
// form is not weaker than the table's.
//
// Strengths. A load: 0 plain (`ldr`, `ldxr`, an LSE form without `a`),
// 1 RCpc acquire (`ldapr`), 2 acquire (`ldar`, `ldaxr`, an LSE form with
// `a`). A store: 0 plain (`str`, `stxr`, an LSE form without `l`),
// 1 release (`stlr`, `stlxr`, an LSE form with `l`). An Oak load asks 0
// when relaxed, 1 when it acquires, 2 when sequentially consistent; an Oak
// store asks 1 when it releases (release, acquire-release, sequentially
// consistent). A read-modify-write asks both; a compare-exchange asks the
// load of the stronger of its two orders and the store of its success
// order.
//
// The comparison runs path by path where the machine's paths are separate
// (no loop, no paths merged at a join): each machine access is paired, in
// order, with the next Oak access of the same kind at the same cell, and
// must be at least as strong; an Oak access left unpaired on a path — a
// load forwarded from a register, the store of a compare-exchange that
// failed — must either not run on that path or ask no more than every
// machine access of its kind to its span provides there (pathOrdering).
// Elsewhere, and whenever the pairing fails, it is by span: every machine
// access of a span's cells against the strongest order any Oak operation
// asks of that span. Both are sound — whichever Oak operation a machine
// access implements, the access is strong enough for it — and the span
// rule is conservative: under it a body that reads one span's cells
// relaxed in one place and acquiring in another is not proven.

// orderDemand is what the Oak body's atomic operations ask of one span's
// cells: the strongest and the weakest order of its loads and of its
// stores (the weakest decides whether a weak machine access is definite).
type orderDemand struct {
	loads, stores      int
	loadMax, loadMin   int
	storeMax, storeMin int
}

// orderSupply is what the machine body's accesses of one span's cells
// provide: the weakest and the strongest form among its loads and stores.
type orderSupply struct {
	loads, stores      int
	loadMin, loadMax   int
	storeMin, storeMax int
}

// orderAccess is one access of a span's cells on a path. On the machine
// side level is the strength its instruction provides; on the Oak side it
// is the strength the atomic operation asks, and cond the condition under
// which the access runs (nil: wherever the body reaches it).
type orderAccess struct {
	store bool
	span  string
	index *term // 32-bit element index in the root span; nil when unknown
	level int
	cond  *term
}

// passedFence is an atomic fence the Oak lowering passed over: the
// outermost inlined call it was reached through (0 and "" for none) and
// the barrier it is.
type passedFence struct {
	call   int
	callee string
	key    string
}

// oakLoadDemand and oakStoreDemand read an order per the table.
func oakLoadDemand(order semir.MemoryOrder) int {
	switch order {
	case semir.MemoryOrderSeqCst:
		return 2
	case semir.MemoryOrderAcquire, semir.MemoryOrderAcqRel:
		return 1
	}
	return 0
}

func oakStoreDemand(order semir.MemoryOrder) int {
	switch order {
	case semir.MemoryOrderRelease, semir.MemoryOrderAcqRel, semir.MemoryOrderSeqCst:
		return 1
	}
	return 0
}

// atomicDemand is what one atomic builtin asks: whether it reads and
// writes the cell, and at which strength.
func atomicDemand(spec semir.AtomicBuiltinSpec) (reads bool, load int, writes bool, store int) {
	switch spec.Kind {
	case semir.AtomicBuiltinLoad:
		return true, oakLoadDemand(spec.Order), false, 0
	case semir.AtomicBuiltinStore:
		return false, 0, true, oakStoreDemand(spec.Order)
	case semir.AtomicBuiltinCompareExchange:
		load := oakLoadDemand(spec.Order)
		if failure := oakLoadDemand(spec.FailureOrder); failure > load {
			load = failure
		}
		return true, load, true, oakStoreDemand(spec.Order)
	case semir.AtomicBuiltinFence:
		return false, 0, false, 0
	}
	// Exchange and the fetch operations: a read and a write at one order.
	return true, oakLoadDemand(spec.Order), true, oakStoreDemand(spec.Order)
}

// anySpan names the demand of an atomic whose span the lowering could not
// name: it is asked of every span.
const anySpan = "*"

// noteAtomicDemand records what an atomic builtin asks of its span.
func (lo *oakLowering) noteAtomicDemand(spec semir.AtomicBuiltinSpec, call *ast.InvocationExpression) {
	reads, load, writes, store := atomicDemand(spec)
	if !reads && !writes {
		return
	}
	span := anySpan
	if len(call.Arguments) > 0 {
		if cell, isIndex := call.Arguments[0].(*ast.IndexExpression); isIndex && !cell.Dot {
			if ident, isIdent := cell.Left.(*ast.Identifier); isIdent {
				if _, isSpan := lo.spans[ident.Value]; isSpan {
					if _, shadowed := lo.locals[ident.Value]; !shadowed {
						span = lo.spanRoot(ident.Value)
					}
				}
			}
		}
	}
	if lo.orderDemands == nil {
		lo.orderDemands = map[string]*orderDemand{}
	}
	demand := lo.orderDemands[span]
	if demand == nil {
		demand = &orderDemand{}
		lo.orderDemands[span] = demand
	}
	if reads {
		if demand.loads == 0 || load < demand.loadMin {
			demand.loadMin = load
		}
		if load > demand.loadMax {
			demand.loadMax = load
		}
		demand.loads++
	}
	if writes {
		if demand.stores == 0 || store < demand.storeMin {
			demand.storeMin = store
		}
		if store > demand.storeMax {
			demand.storeMax = store
		}
		demand.stores++
	}
}

// accessStrength reads a memory instruction's ordering form: whether it
// really loads (an exclusive store's read of the cell is the model's, not
// the machine's), and the strength of its load and of its store.
func accessStrength(mnemonic string) (loads bool, load, store int) {
	if base, aq, rl, isRV := rv64AtomicSpelling(mnemonic); isRV {
		// The A extension's bits: aq acquires, aq with rl is the
		// sequentially consistent form, rl releases.
		if aq {
			load = 1
			if rl {
				load = 2
			}
		}
		if rl {
			store = 1
		}
		return !strings.HasPrefix(base, "sc."), load, store
	}
	switch {
	case strings.HasPrefix(mnemonic, "stlxr") || strings.HasPrefix(mnemonic, "stlxp"):
		return false, 0, 1
	case isExclusiveStore(mnemonic):
		return false, 0, 0
	case strings.HasPrefix(mnemonic, "ldaxr") || strings.HasPrefix(mnemonic, "ldaxp") || strings.HasPrefix(mnemonic, "ldar"):
		return true, 2, 0
	case strings.HasPrefix(mnemonic, "ldapr") || strings.HasPrefix(mnemonic, "ldapur"):
		return true, 1, 0
	case strings.HasPrefix(mnemonic, "stlr") || strings.HasPrefix(mnemonic, "stlur"):
		return false, 0, 1
	}
	if isAtomic(mnemonic) {
		order := strings.TrimPrefix(mnemonic, atomicBase(mnemonic))
		order = strings.TrimSuffix(strings.TrimSuffix(order, "b"), "h")
		switch order {
		case "a":
			return true, 2, 0
		case "l":
			return true, 0, 1
		case "al":
			return true, 2, 1
		}
	}
	return true, 0, 0
}

// noteLoadStrength records a machine load of a span's cells by the
// instruction being executed (accessMnemonic; none is the plain form):
// in the path's log, and in the body's totals by span.
func (x *pathExecutor) noteLoadStrength(state *symbolicState, span string, index *term) {
	loads, load, _ := accessStrength(x.accessMnemonic)
	if !loads {
		return
	}
	if state != nil && !x.concrete {
		state.orderLog = append(state.orderLog[:len(state.orderLog):len(state.orderLog)], orderAccess{span: span, index: index, level: load})
	}
	supply := x.orderSupplyOf(span)
	if supply.loads == 0 || load < supply.loadMin {
		supply.loadMin = load
	}
	if load > supply.loadMax {
		supply.loadMax = load
	}
	supply.loads++
}

// noteStoreStrength records a machine store to a span's cells.
func (x *pathExecutor) noteStoreStrength(state *symbolicState, span string, index *term, mnemonic string) {
	_, _, store := accessStrength(mnemonic)
	if state != nil && !x.concrete {
		state.orderLog = append(state.orderLog[:len(state.orderLog):len(state.orderLog)], orderAccess{store: true, span: span, index: index, level: store})
	}
	supply := x.orderSupplyOf(span)
	if supply.stores == 0 || store < supply.storeMin {
		supply.storeMin = store
	}
	if store > supply.storeMax {
		supply.storeMax = store
	}
	supply.stores++
}

// noteAtomicLoad records an atomic load's access for the path comparison:
// the cell is the one its lowering read, unknown when it read none.
func (lo *oakLowering) noteAtomicLoad(spec semir.AtomicBuiltinSpec, arg ast.Expression) {
	_, load, _, _ := atomicDemand(spec)
	access := orderAccess{span: anySpan, level: load, cond: lo.path}
	if cell, isIndex := arg.(*ast.IndexExpression); isIndex && !cell.Dot {
		if ident, isIdent := cell.Left.(*ast.Identifier); isIdent {
			if _, isSpan := lo.spans[ident.Value]; isSpan {
				if _, shadowed := lo.locals[ident.Value]; !shadowed {
					access.span = lo.spanRoot(ident.Value)
					// The cell is the last read the load's lowering made
					// through the span (its index's own reads come first).
					if lo.lastRead.span == access.span && lo.lastRead.index != nil {
						access.index = lo.lastRead.index
					}
				}
			}
		}
	}
	lo.orderLog = append(lo.orderLog, access)
}

// noteAtomicAccesses records the accesses of an atomic store,
// read-modify-write or compare-exchange at its evaluated place: the load
// under the path, the store under its guard (a compare-exchange stores
// where the cell held the expected value).
func (lo *oakLowering) noteAtomicAccesses(spec semir.AtomicBuiltinSpec, place atomicPlace, storeGuard *term) {
	reads, load, writes, store := atomicDemand(spec)
	if reads {
		lo.orderLog = append(lo.orderLog, orderAccess{span: place.root, index: place.index, level: load, cond: lo.path})
	}
	if writes {
		lo.orderLog = append(lo.orderLog, orderAccess{store: true, span: place.root, index: place.index, level: store, cond: storeGuard})
	}
}

// sameCell reports two index terms known to name one element: the same
// term, or linear forms that agree. Unknown is not the same: the access
// is then left unpaired, which only the span rule can discharge.
func sameCell(a, b *term) bool {
	if a == nil || b == nil {
		return false
	}
	a, b = truncate(a, 32), truncate(b, 32)
	if equalTerms(a, b) {
		return true
	}
	known, equal := linearFormsRelate(a.linearAt(32), b.linearAt(32))
	return known && equal
}

// pathOrdering decides one machine path's accesses against the Oak
// body's. Each machine access takes, in order, the next Oak access of its
// kind at its cell, and must be at least as strong as that access asks.
// An Oak access left unpaired must not run on this path (its condition is
// refuted under the path's), or must ask no more than every machine
// access of its kind to its span provides on the path. A machine access
// that pairs with nothing is held to the strongest order asked of its
// span. Reports whether the path is decided strong enough.
func pathOrdering(machine, oak []orderAccess, pathCond *term, widthOf func(string) int) bool {
	paired := make([]bool, len(oak))
	cursor := 0
	for _, m := range machine {
		match := -1
		for k := cursor; k < len(oak); k++ {
			if oak[k].store == m.store && oak[k].span == m.span && sameCell(oak[k].index, m.index) {
				match = k
				break
			}
		}
		if match < 0 {
			for _, o := range oak {
				if o.store == m.store && (o.span == m.span || o.span == anySpan) && o.level > m.level {
					return false
				}
			}
			continue
		}
		if m.level < oak[match].level {
			return false
		}
		paired[match] = true
		cursor = match + 1
	}
	premise := pathCond
	if premise == nil {
		premise = constTerm(1, 1)
	}
	for k, o := range oak {
		if paired[k] || o.level == 0 {
			continue
		}
		strongEnough := true
		for _, m := range machine {
			if m.store == o.store && (m.span == o.span || o.span == anySpan) && m.level < o.level {
				strongEnough = false
				break
			}
		}
		if strongEnough {
			continue
		}
		if o.cond == nil {
			return false
		}
		// Not run on this path: its condition is false wherever the path
		// is taken.
		if holds, decided := impliesEqual(truncate(premise, 1), truncate(o.cond, 1), constTerm(0, 1), widthOf); !decided || !holds {
			return false
		}
	}
	return true
}

func (x *pathExecutor) orderSupplyOf(span string) *orderSupply {
	if x.orderSupplies == nil {
		x.orderSupplies = map[string]*orderSupply{}
	}
	supply := x.orderSupplies[span]
	if supply == nil {
		supply = &orderSupply{}
		x.orderSupplies[span] = supply
	}
	return supply
}

// noteFenceSite records the fences a callee's summary passed over at the
// call being summarized: they are the callee's, reached by a real call.
func (x *pathExecutor) noteFenceSite(callee string, passed []passedFence) {
	if len(passed) == 0 {
		return
	}
	keys := make([]string, len(passed))
	for k, fence := range passed {
		keys[k] = fence.key
	}
	site := callee + ": " + strings.Join(keys, ", ")
	if x.fenceSites == nil {
		x.fenceSites = map[int]string{}
	}
	if previous, seen := x.fenceSites[x.callAt]; seen && previous != site {
		x.fenceConflict = true
	}
	x.fenceSites[x.callAt] = site
}

// fenceKey is the barrier an atomic fence is, "" for an order with none.
func fenceKey(order semir.MemoryOrder) string {
	switch order {
	case semir.MemoryOrderAcquire:
		return "dmb ishld"
	case semir.MemoryOrderRelease, semir.MemoryOrderAcqRel, semir.MemoryOrderSeqCst:
		return "dmb ish"
	}
	return ""
}

// atomicCellSpans names the function's span parameters of atomic cells:
// every Oak access of such a span is an explicit atomic operation (the
// type checker admits no other use of a cell).
func atomicCellSpans(sig *ast.FunctionStatement) map[string]bool {
	out := map[string]bool{}
	if sig == nil {
		return out
	}
	for _, param := range sig.Parameters {
		if param == nil || param.Name == nil {
			continue
		}
		if _, _, isSpan := spanShape(param.Type); isSpan && strings.Contains(typeText(param.Type), "Atomic[") {
			out[param.Name.Value] = true
		}
	}
	return out
}

// verifyOrdering holds a proven body to the ordering table and to its
// fences. decided reports that both were decided for this verdict (the
// gate of Verify refuses a proof of a body with ordered atomics or fences
// that never came through here).
//
// Fences: every fence the Oak lowering passed over must be one the machine
// reached by a real call to the same callee — the fence is then the
// callee's, whose own verdict carries it — the calls and their fences
// matching as multisets. A fence passed over anywhere else (under a
// conditional, in a loop, in a value, in a callee the machine inlined) was
// compared against nothing: the body is trusted.
//
// Ordering: path by path, then by span, as the file comment describes. A
// machine access weaker than the order its Oak operation asks is never
// proven. It
// is a mismatch when it is definite: the span holds atomic cells (so every
// Oak access is an atomic operation), every Oak access of that kind asks
// more than every machine access of that kind provides, and the lane has
// a table (AArch64). Otherwise the body is trusted.
func verifyOrdering(fn *Function, sig *ast.FunctionStatement, exec *pathExecutor, result Verdict) (verdict Verdict, decided bool) {
	if result.Kind != VerdictProven {
		return result, false
	}
	if exec == nil || exec.oakSide == nil {
		return result, false
	}
	side := exec.oakSide
	trusted := func(format string, args ...any) (Verdict, bool) {
		return verdictWithCallees(Verdict{
			Kind:    VerdictTrusted,
			Message: fmt.Sprintf("asm unit %s: not verified (%s) — trusted per docs/spec/94-assembler.md §5", fn.Name, fmt.Sprintf(format, args...)),
		}, result.Callees), false
	}
	mismatch := func(format string, args ...any) (Verdict, bool) {
		return verdictWithCallees(Verdict{
			Kind:    VerdictMismatch,
			Message: fmt.Sprintf("asm unit %s disagrees with its Oak body in the ordering of an atomic access: %s", fn.Name, fmt.Sprintf(format, args...)),
		}, result.Callees), false
	}

	// Fences the Oak lowering passed over.
	if len(side.passedFences) > 0 {
		if exec.fenceConflict {
			return trusted("an atomic fence reached through calls the machine body summarizes in more than one way")
		}
		calls := map[int][]string{}
		callees := map[int]string{}
		var order []int
		for _, fence := range side.passedFences {
			if fence.call == 0 || fence.callee == "" {
				return trusted("an atomic fence (%s) the Oak body reaches under a conditional, in a loop or in a value: the machine body is compared against no such barrier", fence.key)
			}
			if _, seen := calls[fence.call]; !seen {
				order = append(order, fence.call)
			}
			calls[fence.call] = append(calls[fence.call], fence.key)
			callees[fence.call] = fence.callee
		}
		var oak, machine []string
		for _, call := range order {
			oak = append(oak, callees[call]+": "+strings.Join(calls[call], ", "))
		}
		for _, site := range exec.fenceSites {
			machine = append(machine, site)
		}
		sort.Strings(oak)
		sort.Strings(machine)
		if strings.Join(oak, "\n") != strings.Join(machine, "\n") {
			return trusted("an atomic fence the Oak body reaches through a call (%s) that the machine body does not make as a call, the same number of times (%d call(s) with fences on the machine): the barrier is compared against nothing", strings.Join(oak, "; "), len(machine))
		}
	}

	if len(side.orderDemands) == 0 {
		return result, true // no atomic operation asks anything
	}
	// Ordering strength: path by path where the machine's paths are
	// separate, each against the Oak body's accesses in order. A verdict
	// decided with the paths merged at their joins has no separate paths:
	// the body is executed once more with every path run to its end.
	paths := exec
	if exec.orderMerged && len(exec.loops) == 0 && len(side.loops) == 0 {
		if _, separate, _, ok := executeBodyChunkJoiningWithMode(fn, sig, nil, exec.resultHalf, exec.resultChunk, false, exec.abstractAllPureCalls); ok && separate != nil {
			paths = separate
		}
	}
	if !paths.orderMerged && len(paths.loops) == 0 && len(side.loops) == 0 {
		decidedPaths := true
		for _, end := range paths.ends {
			if !end.ordered {
				continue
			}
			if !pathOrdering(end.order, side.orderLog, end.path.condition(), side.declaredWidth) {
				decidedPaths = false
				break
			}
		}
		if decidedPaths {
			return result, true
		}
	}
	if os.Getenv("OAK_VERIFY_TRACE") != "" {
		fmt.Fprintf(os.Stderr, "verify %s: ordering by span (paths merged=%v, machine loops=%d, oak loops=%d, ends=%d, oak accesses=%d)\n", fn.Name, paths.orderMerged, len(paths.loops), len(side.loops), len(paths.ends), len(side.orderLog))
	}
	// Otherwise span by span; this also says whether a weak access is
	// definite.
	cells := atomicCellSpans(sig)
	spans := make([]string, 0, len(exec.orderSupplies))
	for span := range exec.orderSupplies {
		spans = append(spans, span)
	}
	sort.Strings(spans)
	wild := side.orderDemands[anySpan]
	for _, span := range spans {
		supply := exec.orderSupplies[span]
		demand := side.orderDemands[span]
		loadMax, storeMax := 0, 0
		if demand != nil {
			loadMax, storeMax = demand.loadMax, demand.storeMax
		}
		if wild != nil {
			loadMax, storeMax = max(loadMax, wild.loadMax), max(storeMax, wild.storeMax)
		}
		definite := cells[span] && wild == nil && demand != nil && exec.arch != ArchRV64
		if supply.loads > 0 && supply.loadMin < loadMax {
			if definite && demand.loads > 0 && supply.loadMax < demand.loadMin {
				return mismatch("every atomic load of %s asks at least %s, and the machine body loads its cells with %s (docs/spec/65-machine-memory.md section 7a)", span, loadStrengthName(demand.loadMin), loadStrengthName(supply.loadMax))
			}
			return trusted("a load of %s's cells weaker (%s) than an order the Oak body asks of them (%s)", span, loadStrengthName(supply.loadMin), loadStrengthName(loadMax))
		}
		if supply.stores > 0 && supply.storeMin < storeMax {
			if definite && demand.stores > 0 && supply.storeMax < demand.storeMin {
				return mismatch("every atomic store to %s asks %s, and the machine body stores to its cells with %s (docs/spec/65-machine-memory.md section 7a)", span, storeStrengthName(demand.storeMin), storeStrengthName(supply.storeMax))
			}
			return trusted("a store to %s's cells weaker (%s) than an order the Oak body asks of them (%s)", span, storeStrengthName(supply.storeMin), storeStrengthName(storeMax))
		}
	}
	return result, true
}

func loadStrengthName(level int) string {
	switch level {
	case 2:
		return "an acquire load (ldar, ldaxr, an LSE `a` form)"
	case 1:
		return "an RCpc acquire load (ldapr)"
	}
	return "a plain load"
}

func storeStrengthName(level int) string {
	if level >= 1 {
		return "a release store (stlr, stlxr, an LSE `l` form)"
	}
	return "a plain store"
}

// reachesOrdering reports an Oak body that reaches an atomic fence, or an
// atomic operation whose order asks more than the plain form, itself or
// through the program functions it calls: a proof of such a body stands
// only if verifyOrdering decided it.
func reachesOrdering(node ast.Node, functions map[string]*ast.FunctionStatement) bool {
	if node == nil {
		return false
	}
	seen := map[*ast.FunctionStatement]bool{}
	found := false
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		if found {
			return
		}
		switch v.Kind() {
		case reflect.Interface, reflect.Pointer:
			if v.IsNil() {
				return
			}
			if call, isCall := v.Interface().(*ast.InvocationExpression); isCall {
				if ident, isIdent := call.Function.(*ast.Identifier); isIdent {
					if spec, isAtomic := semir.LookupAtomicBuiltin(ident.Value); isAtomic {
						_, load, _, store := atomicDemand(spec)
						if spec.Kind == semir.AtomicBuiltinFence || load > 0 || store > 0 {
							found = true
							return
						}
					}
					if callee, known := functions[ident.Value]; known && callee != nil && callee.Body != nil && !seen[callee] {
						seen[callee] = true
						walk(reflect.ValueOf(callee.Body))
					}
				}
			}
			walk(v.Elem())
		case reflect.Struct:
			for i := 0; i < v.NumField() && !found; i++ {
				if v.Type().Field(i).IsExported() {
					walk(v.Field(i))
				}
			}
		case reflect.Slice:
			for i := 0; i < v.Len() && !found; i++ {
				walk(v.Index(i))
			}
		}
	}
	walk(reflect.ValueOf(node))
	return found
}
