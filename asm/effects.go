package asm

import (
	"fmt"
	"math/bits"
	"os"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
)

// Memory effects through span parameters (docs/spec/94-assembler.md §9,
// the twenty-eighth increment). A function's stores through a span
// parameter are its observable effect besides the result and the package
// cells; the verdict compares them as it compares a result.
//
// Both sides keep, per span parameter, a write log: the stores made so
// far along the path, each an index term at 32 bits, a value term at the
// element width, and a guard (nil: unconditional) — the path condition
// the Oak side lowers under, or the fork condition the asm side's paths
// meet under when they rejoin. A read consults the log newest-first and
// falls through to the entry memory (the select or the element parameter),
// so a read after a write sees the write on both sides alike. The final
// memory of a span is compared at a fresh symbolic index — equal at every
// index is equal memories — through the same decision as a result:
// witnesses, the linear form, and the bit-level diagrams under the reads'
// functional consistency.
//
// The seam checker has already proven every store in bounds under a
// dominating length guard, so the verifier's only question is which
// element a store reaches and what it stores. A store inside a
// data-dependent loop body, into a by-reference record argument, of a
// register pair, or of a vector register is outside the subset and leaves
// the function trusted with the reason.

// spanWrite is one store to a span parameter along a path — or, with
// memory set, a loop memory marker: from here the span's contents are the
// unknown memory `loop<K>.<span>` (the span as some iteration of loop K
// sees it, and as the loop leaves it), whose element at an index is a
// select over that name. Both sides place the marker at the same loop,
// and the coupling proof shows the loops' iterations store alike
// (verifyLoops), so the two unknown memories are the same memory.
type spanWrite struct {
	index  *term  // 32-bit element index
	value  *term  // at the element width
	guard  *term  // 1-bit condition under which the store happens; nil: always
	memory string // a loop memory marker's name, "" for a store
}

// zeroMemory is the marker a zero-filled owned array's log starts with
// on both sides (declareLocal, the executor's setup): the memory is zero
// from there, whatever entry element memoryAt is handed, so every
// comparison, restore and witness evaluation sees the fill without
// knowing the span (docs/spec/94-assembler.md §9, large arrays).
const zeroMemory = "zero"

// loopMemoryName is the unknown memory of a span across loop K.
func loopMemoryName(loop int, span string) string { return fmt.Sprintf("loop%d.%s", loop, span) }

// appendMarker records that from here the span's contents are the loop's
// unknown memory.
func appendMarker(log map[string][]*spanWrite, span string, loop int) map[string][]*spanWrite {
	if log == nil {
		log = map[string][]*spanWrite{}
	}
	log[span] = append(log[span][:len(log[span]):len(log[span])], &spanWrite{memory: loopMemoryName(loop, span)})
	return log
}

// pathEffects is what a path through the asm body leaves behind besides
// its result: the package cells and the span memories it wrote.
type pathEffects struct {
	cells  map[string]*term
	writes map[string][]*spanWrite
	// trap is the 1-bit condition under which the machine path traps
	// (brk): nil when no path from here does. Value/effect equality is
	// checked where the machine does not trap (oakLowering.domainCondition).
	// Non-loop proofs separately justify that exclusion in verifyTrapDomain.
	trap *term
}

func (s *symbolicState) effects() *pathEffects {
	return &pathEffects{cells: s.globals, writes: s.writes}
}

// appendWrite records a store to span at index of value under guard.
func appendWrite(log map[string][]*spanWrite, span string, index, value, guard *term) map[string][]*spanWrite {
	if log == nil {
		log = map[string][]*spanWrite{}
	}
	log[span] = append(log[span][:len(log[span]):len(log[span])], &spanWrite{index: truncate(index, 32), value: value, guard: guard})
	return log
}

// appendPair64Writes is the staged final-state expansion of one offset-form
// 64-bit pair store: two unconditional logical writes at index and index+1 in
// operand order. It is intentionally not called by an instruction handler.
// Bounds, exact provenance, trap preservation, and sealed private/unpublished
// ordinary-memory authority must be checked before the verifier may use it;
// this helper by itself grants none of them.
func appendPair64Writes(log map[string][]*spanWrite, span string, index, first, second *term) map[string][]*spanWrite {
	index = truncate(index, 32)
	log = appendWrite(log, span, index, truncate(first, 64), nil)
	next := binaryTerm("add", index, constTerm(1, 32))
	return appendWrite(log, span, next, truncate(second, 64), nil)
}

// cloneWrites copies a write log for a forked path: the entries are
// shared (never mutated), the slices are not.
func cloneWrites(log map[string][]*spanWrite) map[string][]*spanWrite {
	if len(log) == 0 {
		return nil
	}
	out := make(map[string][]*spanWrite, len(log))
	for span, writes := range log {
		out[span] = writes[:len(writes):len(writes)]
	}
	return out
}

// A lowering reuses structural index bounds across reads of its write logs.
// Entries describe immutable terms and do not depend on the store, guard or
// span. Drop large maps between reads so a long lowering can release old DAGs.
type spanReader struct {
	bounds        map[*term]indexBounds
	recentIndexes [8]*term
	nextIndex     int
	predicates    map[storePredicateKey]*term
	// record keeps every read made through the reader, in order (loads):
	// the system-effect comparison places them among the events
	// (asm/system_effects.go). Past loadRecordLimit the record overflows
	// and decides nothing.
	record   bool
	loads    []spanLoad
	overflow bool
	// run is the verification the reader works for, found on its first
	// read (runKnown): its allowance for the conditionals the readers
	// build is charged here (spanReadWorkLimit).
	run      *ruleRun
	runKnown bool
}

// spanReadWorkLimit bounds the conditionals the span readers of one
// verification build. A read through a write log costs one conditional
// for each store it cannot rule out, so a body that reads a span n times
// behind n unresolved stores builds n^2 of them, each a term that stays
// reachable: the prover's own `ap_cert_refused` held 1.6 GB of them
// before any decision began. Past the limit the readers return the entry
// memory and Verify answers trusted (docs/spec/94-assembler.md, "Span
// read allowance"): the terms built after it are not the body's, and no
// verdict is drawn from them. The library's largest verification builds
// 24,006 (float_format_digits), its largest proof 304. A variable only so
// that a test can lower it.
var spanReadWorkLimit int64 = 1 << 21

// charge counts n conditionals against the verification's allowance and
// reports whether the reader may go on.
func (reader *spanReader) charge(n int64) bool {
	if !reader.runKnown {
		reader.run, reader.runKnown = currentRuleRun(), true
	}
	if reader.run == nil {
		return true // outside a verification: a test's reader
	}
	reader.run.spanReadWork += n
	if reader.run.spanReadWork > spanReadWorkLimit {
		reader.run.spanReadExhausted = true
	}
	return !reader.run.spanReadExhausted
}

// spanLoad is one read of a span's memory: the index and the entry
// element the read falls through to, which names the span and the cell.
type spanLoad struct {
	index, base *term
}

const loadRecordLimit = 1 << 14

const maxRetainedSpanEntries = 32 * 1024

// Two loads at the same index test the same store predicates even when
// their write logs, entry memories and returned values differ.
type storePredicateKey struct{ read, write, guard *term }

func (reader *spanReader) canonicalReadIndex(index *term) *term {
	for _, previous := range reader.recentIndexes {
		budget := sameTermBudget
		if sameTerm(index, previous, &budget) {
			return previous
		}
	}
	reader.recentIndexes[reader.nextIndex] = index
	reader.nextIndex = (reader.nextIndex + 1) % len(reader.recentIndexes)
	return index
}

// When the addresses might alias, the store applies precisely when its
// guard holds and the indices are equal. Only the predicate is reusable.
func (reader *spanReader) storePredicate(index, sharedIndex, writeIndex, guard *term) *term {
	key := storePredicateKey{sharedIndex, writeIndex, guard}
	if sharedIndex != nil {
		if hit := reader.predicates[key]; hit != nil {
			return hit
		}
	}
	hit := truncate(cmpTerm("eq", index, writeIndex), 1)
	if guard != nil {
		hit = binaryTerm("and", truncate(guard, 1), hit)
	}
	if sharedIndex != nil {
		reader.predicates[key] = hit
	}
	return hit
}

func memoryAt(log []*spanWrite, index, base *term) *term {
	var reader spanReader
	return reader.memoryAt(log, index, base)
}

// memoryAt is the element of span at index after the writes in log, over
// the entry memory base: the newest write whose guard holds at an equal
// index, else the next older, else the entry value. A constant index
// against a constant write index folds, so straight-line code at literal
// indices costs no conditional.
func (reader *spanReader) memoryAt(log []*spanWrite, index, base *term) *term {
	if reader.record {
		if len(reader.loads) >= loadRecordLimit {
			reader.overflow = true
		} else {
			reader.loads = append(reader.loads, spanLoad{index: index, base: base})
		}
	}
	if len(log) == 0 {
		return base
	}
	if !reader.charge(0) {
		return base
	}
	value := base
	index = truncate(index, 32)
	// Short logs already fold cheaply. Long logs build a conditional for
	// each unresolved store and frequently revisit the same read addresses.
	var sharedIndex *term
	if len(log) >= 32 {
		sharedIndex = reader.canonicalReadIndex(index)
		if reader.predicates == nil || len(reader.predicates) >= maxRetainedSpanEntries {
			reader.predicates = make(map[storePredicateKey]*term)
		}
	}
	memo, seen := map[*term]*linearForm{}, map[*term]bool{}
	var form *linearForm
	if len(log) > 0 {
		form = index.linearAtMemo(32, memo, seen)
	}
	type relation struct{ known, equal bool }
	relations := map[*term]relation{}
	if len(reader.bounds) > maxRetainedSpanEntries {
		reader.bounds = nil
	}
	var readBounds indexBounds
	boundsReady := false
	relate := func(other *term) (bool, bool) {
		if r, ok := relations[other]; ok {
			return r.known, r.equal
		}
		known, equal := false, false
		if index.kind == termConst && other.kind == termConst {
			known, equal = true, index.value&mask(32) == other.value&mask(32)
		} else if form != nil {
			known, equal = linearFormsRelate(form, other.linearAtMemo(32, memo, seen))
		}
		if !known {
			if !boundsReady {
				if reader.bounds == nil {
					reader.bounds = make(map[*term]indexBounds)
				}
				readBounds, boundsReady = boundsAt(index, 32, reader.bounds), true
			}
			// The full word cannot be disjoint from any nonempty interval.
			// Avoid walking every write's DAG for an unbounded read.
			if (readBounds.lo != 0 || readBounds.hi != mask(32)) && readBounds.disjoint(boundsAt(other, 32, reader.bounds)) {
				known, equal = true, false
			}
		}
		if !known && boundedIndexSumsDisjoint(index, other, 32, reader.bounds) {
			known, equal = true, false
		}
		relations[other] = relation{known, equal}
		return known, equal
	}
	start := 0
	for i := len(log) - 1; i >= 0; i-- {
		w := log[i]
		if w.memory == zeroMemory || (w.memory != "" && w.guard == nil) {
			start = i
			break
		}
		if w.memory == "" && w.guard == nil {
			if known, equal := relate(w.index); known && equal {
				start = i
				break
			}
		}
	}
	built := int64(0)
	defer func() { reader.charge(built) }()
	applyStore := func(value *term, w *spanWrite, guard *term) *term {
		// Two indices in linear normal form over the same unknowns are
		// equal or unequal by their constants alone — the arena's
		// `base + k` addressing — which spares the diagrams an equality
		// over the index bits for every write met by a read.
		known, equal := relate(w.index)
		if known && !equal {
			return value
		}
		var hit *term
		if !known {
			hit = reader.storePredicate(index, sharedIndex, w.index, guard)
		} else if guard != nil {
			hit = truncate(guard, 1)
		}
		if hit == nil {
			return w.value
		}
		built++
		return iteTerm(hit, w.value, value)
	}
	for i := start; i < len(log); {
		w := log[i]
		i++
		if w.memory == zeroMemory {
			value = constTerm(0, base.width) // a zero-filled array: zero from here
			continue
		}
		if w.memory != "" {
			// A loop memory marker: the element is the unknown memory's,
			// under the marker's guard when it has one (an inner loop
			// reached on some of the enclosing body's paths).
			at := selectTerm(w.memory, index, base.width)
			if w.guard != nil {
				at = iteTerm(truncate(w.guard, 1), at, value)
			}
			value = at
			continue
		}
		// All consecutive stores under the same condition are visible
		// together. Fold the address tests in order, then guard the group.
		end := i
		if w.guard != nil {
			for end < len(log) && log[end].memory == "" && log[end].guard == w.guard {
				end++
			}
		}
		if end == i {
			value = applyStore(value, w, w.guard)
			continue
		}
		taken := applyStore(value, w, nil)
		for _, next := range log[i:end] {
			taken = applyStore(taken, next, nil)
		}
		value = iteTerm(truncate(w.guard, 1), taken, value)
		i = end
	}
	return value
}

// indexRelation decides, syntactically, whether an index (in linear normal
// form at 32 bits, nil when it has none) equals another: both linear over
// the same unknowns with the same coefficients, they are equal exactly
// when their constants agree, modulo 2^32; otherwise unknown.
func indexRelation(form *linearForm, other *term) (known, equal bool) {
	if form == nil {
		return false, false
	}
	return linearFormsRelate(form, other.linearAt(form.width))
}

// Linear indices are congruences modulo 2^width, including overflow. After
// cancelling common coefficients, every variable contribution is divisible
// by 2^shift. Distinct constant residues prove disjointness without blasting
// a word equality. No assumptions about arena regions or bounds are added.
func linearFormsRelate(a, b *linearForm) (known, equal bool) {
	if a == nil || b == nil || a.width != b.width || a.width < 1 || a.width > 64 {
		return false, false
	}
	m := mask(a.width)
	shift := a.width
	for name, c := range a.coeffs {
		shift = min(shift, bits.TrailingZeros64((c-b.coeffs[name])&m))
	}
	for name, c := range b.coeffs {
		if _, exists := a.coeffs[name]; !exists {
			shift = min(shift, bits.TrailingZeros64(c&m))
		}
	}
	delta := (a.constant - b.constant) & m
	if delta&mask(shift) != 0 {
		return true, false
	}
	if shift == a.width {
		return true, true
	}
	return false, false
}

// guardWrites conjoins cond onto the guard of every write in the slice.
func guardWrites(writes []*spanWrite, cond *term) []*spanWrite {
	out := make([]*spanWrite, 0, len(writes))
	for _, w := range writes {
		guard := cond
		if w.guard != nil {
			guard = conjoin(truncate(w.guard, 1), cond)
		}
		out = append(out, &spanWrite{index: w.index, value: w.value, guard: guard, memory: w.memory})
	}
	return out
}

// sameWrite reports two writes that are the same store: one entry, or
// the same index, value and guard as terms — a store both paths make
// after they meet again, built afresh on each (`w[at + 1] = 0` after a
// conditional), whose terms denote the same values on either path.
func sameWrite(a, b *spanWrite) bool {
	if a == b {
		return true
	}
	if a.memory != b.memory || (a.guard == nil) != (b.guard == nil) {
		return false
	}
	if a.guard != nil && !equalTerms(a.guard, b.guard) {
		return false
	}
	return equalTerms(a.index, b.index) && equalTerms(a.value, b.value)
}

// mergeWrites joins the write logs of a fork's two paths: the writes both
// made before the fork (the shared prefix) stay as they are, the taken
// path's own writes run under cond and the fall-through path's under its
// negation, and the writes both made after they met again (the common
// suffix, sameWrite) follow once, unguarded by the fork. The two
// remainders are exclusive, so their order in the merged log is
// immaterial; the suffix's stores come after either remainder on both
// paths, so they come after both in the merged log. Without the suffix a
// store past a conditional is logged once per path and the log doubles
// at every conditional (the prover's `protocol_line_done`: nine writes to
// the Oak side's five after one push, twenty-seven to eight after two).
func mergeWrites(cond *term, taken, fallThrough map[string][]*spanWrite) map[string][]*spanWrite {
	if len(taken) == 0 && len(fallThrough) == 0 {
		return nil
	}
	cond = truncate(cond, 1)
	merged := map[string][]*spanWrite{}
	for span := range taken {
		merged[span] = nil
	}
	for span := range fallThrough {
		merged[span] = nil
	}
	for span := range merged {
		t, f := taken[span], fallThrough[span]
		shared := 0
		for shared < len(t) && shared < len(f) && t[shared] == f[shared] {
			shared++
		}
		suffix := 0
		for shared+suffix < len(t) && shared+suffix < len(f) && sameWrite(t[len(t)-1-suffix], f[len(f)-1-suffix]) {
			suffix++
		}
		log := append([]*spanWrite{}, t[:shared]...)
		log = append(log, guardWrites(t[shared:len(t)-suffix], cond)...)
		log = append(log, guardWrites(f[shared:len(f)-suffix], notTerm(cond))...)
		log = append(log, t[len(t)-suffix:]...)
		merged[span] = log
	}
	return merged
}

// mergeEffects joins the effects of a fork's two paths.
func (x *pathExecutor) mergeEffects(cond *term, taken, fallThrough *pathEffects) *pathEffects {
	var takenCells, fallCells map[string]*term
	var takenWrites, fallWrites map[string][]*spanWrite
	if taken != nil {
		takenCells, takenWrites = taken.cells, taken.writes
	}
	if fallThrough != nil {
		fallCells, fallWrites = fallThrough.cells, fallThrough.writes
	}
	return &pathEffects{cells: x.mergeCells(cond, takenCells, fallCells), writes: mergeWrites(cond, takenWrites, fallWrites), trap: mergeTrap(cond, taken, fallThrough)}
}

// mergeTrap is the trap condition of a fork: the taken side's under cond,
// the fall-through's otherwise; nil when neither side traps.
func mergeTrap(cond *term, taken, fallThrough *pathEffects) *term {
	var takenTrap, fallTrap *term
	if taken != nil {
		takenTrap = taken.trap
	}
	if fallThrough != nil {
		fallTrap = fallThrough.trap
	}
	if takenTrap == nil && fallTrap == nil {
		return nil
	}
	if takenTrap == nil {
		takenTrap = constTerm(0, 1)
	}
	if fallTrap == nil {
		fallTrap = constTerm(0, 1)
	}
	return iteTerm(truncate(cond, 1), takenTrap, fallTrap)
}

// withTrap is effects with the trap condition set: the surviving side of a
// fork whose other side trapped keeps its cells and writes and records
// where the machine trapped.
func withTrap(effects *pathEffects, trap *term) *pathEffects {
	if effects == nil {
		return &pathEffects{trap: trap}
	}
	out := *effects
	out.trap = trap
	return &out
}

// elementIn is the span element at an index term as the path sees it:
// the newest store on the path at that index, else the entry memory
// (element), which in a concrete run is the witness memory's value.
func (x *pathExecutor) elementIn(state *symbolicState, span string, index *term, width int) *term {
	x.noteLoadStrength(state, span, index) // by the instruction being executed (asm/ordering.go)
	return x.noteRead(span, len(state.writes[span]), index, x.spanReader.memoryAt(state.writes[span], index, x.element(span, index, width)))
}

// spanStore executes a store through a span parameter's base: the
// element at the address takes the stored register's value at the element
// width. Reports whether the instruction was a store through a span.
func (x *pathExecutor) spanStore(instr Instruction, state *symbolicState) (handled bool, reason string, ok bool) {
	if !isStoreMnemonic(instr.Mnemonic) || len(instr.Operands) < 2 {
		return false, "", false
	}
	mem, isMem := instr.Operands[len(instr.Operands)-1].(Memory)
	if !isMem || mem.Base.Class != ClassX {
		return false, "", false
	}
	base, bound := state.regs[mem.Base.Num]
	if !bound {
		return false, "", false
	}
	if handled, reason, ok := x.recordSpanStore(instr, mem, base, state); handled {
		return true, reason, ok
	}
	param, baseOffset, isSpan := spanBaseOf(base)
	var index *term
	if isSpan {
		if _, isRecord := x.records[param]; isRecord {
			return true, "a store into a record argument", false
		}
	} else {
		var offset int64
		var shift int
		name, off, idx, sh, isElement := elementBaseOf(base)
		if !isElement {
			return false, "", false
		}
		param, offset, index, shift = name, off, idx, sh
		elem := x.spans[param]
		if derived, at, isDerived := spanAddressOf(base, elem); isDerived && elem > 0 {
			// A derived span's base (asm/derived_spans.go): the root's
			// index is the sum, a scaled index in the addressing mode added.
			param, index, offset, shift = derived, at, 0, log2(elem)
			if mem.Index != nil {
				if int64(1)<<uint(mem.Shift) != elem {
					return true, "an indexed store whose scale is not the element size", false
				}
				further, ok := state.read(*mem.Index)
				if !ok {
					return true, "unbound register read", false
				}
				index = addIndex(index, truncate(further, 32))
				mem.Index = nil
			}
			if index == nil {
				index = constTerm(0, 32)
			}
		}
		if elem == 0 || int64(1)<<uint(shift) != elem || offset%elem != 0 {
			return true, "a store through an element address not aligned to an element", false
		}
		baseOffset = offset
	}
	elem, known := x.spans[param]
	if !known || elem == 0 {
		return false, "", false
	}
	if len(instr.Operands) != 2 {
		return true, "a pair store to a span", false
	}
	src, isReg := instr.Operands[0].(Register)
	if !isReg {
		return true, "a store to a span from an operand that is not a register", false
	}
	// A vector register's store (`str qN` / `str dN`) writes its bytes as
	// whole elements: one write per lane, at consecutive indices — the
	// native lowering's `simd.store` (nativegen/simd.go), the Oak side's
	// simdStore (asm/verify_simd.go). A scalar float's store (`str sN`,
	// `str dN`, `str hN`) is the one-lane case: the register's low lane at
	// the element's width — `ys[i] = x` over `[*]f32` (nativegen's float
	// span store), decided up to the IEEE operations like every float
	// value (docs/spec/94-assembler.md §8).
	vector := src.Class == ClassV
	if vector && (src.Lane >= 0 || instr.Mnemonic != "str" || (src.VecBytes() != 16 && src.VecBytes() != 8 && src.VecBytes() != 4 && src.VecBytes() != 2)) {
		return true, "a vector-register store to a span through the " + src.Vec + " view", false
	}
	if mem.Mode != MemOffset {
		return true, "a span base moved by pre/post-index", false
	}
	if vector {
		if int64(src.VecBytes())%elem != 0 {
			return true, fmt.Sprintf("a %d-byte vector store over %d-byte elements", src.VecBytes(), elem), false
		}
	} else if size := memorySize(instr.Mnemonic, src.Class); size != elem {
		return true, fmt.Sprintf("a %d-byte store over %d-byte elements", size, elem), false
	}
	if baseOffset%elem != 0 || mem.Offset%elem != 0 {
		return true, "a store not aligned to an element", false
	}
	extra := baseOffset/elem + mem.Offset/elem
	switch {
	case index != nil:
		// An element address in the base (add xE, xB, wI, uxtw #s).
		if mem.Index != nil {
			return true, "an indexed store through an element address", false
		}
		index = truncate(index, 32)
	case mem.Index != nil:
		// [base, wI, uxtw #s]: element wI.
		if int64(1)<<uint(mem.Shift) != elem {
			return true, "an indexed store whose scale is not the element size", false
		}
		idx, okIndex := state.read(*mem.Index)
		if !okIndex {
			return true, "unbound register read", false
		}
		index = truncate(idx, 32)
	default:
		if mem.Offset < 0 {
			return true, "a store below the span base", false
		}
		index = constTerm(0, 32)
	}
	if extra != 0 {
		index = binaryTerm("add", index, constTerm(uint64(extra), 32))
	}
	if vector {
		value, okVec := state.readVec(src.Num)
		if !okVec {
			return true, "unbound vector register read", false
		}
		bits := int(elem) * 8
		lanes := value.lanesAt(bits)[:int64(src.VecBytes())/elem]
		for k, lane := range lanes {
			at := index
			if k > 0 {
				at = binaryTerm("add", index, constTerm(uint64(k), 32))
			}
			state.writes = appendWrite(state.writes, param, at, truncate(lane, bits), nil)
		}
		x.noteStoreStrength(state, param, index, instr.Mnemonic)
		return true, "", true
	}
	value, okValue := state.read(src)
	if !okValue {
		return true, "unbound register read", false
	}
	state.writes = appendWrite(state.writes, param, index, truncate(value, int(elem)*8), nil)
	x.noteStoreStrength(state, param, index, instr.Mnemonic)
	return true, "", true
}

// --- the Oak side ---------------------------------------------------------

// spanAssignment recognizes `v[e] = value` over a span parameter.
func (lo *oakLowering) spanAssignment(s *ast.IndexAssignmentStatement) (name string, contract spanContract, ok bool) {
	if s.Target == nil || s.Target.Dot {
		return "", spanContract{}, false
	}
	ident, isIdent := s.Target.Left.(*ast.Identifier)
	if !isIdent {
		return "", spanContract{}, false
	}
	if _, shadowed := lo.locals[ident.Value]; shadowed {
		return "", spanContract{}, false
	}
	contract, isSpan := lo.spans[ident.Value]
	return ident.Value, contract, isSpan
}

// assignSpanElement lowers `v[e] = value` over a span parameter as a write
// to the span's log under the path condition. The bound is the checker's
// (the store is dominated by a length guard); the verifier records which
// element takes which value.
func (lo *oakLowering) assignSpanElement(name string, contract spanContract, s *ast.IndexAssignmentStatement) (string, bool) {
	index, reason, ok := lo.rawElementIndex(s.Target.Index)
	if !ok {
		return reason, false
	}
	value, reason, ok := lo.lower(s.Value, contract.elemWidth)
	if !ok {
		return reason, false
	}
	index = lo.narrowElementIndex(index)
	root := lo.spanRoot(name)
	if lo.concrete != nil || lo.trapDomainTracked {
		// Past the span's own length: Oak traps on this input (noted by
		// the witness run under the path).
		lo.addTrap(cmpTerm("hs", index, lo.witnessBound(name)))
		if lo.witnessTrapped {
			return fmt.Sprintf("an index past len(%s) on this input", name), false
		}
	}
	index = lo.spanIndex(name, index) // a derived span: start + i in the root
	lo.writes = appendWrite(lo.writes, root, index, truncate(value, contract.elemWidth), lo.path)
	return "", true
}

// isSpanLength reports a term that is the caller's span length: the
// parameter `len(v)` in a symbolic run, its concrete value in a witness
// run (where the length register holds the input's constant).
func (x *pathExecutor) isSpanLength(length *term, span string) bool {
	if x.concrete {
		value, known := x.env[spanLenName(span)]
		return known && length.kind == termConst && length.value&mask(32) == value&mask(32)
	}
	return isParamNamed(length, spanLenName(span))
}

// isParamNamed reports a term that is the parameter name at any width:
// the node itself, or its zero-extension by a mask (the width adapters
// copy a parameter node at the use width).
func isParamNamed(t *term, name string) bool {
	switch t.kind {
	case termParam:
		return t.name == name
	case termBinary:
		return t.op == "and" && t.right.kind == termConst && isParamNamed(t.left, name)
	}
	return false
}

// --- the decision ----------------------------------------------------------

// spanIndexName is the fresh index at which a span's final memories are
// compared: `v[?]` reads as "an element of v".
func spanIndexName(span string) string { return span + "[?]" }

// decideSpans decides, for every span parameter either side stores
// through, that the two sides leave the same memory: the final element at
// a fresh symbolic index, over the entry memory, is compared as a result
// is. A side that never stores through a span leaves its entry memory.
// result is the proven verdict so far (the result, the cells) when there
// is one; the proof's message names the spans.
func decideSpans(fn *Function, lowering *oakLowering, exec *pathExecutor, result *Verdict) Verdict {
	names := map[string]bool{}
	for name := range exec.writes {
		names[name] = true
	}
	for name := range lowering.writes {
		names[name] = true
	}
	if len(names) == 0 {
		if result != nil {
			return *result
		}
		return Verdict{Kind: VerdictTrusted, Message: fmt.Sprintf("asm unit %s: not verified (no integer result) — trusted per docs/spec/94-assembler.md §5", fn.Name)}
	}
	sorted := make([]string, 0, len(names))
	for name := range names {
		sorted = append(sorted, name)
	}
	sort.Strings(sorted)
	for _, name := range sorted {
		if exec.localSpans[name] || lowering.localSpans[name] {
			// The body's own large array: no caller observes its final
			// memory; its reads on either side went through the one model.
			continue
		}
		width, isSpan := lowering.spanMemoryWidth(name)
		if !isSpan {
			return Verdict{Kind: VerdictTrusted, Message: fmt.Sprintf("asm unit %s: not verified (a store through %s, which the Oak signature does not declare as a span) — trusted per docs/spec/94-assembler.md §5", fn.Name, name)}
		}
		if _, isScalar := lowering.spans[name]; isScalar {
			if elem := exec.spans[name]; int(elem)*8 != width {
				return Verdict{Kind: VerdictTrusted, Message: fmt.Sprintf("asm unit %s: not verified (the span %s has %d-byte elements in the contract and %d-bit ones in the Oak signature) — trusted per docs/spec/94-assembler.md §5", fn.Name, name, elem, width)}
			}
		}
		lowering.fresh[spanIndexName(name)] = 32
		at := paramTerm(spanIndexName(name), 32)
		entry := selectTerm(name, at, width)
		// Two logs of the same unconditional writes at the same indices in
		// the same order leave the same memory exactly when each pair of
		// values agrees: a vector store's sixteen lanes decide as sixteen
		// small equalities rather than one sixteen-way conditional at a
		// symbolic index (Oak.Simd.store_lane). Otherwise the memories are
		// compared at the fresh index.
		// The fast path only proves: a pair that fails to prove — values
		// that differ where a later write overrides them, or writes under
		// complementary guards logged in opposite orders — leaves the
		// decision to the memories themselves, never refutes on its own.
		pairs, misaligned := alignedWrites(exec.writes[name], lowering.writes[name], width)
		if misaligned == "" {
			decided := true
			oakReads := oakReadsByPrefix(lowering.reads)
			aligned := map[*term]*term{}
			for k, pair := range pairs {
				// The pairs decide in log order, so every write before this
				// pair's is proven when it is decided: the machine's reads
				// over those prefixes are the Oak side's (alignReads).
				pair.asm = alignReads(pair.asm, exec.reads, oakReads, lowering.reads, pair.write, aligned)
				if verdict := decideEqual(fn, lowering, pair.asm, pair.oak, pair.width, ""); verdict.Kind != VerdictProven {
					if os.Getenv("OAK_VERIFY_TRACE") != "" {
						fmt.Fprintf(os.Stderr, "verify %s: the aligned writes of %s: pair %d of %d not proven (%s)\n  asm: %s\n  oak: %s\n", fn.Name, name, k, len(pairs), verdict.Message, pair.asm, pair.oak)
					}
					decided = false
					break
				}
			}
			if decided {
				continue
			}
		} else if os.Getenv("OAK_VERIFY_TRACE") != "" {
			fmt.Fprintf(os.Stderr, "verify %s: the writes of %s do not align: %s\n", fn.Name, name, misaligned)
		}
		if exec.deferMemory && exec.joins == nil && len(exec.writes[name]) != len(lowering.writes[name]) {
			// The logs differ in length with every path run to its end: a
			// store past a conditional logged once per path (mergeWrites).
			// The memory decision at a symbolic index over such a log
			// exhausts the diagrams for seconds and proves nothing the run
			// merging at the joins (verifyChunk) would not prove faster;
			// it is left to deferredSpans, for after that run.
			exec.deferredSpans = func() Verdict {
				exec.deferMemory = false
				return decideSpans(fn, lowering, exec, result)
			}
			return Verdict{Kind: VerdictWitnessed, Message: fmt.Sprintf("asm unit %s (the span %s): agrees with its Oak body on every witness input (evidence, not proof: the write logs differ in length, %d and %d, with every path run to its end)", fn.Name, name, len(exec.writes[name]), len(lowering.writes[name]))}
		}
		// The loop verifier's pointwise theorem also applies to straight-line
		// effects. It can prove equal masked indices and modular narrow values
		// that are not one linear form, without constructing the nested
		// fresh-index memory expression. Failure proves nothing and retains the
		// whole-memory decision below as the fallback.
		pointwise := func(premise *term) bool {
			budget := &nodeBudget{remaining: loopProofNodeBudget}
			implies := func(premise, a, b *term) (bool, bool) {
				return impliesEqualWithin(premise, a, b, lowering.declaredWidth, budget)
			}
			return writeLogsEqualUnder(lowering.writes[name], exec.writes[name], premise, implies)
		}
		// A proof without the function domain is stronger and often much
		// cheaper: trap/path formulas unrelated to the write cannot dominate
		// the guard decision. Failure consumes only this attempt's budget.
		if pointwise(constTerm(1, 1)) {
			continue
		}
		premise := lowering.domainCondition()
		if premise != nil && pointwise(premise) {
			continue
		}
		asmMemory := memoryAt(exec.writes[name], at, entry)
		oakMemory := memoryAt(lowering.writes[name], at, entry)
		verdict := decideEqual(fn, lowering, asmMemory, oakMemory, width, "")
		if verdict.Kind != VerdictProven {
			verdict.Message = strings.Replace(verdict.Message, "asm unit "+fn.Name, fmt.Sprintf("asm unit %s (the span %s)", fn.Name, name), 1)
			return verdict
		}
	}
	spans := "the span memory it writes (" + strings.Join(sorted, ", ") + ")"
	if result != nil {
		return Verdict{Kind: VerdictProven, Message: result.Message + " and " + spans}
	}
	return Verdict{Kind: VerdictProven, Message: fmt.Sprintf("asm unit %s: proven equal to its Oak body in %s", fn.Name, spans)}
}

// writePair is one equality the aligned fast path decides: two values at
// the element width, two indices at 32 bits, or two guards at one bit;
// write is the log position it belongs to.
type writePair struct {
	asm, oak *term
	width    int
	write    int
}

// spanRead is a read of a span's memory through the write log (memoryAt):
// the span, the log's length when read — the prefix the value is over —
// and the index. Each side notes its reads (pathExecutor.noteRead,
// oakLowering.noteRead) so that alignReads can share them.
type spanRead struct {
	span  string
	depth int
	index *term
}

// readKey names the reads over one prefix of one span's log.
type readKey struct {
	span  string
	depth int
}

// noteRead records t as the read of span at index over the log's first
// depth writes; a read that folded to the entry element or a constant
// needs no note.
func noteRead(table map[*term]spanRead, span string, depth int, index, t *term) {
	if t.kind == termConst || t.kind == termParam || t.kind == termSelect {
		return
	}
	table[t] = spanRead{span: span, depth: depth, index: index}
}

func (x *pathExecutor) noteRead(span string, depth int, index, t *term) *term {
	if x.concrete {
		return t
	}
	if x.reads == nil {
		x.reads = map[*term]spanRead{}
	}
	noteRead(x.reads, span, depth, index, t)
	return t
}

func (lo *oakLowering) noteRead(span string, depth int, index, t *term) *term {
	lo.lastRead = spanRead{span: span, depth: depth, index: index} // the cell an atomic load names (asm/ordering.go)
	if lo.concrete != nil {
		return t
	}
	if lo.reads == nil {
		lo.reads = map[*term]spanRead{}
	}
	noteRead(lo.reads, span, depth, index, t)
	return t
}

// oakReadsByPrefix indexes the Oak side's reads by span and depth.
func oakReadsByPrefix(reads map[*term]spanRead) map[readKey][]*term {
	out := map[readKey][]*term{}
	for node, r := range reads {
		out[readKey{r.span, r.depth}] = append(out[readKey{r.span, r.depth}], node)
	}
	return out
}

// alignReads rewrites the machine side's term for the aligned fast path:
// a read of a span over a prefix of the log that alignment has proven —
// every write before position upto equal on the two sides in guard, index
// and value — is the same value as the Oak side's read of that span over
// the same prefix at an equal index, so the machine's read node becomes
// the Oak node. The two sides then meet in the reads through the log, and
// a pair whose operands are such reads (the stack pointer of an
// accumulator in the same span, read back after each push) decides by
// its structure where the memory's conditional chains over address sums
// exhausted the diagrams. Indices are compared aligned themselves, in
// linear form or as terms.
func alignReads(t *term, asmReads map[*term]spanRead, oakReads map[readKey][]*term, oakTable map[*term]spanRead, upto int, memo map[*term]*term) *term {
	if t == nil {
		return nil
	}
	if done, seen := memo[t]; seen {
		return done
	}
	out := t
	if r, isRead := asmReads[t]; isRead && r.depth <= upto {
		index := alignReads(r.index, asmReads, oakReads, oakTable, upto, memo)
		form := index.linearAt(32)
		for _, cand := range oakReads[readKey{r.span, r.depth}] {
			if cand.width != t.width {
				continue
			}
			candIndex := oakTable[cand].index
			if known, equal := indexRelation(form, candIndex); (known && equal) || (!known && equalTerms(index, candIndex)) {
				out = cand
				break
			}
		}
	}
	if out == t {
		cond := alignReads(t.cond, asmReads, oakReads, oakTable, upto, memo)
		left := alignReads(t.left, asmReads, oakReads, oakTable, upto, memo)
		right := alignReads(t.right, asmReads, oakReads, oakTable, upto, memo)
		args, argsChanged := rewriteTermArgs(t.args, func(arg *term) *term {
			return alignReads(arg, asmReads, oakReads, oakTable, upto, memo)
		})
		if cond != t.cond || left != t.left || right != t.right || argsChanged {
			copied := t.copyForRewrite()
			copied.cond, copied.left, copied.right = cond, left, right
			copied.args = args
			out = &copied
		}
	}
	memo[t] = out
	return out
}

// alignedWrites pairs the values of two write logs that are the same
// sequence of writes at the same indices (each index pair equal in linear
// normal form, or a pair to decide when the forms cannot relate them):
// the values, and — for writes guarded on both sides, as a store under a
// conditional is — the guards, decided as one-bit terms.
// The reason is empty when aligned, otherwise why not: the logs differ in
// length, a write is guarded on one side only, or an index pair is not
// known equal.
func alignedWrites(asm, oak []*spanWrite, width int) ([]writePair, string) {
	if len(asm) == 0 || len(asm) != len(oak) {
		return nil, fmt.Sprintf("%d writes on the asm side and %d on the Oak side", len(asm), len(oak))
	}
	var pairs []writePair
	for i := range asm {
		if (asm[i].guard == nil) != (oak[i].guard == nil) {
			return nil, fmt.Sprintf("write %d is guarded on one side only", i)
		}
		if asm[i].memory != "" || oak[i].memory != "" {
			return nil, fmt.Sprintf("write %d is a loop memory marker", i)
		}
		known, equal := indexRelation(asm[i].index.linearAt(32), oak[i].index)
		if known && !equal {
			return nil, fmt.Sprintf("the indices of write %d differ (asm %s, Oak %s)", i, asm[i].index, oak[i].index)
		}
		if asm[i].guard != nil {
			// Guarded on both sides: the guards must agree, and the values
			// — and the indices the linear forms cannot relate (an index
			// read through the log, a conditional) — where the guard holds
			// (elsewhere the store does not happen).
			// The pairs decide in order, so the guards are proven equivalent
			// before the index and the value: the Oak guard stands on both
			// sides of those, and a value the two sides build alike (their
			// reads aligned, alignReads) is equal by its structure alone.
			ga, go_ := truncate(asm[i].guard, 1), truncate(oak[i].guard, 1)
			pairs = append(pairs, writePair{asm: ga, oak: go_, width: 1, write: i})
			if !known {
				zero := constTerm(0, 32)
				pairs = append(pairs, writePair{asm: iteTerm(go_, asm[i].index, zero), oak: iteTerm(go_, oak[i].index, zero), width: 32, write: i})
			}
			zero := constTerm(0, width)
			pairs = append(pairs, writePair{asm: iteTerm(go_, asm[i].value, zero), oak: iteTerm(go_, oak[i].value, zero), width: width, write: i})
			continue
		}
		if !known {
			pairs = append(pairs, writePair{asm: asm[i].index, oak: oak[i].index, width: 32, write: i})
		}
		pairs = append(pairs, writePair{asm: asm[i].value, oak: oak[i].value, width: width, write: i})
	}
	return pairs, ""
}

// decideEffects decides the package cells and then the span memories
// either side writes, after the result's proven verdict when there is one.
func decideEffects(fn *Function, lowering *oakLowering, exec *pathExecutor, result *Verdict) Verdict {
	writesCells := len(exec.cells) > 0 || len(lowering.writtenCells()) > 0
	writesSpans := len(exec.writes) > 0 || len(lowering.writes) > 0
	if !writesCells && !writesSpans && result == nil {
		// A unit body with no effect on either side — an assert over a
		// call, a body whose stores the model tracks are none — leaves the
		// entry state as it is on both sides, so the sides agree
		// (docs/spec/94-assembler.md §8, unit bodies without effects;
		// Oak.UnitBodies: an empty effect log is the identity).
		return Verdict{Kind: VerdictProven, Message: fmt.Sprintf("asm unit %s: proven equal to its Oak body (a unit body that writes no package state and no span memory on either side)", fn.Name)}
	}
	if writesCells {
		verdict := decideCells(fn, lowering, exec, result)
		if verdict.Kind != VerdictProven || !writesSpans {
			return verdict
		}
		result = &verdict
	}
	return decideSpans(fn, lowering, exec, result)
}
